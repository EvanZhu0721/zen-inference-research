import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Rat.BigOperators
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

/-!
# A finite table that forces a proposal cost

Section 5 of *The proposal cost of skipping a read*. A reuse limit is
`none` for unlimited eligibility or `some l` for at most l positions.
The only inputs from the sampler are the two inequalities in `Charges`.
All infinite sums below have explicitly proved finite support on their
stated domains. Index i of a prefix represents exponent j = i + 1.
-/

noncomputable section
namespace DrawOrder

section Finite
variable {K : Type*} [LinearOrderedField K]

def excess (u a : K) (k : ℕ) : K := max (a ^ k - (1 - u)) 0

def prefixCost (u a : K) (k : ℕ) : K :=
  ∑ i ∈ range k, excess u a (i + 1)

def slope (b : K) (k : ℕ) : K :=
  ∑ i ∈ range k, ((i : K) + 1) * b ^ i

def intercept (δ b : K) (k : ℕ) : K :=
  ∑ i ∈ range k, ((i : K) * b ^ (i + 1) + (1 - δ))

theorem prefix_succ (u a : K) (k : ℕ) :
    prefixCost u a (k + 1) = prefixCost u a k + excess u a (k + 1) :=
  sum_range_succ _ _

theorem prefix_mono (u a : K) {m n : ℕ} (h : m ≤ n) :
    prefixCost u a m ≤ prefixCost u a n :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => le_max_right _ _)

/-- Induction leaves a nonnegative multiple of (a - b)² at each step. -/
theorem power_support {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ℕ) :
    ((i : K) + 1) * b ^ i * a ≤ a ^ (i + 1) + (i : K) * b ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    have h := mul_le_mul_of_nonneg_left ih ha
    have sq : 0 ≤ ((i : K) + 1) * b ^ i * (a - b) ^ 2 := by positivity
    simp only [pow_succ] at h ⊢
    linarith only [h, sq]

theorem prefix_support {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (δ : K) (k : ℕ) :
    slope b k * a ≤ prefixCost δ a k + intercept δ b k := by
  unfold slope prefixCost intercept
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold excess
  linarith only [power_support ha hb i,
    le_max_left (a ^ (i + 1) - (1 - δ)) (0 : K)]

theorem intercept_eq {δ b : K} {k : ℕ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hk : 1 - δ ≤ b ^ k) :
    intercept δ b k = b * slope b k - prefixCost δ b k := by
  unfold intercept slope prefixCost
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := hk.trans (pow_le_pow_of_le_one hb hb' (Nat.succ_le_of_lt (mem_range.mp hi)))
  rw [excess, max_eq_left (sub_nonneg.mpr h), pow_succ]
  ring

theorem intercept_pos {δ b : K} {k : ℕ} (hδ : δ < 1) (hb : 0 ≤ b) (hk : 0 < k) :
    0 < intercept δ b k := by
  have hp := sub_pos.mpr hδ
  exact sum_pos (fun i _ => add_pos_of_nonneg_of_pos (by positivity) hp)
    ⟨0, mem_range.mpr hk⟩

end Finite

/-! ## The literal fill in (9) at ρ = 0 -/

/-- Unlimited eligibility has G_k(0) = k and Δ_k = 1. For a finite
limit the first position with Δ_k = 0 is k = l, including l = 0. -/
def price (limit : Option ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  match limit with
  | none => k
  | some l => if k < l then k else (l : ℝ) + a / (1 - a)

def slot (u a : ℝ) (k : ℕ) : ℝ :=
  min ((1 - a) * a ^ k) (max (u - 1 + a ^ k) 0)

def fill (limit : Option ℕ) (u a : ℝ) : ℝ :=
  ∑' k : ℕ, slot u a k * price limit a k

def geometric (u a : ℝ) : ℝ := ∑' i : ℕ, excess u a (i + 1)

def rational (l : ℕ) (u a : ℝ) : ℝ := u * a / (1 - a) - (1 - u) * l

variable {a b u δ γ β : ℝ} {k n : ℕ} {limit : Option ℕ}

theorem slot_diff (ha : 0 ≤ a) (ha' : a ≤ 1) (u : ℝ) (k : ℕ) :
    slot u a k = excess u a k - excess u a (k + 1) := by
  have cap := mul_nonneg (sub_nonneg.mpr ha') (pow_nonneg ha k)
  unfold slot excess
  rw [pow_succ]
  rcases le_total (a ^ k * a) (1 - u) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero,
        show u - 1 + a ^ k = a ^ k - (1 - u) by ring]
    exact min_eq_right (max_le (by linarith only [h]) cap)
  · have h₁ : 0 ≤ a ^ k - (1 - u) := by linarith only [cap, h]
    rw [max_eq_left h₁, max_eq_left (sub_nonneg.mpr h),
        min_eq_left (le_trans (by linarith only [h] : (1-a)*a^k ≤ u-1+a^k)
          (le_max_left _ _))]
    ring

theorem excess_zero (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : a ^ k ≤ 1 - u)
    {j : ℕ} (hj : k ≤ j) : excess u a j = 0 :=
  max_eq_right (sub_nonpos.mpr ((pow_le_pow_of_le_one ha ha' hj).trans hk))

theorem geometric_eq (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : a ^ (k + 1) ≤ 1 - u) :
    geometric u a = prefixCost u a k := by
  apply tsum_eq_sum
  exact fun i hi => excess_zero ha ha' hk (Nat.succ_le_succ (not_lt.mp (mt mem_range.mpr hi)))

theorem prefix_le_geometric (ha : 0 ≤ a) (ha' : a < 1) (hu : u < 1) (k : ℕ) :
    prefixCost u a k ≤ geometric u a := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu) ha'
  have hz := (pow_le_pow_of_le_one ha ha'.le (show m ≤ max m k + 1 by omega)).trans hm.le
  rw [geometric_eq ha ha'.le hz]
  exact prefix_mono _ _ (le_max_right _ _)

theorem fill_eq_sum (limit : Option ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : a ^ k ≤ 1 - u) :
    fill limit u a = ∑ i ∈ range k, slot u a i * price limit a i := by
  apply tsum_eq_sum
  intro i hi
  have h : k ≤ i := not_lt.mp (mt mem_range.mpr hi)
  rw [slot_diff ha ha', excess_zero ha ha' hk h, excess_zero ha ha' hk (Nat.le_succ_of_le h)]
  ring

/-- Keep the boundary mass until the final cutoff is known. -/
theorem partial_fill (ha : 0 ≤ a) (ha' : a ≤ 1) (u : ℝ) (k : ℕ) :
    (∑ i ∈ range k, slot u a i * (i : ℝ)) + excess u a k * k = prefixCost u a k := by
  induction k with
  | zero => simp [prefixCost]
  | succ k ih =>
    rw [sum_range_succ, slot_diff ha ha', prefix_succ, ← ih]
    push_cast
    ring

theorem fill_unlimited (ha : 0 ≤ a) (ha' : a < 1) (hu : u < 1) :
    fill none u a = geometric u a := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu) ha'
  have hz := excess_zero ha ha'.le hk.le (le_refl k)
  rw [fill_eq_sum none ha ha'.le hk.le,
      geometric_eq ha ha'.le ((pow_le_pow_of_le_one ha ha'.le (Nat.le_succ k)).trans hk.le),
      ← partial_fill ha ha'.le, hz, zero_mul, add_zero]
  rfl


/-- Exact cost when the last eligible position is just before l. -/
def capped (u a : ℝ) (l : ℕ) : ℝ :=
  prefixCost u a l + excess u a l * (a / (1 - a))

theorem tail_slots (ha : 0 ≤ a) (ha' : a ≤ 1) (u : ℝ) (l m : ℕ) :
    (∑ i ∈ range m, slot u a (l + i)) = excess u a l - excess u a (l + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, slot_diff ha ha', ← add_assoc]
    ring

theorem fill_capped (ha : 0 ≤ a) (ha' : a < 1) (hu : u < 1) (l : ℕ) :
    fill (some l) u a = capped u a l := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu) ha'
  have hz := (pow_le_pow_of_le_one ha ha'.le (Nat.le_add_left m l)).trans hm.le
  rw [fill_eq_sum _ ha ha'.le hz, sum_range_add]
  have early : (∑ i ∈ range l, slot u a i * price (some l) a i) =
      ∑ i ∈ range l, slot u a i * (i : ℝ) := by
    refine sum_congr rfl fun i hi => ?_
    simp [price, mem_range.mp hi]
  have late (i : ℕ) : price (some l) a (l + i) = (l : ℝ) + a / (1 - a) :=
    if_neg (not_lt.mpr (Nat.le_add_right l i))
  simp only [early, late, ← sum_mul, tail_slots ha ha'.le, excess_zero ha ha'.le hz (le_refl _)]
  unfold capped
  rw [← partial_fill ha ha'.le]
  ring

/-- Extending the list cannot increase the cost. -/
theorem capped_antitone (ha : 0 ≤ a) (ha' : a < 1) (hu : u ≤ 1) :
    Antitone (capped u a) := by
  apply antitone_nat_of_succ_le
  intro l
  have ht : excess u a (l + 1) ≤ excess u a l * a := by
    unfold excess
    rw [pow_succ]
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_right (le_max_left (a ^ l - (1-u)) 0) ha,
        mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha'.le)]
    · exact mul_nonneg (le_max_right _ _) ha
  unfold capped
  rw [prefix_succ, add_assoc, add_le_add_iff_left, ← mul_div_assoc, ← mul_div_assoc]
  have hd := sub_pos.mpr ha'
  field_simp
  rw [div_le_div_iff hd hd]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht]) hd.le

/-- Replacing the positive parts by the signed terms yields the rational entry. -/
theorem raw_sum (ha' : a < 1) (u : ℝ) (l : ℕ) :
    (∑ i ∈ range l, (a ^ (i + 1) - (1 - u))) +
      (a ^ l - (1 - u)) * (a / (1 - a)) = rational l u a := by
  have hd := sub_ne_zero.mpr ha'.ne'
  induction l with
  | zero =>
    simp only [range_zero, sum_empty, pow_zero, rational, Nat.cast_zero]
    field_simp
  | succ l ih =>
    rw [sum_range_succ, add_assoc]
    calc
      _ = (∑ i ∈ range l, (a ^ (i + 1) - (1 - u))) +
          (a ^ l - (1 - u)) * (a / (1 - a)) - (1 - u) := by
            rw [pow_succ]
            field_simp
            ring
      _ = _ := by rw [ih]; unfold rational; push_cast; ring

theorem rational_le_capped (ha : 0 ≤ a) (ha' : a < 1) (u : ℝ) (l : ℕ) :
    rational l u a ≤ capped u a l := by
  rw [← raw_sum ha' u l]
  exact add_le_add (sum_le_sum fun _ _ => le_max_left _ _)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg ha (sub_nonneg.mpr ha'.le)))

theorem geometric_le_capped (ha : 0 ≤ a) (ha' : a < 1) (hu : u < 1) (l : ℕ) :
    geometric u a ≤ capped u a l := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu) ha'
  have hz := (pow_le_pow_of_le_one ha ha'.le (Nat.le_add_left m l)).trans hm.le
  apply le_trans _ (capped_antitone ha ha' hu.le (Nat.le_add_right l m))
  rw [capped, geometric_eq ha ha'.le
    ((pow_le_pow_of_le_one ha ha'.le (Nat.le_succ (l + m))).trans hz),
    excess_zero ha ha'.le hz (le_refl _), zero_mul, add_zero]

/-- Equation (19), including l = 0 and ties at the cutoff. -/
theorem fill_finite (ha : 0 ≤ a) (ha' : a < 1) (hu : u < 1) (l : ℕ) :
    fill (some l) u a = max (geometric u a) (rational l u a) := by
  rw [fill_capped ha ha' hu]
  refine le_antisymm ?_ (max_le (geometric_le_capped ha ha' hu l)
    (rational_le_capped ha ha' u l))
  rcases le_total (a ^ l) (1 - u) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    rw [capped, excess_zero ha ha'.le h (le_refl _), zero_mul, add_zero]
    exact prefix_le_geometric ha ha' hu l
  · refine le_trans ?_ (le_max_right _ _)
    rw [← raw_sum ha' u l, capped, excess, max_eq_left (sub_nonneg.mpr h)]
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr ?_)
    exact h.trans (pow_le_pow_of_le_one ha ha'.le (Nat.succ_le_of_lt (mem_range.mp hi)))

theorem geometric_le_fill (limit : Option ℕ) (ha : 0 ≤ a) (ha' : a < 1) (hu : u < 1) :
    geometric u a ≤ fill limit u a := by
  cases limit with
  | none => exact (fill_unlimited ha ha' hu).ge
  | some l => rw [fill_finite ha ha' hu]; exact le_max_left _ _

theorem fill_mono (limit : Option ℕ) (ha : 0 ≤ a) (ha' : a < 1)
    (hδ : δ ≤ u) (hu : u < 1) : fill limit δ a ≤ fill limit u a := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu) ha'
  rw [fill_eq_sum _ ha ha'.le (hk.le.trans (sub_le_sub_left hδ 1)),
      fill_eq_sum _ ha ha'.le hk.le]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ ?_
  · exact min_le_min le_rfl (max_le_max (by linarith only [hδ]) le_rfl)
  · have hd := sub_pos.mpr ha'
    cases limit with
    | none => exact Nat.cast_nonneg _
    | some l => rw [price]; split <;> positivity

theorem fill_nonneg (limit : Option ℕ) (ha : 0 ≤ a) (ha' : a < 1) (hu : u < 1) :
    0 ≤ fill limit u a := by
  apply le_trans _ (geometric_le_fill limit ha ha' hu)
  simpa [prefixCost] using prefix_le_geometric ha ha' hu 0


/-! ## Selecting a branch and deriving its supporting line -/

/-- Finite evidence for the value one on a single branch. The other branch
may be larger without invalidating the resulting lower bound. -/
def Branch (limit : Option ℕ) (δ b g : ℝ) : Prop :=
  (∃ k : ℕ, 1 - δ < b ^ k ∧ b ^ (k+1) ≤ 1 - δ ∧
    prefixCost δ b k = 1 ∧ g = slope b k) ∨
  (∃ l : ℕ, limit = some l ∧ rational l δ b = 1 ∧ g = δ / (1-b)^2)

/-- With a strict break the slope is the ordinary derivative too.
At a tie only the supporting inequality is needed. -/
theorem unlimited_derivative (hδ : δ < 1) (hb : 0 < b) (hb' : b < 1)
    (hk : 1 - δ < b ^ k) (hn : b ^ (k+1) < 1 - δ) :
    HasDerivAt (fill none δ) (slope b k) b := by
  have hp : HasDerivAt (fun x : ℝ => ∑ i ∈ range k, (x ^ (i+1) - (1-δ)))
      (slope b k) b := by
    unfold slope
    refine HasDerivAt.sum (A := fun i (x : ℝ) => x ^ (i+1) - (1-δ)) ?_
    intro i _
    simpa using (hasDerivAt_pow (i+1) b).sub_const (1-δ)
  apply hp.congr_of_eventuallyEq
  have he := (continuous_id.pow k).continuousAt (x := b) |>.eventually_mem (Ioi_mem_nhds hk)
  have hf := (continuous_id.pow (k+1)).continuousAt (x := b) |>.eventually_mem (Iio_mem_nhds hn)
  filter_upwards [Ioo_mem_nhds hb hb', he, hf] with x hx hxk hxn
  change 1 - δ < x ^ k at hxk
  change x ^ (k+1) < 1 - δ at hxn
  rw [fill_unlimited hx.1.le hx.2 hδ, geometric_eq hx.1.le hx.2.le hxn.le]
  refine sum_congr rfl fun i hi => max_eq_left (sub_nonneg.mpr ?_)
  exact hxk.le.trans (pow_le_pow_of_le_one hx.1.le hx.2.le (Nat.succ_le_of_lt (mem_range.mp hi)))

theorem geometric_branch (limit : Option ℕ) (hδ : 0 < δ) (hδ' : δ < 1)
    (hb : 0 < b) (hb' : b < 1) (h : geometric δ b = 1) :
    ∃ g, Branch limit δ b g := by
  have hex : ∃ m : ℕ, b ^ (m + 1) ≤ 1 - δ := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hδ') hb'
    exact ⟨m, (pow_le_pow_of_le_one hb.le hb'.le (Nat.le_succ m)).trans hm.le⟩
  let k := Nat.find hex
  have hn : b ^ (k + 1) ≤ 1 - δ := Nat.find_spec hex
  have hp : 1 - δ < b ^ k := by
    by_cases hk : k = 0
    · rw [hk, pow_zero]; linarith
    · have hm : k - 1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero hk) one_pos
      have he := lt_of_not_ge (Nat.find_min hex hm)
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)] at he
  rw [geometric_eq hb.le hb'.le hn] at h
  exact ⟨slope b k, Or.inl ⟨k, hp, hn, h, rfl⟩⟩

theorem branch_at_root (hδ : 0 < δ) (hδ' : δ < 1) (hb : 0 < b) (hb' : b < 1)
    (h : fill limit δ b = 1) : ∃ g, Branch limit δ b g := by
  cases limit with
  | none =>
    rw [fill_unlimited hb.le hb' hδ'] at h
    exact geometric_branch _ hδ hδ' hb hb' h
  | some l =>
    rw [fill_finite hb.le hb' hδ'] at h
    rcases le_total (rational l δ b) (geometric δ b) with hle | hle
    · rw [max_eq_left hle] at h
      exact geometric_branch _ hδ hδ' hb hb' h
    · rw [max_eq_right hle] at h
      exact ⟨_, Or.inr ⟨l, rfl, h, rfl⟩⟩

theorem rational_intercept (hb' : b < 1) {l : ℕ} (h : rational l δ b = 1) :
    b * (δ / (1-b)^2) - 1 = δ * b^2 / (1-b)^2 + (1-δ) * l := by
  have hd := sub_ne_zero.mpr hb'.ne'
  calc
    _ = b * (δ / (1-b)^2) - rational l δ b := by rw [h]
    _ = _ := by unfold rational; field_simp; ring

theorem rational_gap (ha' : a < 1) (hb' : b < 1) (δ : ℝ) (l : ℕ) :
    rational l δ a - rational l δ b - δ / (1-b)^2 * (a-b) =
      δ * (a-b)^2 / ((1-a) * (1-b)^2) := by
  have h₁ := sub_ne_zero.mpr ha'.ne'
  have h₂ := sub_ne_zero.mpr hb'.ne'
  unfold rational
  field_simp
  ring

/-- The line is a consequence of powers and the exact rational gap.
Only the powers active at b are needed, even if a has a much longer prefix. -/
theorem support_of_branch {g : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hb : 0 < b) (hb' : b < 1) (h : Branch limit δ b g) :
    0 < b*g - 1 ∧ ∀ a : ℝ, 0 ≤ a → a < 1 → g*a ≤ fill limit δ a + (b*g - 1) := by
  rcases h with ⟨k, hk, _, hone, rfl⟩ | ⟨l, rfl, hone, rfl⟩
  · have hk' : 0 < k := Nat.pos_of_ne_zero (by
      intro h0
      simp [h0, prefixCost] at hone)
    have hi := intercept_eq hb.le hb'.le hk.le
    rw [hone] at hi
    refine ⟨hi ▸ intercept_pos hδ' hb.le hk', ?_⟩
    intro a ha ha'
    rw [← hi]
    exact (prefix_support ha hb.le δ k).trans (add_le_add_right
      ((prefix_le_geometric ha ha' hδ' k).trans (geometric_le_fill limit ha ha' hδ')) _)
  · constructor
    · rw [rational_intercept hb' hone]
      have hd := sub_pos.mpr hb'
      have hp := sub_pos.mpr hδ'
      positivity
    · intro a ha ha'
      have hd := sub_pos.mpr ha'
      have he := sub_pos.mpr hb'
      have hgap := rational_gap ha' hb' δ l
      have hsq : 0 ≤ δ * (a-b)^2 / ((1-a) * (1-b)^2) := by positivity
      rw [fill_finite ha ha' hδ']
      linarith only [hgap, hsq, hone, le_max_right (geometric δ a) (rational l δ a)]

/-! ## The root used by the finite construction -/

theorem continuous_excess (δ : ℝ) (i : ℕ) : Continuous (fun x => excess δ x i) :=
  ((continuous_id.pow i).sub continuous_const).max continuous_const

theorem continuous_prefix (δ : ℝ) (k : ℕ) : Continuous (fun x => prefixCost δ x k) := by
  unfold prefixCost
  exact continuous_finset_sum _ (fun i _ => continuous_excess δ (i + 1))

theorem continuous_fill (limit : Option ℕ) (hδ : δ < 1) {c : ℝ} (hc : c < 1) :
    ContinuousOn (fill limit δ) (Set.Icc 0 c) := by
  cases limit with
  | none =>
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hδ) hc
    apply (continuous_prefix δ m).continuousOn.congr
    intro x hx
    have h := hx.2.trans_lt hc
    rw [fill_unlimited hx.1 h hδ]
    exact geometric_eq hx.1 h.le ((pow_le_pow_of_le_one hx.1 h.le (Nat.le_succ m)).trans
      ((pow_le_pow_left hx.1 hx.2 m).trans hm.le))
  | some l =>
    have hdiv : ContinuousOn (fun x : ℝ => x / (1-x)) (Set.Icc 0 c) :=
      continuousOn_id.div (continuousOn_const.sub continuousOn_id)
        (fun x hx => sub_ne_zero.mpr (hx.2.trans_lt hc).ne')
    have hcost := (continuous_prefix δ l).continuousOn.add
      ((continuous_excess δ l).continuousOn.mul hdiv)
    exact hcost.congr fun x hx => fill_capped hx.1 (hx.2.trans_lt hc) hδ l

theorem prefix_zero (hδ : δ < 1) (m : ℕ) : prefixCost δ 0 m = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [excess, zero_pow (Nat.succ_ne_zero i), max_eq_right (by linarith)]

theorem fill_zero (limit : Option ℕ) (hδ : δ < 1) : fill limit δ 0 = 0 := by
  cases limit with
  | none =>
    rw [fill_unlimited le_rfl zero_lt_one hδ,
      geometric_eq le_rfl zero_le_one (k := 0) (by simp; linarith), prefix_zero hδ]
  | some l =>
    rw [fill_capped le_rfl zero_lt_one hδ, capped, prefix_zero hδ]
    simp

/-- A fixed finite prefix crosses 2 before x = 1. No infinite series
is evaluated at the endpoint x = 1. -/
theorem root_exists (limit : Option ℕ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ fill limit δ b = 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have h₁ : prefixCost δ 1 m = (m : ℝ) * δ := by
    simp [prefixCost, excess, max_eq_left hδ.le]
  have h₂ : (2 : ℝ) ∈ Set.Ioo (prefixCost δ 0 m) (prefixCost δ 1 m) := by
    rw [h₁, prefix_zero hδ']
    exact ⟨by norm_num, (div_lt_iff hδ).mp hm⟩
  obtain ⟨c, hc, he⟩ := intermediate_value_Ioo zero_le_one
    (continuous_prefix δ m).continuousOn h₂
  have h₃ : (1 : ℝ) ∈ Set.Ioo (fill limit δ 0) (fill limit δ c) := by
    rw [fill_zero limit hδ']
    have hl := (prefix_le_geometric hc.1.le hc.2 hδ' m).trans
      (geometric_le_fill limit hc.1.le hc.2 hδ')
    exact ⟨zero_lt_one, by linarith only [hl, he]⟩
  obtain ⟨b, hb, hr⟩ := intermediate_value_Ioo hc.1.le (continuous_fill limit hδ' hc.2) h₃
  exact ⟨b, hb.1, hb.2.trans hc.2, hr⟩

theorem root_order (hδ : 0 < δ) (hδ' : δ < 1) (hb : 0 < b) (hb' : b < 1)
    (hr : fill limit δ b = 1) (ha : 0 ≤ a) (ha' : a < 1)
    (hv : fill limit δ a ≤ 1) : a ≤ b := by
  obtain ⟨g, hg⟩ := branch_at_root hδ hδ' hb hb' hr
  obtain ⟨hβ, hs⟩ := support_of_branch hδ hδ' hb hb' hg
  have hg' : 0 < g := pos_of_mul_pos_right (by linarith only [hβ] : 0 < b*g) hb.le
  exact le_of_mul_le_mul_left (by linarith only [hv, hs a ha ha']) hg'

theorem unique_root (limit : Option ℕ) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃! b : ℝ, 0 < b ∧ b < 1 ∧ fill limit δ b = 1 := by
  obtain ⟨b, hb, hb', hr⟩ := root_exists limit hδ hδ'
  refine ⟨b, ⟨hb, hb', hr⟩, ?_⟩
  rintro a ⟨ha, ha', hv⟩
  exact le_antisymm (root_order hδ hδ' hb hb' hr ha.le ha' hv.le)
    (root_order hδ hδ' ha ha' hv hb.le hb' hr.le)


/-! ## Positive tables, with columns indexed by Option (Fin n) -/

section Scalars
variable {K : Type*} [LinearOrderedField K]

def common (n : ℕ) (β : K) : K := n / ((n : K) + β)

def baseline (n : ℕ) (β : K) : K := (1 + β) * common n β

def eta (n : ℕ) (β : K) : K := 1 / ((n : K) + β)

def threshold (n : ℕ) (β γ : K) : K := ((n : K) * γ - 1) / ((n : K) + β)

def row (n : ℕ) (β : K) (i : Fin n) : Option (Fin n) → K
  | none => ((n : K) - 1) / ((n : K) + β)
  | some j => (1 / (n : K) + if i = j then β else 0) / ((n : K) + β)

def envelope (n : ℕ) (β d : K) : Option (Fin n) → K
  | none => ((n : K) - 1) / ((n : K) + β)
  | some _ => (1 / (n : K) + d) / ((n : K) + β)

end Scalars

/-- The formulas for h and S are witnessed by attained column bounds. -/
structure TableFacts (n : ℕ) (β : ℝ) : Prop where
  positive : ∀ i j, 0 < row n β i j
  normalized : ∀ i, ∑ j, row n β i j = 1
  distinct : Function.Injective (row n β)
  minima : ∀ j, IsLeast (Set.range (fun i => row n β i j)) (envelope n β 0 j)
  maxima : ∀ j, IsGreatest (Set.range (fun i => row n β i j)) (envelope n β β j)
  sumMin : ∑ j, envelope n β 0 j = common n β
  sumMax : ∑ j, envelope n β β j = baseline n β
  etaPos : 0 < eta n β
  etaLt : eta n β < common n β
  commonLt : common n β < 1
  baselineGt : 1 < baseline n β

theorem table_facts (hn : 2 ≤ n) (hβ : 0 < β) : TableFacts n β := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn₁
  have hd := add_pos hn₀ hβ
  have sep : 1 / (n : ℝ) / (n + β) < (1 / (n : ℝ) + β) / (n + β) :=
    (div_lt_div_right hd).mpr (lt_add_of_pos_right _ hβ)
  have env (d : ℝ) : ∑ j, envelope n β d j = (1+d) * common n β := by
    rw [Fintype.sum_option]
    simp only [envelope, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, common]
    field_simp
    ring
  let i₀ : Fin n := ⟨0, by omega⟩
  constructor
  · intro i j
    cases j with
    | none => exact div_pos (sub_pos.mpr hn₁) hd
    | some j => simp only [row]; split <;> positivity
  · intro i
    rw [Fintype.sum_option]
    simp only [row, ← Finset.sum_div, sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, if_true]
    field_simp
    ring
  · intro i j hij
    by_contra h
    have he := congrFun hij (some j)
    simp [row, h] at he
    exact sep.ne (by simpa only [one_div] using he)
  · intro j
    cases j with
    | none => exact ⟨⟨i₀, rfl⟩, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩
    | some j =>
      obtain ⟨i, hi⟩ := Fintype.exists_ne_of_one_lt_card
        (show 1 < Fintype.card (Fin n) by simpa using (show 1 < n from hn)) j
      refine ⟨⟨i, by simp [row, envelope, hi]⟩, ?_⟩
      rintro _ ⟨r, rfl⟩
      by_cases h : r = j
      · simpa [row, envelope, h] using sep.le
      · simp [row, envelope, h]
  · intro j
    cases j with
    | none => exact ⟨⟨i₀, rfl⟩, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩
    | some j =>
      refine ⟨⟨j, by simp [row, envelope]⟩, ?_⟩
      rintro _ ⟨r, rfl⟩
      by_cases h : r = j
      · simp [row, envelope, h]
      · simpa [row, envelope, h] using sep.le
  · simpa using env 0
  · exact env β
  · exact div_pos one_pos hd
  · exact (div_lt_div_right hd).mpr hn₁
  · exact (div_lt_one hd).mpr (lt_add_of_pos_right _ hβ)
  · rw [baseline, common, ← mul_div_assoc, lt_div_iff hd]
    linarith only [mul_pos (sub_pos.mpr hn₁) hβ]

theorem threshold_eq (n : ℕ) (β γ : ℝ) :
    γ * common n β - eta n β = threshold n β γ := by
  unfold common eta threshold
  rw [← mul_div_assoc, ← sub_div, mul_comm γ]

theorem enough_rows (hβ : 0 < β) (hd : δ < γ) (n : ℕ) :
    δ ≤ threshold n β γ ↔ (1 + δ * β) / (γ - δ) ≤ n := by
  have hden := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) hβ
  rw [threshold, le_div_iff hden, div_le_iff (sub_pos.mpr hd)]
  constructor <;> intro h <;> linarith only [h]

theorem choose_rows (hβ : 0 < β) (hd : δ < γ) :
    ∃ n : ℕ, 2 ≤ n ∧ δ ≤ threshold n β γ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + δ * β) / (γ - δ))
  exact ⟨max 2 n, le_max_left _ _, (enough_rows hβ hd _).mpr
    (hn.le.trans (Nat.cast_le.mpr (le_max_right _ _)))⟩


/-! ## From the charges in (15) and (17) to the ratio -/

/-- W denotes the expectation in (15). No proposal probabilities beyond
a = 1 - q₀ occur in these two inequalities. -/
structure Charges (limit : Option ℕ) (n : ℕ) (β γ a C W : ℝ) : Prop where
  waste : baseline n β - common n β + W ≤ a * C
  slots : fill limit (max (γ * common n β - eta n β) 0) a ≤ W

variable {C W g : ℝ}

/-- Both links of the displayed price comparison in Section 5. -/
theorem price_comparison (hn : 2 ≤ n) (hβ : 0 < β) (hγ : γ < 1)
    (hnδ : δ ≤ threshold n β γ) (ha : 0 < a) (ha' : a < 1)
    (hc : Charges limit n β γ a C W) :
    (β + fill limit δ a / common n β) / (1+β) ≤ a*C / baseline n β ∧
    (β + fill limit δ a) / (1+β) ≤ (β + fill limit δ a / common n β) / (1+β) := by
  have t := table_facts hn hβ
  have hh := t.etaPos.trans t.etaLt
  have hS := zero_lt_one.trans t.baselineGt
  have hden := add_pos one_pos hβ
  have hu : max (γ * common n β - eta n β) 0 < 1 := by
    apply max_lt _ zero_lt_one
    have h := mul_lt_mul_of_pos_right hγ hh
    linarith only [h, t.etaPos, t.commonLt]
  rw [← threshold_eq] at hnδ
  have hv := hnδ.trans (le_max_left _ 0)
  have hF := (fill_mono limit ha.le ha' hv hu).trans hc.slots
  have hz : β * common n β + fill limit δ a ≤ a*C := by
    have hw := hc.waste
    unfold baseline at hw
    linarith only [hw, hF]
  constructor
  · rw [div_le_div_iff hden hS, baseline]
    calc
      _ = (β * common n β + fill limit δ a) * (1+β) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hz hden.le
  · refine div_le_div_of_nonneg_right ?_ hden.le
    apply add_le_add_left
    rw [le_div_iff hh]
    exact mul_le_of_le_one_right (fill_nonneg limit ha.le ha' (hv.trans_lt hu)) t.commonLt.le

/-- No deadline. The sampler can choose any a in (0,1) after seeing the table. -/
theorem force_price (hδ : 0 < δ) (hd : δ < γ) (hγ : γ < 1)
    (hb : 0 < b) (hb' : b < 1) (hbranch : Branch limit δ b g)
    (he : β = b*g - 1) (hn : 2 ≤ n) (hnδ : δ ≤ threshold n β γ)
    (ha : 0 < a) (ha' : a < 1) (hc : Charges limit n β γ a C W) :
    1 / b ≤ C / baseline n β := by
  obtain ⟨hβ, hs⟩ := support_of_branch hδ (hd.trans hγ) hb hb' hbranch
  rw [← he] at hβ hs
  obtain ⟨hc₁, hc₂⟩ := price_comparison hn hβ hγ hnδ ha ha' hc
  have hline : a/b ≤ (β + fill limit δ a) / (1+β) := by
    rw [div_le_div_iff hb (add_pos one_pos hβ), show 1+β = b*g by linarith only [he]]
    linarith only [mul_le_mul_of_nonneg_right (hs a ha.le ha') hb.le]
  have h := (hline.trans hc₂).trans hc₁
  rw [mul_div_assoc, show a / b = a * (1 / b) by ring] at h
  exact le_of_mul_le_mul_left h ha

/-- A finite table exists before a, C and W are quantified. -/
theorem finite_forcing (limit : Option ℕ) (hδ : 0 < δ) (hd : δ < γ) (hγ : γ < 1) :
    ∃ (b β : ℝ) (n : ℕ), 0 < b ∧ b < 1 ∧ fill limit δ b = 1 ∧
      0 < β ∧ 2 ≤ n ∧ δ ≤ threshold n β γ ∧ TableFacts n β ∧
      ∀ a C W : ℝ, 0 < a → a < 1 → Charges limit n β γ a C W →
        1 / b ≤ C / baseline n β := by
  have hδ' := hd.trans hγ
  obtain ⟨b, hb, hb', hr⟩ := root_exists limit hδ hδ'
  obtain ⟨g, hg⟩ := branch_at_root hδ hδ' hb hb' hr
  have hβ := (support_of_branch hδ hδ' hb hb' hg).1
  obtain ⟨n, hn, hnδ⟩ := choose_rows hβ hd
  exact ⟨b, b*g-1, n, hb, hb', hr, hβ, hn, hnδ, table_facts hn hβ,
    fun _ _ _ ha ha' hc => force_price hδ hd hγ hb hb' hg rfl hn hnδ ha ha' hc⟩


/-! ## Approaching the price at γ with finite tables -/

/-- At a fixed interior proposal weight, a common finite cutoff works
for every u ≤ γ. Interpolate to a value strictly between 1 and the
price at γ. -/
theorem lower_mass (hγ : 0 < γ) (hγ' : γ < 1) (ha : 0 ≤ a) (ha' : a < 1)
    (hh : 1 < fill limit γ a) : ∃ δ : ℝ, 0 < δ ∧ δ < γ ∧ 1 < fill limit δ a := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hγ') ha'
  let F (u : ℝ) := ∑ i ∈ range k, slot u a i * price limit a i
  have hF (u : ℝ) (hu : u ≤ γ) : fill limit u a = F u :=
    fill_eq_sum _ ha ha'.le (hk.le.trans (sub_le_sub_left hu 1))
  have cont : Continuous F := by
    dsimp only [F, slot]
    refine continuous_finset_sum _ fun i _ => ?_
    exact (continuous_const.min
      (((continuous_id.sub continuous_const).add continuous_const).max continuous_const)).mul
        continuous_const
  have hz : F 0 = 0 := by
    rw [← hF 0 hγ.le, fill_eq_sum limit ha ha'.le (k := 0) (by simp)]
    simp
  rw [hF γ le_rfl] at hh
  obtain ⟨y, hy, hy'⟩ := exists_between hh
  obtain ⟨δ, hd, he⟩ := intermediate_value_Ioo hγ.le cont.continuousOn
    (show y ∈ Set.Ioo (F 0) (F γ) from ⟨hz.symm ▸ zero_lt_one.trans hy, hy'⟩)
  exact ⟨δ, hd.1, hd.2, by rwa [hF δ hd.2.le, he]⟩

/-- The lower half of the limiting argument with explicit quantifiers.
No interchange of an infimum with a limit is needed. -/
theorem approach_price (hγ : 0 < γ) (hγ' : γ < 1) (hb : 0 < b) (hb' : b < 1)
    (hr : fill limit γ b = 1) {R : ℝ} (hR : 0 < R) (hlt : R < 1/b) :
    ∃ (δ β : ℝ) (n : ℕ), 0 < δ ∧ δ < γ ∧ 0 < β ∧ 2 ≤ n ∧
      δ ≤ threshold n β γ ∧ TableFacts n β ∧
      ∀ a C W : ℝ, 0 < a → a < 1 → Charges limit n β γ a C W →
        R < C / baseline n β := by
  have hbr : b < 1/R := (lt_div_iff hR).mpr (by
    rw [mul_comm]; exact (lt_div_iff hb).mp hlt)
  obtain ⟨c, hbc, hc⟩ := exists_between (lt_min hb' hbr)
  have hc₀ := hb.trans hbc
  obtain ⟨hc₁, hcR⟩ := lt_min_iff.mp hc
  have hh : 1 < fill limit γ c := lt_of_not_ge fun h =>
    hbc.not_le (root_order hγ hγ' hb hb' hr hc₀.le hc₁ h)
  obtain ⟨δ, hδ, hd, hhigh⟩ := lower_mass hγ hγ' hc₀.le hc₁ hh
  have hδ' := hd.trans hγ'
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Ioo hc₀.le (continuous_fill limit hδ' hc₁)
    (show (1 : ℝ) ∈ Set.Ioo (fill limit δ 0) (fill limit δ c) from
      ⟨by rw [fill_zero limit hδ']; exact zero_lt_one, hhigh⟩)
  obtain ⟨d, β, n, hd₀, hd₁, hde, hβ, hn, hnδ, ht, hforce⟩ :=
    finite_forcing limit hδ hd hγ'
  have hdx := root_order hδ hδ' hx.1 (hx.2.trans hc₁) hxe hd₀.le hd₁ hde.le
  have hdR : d < 1/R := hdx.trans_lt (hx.2.trans hcR)
  have hRd : R < 1/d := (lt_div_iff hd₀).mpr (by
    rw [mul_comm]; exact (lt_div_iff hR).mp hdR)
  exact ⟨δ, β, n, hδ, hd, hβ, hn, hnδ, ht,
    fun a C W ha ha' hw => hRd.trans_le (hforce a C W ha ha' hw)⟩

/-! ## Three quarters with unlimited reuse -/

/-- Arithmetic checks, including the first excluded position and the
row count just below the threshold. -/
structure Arithmetic (K : Type) [LinearOrderedField K] : Prop where
  deltaPos : (0 : K) < 755/1024
  deltaLt : (755/1024 : K) < 3/4
  bPos : (0 : K) < 3/4
  bLt : (3/4 : K) < 1
  fourth : (1 - 755/1024 : K) < (3/4)^4
  fifth : (3/4 : K)^5 < 1 - 755/1024
  value : prefixCost (755/1024 : K) (3/4) 4 = 1
  derivative : slope (3/4 : K) 4 = 47/8
  betaEq : (109/32 : K) = (3/4)*(47/8) - 1
  rowCut : ((1 + (755/1024)*(109/32)) / (3/4 - 755/1024) : K) = 8851/32
  below : threshold 276 (109/32 : K) (3/4) - 755/1024 = -(247/9155584)
  above : threshold 277 (109/32 : K) (3/4) - 755/1024 = 169/9188352
  hEq : common 277 (109/32 : K) = 8864/8973
  etaEq : eta 277 (109/32 : K) = 32/8973
  sEq : baseline 277 (109/32 : K) = 13019/2991
  ratio : (1 / (3/4) : K) = 4/3

theorem rational_certificate : Arithmetic ℚ := by
  constructor <;> norm_num [prefixCost, slope, excess, sum_range_succ, max_def,
    threshold, common, eta, baseline]

theorem real_certificate : Arithmetic ℝ := by
  have q := rational_certificate
  constructor
  · simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_strictMono (K := ℝ) q.deltaPos)
  · simpa using (Rat.cast_strictMono (K := ℝ) q.deltaLt)
  · simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_strictMono (K := ℝ) q.bPos)
  · simpa using (Rat.cast_strictMono (K := ℝ) q.bLt)
  · simpa using (Rat.cast_strictMono (K := ℝ) q.fourth)
  · simpa using (Rat.cast_strictMono (K := ℝ) q.fifth)
  · simpa [prefixCost, excess] using congrArg (fun x : ℚ => (x : ℝ)) q.value
  · simpa [slope] using congrArg (fun x : ℚ => (x : ℝ)) q.derivative
  · simpa using congrArg (fun x : ℚ => (x : ℝ)) q.betaEq
  · simpa using congrArg (fun x : ℚ => (x : ℝ)) q.rowCut
  · simpa [threshold] using congrArg (fun x : ℚ => (x : ℝ)) q.below
  · simpa [threshold] using congrArg (fun x : ℚ => (x : ℝ)) q.above
  · simpa [common] using congrArg (fun x : ℚ => (x : ℝ)) q.hEq
  · simpa [eta] using congrArg (fun x : ℚ => (x : ℝ)) q.etaEq
  · simpa [baseline, common] using congrArg (fun x : ℚ => (x : ℝ)) q.sEq
  · simpa only [Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using
      congrArg (fun x : ℚ => (x : ℝ)) q.ratio


theorem rows_277 (n : ℕ) :
    (755/1024 : ℝ) ≤ threshold n (109/32) (3/4) ↔ 277 ≤ n := by
  rw [enough_rows (by norm_num : (0 : ℝ) < 109/32) real_certificate.deltaLt,
      real_certificate.rowCut]
  constructor
  · intro h
    by_contra hc
    have h' : (n : ℝ) ≤ 276 := by exact_mod_cast (by omega : n ≤ 276)
    linarith
  · intro h
    have h' : (277 : ℝ) ≤ n := by exact_mod_cast h
    linarith

theorem table_277 :
    TableFacts 277 (109/32) ∧
    fill none (755/1024) (3/4) = 1 ∧
    HasDerivAt (fill none (755/1024)) (47/8) (3/4) ∧
    Branch none (755/1024) (3/4) (47/8) := by
  have q := real_certificate
  have hd := q.deltaLt.trans q.bLt
  refine ⟨table_facts (by norm_num) (by norm_num), ?_, ?_,
    Or.inl ⟨4, q.fourth, q.fifth.le, q.value, q.derivative.symm⟩⟩
  · rw [fill_unlimited q.bPos.le q.bLt hd,
      geometric_eq q.bPos.le q.bLt.le (k := 4) q.fifth.le, q.value]
  · rw [← q.derivative]
    exact unlimited_derivative hd q.bPos q.bLt q.fourth q.fifth

/-- The only sampler premises are the two charges and the open domain of a.
Here z = S-h and v = max (γh-η) 0 are evaluated explicitly. -/
theorem three_quarters (ha : 0 < a) (ha' : a < 1)
    (h15 : 30193/8973 + W ≤ a * C) (h17 : fill none (6616/8973) a ≤ W) :
    4/3 ≤ C / (13019/2991) := by
  have q := real_certificate
  have hc : Charges none 277 (109/32) (3/4) a C W := by
    constructor
    · rw [q.sEq, q.hEq, show (13019/2991 - 8864/8973 : ℝ) = 30193/8973 by norm_num]
      exact h15
    · rw [q.hEq, q.etaEq, show max ((3/4 : ℝ) * (8864/8973) - 32/8973) 0 = 6616/8973 by
        norm_num [max_def]]
      exact h17
  rw [← q.ratio, ← q.sEq]
  exact force_price q.deltaPos q.deltaLt q.bLt q.bPos q.bLt table_277.2.2.2
    q.betaEq (by norm_num) ((rows_277 277).mpr le_rfl) ha ha' hc

end DrawOrder
end

#print axioms DrawOrder.power_support
#print axioms DrawOrder.fill_unlimited
#print axioms DrawOrder.fill_finite
#print axioms DrawOrder.support_of_branch
#print axioms DrawOrder.unique_root
#print axioms DrawOrder.table_facts
#print axioms DrawOrder.price_comparison
#print axioms DrawOrder.force_price
#print axioms DrawOrder.finite_forcing
#print axioms DrawOrder.approach_price
#print axioms DrawOrder.rational_certificate
#print axioms DrawOrder.real_certificate
#print axioms DrawOrder.rows_277
#print axioms DrawOrder.table_277
#print axioms DrawOrder.three_quarters
