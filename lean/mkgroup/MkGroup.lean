import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Function

/-!
# Retaining a convex witness under deterministic output coarsening

All probabilities and prices are real. No optimization over trees is defined here.
The input to the partition argument is a convex reward and a finite array of
signed posteriors. The last theorems expose the support inequalities needed to
interpret the result as a price bound.
-/

noncomputable section
namespace MkGroup
open Finset

variable {Y J : Type*} {p b : Y → ℝ} {φ : ℝ → ℝ} {a H r θ : ℝ}

/-- Zero posterior has zero rate by real division in Lean. -/
def rate (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ x / |x|

theorem rate_identity (h0 : φ 0 = 0) (x : ℝ) : |x| * rate φ x = φ x := by
  by_cases hx : x = 0
  · simp [hx, h0]
  exact mul_div_cancel₀ _ (abs_ne_zero.mpr hx)

/-- A direction has two values. Zero is assigned to the positive side. -/
def side (x : ℝ) : Bool := decide (0 ≤ x)

def dir (d : Bool) : ℝ := if d then 1 else -1

theorem dir_abs (d : Bool) : |dir d| = 1 := by cases d <;> simp [dir]

theorem side_spec (x : ℝ) : dir (side x) * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [side, dir, hx, abs_of_nonneg hx]
  simp [side, dir, hx, abs_of_neg (lt_of_not_ge hx)]

/-- Secant slopes from the origin on either ray. The left endpoint may be zero. -/
theorem rate_mono (hc : ConvexOn ℝ (Set.Icc (-a) a) φ) (h0 : φ 0 = 0)
    {x y : ℝ} {d : Bool} (hx : dir d * x = |x|) (hy : dir d * y = |y|)
    (hxy : |x| ≤ |y|) (hya : |y| ≤ a) (hφ : 0 ≤ φ y) :
    rate φ x ≤ rate φ y := by
  by_cases h : x = 0
  · simpa [h, rate] using div_nonneg hφ (abs_nonneg y)
  have px := abs_pos.mpr h
  have py := px.trans_le hxy
  have ha := py.trans_le hya
  have hd : dir d ≠ 0 := abs_pos.mp (by rw [dir_abs]; exact one_pos)
  have he : |x| / |y| * y = x := by
    apply mul_left_cancel₀ hd
    rw [mul_left_comm, hy, hx, div_mul_cancel₀ _ py.ne']
  have ht := (div_le_one py).2 hxy
  have hv := hc.2 (show y ∈ Set.Icc (-a) a from abs_le.mp hya)
    (show (0 : ℝ) ∈ Set.Icc (-a) a from ⟨neg_nonpos.mpr ha.le, ha.le⟩)
    (div_nonneg px.le py.le) (sub_nonneg.mpr ht) (add_sub_cancel _ _)
  simp only [smul_eq_mul, he, mul_zero, h0, add_zero] at hv
  unfold rate
  rw [div_le_iff px]
  exact hv.trans_eq (by ring)

/-- Endpoint control from the symmetric two-letter test. -/
theorem rate_cap (hc : ConvexOn ℝ (Set.Icc (-a) a) φ) (h0 : φ 0 = 0)
    (hn : ∀ x, 0 ≤ φ x) (ha : 0 < a) {S : ℝ} (hs : φ a + φ (-a) ≤ 2 * S)
    {x : ℝ} (hx : |x| ≤ a) : rate φ x ≤ 2 * S / a := by
  let d := side x
  have hy : |dir d * a| = a := by rw [abs_mul, dir_abs, one_mul, abs_of_pos ha]
  have hd : dir d * (dir d * a) = |dir d * a| := by
    rw [hy]
    cases d <;> simp [dir]
  refine (rate_mono hc h0 (side_spec x) hd (by rw [hy]; exact hx) hy.le (hn _)).trans ?_
  unfold rate
  rw [hy]
  apply div_le_div_of_nonneg_right _ ha.le
  cases d <;> simp [dir] <;> linarith [hn a, hn (-a)]

def mass (p : Y → ℝ) (s : Finset Y) := ∑ i ∈ s, p i
def moment (p b : Y → ℝ) (s : Finset Y) := ∑ i ∈ s, p i * b i
def post (p b : Y → ℝ) (s : Finset Y) := moment p b s / mass p s
def variation (p b : Y → ℝ) (s : Finset Y) := ∑ i ∈ s, p i * |b i|
def reward (p b : Y → ℝ) (φ : ℝ → ℝ) (s : Finset Y) := ∑ i ∈ s, p i * φ (b i)
def cell (p b : Y → ℝ) (φ : ℝ → ℝ) (s : Finset Y) := mass p s * φ (post p b s)

theorem mass_nonneg (hp : ∀ i, 0 ≤ p i) (s : Finset Y) : 0 ≤ mass p s :=
  sum_nonneg fun i _ => hp i

theorem reward_nonneg (hp : ∀ i, 0 ≤ p i) (hn : ∀ x, 0 ≤ φ x) (s : Finset Y) :
    0 ≤ reward p b φ s :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (hn _)

theorem reward_eq (h0 : φ 0 = 0) (p b : Y → ℝ) (s : Finset Y) :
    reward p b φ s = ∑ i ∈ s, p i * |b i| * rate φ (b i) := by
  simp only [reward, mul_assoc, rate_identity h0]

/-- The normalized change of measure, with no division by a column probability. -/
theorem tilted_law [Fintype Y] (hp : ∀ i, 0 ≤ p i) (h0 : φ 0 = 0)
    (hv : 0 < variation p b univ) :
    let w := fun i => p i * |b i| / variation p b univ
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * rate φ (b i)) = reward p b φ univ / variation p b univ := by
  refine ⟨fun i => div_nonneg (mul_nonneg (hp i) (abs_nonneg _)) hv.le, ?_, ?_⟩
  · rw [← sum_div]
    exact div_self hv.ne'
  rw [reward_eq h0, sum_div]
  exact sum_congr rfl fun i _ => by ring

theorem reward_le (hp : ∀ i, 0 ≤ p i) (h0 : φ 0 = 0) {s : Finset Y}
    (hu : ∀ i ∈ s, rate φ (b i) ≤ H) : reward p b φ s ≤ H * variation p b s := by
  rw [reward_eq h0, variation, mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm H]
  exact mul_le_mul_of_nonneg_left (hu i hi) (mul_nonneg (hp i) (abs_nonneg _))

/-- The signed first moment survives aggregation, even for a zero-mass fiber. -/
theorem mass_post (hp : ∀ i, 0 ≤ p i) (b : Y → ℝ) (s : Finset Y) :
    mass p s * post p b s = moment p b s := by
  by_cases hz : mass p s = 0
  · have hz' := (sum_eq_zero_iff_of_nonneg (s := s) (fun i _ => hp i)).mp hz
    rw [hz, zero_mul, moment]
    exact (sum_eq_zero fun i hi => by rw [hz' i hi, zero_mul]).symm
  exact mul_div_cancel₀ _ hz

/-- Pushforward of each actual row. The scalar sign may in particular be ±1. -/
theorem row_sum (hp : ∀ i, 0 ≤ p i) (b : Y → ℝ) (s : Finset Y) (u : ℝ) :
    (∑ i ∈ s, p i * (1 + u * b i)) = mass p s * (1 + u * post p b s) := by
  calc
    _ = mass p s + u * moment p b s := by
      rw [mass, moment, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← mass_post hp]; ring

theorem variation_nonneg (hp : ∀ i, 0 ≤ p i) (b : Y → ℝ) (s : Finset Y) :
    0 ≤ variation p b s :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (abs_nonneg _)

theorem variation_le (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, |b i| ≤ a) (s : Finset Y) :
    variation p b s ≤ mass p s * a := by
  rw [mass, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp i)

/-- The common sign prevents any cancellation in the first moment. -/
theorem one_side (hp : ∀ i, 0 ≤ p i) {s : Finset Y} {d : Bool}
    (hs : ∀ i ∈ s, side (b i) = d) :
    dir d * post p b s = |post p b s| ∧ mass p s * |post p b s| = variation p b s := by
  have h : dir d * moment p b s = variation p b s := by
    rw [moment, mul_sum, variation]
    apply sum_congr rfl
    intro i hi
    rw [mul_left_comm, ← hs i hi, side_spec]
  have he : dir d * post p b s = |post p b s| := by
    have hn : 0 ≤ dir d * post p b s := by
      rw [post, ← mul_div_assoc, h]
      exact div_nonneg (variation_nonneg hp _ _) (mass_nonneg hp _)
    simpa only [abs_mul, dir_abs, one_mul] using (abs_of_nonneg hn).symm
  exact ⟨he, by rw [← he, mul_left_comm, mass_post hp, h]⟩

/-- The rate at the weighted posterior dominates the lowest rate in the band. -/
theorem mean_rate_ge (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, |b i| ≤ a)
    (hc : ConvexOn ℝ (Set.Icc (-a) a) φ) (h0 : φ 0 = 0) (hn : ∀ x, 0 ≤ φ x)
    {s : Finset Y} {d : Bool} (hs : ∀ i ∈ s, side (b i) = d) (hm : 0 < mass p s)
    (hl : ∀ i ∈ s, θ ≤ rate φ (b i)) : θ ≤ rate φ (post p b s) := by
  have hne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hm
    simp [mass] at hm
  obtain ⟨i, hi, hmin⟩ := exists_min_image s (fun i => |b i|) hne
  obtain ⟨hd, hv⟩ := one_side hp hs
  have hlow : |b i| ≤ |post p b s| := by
    apply le_of_mul_le_mul_left _ hm
    rw [hv, mass, sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin j hj) (hp j)
  have hu : |post p b s| ≤ a := by
    apply le_of_mul_le_mul_left _ hm
    rw [hv]
    exact variation_le hp hb s
  exact (hl i hi).trans (rate_mono hc h0 (by rw [← hs i hi, side_spec]) hd hlow hu (hn _))

/-- A single one-sided band of width factor r loses at most this factor. -/
theorem band_retains (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, |b i| ≤ a)
    (hc : ConvexOn ℝ (Set.Icc (-a) a) φ) (h0 : φ 0 = 0) (hn : ∀ x, 0 ≤ φ x)
    {s : Finset Y} {d : Bool} (hs : ∀ i ∈ s, side (b i) = d) (hr : 0 ≤ r)
    (hband : ∀ i ∈ s, θ ≤ rate φ (b i) ∧ rate φ (b i) ≤ r * θ) :
    reward p b φ s ≤ r * cell p b φ s := by
  have hv := (one_side hp hs).2
  refine (reward_le hp h0 (fun i hi => (hband i hi).2)).trans ?_
  rw [← hv, cell]
  rcases (mass_nonneg hp s).eq_or_lt with hz | hm
  · simp [← hz]
  have hl := mean_rate_ge hp hb hc h0 hn hs hm (fun i hi => (hband i hi).1)
  calc
    _ ≤ r * rate φ (post p b s) * (mass p s * |post p b s|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hr) (by positivity)
    _ = r * (mass p s * (|post p b s| * rate φ (post p b s))) := by ring
    _ = _ := by rw [rate_identity h0]

/-! ## Exact geometric partition -/

def levels (r θ H : ℝ) : ℕ := ⌊Real.logb r (H / θ)⌋₊ + 1

abbrev Band (r θ H : ℝ) := Bool × Fin (levels r θ H)

theorem band_count (r θ H : ℝ) :
    Fintype.card (Band r θ H) = 2 * levels r θ H := by
  simp [Band, Fintype.card_prod]

theorem level_iff (hr : 1 < r) (ht : 0 < θ) {z : ℝ} (hz : θ ≤ z) (n : ℕ) :
    ⌊Real.logb r (z / θ)⌋₊ = n ↔ r ^ n * θ ≤ z ∧ z < r * (r ^ n * θ) := by
  have hp : 0 < z / θ := div_pos (ht.trans_le hz) ht
  have h := Real.logb_nonneg hr ((one_le_div ht).mpr hz)
  rw [Nat.floor_eq_iff h, Real.le_logb_iff_rpow_le hr hp, Real.rpow_natCast, le_div_iff ht,
    Real.logb_lt_iff_lt_rpow hr hp, ← Nat.cast_succ, Real.rpow_natCast, pow_succ',
    div_lt_iff ht, mul_assoc]

/-- A total deterministic label. The bottom bin is kept separate until selection. -/
def classify (hr : 1 < r) (ht : 0 < θ) {x : ℝ} (hu : rate φ x ≤ H) :
    Option (Band r θ H) :=
  if hz : θ ≤ rate φ x then
    some (side x, ⟨⌊Real.logb r (rate φ x / θ)⌋₊,
      Nat.lt_succ_of_le (Nat.floor_mono (Real.logb_le_logb_of_le hr
        (div_pos (ht.trans_le hz) ht) (div_le_div_of_nonneg_right hu ht.le)))⟩)
  else none

theorem classify_none (hr : 1 < r) (ht : 0 < θ) {x : ℝ} (hu : rate φ x ≤ H) :
    classify hr ht hu = none ↔ rate φ x < θ := by
  simp [classify, not_le]

/-- Both cutoff and geometric grid points belong to the band on their right. -/
theorem classify_some (hr : 1 < r) (ht : 0 < θ) {x : ℝ} (hu : rate φ x ≤ H)
    (j : Band r θ H) :
    classify hr ht hu = some j ↔ side x = j.1 ∧
      r ^ j.2.val * θ ≤ rate φ x ∧ rate φ x < r * (r ^ j.2.val * θ) := by
  unfold classify
  split
  next hz =>
    rw [← level_iff hr ht hz]
    simp [Prod.ext_iff, Fin.ext_iff]
  next hz =>
    have h : rate φ x < r ^ j.2.val * θ :=
      (lt_of_not_ge hz).trans_le (le_mul_of_one_le_left ht.le (one_le_pow_of_one_le hr.le _))
    simp [not_le.mpr h]

variable [Fintype Y]

def fiber [DecidableEq J] (q : Y → J) (j : J) : Finset Y := univ.filter (fun i => q i = j)

@[simp] theorem mem_fiber [DecidableEq J] {q : Y → J} {i : Y} {j : J} :
    i ∈ fiber q j ↔ q i = j := by simp [fiber]

theorem split_reward [Fintype J] [DecidableEq J] (p b : Y → ℝ) (φ : ℝ → ℝ)
    (q : Y → Option J) :
    reward p b φ univ = reward p b φ (fiber q none) +
      ∑ j : J, reward p b φ (fiber q (some j)) := by
  have h := sum_fiberwise univ q (fun i => p i * φ (b i))
  rw [Fintype.sum_option] at h
  exact h.symm

theorem variation_mono (hp : ∀ i, 0 ≤ p i) (b : Y → ℝ) (s : Finset Y) :
    variation p b s ≤ variation p b univ :=
  sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => mul_nonneg (hp i) (abs_nonneg _)

/-- Loss from deleting the low-rate tail is bounded in variation units. -/
theorem tail_loss (hp : ∀ i, 0 ≤ p i) (h0 : φ 0 = 0)
    (hr : 1 < r) (ht : 0 < θ) (hu : ∀ i, rate φ (b i) ≤ H) :
    reward p b φ (fiber (fun i => classify hr ht (hu i)) none) ≤ θ * variation p b univ := by
  refine (reward_le hp h0 (H := θ) ?_).trans
    (mul_le_mul_of_nonneg_left (variation_mono hp _ _) ht.le)
  intro i hi
  rw [mem_fiber] at hi
  exact ((classify_none hr ht (hu i)).mp hi).le

/-! ## Selecting the largest contributions, including ties -/

def Top (f : J → ℝ) (s t : Finset J) : Prop :=
  t ⊆ s ∧ ∀ x ∈ t, ∀ y ∈ s, y ∉ t → f y ≤ f x

theorem exists_top (f : J → ℝ) (s : Finset J) (n : ℕ) (h : n ≤ s.card) :
    ∃ t, Top f s t ∧ t.card = n := by
  classical
  induction n generalizing s with
  | zero => exact ⟨∅, by simp [Top]⟩
  | succ n ih =>
    obtain ⟨x, hx, hm⟩ := exists_max_image s f (card_pos.mp (by omega))
    obtain ⟨t, ⟨hst, ht⟩, hcard⟩ := ih (s.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hxt : x ∉ t := fun he => (mem_erase.mp (hst he)).1 rfl
    refine ⟨insert x t, ⟨insert_subset hx (hst.trans (erase_subset x s)), ?_⟩,
      by rw [card_insert_of_not_mem hxt, hcard]⟩
    intro i hi j hj hjt
    simp only [mem_insert, not_or] at hjt
    rcases mem_insert.mp hi with rfl | he
    · exact hm _ hj
    exact ht i he j (mem_erase.mpr ⟨hjt.1, hj⟩) hjt.2

/-- Summing all omitted-versus-kept comparisons proves the exact average bound. -/
theorem top_average {f : J → ℝ} {s t : Finset J} (ht : Top f s t) :
    (t.card : ℝ) * (∑ i ∈ s, f i) ≤ (s.card : ℝ) * ∑ i ∈ t, f i := by
  classical
  have hp : ∀ j ∈ s \ t, (t.card : ℝ) * f j ≤ ∑ i ∈ t, f i := by
    intro j hj
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => ht.2 i hi j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
  have he := sum_le_sum hp
  rw [← mul_sum, sum_const, nsmul_eq_mul] at he
  have hcard : ((s \ t).card : ℝ) + t.card = s.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ht.1
  rw [← sum_sdiff ht.1, ← hcard, mul_add, add_mul]
  exact add_le_add he le_rfl

/-- Select all available bands if the budget permits it. -/
theorem select_top (f : J → ℝ) (hf : ∀ j, 0 ≤ f j) (s : Finset J)
    {n N : ℕ} (hn : 0 < n) (hN : s.card ≤ N) :
    ∃ t, Top f s t ∧ t.card = min n s.card ∧
      (∑ i ∈ s, f i) ≤ max 1 ((N : ℝ) / n) * ∑ i ∈ t, f i := by
  have hsum (t : Finset J) : 0 ≤ ∑ i ∈ t, f i := sum_nonneg fun i _ => hf i
  by_cases h : s.card ≤ n
  · exact ⟨s, ⟨Subset.rfl, fun _ _ _ hy hys => (hys hy).elim⟩, (min_eq_right h).symm,
      le_mul_of_one_le_left (hsum s) (le_max_left _ _)⟩
  obtain ⟨t, ht, hcard⟩ := exists_top f s n (le_of_not_ge h)
  refine ⟨t, ht, by rw [hcard, min_eq_left (le_of_not_ge h)], ?_⟩
  have hle := top_average ht
  rw [hcard] at hle
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (hsum t))
  rw [div_mul_eq_mul_div, le_div_iff (by exact_mod_cast hn : (0 : ℝ) < n), mul_comm]
  exact hle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (hsum t))

/-! ## Realizing the coarsening on a k-letter alphabet -/

def value [Fintype J] [DecidableEq J] (p b : Y → ℝ) (φ : ℝ → ℝ) (q : Y → J) :=
  ∑ j, cell p b φ (fiber q j)

theorem cell_nonneg (hp : ∀ i, 0 ≤ p i) (hn : ∀ x, 0 ≤ φ x) (s : Finset Y) :
    0 ≤ cell p b φ s := mul_nonneg (mass_nonneg hp _) (hn _)

theorem value_nonneg [Fintype J] [DecidableEq J] (hp : ∀ i, 0 ≤ p i) (hn : ∀ x, 0 ≤ φ x)
    (q : Y → J) : 0 ≤ value p b φ q :=
  sum_nonneg fun _ _ => cell_nonneg hp hn _

/-- All rejected bands and the bottom bin share the single label none. -/
def collapse [DecidableEq J] (t : Finset J) : Option J → Option ↥t
  | none => none
  | some j => if hj : j ∈ t then some ⟨j, hj⟩ else none

theorem collapse_some [DecidableEq J] (t : Finset J) (x : Option J) (i : ↥t) :
    collapse t x = some i ↔ x = some i.val := by
  cases x with
  | none => simp [collapse]
  | some j =>
    by_cases h : j ∈ t
    · simp [collapse, h, Subtype.ext_iff]
    have he : j ≠ i.val := by rintro rfl; exact h i.property
    simp [collapse, h, he]

theorem collapse_value [DecidableEq J] (p b : Y → ℝ) (φ : ℝ → ℝ) (t : Finset J)
    (q : Y → Option J) :
    value p b φ (collapse t ∘ q) =
      cell p b φ (fiber (collapse t ∘ q) none) + ∑ i ∈ t, cell p b φ (fiber q (some i)) := by
  have he (i : ↥t) : fiber (collapse t ∘ q) (some i) = fiber q (some i.val) := by
    ext x
    simp only [mem_fiber, Function.comp_apply, collapse_some]
  rw [value, Fintype.sum_option]
  simp_rw [he]
  exact congrArg (_ + ·) (sum_attach t (fun i => cell p b φ (fiber q (some i))))

/-- Padding with unused output letters leaves the value unchanged. -/
theorem embed_value [Fintype J] [DecidableEq J] (p b : Y → ℝ) (φ : ℝ → ℝ)
    {k : ℕ} (e : J ↪ Fin k) (q : Y → J) :
    value p b φ (e ∘ q) = value p b φ q := by
  have he (j : J) : fiber (e ∘ q) (e j) = fiber q j := by
    ext i
    simp only [mem_fiber, Function.comp_apply, e.injective.eq_iff]
  unfold value
  rw [← sum_subset (subset_univ (univ.image e)) ?_, sum_image e.injective.injOn]
  · simp_rw [he]
  intro j _ hj
  have hz : fiber (e ∘ q) j = ∅ := by
    ext i
    simp only [mem_fiber, Function.comp_apply, not_mem_empty, iff_false]
    exact fun h => hj (mem_image.mpr ⟨q i, mem_univ _, h⟩)
  simp [hz, cell, mass]

theorem realize [DecidableEq J] (hp : ∀ i, 0 ≤ p i) (hn : ∀ x, 0 ≤ φ x)
    (b : Y → ℝ) {k : ℕ} {t : Finset J} (hk : t.card + 1 ≤ k) (q : Y → Option J) :
    ∃ g : Y → Fin k, (∑ i ∈ t, cell p b φ (fiber q (some i))) ≤ value p b φ g := by
  obtain ⟨e⟩ : Nonempty (Option ↥t ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  refine ⟨e ∘ (collapse t ∘ q), ?_⟩
  rw [embed_value, collapse_value]
  exact le_add_of_nonneg_left (cell_nonneg hp hn _)

/-! ## The combined finite theorem -/

/-- Inflation from retaining at most k - 1 of N contributions. -/
def factor (N k : ℕ) : ℝ := max 1 ((N : ℝ) / ((k : ℝ) - 1))

theorem factor_pos (N k : ℕ) : 0 < factor N k :=
  one_pos.trans_le (le_max_left _ _)

theorem retain_top [Fintype J] [DecidableEq J] (hp : ∀ i, 0 ≤ p i)
    (hn : ∀ x, 0 ≤ φ x) (hr : 0 ≤ r) {k : ℕ} (hk : 2 ≤ k) (q : Y → Option J)
    (hcell : ∀ j, reward p b φ (fiber q (some j)) ≤ r * cell p b φ (fiber q (some j))) :
    ∃ g : Y → Fin k, (∑ j, reward p b φ (fiber q (some j))) ≤
      factor (Fintype.card J) k * (r * value p b φ g) := by
  classical
  let s := univ.filter (fun j => (fiber q (some j)).Nonempty)
  let f := fun j => reward p b φ (fiber q (some j))
  have hs : (∑ j ∈ s, f j) = ∑ j, f j := by
    apply sum_filter_of_ne
    intro j _ hj
    by_contra h
    exact hj (by simp [f, not_nonempty_iff_eq_empty.mp h, reward])
  obtain ⟨t, _, ht, hsum⟩ := select_top f (fun _ => reward_nonneg hp hn _) s
    (n := k - 1) (by omega) (card_le_univ s)
  obtain ⟨g, hg⟩ := realize hp hn b (t := t) (k := k) (by omega) q
  rw [hs, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at hsum
  refine ⟨g, hsum.trans (mul_le_mul_of_nonneg_left ?_ (factor_pos _ _).le)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hr)
  rw [mul_sum]
  exact sum_le_sum fun j _ => hcell j

/-- Arbitrary positive cutoff and geometric ratio. No LP hypothesis occurs here. -/
theorem quantize (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, |b i| ≤ a)
    (hc : ConvexOn ℝ (Set.Icc (-a) a) φ) (h0 : φ 0 = 0) (hn : ∀ x, 0 ≤ φ x)
    (hu : ∀ i, rate φ (b i) ≤ H) (hr : 1 < r) (ht : 0 < θ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ g : Y → Fin k, reward p b φ univ - θ * variation p b univ ≤
      factor (2 * levels r θ H) k * (r * value p b φ g) := by
  let q := fun i => classify hr ht (hu i)
  have hcell (j : Band r θ H) :
      reward p b φ (fiber q (some j)) ≤ r * cell p b φ (fiber q (some j)) := by
    have h (i) (hi : i ∈ fiber q (some j)) :=
      (classify_some hr ht (hu i) j).mp (show q i = some j from mem_fiber.mp hi)
    exact band_retains hp hb hc h0 hn (d := j.1) (fun i hi => (h i hi).1)
      (zero_le_one.trans hr.le) (θ := r ^ j.2.val * θ)
      (fun i hi => ⟨(h i hi).2.1, (h i hi).2.2.le⟩)
  obtain ⟨g, hg⟩ := retain_top hp hn (zero_le_one.trans hr.le) hk q hcell
  rw [band_count] at hg
  refine ⟨g, le_trans ?_ hg⟩
  rw [split_reward p b φ q, sub_le_iff_le_add, add_comm]
  exact add_le_add le_rfl (tail_loss hp h0 hr ht hu)

/-! ## Actual two-row targets and a price interface -/

/-- A valid finite posterior representation, allowing zero columns. -/
structure Channel (p b : Y → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : mass p univ = 1
  centered : moment p b univ = 0
  bounded : ∀ i, |b i| ≤ 1

def row (p b : Y → ℝ) (u : ℝ) (i : Y) := p i * (1 + u * b i)
def push [DecidableEq J] (q : Y → J) (w : Y → ℝ) (j : J) := ∑ i ∈ fiber q j, w i

theorem push_row [DecidableEq J] (hp : ∀ i, 0 ≤ p i) (b : Y → ℝ) (q : Y → J) (u : ℝ) :
    push q (row p b u) = row (mass p ∘ fiber q) (post p b ∘ fiber q) u :=
  funext fun _ => row_sum hp _ _ _

theorem post_bound (hp : ∀ i, 0 ≤ p i) (ha : 0 ≤ a) (hb : ∀ i, |b i| ≤ a) (s : Finset Y) :
    |post p b s| ≤ a := by
  rcases (mass_nonneg hp s).eq_or_lt with hz | hm
  · simpa [post, ← hz] using ha
  have he : |moment p b s| ≤ variation p b s := by
    refine (abs_sum_le_sum_abs (fun i => p i * b i) s).trans_eq ?_
    exact sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hp i)]
  rw [post, abs_div, abs_of_pos hm, div_le_iff' hm]
  exact he.trans (variation_le hp hb s)

theorem Channel.coarsen [Fintype J] [DecidableEq J] (h : Channel p b) (q : Y → J) :
    Channel (mass p ∘ fiber q) (post p b ∘ fiber q) where
  nonneg _ := mass_nonneg h.nonneg _
  total := (sum_fiberwise univ q p).trans h.total
  centered := by
    simp only [moment, Function.comp_apply, mass_post h.nonneg]
    exact (sum_fiberwise univ q (fun i => p i * b i)).trans h.centered
  bounded _ := post_bound h.nonneg zero_le_one h.bounded _

/-- A price takes the two output rows, in positive then negative order. -/
abbrev Price (J : Type*) := (J → ℝ) → (J → ℝ) → ℝ

/-- The external support inequality is required only for normalized channels. -/
def Supports [Fintype J] (P : Price J) (φ : ℝ → ℝ) : Prop :=
  ∀ u z : J → ℝ, Channel u z → reward u z φ univ ≤ P (row u z 1) (row u z (-1))

def cost [DecidableEq J] (P : Price J) (p b : Y → ℝ) (q : Y → J) :=
  P (push q (row p b 1)) (push q (row p b (-1)))

theorem value_le_cost [Fintype J] [DecidableEq J] (h : Channel p b)
    {P : Price J} (hs : Supports P φ) (q : Y → J) : value p b φ q ≤ cost P p b q := by
  rw [cost, push_row h.nonneg, push_row h.nonneg]
  exact hs _ _ (h.coarsen q)

variable {k : ℕ} {P : Price (Fin k)} {C v m : ℝ}

/-- T_k is the finite maximum over deterministic maps. Unused labels are permitted. -/
def target (P : Price (Fin k)) (p b : Y → ℝ) (hk : 2 ≤ k) : ℝ := by
  classical
  exact univ.sup' ⟨fun _ => (⟨0, by omega⟩ : Fin k), mem_univ _⟩ (cost P p b)

theorem cost_le_target (P : Price (Fin k)) (p b : Y → ℝ) (hk : 2 ≤ k) (q : Y → Fin k) :
    cost P p b q ≤ target P p b hk := by
  classical
  exact le_sup' (cost P p b) (mem_univ q)

theorem target_le (hk : 2 ≤ k) (h : ∀ q, cost P p b q ≤ C) : target P p b hk ≤ C := by
  classical
  exact sup'_le _ _ (fun q _ => h q)

/-- One witness for the original target suffices for the whole comparison.
The conclusion is a price statement for the maximum over output maps. -/
theorem target_retention (h : Channel p b) (hb : ∀ i, |b i| ≤ a)
    (hc : ConvexOn ℝ (Set.Icc (-a) a) φ) (h0 : φ 0 = 0) (hn : ∀ x, 0 ≤ φ x)
    (hs : Supports P φ) (hC : reward p b φ univ = C) (hv : variation p b univ = v)
    (hu : ∀ i, rate φ (b i) ≤ H) (hr : 1 < r) (ht : 0 < θ) (hk : 2 ≤ k) :
    C - θ * v ≤ factor (2 * levels r θ H) k * (r * target P p b hk) := by
  obtain ⟨q, hq⟩ := quantize h.nonneg hb hc h0 hn hu hr ht hk
  rw [hC, hv] at hq
  exact hq.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((value_le_cost h hs q).trans (cost_le_target _ _ _ hk q))
      (zero_le_one.trans hr.le)) (factor_pos _ _).le)

/-! ## Dyadic constants in (A) -/

def dyadicCount (H v C : ℝ) : ℕ := 2 * (⌊Real.logb 2 (2 * H * v / C)⌋₊ + 1)

theorem dyadic_retention (h : Channel p b) (hb : ∀ i, |b i| ≤ a)
    (hc : ConvexOn ℝ (Set.Icc (-a) a) φ) (h0 : φ 0 = 0) (hn : ∀ x, 0 ≤ φ x)
    (hs : Supports P φ) (hC : reward p b φ univ = C) (hv : variation p b univ = v)
    (hu : ∀ i, rate φ (b i) ≤ H) (pv : 0 < v) (pC : 0 < C) (hk : 2 ≤ k) :
    C ≤ 4 * factor (dyadicCount H v C) k * target P p b hk := by
  have ht : 0 < C / (2 * v) := by positivity
  have hq := target_retention h hb hc h0 hn hs hC hv hu (by norm_num : (1 : ℝ) < 2) ht hk
  have he : levels 2 (C / (2 * v)) H = ⌊Real.logb 2 (2 * H * v / C)⌋₊ + 1 := by
    unfold levels
    rw [div_div_eq_mul_div]
    ring_nf
  have hh : C / (2 * v) * v = C / 2 := by field_simp; ring
  rw [he, hh] at hq
  unfold dyadicCount
  linarith only [hq]

/-- An explicit absolute constant after converting the floor to a logarithm. -/
theorem log_factor (hC : 0 < C) (hupper : C ≤ H * v) (hk : 2 ≤ k) :
    4 * factor (dyadicCount H v C) k ≤ 16 * (1 + Real.logb 2 (H * v / C) / k) := by
  have hx : 1 ≤ H * v / C := (one_le_div hC).2 hupper
  have px := zero_lt_one.trans_le hx
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have pk : (0 : ℝ) < k := by linarith
  have hkm : (0 : ℝ) < k - 1 := by linarith
  let L := Real.logb 2 (H * v / C)
  have hl : 0 ≤ L := Real.logb_nonneg h2 hx
  have hd := div_nonneg hl pk.le
  have hf : (dyadicCount H v C : ℝ) ≤ 2 * (2 + L) := by
    unfold dyadicCount
    rw [show 2 * H * v / C = 2 * (H * v / C) by ring,
      Real.logb_mul (by norm_num) px.ne', Real.logb_self_eq_one h2]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 1 + L by linarith)]
  have hmax : factor (dyadicCount H v C) k ≤ 4 * (1 + L / k) := by
    refine max_le (by linarith) ((div_le_iff hkm).mpr ?_)
    have he := mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ 2 * (k - 1) by linarith) hd
    rw [div_mul_cancel₀ _ pk.ne'] at he
    linarith only [hf, he, hk']
  change _ ≤ 16 * (1 + L / k)
  linarith only [hmax]

theorem ratio_bound (h : Channel p b) (hb : ∀ i, |b i| ≤ a)
    (hc : ConvexOn ℝ (Set.Icc (-a) a) φ) (h0 : φ 0 = 0) (hn : ∀ x, 0 ≤ φ x)
    (hs : Supports P φ) (hC : reward p b φ univ = C) (hv : variation p b univ = v)
    (hu : ∀ i, rate φ (b i) ≤ H) (pv : 0 < v) (pC : 0 < C) (hk : 2 ≤ k) :
    0 < target P p b hk ∧
    C / target P p b hk ≤ 4 * factor (dyadicCount H v C) k ∧
    4 * factor (dyadicCount H v C) k ≤ 16 * (1 + Real.logb 2 (H * v / C) / k) := by
  have hu' : C ≤ H * v := by rw [← hC, ← hv]; exact reward_le h.nonneg h0 (fun i _ => hu i)
  have hd := dyadic_retention h hb hc h0 hn hs hC hv hu pv pC hk
  have ht : 0 < target P p b hk :=
    pos_of_mul_pos_right (pC.trans_le hd) (mul_nonneg (by norm_num) (factor_pos _ _).le)
  exact ⟨ht, (div_le_iff ht).mpr hd, log_factor pC hu' hk⟩

/-! ## The binary tests used to identify H and the lower bound in (A) -/

def signLaw (t : ℝ) (j : Fin 2) : ℝ := if j = 0 then (1 + t) / 2 else (1 - t) / 2
def signPrice (Q : Price (Fin 2)) (t : ℝ) := Q (signLaw t) (signLaw (-t))

def halfMass (_ : Fin 2) := (1 / 2 : ℝ)
def bias (a : ℝ) (j : Fin 2) := if j = 0 then a else -a

theorem binary_channel (ha : 0 ≤ a) (ha1 : a ≤ 1) : Channel halfMass (bias a) := by
  refine ⟨fun _ => by norm_num [halfMass], ?_, ?_, ?_⟩
  · norm_num [mass, Fin.sum_univ_two, halfMass]
  · simp [moment, Fin.sum_univ_two, halfMass, bias]
  intro j
  by_cases hj : j = 0 <;> simp [bias, hj, abs_of_nonneg ha, ha1]

theorem symmetric_test {Q : Price (Fin 2)} (hs : Supports Q φ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    φ a + φ (-a) ≤ 2 * signPrice Q a := by
  have he (s : ℝ) : row halfMass (bias a) s = signLaw (s * a) := by
    funext j
    by_cases hj : j = 0 <;> simp [row, halfMass, bias, signLaw, hj] <;> ring
  have ht := hs _ _ (binary_channel ha ha1)
  rw [he, he, one_mul, neg_one_mul] at ht
  simp [reward, Fin.sum_univ_two, halfMass, bias] at ht
  rw [← one_div] at ht
  unfold signPrice
  linarith only [ht]

/-- The infimum in (A) ranges over positive strengths up to and including one. -/
def slopeInf (Q : Price (Fin 2)) : ℝ :=
  sInf ((fun t => signPrice Q t / t) '' Set.Ioc 0 1)

/-- Instantiates the uniform slope premise of statement_A with the actual infimum. -/
theorem slopeInf_le {Q : Price (Fin 2)} (hs : Supports Q φ) (hn : ∀ x, 0 ≤ φ x)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : slopeInf Q ≤ signPrice Q t / t := by
  refine csInf_le ?_ ⟨t, ⟨ht, ht1⟩, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hh := symmetric_test hs hx.1.le hx.2
  exact div_nonneg (by linarith [hn x, hn (-x)]) hx.1.le

/-- A uniform first-probe lower bound suffices for positivity of the infimum. -/
theorem slopeInf_pos {Q : Price (Fin 2)} {c : ℝ} (pc : 0 < c)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → c * t ≤ signPrice Q t) : 0 < slopeInf Q := by
  refine pc.trans_le (le_csInf ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact (le_div_iff hx.1).mpr (h x hx.1 hx.2)

/-- A randomized sign output with conditional mean g(i). -/
def coin (g w : Y → ℝ) (j : Fin 2) := ∑ i, w i * signLaw (g i) j

theorem coin_eq (g w : Y → ℝ) (hw : mass w univ = 1) :
    coin g w = signLaw (moment w g univ) := by
  funext j
  unfold mass at hw
  by_cases hj : j = 0
  · simp only [coin, signLaw, if_pos hj, ← mul_div_assoc, ← sum_div, mul_add, mul_one,
      sum_add_distrib, hw, moment]
  simp only [coin, signLaw, if_neg hj, ← mul_div_assoc, ← sum_div, mul_sub, mul_one,
    sum_sub_distrib, hw, moment]

/-- Center the observed direction and divide by two. For the two input rows
the resulting binary means are exactly v/2 and -v/2. -/
theorem tv_coin (h : Channel p b) (hv : variation p b univ = v) :
    ∃ g : Y → ℝ, (∀ i, |g i| ≤ 1) ∧
      ∀ u : ℝ, coin g (row p b u) = signLaw (u * (v / 2)) := by
  let d := fun i => dir (side (b i))
  let D := moment p d univ
  have hd : |D| ≤ 1 := by
    refine (abs_sum_le_sum_abs (fun i => p i * d i) univ).trans_eq ?_
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h.total
    rw [abs_mul, abs_of_nonneg (h.nonneg i), show |d i| = 1 from dir_abs _, mul_one]
  refine ⟨fun i => (d i - D) / 2, ?_, ?_⟩
  · intro i
    have hi := abs_le.mp (show |d i| ≤ 1 from (dir_abs _).le)
    change |(d i - D) / 2| ≤ 1
    exact abs_le.mpr ⟨by linarith [hi.1, (abs_le.mp hd).2], by linarith [hi.2, (abs_le.mp hd).1]⟩
  intro u
  have hw : mass (row p b u) univ = 1 := by
    change (∑ i, p i * (1 + u * b i)) = 1
    rw [row_sum h.nonneg, post, h.total, h.centered]
    ring
  have he : moment (row p b u) d univ = D + u * v := by
    change _ = (∑ i, p i * d i) + u * v
    rw [← hv, variation, mul_sum, ← sum_add_distrib, moment]
    apply sum_congr rfl
    intro i _
    rw [← side_spec, row]
    dsimp [d]
    ring
  rw [coin_eq _ _ hw]
  apply congrArg signLaw
  unfold mass at hw
  unfold moment at he ⊢
  simp only [← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib, ← sum_mul, he, hw]
  ring

theorem tv_lower {Q : Price (Fin 2)} (h : Channel p b)
    (hv : variation p b univ = v) (pv : 0 < v)
    (hcoin : ∀ g : Y → ℝ, (∀ i, |g i| ≤ 1) →
      Q (coin g (row p b 1)) (coin g (row p b (-1))) ≤ C)
    (hm : ∀ t : ℝ, 0 < t → t ≤ 1 → m ≤ signPrice Q t / t) :
    m * v / 2 ≤ C := by
  obtain ⟨g, hg, he⟩ := tv_coin h hv
  have htv := hcoin g hg
  rw [he, he, one_mul, neg_one_mul] at htv
  have hv' := variation_le h.nonneg h.bounded univ
  rw [hv, h.total] at hv'
  have ht : 0 < v / 2 := by positivity
  have hle := (le_div_iff ht).mp (hm (v / 2) ht (by linarith))
  rw [mul_div_assoc]
  exact hle.trans htv

theorem compare_logs (pm : 0 < m) (pv : 0 < v) (pC : 0 < C)
    (hl : m * v / 2 ≤ C) (hu : C ≤ H * v) (k : ℕ) :
    16 * (1 + Real.logb 2 (H * v / C) / k) ≤
      16 * (1 + Real.logb 2 (2 * H / m) / k) := by
  have ph := pos_of_mul_pos_left (pC.trans_le hu) pv.le
  have hx : H * v / C ≤ 2 * H / m := by
    rw [div_le_div_iff pC pm]
    linarith only [mul_le_mul_of_nonneg_left hl ph.le]
  have he := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos (pC.trans_le hu) pC) hx
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (div_le_div_of_nonneg_right he (Nat.cast_nonneg k)) _) (by norm_num)

/-- Quantitative (A). The two free postprocessing assumptions concern deterministic
maps to Fin k and stochastic maps to a sign. The same convex witness supports both
output prices and attains C. Any positive uniform lower price slope m suffices. -/
theorem statement_A {Q : Price (Fin 2)} (h : Channel p b)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : ∀ i, |b i| ≤ a) (hk : 2 ≤ k)
    (hv : variation p b univ = v) (pv : 0 < v)
    (hc : ConvexOn ℝ (Set.Icc (-a) a) φ) (h0 : φ 0 = 0) (hn : ∀ x, 0 ≤ φ x)
    (hs : Supports P φ) (hsign : Supports Q φ) (hC : reward p b φ univ = C)
    (hH : H = 2 * signPrice Q a / a)
    (hmap : ∀ q, cost P p b q ≤ C)
    (hcoin : ∀ g : Y → ℝ, (∀ i, |g i| ≤ 1) →
      Q (coin g (row p b 1)) (coin g (row p b (-1))) ≤ C)
    (pm : 0 < m) (hm : ∀ t : ℝ, 0 < t → t ≤ 1 → m ≤ signPrice Q t / t) :
    m * v / 2 ≤ C ∧ C ≤ H * v ∧ 0 < target P p b hk ∧
    1 ≤ C / target P p b hk ∧
    C / target P p b hk ≤ 4 * factor (dyadicCount H v C) k ∧
    4 * factor (dyadicCount H v C) k ≤ 16 * (1 + Real.logb 2 (H * v / C) / k) ∧
    16 * (1 + Real.logb 2 (H * v / C) / k) ≤ 16 * (1 + Real.logb 2 (2 * H / m) / k) := by
  have hl := tv_lower h hv pv hcoin hm
  have pC : 0 < C := lt_of_lt_of_le (by positivity) hl
  have hu (i) : rate φ (b i) ≤ H :=
    (rate_cap hc h0 hn ha (symmetric_test hsign ha.le ha1) (hb i)).trans_eq hH.symm
  have hc' : C ≤ H * v := by
    rw [← hC, ← hv]
    exact reward_le h.nonneg h0 (fun i _ => hu i)
  obtain ⟨pt, ht, hf⟩ := ratio_bound h hb hc h0 hn hs hC hv hu pv pC hk
  exact ⟨hl, hc', pt, (one_le_div pt).mpr (target_le hk hmap), ht, hf,
    compare_logs pm pv pC hl hc' k⟩

/-! ## Relative accuracy with an explicit alphabet budget -/

def nearCount (H v C δ : ℝ) : ℕ := 2 * levels (1 + δ / 2) (δ * C / (2 * v)) H + 1

theorem near_retention (h : Channel p b) (hb : ∀ i, |b i| ≤ a)
    (hc : ConvexOn ℝ (Set.Icc (-a) a) φ) (h0 : φ 0 = 0) (hn : ∀ x, 0 ≤ φ x)
    (hs : Supports P φ) (hC : reward p b φ univ = C) (hv : variation p b univ = v)
    (hu : ∀ i, rate φ (b i) ≤ H) (pv : 0 < v) (pC : 0 < C) {δ : ℝ}
    (pd : 0 < δ) (hk : 2 ≤ k) (hbudget : nearCount H v C δ ≤ k) :
    (1 - δ) * C ≤ target P p b hk := by
  have hr : 1 < 1 + δ / 2 := by linarith
  have ht : 0 < δ * C / (2 * v) := by positivity
  have hq := target_retention h hb hc h0 hn hs hC hv hu hr ht hk
  have hf : factor (2 * levels (1 + δ / 2) (δ * C / (2 * v)) H) k = 1 := by
    apply max_eq_left
    apply (div_le_one (by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                          linarith)).mpr
    apply le_sub_iff_add_le.mpr
    unfold nearCount at hbudget
    exact_mod_cast hbudget
  have he : δ * C / (2 * v) * v = δ * C / 2 := by field_simp; ring
  rw [hf, one_mul, he] at hq
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans hr)
  exact le_trans (by linarith only [mul_nonneg (sq_nonneg δ) pC.le]) hq

theorem log_step {δ : ℝ} (pd : 0 < δ) (hd : δ ≤ 1) :
    δ / 3 ≤ Real.log (1 + δ / 2) := by
  have hp : 0 < 1 + δ / 2 := by positivity
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hu : (1 + δ / 2)⁻¹ ≤ 1 - δ / 3 := by
    rw [← one_div, div_le_iff hp]
    linarith only [mul_le_mul_of_nonneg_left hd pd.le]
  linarith

theorem nearCount_le (pC : 0 < C) (hu : C ≤ H * v) {δ : ℝ}
    (pd : 0 < δ) (hd : δ ≤ 1) :
    (nearCount H v C δ : ℝ) ≤ 3 + 6 * Real.log (2 * H * v / (δ * C)) / δ := by
  let x := 2 * H * v / (δ * C)
  have hx : 1 ≤ x := by
    apply (one_le_div (mul_pos pd pC)).2
    linarith [mul_le_mul_of_nonneg_right hd pC.le]
  have hr : 1 < 1 + δ / 2 := by linarith
  have hle : Real.logb (1 + δ / 2) x ≤ Real.log x / (δ / 3) :=
    div_le_div_of_nonneg_left (Real.log_nonneg hx) (by positivity) (log_step pd hd)
  have hf := (Nat.floor_le (Real.logb_nonneg hr hx)).trans hle
  have he : H / (δ * C / (2 * v)) = x := by
    rw [div_div_eq_mul_div]
    dsimp [x]
    ring
  unfold nearCount levels
  rw [he]
  push_cast
  change _ ≤ 3 + 6 * Real.log x / δ
  rw [show 6 * Real.log x / δ = 2 * (Real.log x / (δ / 3)) by ring]
  linarith only [hf]

/-- Counterexample to grouping by rate without separating the two signs.
Every rate is exactly one. Merging both letters destroys all reward. -/
theorem cancellation (ha : 0 < a) (ha1 : a ≤ 1) :
    Channel halfMass (bias a) ∧ ConvexOn ℝ (Set.Icc (-a) a) (fun x : ℝ => |x|) ∧
    (∀ i, |bias a i| = a ∧ rate (fun x => |x|) (bias a i) = 1) ∧
    reward halfMass (bias a) (fun x => |x|) univ = a ∧
    cell halfMass (bias a) (fun x => |x|) univ = 0 := by
  have h := binary_channel ha.le ha1
  have hb (i) : |bias a i| = a := by
    by_cases hi : i = 0 <;> simp [bias, hi, abs_of_pos ha]
  refine ⟨h, ⟨convex_Icc _ _, ?_⟩, fun i => ⟨hb i, ?_⟩, ?_, ?_⟩
  · intro x _ y _ s t hs ht _
    simp only [smul_eq_mul]
    exact (abs_add _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
  · simp only [rate, hb, div_self ha.ne']
  · simp only [reward, hb, ← sum_mul]
    exact (congrArg (· * a) h.total).trans (one_mul a)
  simp [cell, post, h.centered]

#print axioms tilted_law
#print axioms mean_rate_ge
#print axioms band_retains
#print axioms classify_some
#print axioms select_top
#print axioms collapse_value
#print axioms quantize
#print axioms push_row
#print axioms target_retention
#print axioms slopeInf_le
#print axioms slopeInf_pos
#print axioms tv_coin
#print axioms dyadic_retention
#print axioms statement_A
#print axioms near_retention
#print axioms nearCount_le
#print axioms cancellation

end MkGroup
