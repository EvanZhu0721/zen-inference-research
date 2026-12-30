import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Binary experiments on a finite alphabet

The erasure parameter is the probability of the blank report. The two
conditional errors are *added*, so equal-prior Bayes risk is half this sum.
-/

open Finset
noncomputable section
namespace PairExperiment

variable {Y : Type*} [Fintype Y]

structure Law (Y : Type*) [Fintype Y] where
  mass : Y → ℝ
  nn : ∀ y, 0 ≤ mass y
  total : ∑ y, mass y = 1

instance : CoeFun (Law Y) (fun _ => Y → ℝ) := ⟨Law.mass⟩

abbrev Rate := Set.Icc (0 : ℝ) 1
abbrev Test (Y : Type*) := Y → Rate

variable (p q : Law Y)

def common (y : Y) : ℝ := min (p y) (q y)
def overlap : ℝ := ∑ y, common p q y
def tv : ℝ := (∑ y, |p y - q y|) / 2

theorem common_nonneg (y : Y) : 0 ≤ common p q y := le_min (p.nn y) (q.nn y)

theorem overlap_bounds : 0 ≤ overlap p q ∧ overlap p q ≤ 1 :=
  ⟨sum_nonneg fun y _ => common_nonneg p q y,
    (sum_le_sum fun y _ => min_le_left (p y) (q y)).trans_eq p.total⟩

private theorem zero_sum {f : Y → ℝ} (hf : ∀ y, 0 ≤ f y) :
    (∑ y, f y) = 0 ↔ ∀ y, f y = 0 := by
  simp only [sum_eq_zero_iff_of_nonneg (fun y _ => hf y), mem_univ, forall_true_left]

/-! ## Tests, including randomized tie breaking -/

/-- Probability of guessing one. The strict test guesses zero at equality. -/
def threshold (y : Y) : Rate :=
  if p y < q y then ⟨1, le_of_lt zero_lt_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩

def accept (r : Law Y) (t : Test Y) : ℝ := ∑ y, r y * (t y).val

theorem accept_bounds (r : Law Y) (t : Test Y) :
    0 ≤ accept r t ∧ accept r t ≤ 1 := by
  refine ⟨sum_nonneg fun y _ => mul_nonneg (r.nn y) (t y).property.1, ?_⟩
  exact (sum_le_sum fun y _ => mul_le_of_le_one_right (r.nn y) (t y).property.2).trans_eq
    r.total

theorem accept_threshold (r : Law Y) :
    accept r (threshold p q) = ∑ y ∈ univ.filter (fun y => p y < q y), r y := by
  rw [sum_filter]
  exact sum_congr rfl fun y _ => by by_cases h : p y < q y <;> simp [threshold, h]

/-- False positive plus false negative. -/
def errors (t : Test Y) : ℝ := accept p t + (1 - accept q t)

private theorem local_loss (y : Y) (t : Test Y) :
    p y * (t y).val + (q y - q y * (t y).val) =
      common p q y + |p y - q y| * |(t y).val - (threshold p q y).val| := by
  by_cases h : p y < q y
  · simp only [threshold, if_pos h, common, min_eq_left h.le,
      abs_of_nonpos (sub_nonpos.mpr h.le), abs_of_nonpos (sub_nonpos.mpr (t y).property.2)]
    ring
  · have h' := le_of_not_gt h
    simp only [threshold, if_neg h, common, min_eq_right h',
      abs_of_nonneg (sub_nonneg.mpr h'), sub_zero, abs_of_nonneg (t y).property.1]
    ring

/-- Exact penalty for every randomized test, atom by atom. -/
theorem regret (t : Test Y) :
    errors p q t = overlap p q +
      ∑ y, |p y - q y| * |(t y).val - (threshold p q y).val| := by
  have h := sum_congr (s₁ := univ) rfl (fun y _ => local_loss p q y t)
  rw [sum_add_distrib, sum_sub_distrib, q.total, sum_add_distrib] at h
  exact h

theorem bayes_lower (t : Test Y) : overlap p q ≤ errors p q t := by
  rw [regret]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem bayes_eq_iff (t : Test Y) :
    errors p q t = overlap p q ↔
      ∀ y, p y ≠ q y → t y = threshold p q y := by
  rw [regret, ← sub_eq_zero, add_sub_cancel_left,
    zero_sum (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  simp only [mul_eq_zero, abs_eq_zero, sub_eq_zero, Subtype.val_inj]
  constructor
  · exact fun h y hne => (h y).resolve_left hne
  · intro h y
    exact or_iff_not_imp_left.mpr (h y)

theorem threshold_errors :
    errors p q (threshold p q) = overlap p q :=
  (bayes_eq_iff p q _).mpr fun _ _ => rfl

/-- Minimum misclassification probability when the hidden bit is fair. -/
theorem bayes_risk :
    IsLeast (Set.range fun t : Test Y => errors p q t / 2) (overlap p q / 2) := by
  refine ⟨⟨threshold p q, congrArg (fun x : ℝ => x / 2) (threshold_errors p q)⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact div_le_div_of_nonneg_right (bayes_lower p q t) (by norm_num)

theorem conditional_bounds :
    let t := threshold p q
    (0 ≤ accept p t ∧ accept p t ≤ overlap p q) ∧
    (0 ≤ 1 - accept q t ∧ 1 - accept q t ≤ overlap p q) := by
  dsimp only
  rw [← threshold_errors, errors]
  have ha := (accept_bounds p (threshold p q)).1
  have hb := sub_nonneg.mpr (accept_bounds q (threshold p q)).2
  exact ⟨⟨ha, le_add_of_nonneg_right hb⟩, ⟨hb, le_add_of_nonneg_left ha⟩⟩

/-- A fair coin makes one unit of total error and pays half the L¹ gap in regret. -/
theorem tv_overlap : tv p q = 1 - overlap p q := by
  let coin : Test Y := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
  have hc (r : Law Y) : accept r coin = 1 / 2 := by
    simp only [accept, coin, ← sum_mul, r.total, one_mul]
  have hd (y : Y) : |(coin y).val - (threshold p q y).val| = 1 / 2 := by
    by_cases h : p y < q y <;> norm_num [coin, threshold, h]
  have h := regret p q coin
  simp only [errors, hc, hd, ← sum_mul] at h
  unfold tv
  linarith

theorem tv_bounds : 0 ≤ tv p q ∧ tv p q ≤ 1 := by
  rw [tv_overlap]
  exact ⟨sub_nonneg.mpr (overlap_bounds p q).2, sub_le_self _ (overlap_bounds p q).1⟩

theorem gap_le_tv (t : Test Y) : accept q t - accept p t ≤ tv p q := by
  rw [tv_overlap]
  have h := bayes_lower p q t
  unfold errors at h
  linarith

theorem threshold_probability (z : Bool) :
    accept (if z then q else p) (threshold p q) =
      accept p (threshold p q) + (1 - overlap p q) * (if z then 1 else 0) := by
  have h := threshold_errors p q
  unfold errors at h
  cases z
  · simp
  · simp only [if_true, mul_one]
    linarith

/-! ## Equality and separation -/

theorem overlap_zero_iff :
    overlap p q = 0 ↔ ∀ y, p y = 0 ∨ q y = 0 := by
  rw [overlap, zero_sum (common_nonneg p q)]
  constructor
  · intro h y
    rcases le_total (p y) (q y) with hy | hy
    · exact Or.inl ((min_eq_left hy).symm.trans (h y))
    · exact Or.inr ((min_eq_right hy).symm.trans (h y))
  · intro h y
    unfold common
    rcases h y with hy | hy
    · rw [hy, min_eq_left (q.nn y)]
    · rw [hy, min_eq_right (p.nn y)]

theorem overlap_one_iff :
    overlap p q = 1 ↔ ∀ y, p y = q y := by
  have he : overlap p q = 1 ↔ (∑ y, |p y - q y|) = 0 := by
    have h := tv_overlap p q
    unfold tv at h
    constructor <;> intro <;> linarith
  rw [he, zero_sum (fun y => abs_nonneg (p y - q y))]
  simp only [abs_eq_zero, sub_eq_zero]

theorem tv_zero_iff : tv p q = 0 ↔ ∀ y, p y = q y := by
  rw [tv_overlap, sub_eq_zero, eq_comm, overlap_one_iff]

theorem tv_one_iff : tv p q = 1 ↔ ∀ y, p y = 0 ∨ q y = 0 := by
  rw [tv_overlap, ← overlap_zero_iff]
  constructor <;> intro <;> linarith

/-! ## The three-report experiment and a single postprocessing kernel -/

abbrev Report := Option Bool

def erasure (e : Rate) (z : Bool) : Law Report where
  mass u := match u with
    | none => e.val
    | some b => if b = z then 1 - e.val else 0
  nn := by
    rintro (_ | (_ | _)) <;> cases z <;> simp [e.property.1, sub_nonneg.mpr e.property.2]
  total := by cases z <;> simp [Fintype.sum_option, Fintype.sum_bool]

/-- The composition is a normalized law for every stochastic kernel. -/
def push {X : Type*} [Fintype X] (r : Law X) (K : X → Law Y) : Law Y where
  mass y := ∑ x, r x * K x y
  nn y := sum_nonneg fun x _ => mul_nonneg (r.nn x) ((K x).nn y)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, Law.total, mul_one]

theorem push_erasure (e : Rate) (K : Report → Law Y) (z : Bool) (y : Y) :
    push (erasure e z) K y =
      e.val * K none y + (1 - e.val) * K (some z) y := by
  cases z <;> simp [push, erasure, Fintype.sum_option, Fintype.sum_bool]

/-- The hidden bit only affects the report. Both inputs use the same K. -/
def Generates (e : Rate) (K : Report → Law Y) : Prop :=
  ∀ (z : Bool) (y : Y), push (erasure e z) K y = (if z then q else p) y

theorem generates_iff (e : Rate) (K : Report → Law Y) :
    Generates p q e K ↔
      (∀ y, e.val * K none y + (1 - e.val) * K (some false) y = p y) ∧
      (∀ y, e.val * K none y + (1 - e.val) * K (some true) y = q y) := by
  simp only [Generates, push_erasure, Bool.forall_bool, Bool.false_eq_true,
    if_false, if_true]

/-- Every common submass is bounded, with equality only at the pointwise minimum. -/
theorem common_max {w : Y → ℝ} (hw : ∀ y, w y ≤ common p q y) :
    (∑ y, w y) ≤ overlap p q ∧
    ((∑ y, w y) = overlap p q ↔ ∀ y, w y = common p q y) := by
  refine ⟨sum_le_sum fun y _ => hw y, ?_⟩
  have h := zero_sum (fun y => sub_nonneg.mpr (hw y))
  simp only [sum_sub_distrib, sub_eq_zero] at h
  rw [eq_comm, overlap, h]
  exact forall_congr' fun _ => eq_comm

section Necessity
variable {p q} {e : Rate} {K : Report → Law Y}

theorem Generates.common_le (h : Generates p q e K) (y : Y) :
    e.val * K none y ≤ common p q y := by
  have hm := (generates_iff p q e K).mp h
  have hn := sub_nonneg.mpr e.property.2
  unfold common
  rw [← hm.1 y, ← hm.2 y]
  exact le_min (le_add_of_nonneg_right (mul_nonneg hn ((K (some false)).nn y)))
    (le_add_of_nonneg_right (mul_nonneg hn ((K (some true)).nn y)))

theorem Generates.maximality (h : Generates p q e K) :
    e.val ≤ overlap p q ∧
    (e.val = overlap p q ↔ ∀ y, e.val * K none y = common p q y) := by
  have hb := common_max p q h.common_le
  rw [← mul_sum, (K none).total, mul_one] at hb
  exact hb

/-- The remaining overlap measures exactly how far a feasible rate is from optimal. -/
theorem Generates.overlap_split (h : Generates p q e K) :
    overlap p q = e.val + (1 - e.val) * overlap (K (some false)) (K (some true)) := by
  have hm := (generates_iff p q e K).mp h
  have hx (y : Y) : common p q y = e.val * K none y +
      (1 - e.val) * common (K (some false)) (K (some true)) y := by
    unfold common
    rw [← hm.1 y, ← hm.2 y, min_add_add_left,
      mul_min_of_nonneg _ _ (sub_nonneg.mpr e.property.2)]
  simp only [overlap, hx, sum_add_distrib, ← mul_sum, (K none).total, mul_one]

theorem Generates.optimal_iff_separated (h : Generates p q e K) (he : e.val < 1) :
    e.val = overlap p q ↔ ∀ y, K (some false) y = 0 ∨ K (some true) y = 0 := by
  rw [h.overlap_split, ← overlap_zero_iff, eq_comm, ← sub_eq_zero, add_sub_cancel_left,
    mul_eq_zero, or_iff_right (sub_ne_zero.mpr he.ne')]

/-- Only a positive-probability branch has its conditional law forced. -/
theorem Generates.blank_unique (h : Generates p q e K)
    (he : e.val = overlap p q) (hp : e.val ≠ 0) (y : Y) :
    K none y = common p q y / e.val := by
  rw [eq_div_iff hp, mul_comm]
  exact h.maximality.2.mp he y

theorem Generates.reveal_unique (h : Generates p q e K)
    (he : e.val = overlap p q) (hp : e.val ≠ 1) (z : Bool) (y : Y) :
    K (some z) y = ((if z then q else p) y - common p q y) / (1 - e.val) := by
  have hm := h z y
  rw [push_erasure, h.maximality.2.mp he y] at hm
  rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hp)), mul_comm, ← hm, add_sub_cancel_left]

end Necessity

/-! ## Construction at every admissible rate -/

/-- Normalize a nonnegative row. When it has no mass the row is never used. -/
private theorem factor_mass (fallback : Law Y) {w : Y → ℝ} {a : ℝ}
    (hw : ∀ y, 0 ≤ w y) (ha : ∑ y, w y = a) :
    ∃ r : Law Y, ∀ y, a * r y = w y := by
  by_cases h : a = 0
  · refine ⟨fallback, fun y => ?_⟩
    rw [h, zero_mul, (zero_sum hw).mp (ha.trans h) y]
  · have hn : 0 ≤ a := (sum_nonneg fun y _ => hw y).trans_eq ha
    refine ⟨⟨fun y => w y / a, fun y => div_nonneg (hw y) hn, ?_⟩, fun y => ?_⟩
    · rw [← sum_div, ha, div_self h]
    · exact mul_div_cancel₀ _ h

private theorem residual (r c : Law Y) (e : Rate) (hc : ∀ y, e.val * c y ≤ r y) :
    ∃ s : Law Y, ∀ y, e.val * c y + (1 - e.val) * s y = r y := by
  have ht : (∑ y, (r y - e.val * c y)) = 1 - e.val := by
    rw [sum_sub_distrib, ← mul_sum, r.total, c.total, mul_one]
  obtain ⟨s, hs⟩ := factor_mass r (fun y => sub_nonneg.mpr (hc y)) ht
  exact ⟨s, fun y => by rw [hs y, add_sub_cancel]⟩

/-- Even with a prescribed blank law, pointwise domination is sufficient. -/
theorem fixed_blank_iff (e : Rate) (c : Law Y) :
    (∃ K, Generates p q e K ∧ K none = c) ↔
      ∀ y, e.val * c y ≤ common p q y := by
  constructor
  · rintro ⟨K, h, rfl⟩
    exact h.common_le
  · intro hc
    obtain ⟨s, hs⟩ := residual p c e (fun y => (hc y).trans (min_le_left _ _))
    obtain ⟨t, ht⟩ := residual q c e (fun y => (hc y).trans (min_le_right _ _))
    let K : Report → Law Y
      | none => c
      | some false => s
      | some true => t
    exact ⟨K, (generates_iff p q e K).mpr ⟨hs, ht⟩, rfl⟩

theorem can_generate_iff (e : Rate) :
    (∃ K, Generates p q e K) ↔ e.val ≤ overlap p q := by
  constructor
  · rintro ⟨K, h⟩
    exact h.maximality.1
  · intro he
    obtain ⟨c, hc⟩ := factor_mass p (a := overlap p q) (common_nonneg p q) rfl
    have hb (y : Y) : e.val * c y ≤ common p q y :=
      (mul_le_mul_of_nonneg_right he (c.nn y)).trans_eq (hc y)
    obtain ⟨K, h, _⟩ := (fixed_blank_iff p q e c).mpr hb
    exact ⟨K, h⟩

/-- A failed simulation always has a binary test as a certificate. -/
theorem test_duality (e : Rate) :
    (∃ K, Generates p q e K) ↔ ∀ t : Test Y, e.val ≤ errors p q t := by
  rw [can_generate_iff]
  exact ⟨fun h t => h.trans (bayes_lower p q t),
    fun h => (h (threshold p q)).trans_eq (threshold_errors p q)⟩

/-- Both weighted laws are specified even at the endpoints. No division by zero. -/
theorem optimal_kernel :
    ∃ K, Generates p q ⟨overlap p q, overlap_bounds p q⟩ K ∧
      (∀ y, overlap p q * K none y = common p q y) ∧
      ∀ (z : Bool) (y : Y), (1 - overlap p q) * K (some z) y =
        (if z then q else p) y - common p q y := by
  let d : Rate := ⟨overlap p q, overlap_bounds p q⟩
  obtain ⟨K, h⟩ := (can_generate_iff p q d).mpr le_rfl
  have hb := h.maximality.2.mp rfl
  refine ⟨K, h, hb, fun z y => ?_⟩
  have hm := h z y
  rw [push_erasure, hb y] at hm
  rw [← hm, add_sub_cancel_left]

/-! ## Endpoint reports and an input-independent coin -/

theorem no_erasure (e : Rate) (he : e.val = 0) (K : Report → Law Y) :
    Generates p q e K ↔
      (∀ y, K (some false) y = p y) ∧ (∀ y, K (some true) y = q y) := by
  simp only [generates_iff, he, zero_mul, sub_zero, one_mul, zero_add]

theorem all_erased (e : Rate) (he : e.val = 1) (K : Report → Law Y) :
    Generates p q e K ↔ (∀ y, K none y = p y) ∧ (∀ y, K none y = q y) := by
  simp only [generates_iff, he, one_mul, sub_self, zero_mul, add_zero]

theorem erasure_overlap (e : Rate) :
    overlap (erasure e false) (erasure e true) = e.val := by
  have hn := sub_nonneg.mpr e.property.2
  simp [overlap, common, erasure, Fintype.sum_option, Fintype.sum_bool,
    min_eq_left hn, min_eq_right hn]

theorem erasure_rescale (e : Rate) (he : e.val < 1) (z : Bool) :
    erasure e z (some true) / (1 - e.val) = if z then 1 else 0 := by
  cases z <;> simp [erasure, div_self (sub_ne_zero.mpr he.ne')]

/-- A blank stays blank. Independently erase a genuine report with probability c. -/
def thin (c : Rate) : Report → Law Report
  | none => erasure ⟨1, zero_le_one, le_rfl⟩ false
  | some z => erasure c z

theorem thin_spec (e d c : Rate) :
    (∀ z u, push (erasure e z) (thin c) u = erasure d z u) ↔
      d.val = e.val + (1 - e.val) * c.val := by
  constructor
  · intro h
    have hb := h false none
    rw [push_erasure] at hb
    simpa [thin, erasure] using hb.symm
  · intro h z u
    rw [push_erasure]
    rcases u with _ | b
    · simp [thin, erasure, h]
    · by_cases hb : b = z <;> simp [thin, erasure, h, hb]
      ring

theorem thin_iff (e d : Rate) :
    (∃ c : Rate, ∀ z u, push (erasure e z) (thin c) u = erasure d z u) ↔
      e.val ≤ d.val := by
  constructor
  · rintro ⟨c, hc⟩
    rw [(thin_spec e d c).mp hc]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr e.property.2) c.property.1)
  · intro h
    rcases lt_or_eq_of_le e.property.2 with he | he
    · have hp := sub_pos.mpr he
      have hn := div_nonneg (sub_nonneg.mpr h) hp.le
      have hu : (d.val - e.val) / (1 - e.val) ≤ 1 := by
        rw [div_le_iff hp, one_mul]
        exact sub_le_sub_right d.property.2 _
      let c : Rate := ⟨(d.val - e.val) / (1 - e.val), hn, hu⟩
      refine ⟨c, (thin_spec e d c).mpr ?_⟩
      change d.val = e.val + (1 - e.val) * ((d.val - e.val) / (1 - e.val))
      rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]
    · have hd := le_antisymm d.property.2 (he ▸ h : (1 : ℝ) ≤ d.val)
      exact ⟨d, (thin_spec e d d).mpr (by rw [he, hd, sub_self, zero_mul, add_zero])⟩

/-- At every overlap, all the error of the optimal event can fall on one input. -/
theorem conditional_sharp (d : Rate) :
    ∃ a b : Law Bool, overlap a b = d.val ∧
      accept a (threshold a b) = 0 ∧ 1 - accept b (threshold a b) = d.val := by
  let a : Law Bool :=
    ⟨fun y => if y then 0 else 1, by intro y; cases y <;> simp,
      by simp [Fintype.sum_bool]⟩
  let b : Law Bool :=
    ⟨fun y => if y then 1 - d.val else d.val,
      by intro y; cases y <;> simp [d.property.1, sub_nonneg.mpr d.property.2],
      by simp [Fintype.sum_bool]⟩
  have hd : overlap a b = d.val := by
    simp [overlap, common, Fintype.sum_bool, a, b, min_eq_right d.property.2,
      min_eq_left (sub_nonneg.mpr d.property.2)]
  have hz : accept a (threshold a b) = 0 := by
    simp [accept, Fintype.sum_bool, a, b, threshold, not_lt.mpr d.property.2]
  refine ⟨a, b, hd, hz, ?_⟩
  have h := threshold_errors a b
  rwa [errors, hd, hz, zero_add] at h

#print axioms regret
#print axioms bayes_eq_iff
#print axioms threshold_errors
#print axioms bayes_risk
#print axioms conditional_bounds
#print axioms tv_overlap
#print axioms threshold_probability
#print axioms overlap_zero_iff
#print axioms overlap_one_iff
#print axioms Generates.maximality
#print axioms Generates.overlap_split
#print axioms Generates.optimal_iff_separated
#print axioms Generates.blank_unique
#print axioms Generates.reveal_unique
#print axioms fixed_blank_iff
#print axioms can_generate_iff
#print axioms test_duality
#print axioms optimal_kernel

#print axioms no_erasure
#print axioms all_erased
#print axioms erasure_overlap
#print axioms erasure_rescale
#print axioms thin_spec
#print axioms thin_iff
#print axioms conditional_sharp

end PairExperiment
