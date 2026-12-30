import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Two tests after the same cutoff

The leaves already include any private randomness that the transcript records.
A map sends each leaf to its surviving record. The records in `stop` are
exactly the prefixes at which a query was removed. Their fibers can have
any size. Every other fiber contains at most one leaf.

All weights are real. The bounds work for finite nonnegative measures of
arbitrary mass, including probability laws.
-/

noncomputable section
open Finset
namespace JointCutoff

variable {X Y I : Type*}

/-- Contribution of one outcome to the directed hockey-stick excess. -/
def score (r p q : ℝ) : ℝ := max (p - r * q) 0

def excess [Fintype X] (r : ℝ) (P Q : X → ℝ) : ℝ :=
  ∑ x, score r (P x) (Q x)

/-- The larger of the two directed tests, with the maximum taken after summing. -/
def test [Fintype X] (r : ℝ) (P Q : X → ℝ) : ℝ :=
  max (excess r P Q) (excess r Q P)

variable [Fintype X]

def push [DecidableEq Y] (f : X → Y) (P : X → ℝ) (y : Y) : ℝ :=
  ∑ x ∈ univ.filter (fun x => f x = y), P x

variable [DecidableEq Y] {f : X → Y} {stop : Finset Y} {P Q : X → ℝ} {r s t : ℝ}

def mass (f : X → Y) (stop : Finset Y) (P : X → ℝ) : ℝ :=
  ∑ y ∈ stop, push f P y

theorem mass_eq_sum (f : X → Y) (stop : Finset Y) (P : X → ℝ) :
    mass f stop P = ∑ x ∈ univ.filter (fun x => f x ∈ stop), P x :=
  sum_fiberwise_eq_sum_filter univ stop f P

/-- No merging of leaves that reach their original ends. -/
def ExactOutside (f : X → Y) (stop : Finset Y) : Prop :=
  ∀ x x', f x = f x' → f x ∉ stop → x = x'

/-- Only the stopped fibers have to pass the strict prefix test. -/
structure IsCutoff (f : X → Y) (stop : Finset Y) (t : ℝ) (P Q : X → ℝ) : Prop where
  exactOutside : ExactOutside f stop
  below : ∀ y ∈ stop, push f Q y < t * push f P y

theorem IsCutoff.mass_le (h : IsCutoff f stop t P Q) :
    mass f stop Q ≤ t * mass f stop P := by
  unfold mass
  rw [mul_sum]
  exact sum_le_sum fun y hy => (h.below y hy).le

variable [Fintype Y]

theorem sum_push (f : X → Y) (P : X → ℝ) :
    ∑ y, push f P y = ∑ x, P x :=
  sum_fiberwise univ f P

/-- A singleton or empty fiber preserves its contribution in either direction. -/
theorem ExactOutside.score_eq (h : ExactOutside f stop) {y : Y} (hy : y ∉ stop)
    (r : ℝ) (P Q : X → ℝ) :
    push f (fun x => score r (P x) (Q x)) y = score r (push f P y) (push f Q y) := by
  by_cases he : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := he
    have hf : univ.filter (fun z => f z = f x) = {x} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hz => (h x z hz.symm hy).symm, fun hz => congrArg f hz⟩
    simp only [push, hf, sum_singleton]
  · have hf : univ.filter (fun z => f z = y) = ∅ := by
      ext z
      simp [show f z ≠ y from fun hz => he ⟨z, hz⟩]
    simp [push, hf, score]

/-- The full directed loss is a sum over just the records that removed a query. -/
theorem ExactOutside.loss_eq (h : ExactOutside f stop) (r : ℝ) (P Q : X → ℝ) :
    excess r P Q - excess r (push f P) (push f Q) =
      ∑ y ∈ stop, (push f (fun x => score r (P x) (Q x)) y -
        score r (push f P y) (push f Q y)) := by
  unfold excess
  rw [← sum_push f (fun x => score r (P x) (Q x)), ← sum_sub_distrib]
  exact (sum_subset (subset_univ stop)
    (fun y _ hy => sub_eq_zero.mpr (h.score_eq hy r P Q))).symm

theorem push_score_le (f : X → Y) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hr : 0 ≤ r) (y : Y) :
    push f (fun x => score r (P x) (Q x)) y ≤ push f P y := by
  apply sum_le_sum
  intro x _
  exact max_le (sub_le_self _ (mul_nonneg hr (hQ x))) (hP x)

/-- Two bounds on a directed loss. Swapping the laws lets us use the
first bound for the reverse direction and the second for the forward one. -/
theorem ExactOutside.loss_le (h : ExactOutside f stop)
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) (hr : 0 ≤ r) :
    excess r P Q - excess r (push f P) (push f Q) ≤
      min (mass f stop P) (r * mass f stop Q) := by
  rw [h.loss_eq]
  unfold mass
  rw [mul_sum]
  apply le_min
  · exact sum_le_sum fun y _ =>
      (sub_le_self _ (le_max_right _ _)).trans (push_score_le f hP hQ hr y)
  · apply sum_le_sum
    intro y _
    exact (sub_le_sub (push_score_le f hP hQ hr y) (le_max_left _ _)).trans_eq
      (sub_sub_cancel _ _)

theorem mass_nonneg (f : X → Y) (stop : Finset Y) (hP : ∀ x, 0 ≤ P x) :
    0 ≤ mass f stop P :=
  sum_nonneg fun _ _ => sum_nonneg fun x _ => hP x

/-- Use the stopped records themselves as the event in the forward test. -/
theorem mass_sub_le_excess (f : X → Y) (stop : Finset Y) (s : ℝ) (P Q : X → ℝ) :
    mass f stop P - s * mass f stop Q ≤ excess s (push f P) (push f Q) := by
  unfold mass excess
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ y ∈ stop, score s (push f P y) (push f Q y) :=
      sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ stop) fun _ _ _ => le_max_right _ _

/-- Before using the cutoff, retain the actual stopped mass under each law.
The first bound allows the maximizing direction to change after stopping. -/
theorem joint_mass (h : ExactOutside f stop) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hr : 1 ≤ r) (s : ℝ) :
    test r P Q - r * mass f stop Q ≤ test r (push f P) (push f Q) ∧
    mass f stop P - s * mass f stop Q ≤ test s (push f P) (push f Q) := by
  have hr0 := zero_le_one.trans hr
  have hf := (h.loss_le hP hQ hr0).trans (min_le_right _ _)
  have hb := (h.loss_le hQ hP hr0).trans (min_le_left _ _)
  have hq := le_mul_of_one_le_left (mass_nonneg f stop hQ) hr
  unfold test
  constructor
  · rw [sub_le_iff_le_add']
    exact max_le
      ((sub_le_iff_le_add.mp hf).trans (add_le_add le_rfl (le_max_left _ _)))
      ((sub_le_iff_le_add.mp hb).trans (add_le_add hq (le_max_right _ _)))
  · exact (mass_sub_le_excess f stop s P Q).trans (le_max_left _ _)

/-- Equation (5). The one fixed map, stopped set and pair of laws work
simultaneously for every r ≥ 1 and s ≥ 0. No upper bound on t is needed. -/
theorem jointCutoff (h : IsCutoff f stop t P Q) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x)
    (hr : 1 ≤ r) (hs : 0 ≤ s) :
    test r P Q - r * t * mass f stop P ≤ test r (push f P) (push f Q) ∧
    (1 - s * t) * mass f stop P ≤ test s (push f P) (push f Q) := by
  obtain ⟨h₁, h₂⟩ := joint_mass h.exactOutside hP hQ hr s
  constructor
  · rw [mul_assoc]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left h.mass_le (zero_le_one.trans hr)) _).trans h₁
  · rw [sub_mul, one_mul, mul_assoc]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left h.mass_le hs) _).trans h₂

/-! ## Processing a transcript -/

theorem excess_push_le (f : X → Y) (r : ℝ) (P Q : X → ℝ) :
    excess r (push f P) (push f Q) ≤ excess r P Q := by
  unfold excess
  rw [← sum_push f (fun x => score r (P x) (Q x))]
  apply sum_le_sum
  intro y _
  apply max_le
  · unfold push
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_left _ _
  · exact sum_nonneg fun _ _ => le_max_right _ _

/-- Deterministic data processing, with no injectivity or stopping assumptions. -/
theorem test_push_le (f : X → Y) (r : ℝ) (P Q : X → ℝ) :
    test r (push f P) (push f Q) ≤ test r P Q :=
  max_le_max (excess_push_le f r P Q) (excess_push_le f r Q P)

theorem excess_antitone (P : X → ℝ) (hQ : ∀ x, 0 ≤ Q x) : Antitone (fun r => excess r P Q) := by
  intro r s hrs
  exact sum_le_sum fun x _ =>
    max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hrs (hQ x)) _) le_rfl

theorem test_antitone (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) :
    Antitone (fun r => test r P Q) := by
  intro r s hrs
  exact max_le_max (excess_antitone P hQ hrs) (excess_antitone Q hP hrs)

/-! ## Mixing pairs of laws with the same finite weights -/

variable [Fintype I]

def mix (w : I → ℝ) (A : I → X → ℝ) (x : X) : ℝ :=
  ∑ i, w i * A i x

theorem excess_mix_le {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (r : ℝ) (A B : I → X → ℝ) :
    excess r (mix w A) (mix w B) ≤ ∑ i, w i * excess r (A i) (B i) := by
  calc
    _ ≤ ∑ x, ∑ i, w i * score r (A i x) (B i x) := by
      apply sum_le_sum
      intro x _
      apply max_le
      · unfold mix
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_le_sum
        intro i _
        rw [mul_left_comm r, ← mul_sub]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
      · exact sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_right _ _)
    _ = _ := by rw [sum_comm]; simp only [excess, mul_sum]

/-- Finite joint convexity when the weights sum to one. Positive homogeneity
allows the same inequality for unnormalized nonnegative weights. -/
theorem test_mix_le {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (r : ℝ) (A B : I → X → ℝ) :
    test r (mix w A) (mix w B) ≤ ∑ i, w i * test r (A i) (B i) := by
  apply max_le
  · exact (excess_mix_le hw r A B).trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i))
  · exact (excess_mix_le hw r B A).trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i))

/-! ## Sharpness on three leaves

The surviving leaf is `none`. One stopped prefix joins the two `some`
leaves, on which the laws have disjoint support. -/
namespace Sharp

def keep : Option Bool → Bool
  | none => false
  | some _ => true

def left : Option Bool → ℝ
  | none => 1 / 2
  | some true => 1 / 2
  | some false => 0

def right (q : ℝ) : Option Bool → ℝ
  | none => 1 - q
  | some true => 0
  | some false => q

variable {q : ℝ}

theorem laws (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    ((∀ x, 0 ≤ left x) ∧ ∑ x, left x = 1) ∧
    ((∀ x, 0 ≤ right q x) ∧ ∑ x, right q x = 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro (_ | (_ | _)) <;> norm_num [left]
  · rw [Fintype.sum_option, Fintype.sum_bool]
    norm_num [left]
  · rintro (_ | (_ | _)) <;> simp only [right] <;> linarith
  · rw [Fintype.sum_option, Fintype.sum_bool]
    simp [right]

theorem records (A : Option Bool → ℝ) :
    push keep A true = A (some true) + A (some false) ∧ push keep A false = A none := by
  simp [push, sum_filter, Fintype.sum_option, Fintype.sum_bool, keep]

theorem cutoff (ht : q < t * (1 / 2)) : IsCutoff keep {true} t left (right q) := by
  constructor
  · rintro (_ | x) (_ | y) <;> simp [keep]
  · intro y hy
    obtain rfl := mem_singleton.mp hy
    rw [(records _).1, (records _).1]
    simpa [right, left] using ht

theorem original (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hr : 1 ≤ r) :
    test r left (right q) = 1 / 2 := by
  have hl : (1 : ℝ) / 2 ≤ r * (1 - q) :=
    (show (1 : ℝ) / 2 ≤ 1 - q by linarith).trans
      (le_mul_of_one_le_left (by linarith) hr)
  have h0 := mul_nonneg (zero_le_one.trans hr) hq
  unfold test excess
  simp only [Fintype.sum_option, Fintype.sum_bool, left, right, score, mul_zero, sub_zero]
  rw [max_eq_right (sub_nonpos.mpr hl), max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
    max_eq_right (by linarith : 0 - r * q ≤ 0),
    max_eq_right (by linarith : 0 - r * (1 / 2) ≤ 0), max_eq_left hq]
  simp only [zero_add, add_zero]
  exact max_eq_left (le_sub_iff_add_le.mp (max_le (by linarith) (by linarith)))

theorem stopped (hq : 0 ≤ q) (hr : 1 ≤ r) (hrq : r * q ≤ 1 / 2) :
    test r (push keep left) (push keep (right q)) = 1 / 2 - r * q := by
  have hq' := (le_mul_of_one_le_left hq hr).trans hrq
  have hl : (1 : ℝ) / 2 ≤ r * (1 - q) :=
    (show (1 : ℝ) / 2 ≤ 1 - q by linarith).trans
      (le_mul_of_one_le_left (by linarith) hr)
  have hr' : (1 : ℝ) / 2 ≤ r * (1 / 2) := le_mul_of_one_le_left (by norm_num) hr
  have hgap := le_mul_of_one_le_left (sub_nonneg.mpr hq') hr
  unfold test excess
  simp only [Fintype.sum_bool, (records _).1, (records _).2, left, right,
    score, zero_add, add_zero]
  rw [max_eq_left (sub_nonneg.mpr hrq), max_eq_right (sub_nonpos.mpr hl),
    max_eq_right (sub_nonpos.mpr (hq'.trans hr')), add_zero, zero_add]
  exact max_eq_left (max_le (by linarith) (sub_nonneg.mpr hrq))

theorem masses (q : ℝ) :
    mass keep {true} left = 1 / 2 ∧ mass keep {true} (right q) = q := by
  simp only [mass, sum_singleton, (records _).1, left, right, add_zero, zero_add, and_self]

/-- Keep the strict cutoff at t, but try using u < t on the two right-hand
sides of (5). One pair of probability laws violates both proposed bounds. -/
theorem no_smaller {u : ℝ} (hu : 0 ≤ u) (hut : u < t) (hst : s * t ≤ 1)
    (hr : 1 ≤ r) (hrs : r ≤ s) :
    ∃ P Q : Option Bool → ℝ,
      ((∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1) ∧ ((∀ x, 0 ≤ Q x) ∧ ∑ x, Q x = 1) ∧
      IsCutoff keep {true} t P Q ∧
      test r (push keep P) (push keep Q) < test r P Q - r * u * mass keep {true} P ∧
      test s (push keep P) (push keep Q) < (1 - s * u) * mass keep {true} P := by
  obtain ⟨q, huq, hqt⟩ := exists_between (show u * (1 / 2) < t * (1 / 2) by linarith)
  have hq : 0 ≤ q := by linarith
  have hs := hr.trans hrs
  have hs0 := zero_lt_one.trans_le hs
  have hsq : s * q ≤ 1 / 2 := by
    have h := mul_lt_mul_of_pos_left hqt hs0
    rw [← mul_assoc] at h
    linarith
  have hrq := (mul_le_mul_of_nonneg_right hrs hq).trans hsq
  have hq' := (le_mul_of_one_le_left hq hr).trans hrq
  obtain ⟨hP, hQ⟩ := laws hq hq'
  refine ⟨left, right q, hP, hQ, cutoff hqt, ?_, ?_⟩
  · rw [stopped hq hr hrq, original hq hq' hr, (masses q).1, mul_assoc]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left huq (zero_lt_one.trans_le hr)) _
  · rw [stopped hq hs hsq, (masses q).1, sub_mul, one_mul, mul_assoc]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left huq hs0) _

/-- If the map is allowed to merge unmarked leaves, even an empty stop set
can lose the entire test. The normalized laws are those of `laws` at q = 0. -/
theorem merge_unmarked (hr : 1 ≤ r) (t : ℝ) :
    let f : Option Bool → Unit := fun _ => ()
    (∀ y ∈ (∅ : Finset Unit), push f (right 0) y < t * push f left y) ∧
    ¬ ExactOutside f ∅ ∧
    test r (push f left) (push f (right 0)) < test r left (right 0) - r * t * mass f ∅ left := by
  intro f
  refine ⟨by simp, fun h => ?_, ?_⟩
  · have he := h none (some true) rfl (by simp)
    cases he
  · have hq : (0 : ℝ) ≤ 1 / 2 := by norm_num
    obtain ⟨⟨_, hP⟩, ⟨_, hQ⟩⟩ := laws le_rfl hq
    have hf (A : Option Bool → ℝ) : push f A () = ∑ x, A x := by simp [push, f]
    rw [original le_rfl hq hr]
    simp [test, excess, Fintype.sum_unique, hf, hP, hQ, score,
      max_eq_right (sub_nonpos.mpr hr), mass]

end Sharp

#print axioms Sharp.merge_unmarked
#print axioms Sharp.no_smaller
#print axioms Sharp.masses
#print axioms mass_eq_sum
#print axioms joint_mass
#print axioms test_mix_le
#print axioms test_antitone
#print axioms jointCutoff
#print axioms test_push_le

end JointCutoff
