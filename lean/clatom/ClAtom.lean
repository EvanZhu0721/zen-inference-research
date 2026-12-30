import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite posterior laws and exact recovery by dilution

All probabilities are real. A label can have mass zero, and several labels can
carry the same posterior. A law on posterior values is read by summing the
label weights against tests of the posterior. No choice of a prior on the
hidden sign is needed for equality of the two rows.
-/

open Finset
open scoped BigOperators

namespace ClAtom

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-! ## Two rows, fair coordinates and variation -/

/-- A probability table, allowing unused labels. -/
structure Prob (w : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

/-- Fair marginal and posterior mean at each label. -/
structure Experiment (a b : I → ℝ) extends Prob a : Prop where
  bound : ∀ i, |b i| ≤ 1
  center : ∑ i, a i * b i = 0

noncomputable def row (a b : I → ℝ) (s : ℝ) (i : I) : ℝ :=
  a i * (1 + s * b i)

noncomputable def variation (a b : I → ℝ) : ℝ := ∑ i, a i * |b i|

variable {a b w : I → ℝ}

theorem Experiment.prob_row (E : Experiment a b) {s : ℝ} (hs : |s| ≤ 1) :
    Prob (row a b s) := by
  constructor
  · intro i
    have h : |s * b i| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hs (E.bound i) (abs_nonneg _) zero_le_one).trans (by simp)
    exact mul_nonneg (E.nonneg i) (by linarith [(abs_le.mp h).1])
  · simp only [row, mul_add, mul_one, mul_left_comm (a _) s, sum_add_distrib,
      ← mul_sum, E.total, E.center, mul_zero, add_zero]

theorem row_difference (a b : I → ℝ) (i : I) :
    row a b 1 i - row a b (-1) i = 2 * (a i * b i) := by
  unfold row
  ring

theorem Experiment.tv (E : Experiment a b) :
    (∑ i, |row a b 1 i - row a b (-1) i|) / 2 = variation a b := by
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [row_difference, abs_mul, abs_mul, abs_of_nonneg (E.nonneg i),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

theorem Experiment.variation_bounds (E : Experiment a b) :
    0 ≤ variation a b ∧ variation a b ≤ 1 := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (E.nonneg i) (abs_nonneg _), ?_⟩
  calc
    _ ≤ ∑ i, a i := sum_le_sum fun i _ => mul_le_of_le_one_right (E.nonneg i) (E.bound i)
    _ = 1 := E.total

theorem Experiment.zero_iff (E : Experiment a b) :
    variation a b = 0 ↔ row a b 1 = row a b (-1) := by
  rw [← E.tv, div_eq_zero_iff]
  simp only [show (2 : ℝ) ≠ 0 by norm_num, or_false,
    sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (row a b 1 i - row a b (-1) i)),
    mem_univ, forall_const, abs_eq_zero, sub_eq_zero]
  exact ⟨funext, congrFun⟩

noncomputable def fair (p q : I → ℝ) (i : I) := (p i + q i) / 2

/-- The value is zero at a column absent in both rows. -/
noncomputable def posterior (p q : I → ℝ) (i : I) := (p i - q i) / (p i + q i)

private theorem fair_column {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(x - y) / (x + y)| ≤ 1 ∧ (x + y) / 2 * ((x - y) / (x + y)) = (x - y) / 2 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · constructor
    · rw [abs_div, abs_of_pos h, div_le_iff h, one_mul, abs_le]
      constructor <;> linarith
    · rw [div_mul_eq_mul_div, mul_div_cancel₀ _ h.ne']

/-- Every pair of stochastic rows is covered, including zero columns. -/
theorem of_rows {p q : I → ℝ} (P : Prob p) (Q : Prob q) :
    Experiment (fair p q) (posterior p q) ∧
    row (fair p q) (posterior p q) 1 = p ∧ row (fair p q) (posterior p q) (-1) = q := by
  have h (i : I) : fair p q i * posterior p q i = (p i - q i) / 2 :=
    (fair_column (P.nonneg i) (Q.nonneg i)).2
  refine ⟨⟨⟨fun i => div_nonneg (add_nonneg (P.nonneg i) (Q.nonneg i)) (by norm_num),
    ?_⟩, fun i => (fair_column (P.nonneg i) (Q.nonneg i)).1, ?_⟩, ?_, ?_⟩
  · simp only [fair, ← sum_div, sum_add_distrib, P.total, Q.total]
    norm_num
  · simp only [h, ← sum_div, sum_sub_distrib, P.total, Q.total, sub_self, zero_div]
  · funext i
    rw [row, one_mul, mul_add, mul_one, h, fair]
    ring
  · funext i
    rw [row, neg_one_mul, mul_add, mul_one, mul_neg, h, fair]
    ring

/-! ## The two open sides and the atom at zero -/

noncomputable def posPart (x u : ℝ) : ℝ := if 0 < x then u else 0

noncomputable def plus (w b : I → ℝ) := ∑ i, posPart (b i) (w i)
noncomputable def minus (w b : I → ℝ) := ∑ i, posPart (-b i) (w i)
noncomputable def atZero (w b : I → ℝ) := ∑ i, if b i = 0 then w i else 0

/-- The finite part of the closed space, before splitting the origin. -/
structure ClosedLaw (w b : I → ℝ) extends Prob w : Prop where
  bound : ∀ i, |b i| ≤ 1
  plus_le : plus w b ≤ 1 / 2
  minus_le : minus w b ≤ 1 / 2

/-- Weights indexed by labels, each contributing a point mass at its posterior. -/
structure Law (w b : I → ℝ) extends Prob w : Prop where
  bound : ∀ i, |b i| ≤ 1
  plus_eq : plus w b = 1 / 2
  minus_eq : minus w b = 1 / 2

theorem Prob.partition (W : Prob w) (b : I → ℝ) :
    plus w b + minus w b + atZero w b = 1 := by
  unfold plus minus atZero
  rw [← sum_add_distrib, ← sum_add_distrib, ← W.total]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (b i) 0 with h | h | h
  · simp [posPart, not_lt_of_ge h.le, h, h.ne]
  · simp [posPart, h]
  · simp [posPart, h, not_lt_of_ge h.le, h.ne']

/-- Any split into two half-masses must allocate exactly these deficits. -/
theorem ClosedLaw.split_origin (W : ClosedLaw w b) :
    let u := 1 / 2 - plus w b
    let v := 1 / 2 - minus w b
    0 ≤ u ∧ 0 ≤ v ∧ u + v = atZero w b ∧
    ∀ x y : ℝ, (x + plus w b = 1 / 2 ∧ y + minus w b = 1 / 2) ↔ (x = u ∧ y = v) := by
  dsimp only
  refine ⟨sub_nonneg.mpr W.plus_le, sub_nonneg.mpr W.minus_le, ?_, ?_⟩
  · linarith [W.toProb.partition b]
  · intro x y
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]

theorem Law.no_zero (W : Law w b) {i : I} (h : b i = 0) : w i = 0 := by
  have hz : atZero w b = 0 := by
    linarith [W.toProb.partition b, W.plus_eq, W.minus_eq]
  unfold atZero at hz
  have hn (j : I) (_ : j ∈ univ) : 0 ≤ if b j = 0 then w j else 0 := by
    split
    · exact W.nonneg _
    · exact le_rfl
  simpa only [if_pos h] using (sum_eq_zero_iff_of_nonneg hn).mp hz i (mem_univ i)

theorem ClosedLaw.realizable_sides (W : ClosedLaw w b) :
    Law w b ↔ atZero w b = 0 := by
  have h := W.toProb.partition b
  constructor
  · intro L
    linarith [L.plus_eq, L.minus_eq]
  · intro hz
    refine ⟨W.toProb, W.bound, ?_, ?_⟩ <;> linarith [W.minus_le, W.plus_le]

/-- Conditional magnitude table for one side, with its copy of zero at 'none'. -/
noncomputable def conditional (w b : I → ℝ) : Option I → ℝ
  | none => 2 * (1 / 2 - plus w b)
  | some i => 2 * posPart (b i) (w i)

noncomputable def magnitude (b : I → ℝ) : Option I → ℝ
  | none => 0
  | some i => |b i|

theorem ClosedLaw.conditionals (W : ClosedLaw w b) :
    Prob (conditional w b) ∧ Prob (conditional w (-b)) ∧
    ∀ i, 0 ≤ magnitude b i ∧ magnitude b i ≤ 1 := by
  have side (d : I → ℝ) (h : plus w d ≤ 1 / 2) : Prob (conditional w d) := by
    constructor
    · rintro (_ | i)
      · exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)
      · apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        unfold posPart
        split
        · exact W.nonneg i
        · exact le_rfl
    · rw [Fintype.sum_option]
      simp only [conditional, ← mul_sum, plus]
      ring
  refine ⟨side b W.plus_le, side (-b) W.minus_le, ?_⟩
  rintro (_ | i)
  · simp [magnitude]
  · exact ⟨abs_nonneg _, W.bound i⟩

/-- Glue the two conditionals at half weight. Equality holds for every test,
including tests that do not vanish at the origin. -/
theorem ClosedLaw.glue (W : ClosedLaw w b) (f : ℝ → ℝ) :
    ((∑ i, conditional w b i * f (magnitude b i)) +
     (∑ i, conditional w (-b) i * f (-magnitude b i))) / 2 =
      ∑ i, w i * f (b i) := by
  have h : (∑ i, posPart (b i) (w i) * f |b i|) +
      (∑ i, posPart (-b i) (w i) * f (-|b i|)) + atZero w b * f 0 =
      ∑ i, w i * f (b i) := by
    unfold atZero
    rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (b i) 0 with t | t | t
    · simp [posPart, not_lt_of_ge t.le, t, t.ne, abs_of_neg t]
    · simp [posPart, t]
    · simp [posPart, t, not_lt_of_ge t.le, t.ne', abs_of_pos t]
  rw [Fintype.sum_option, Fintype.sum_option, ← h, ← W.split_origin.2.2.1]
  simp only [conditional, magnitude, neg_zero, Pi.neg_apply, mul_assoc, ← mul_sum,
    plus, minus]
  ring

/-! ## Size bias and the inverse on the open sides -/

noncomputable def weighted (a b : I → ℝ) (i : I) :=
  a i * |b i| / variation a b

private theorem part_identity (x t : ℝ) :
    posPart x (t * |x|) = (t * |x| + t * x) / 2 ∧
    posPart (-x) (t * |x|) = (t * |x| - t * x) / 2 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [posPart, h, not_lt_of_ge h.le, abs_of_neg h]
    ring
  · simp [posPart, h]
  · simp [posPart, h, not_lt_of_ge h.le, abs_of_pos h]

theorem Experiment.weighted_law (E : Experiment a b) (hv : 0 < variation a b) :
    Law (weighted a b) b := by
  have scale (x t : ℝ) :
      posPart x (t / variation a b) = posPart x t / variation a b := by
    unfold posPart
    split <;> simp
  refine ⟨⟨fun i => div_nonneg (mul_nonneg (E.nonneg i) (abs_nonneg _)) hv.le,
    ?_⟩, E.bound, ?_, ?_⟩
  · unfold weighted
    rw [← sum_div]
    exact div_self hv.ne'
  · simp only [plus, weighted, scale, (part_identity _ _).1, ← sum_div, sum_add_distrib,
      E.center, add_zero]
    change variation a b / 2 / variation a b = 1 / 2
    rw [div_right_comm, div_self hv.ne']
  · simp only [minus, weighted, scale, (part_identity _ _).2, ← sum_div, sum_sub_distrib,
      E.center, sub_zero]
    change variation a b / 2 / variation a b = 1 / 2
    rw [div_right_comm, div_self hv.ne']

/-- The raw inverse weights. At b = 0 all admissible weights are zero. -/
noncomputable def raw (w b : I → ℝ) (i : I) := w i / |b i|
noncomputable def normalizer (w b : I → ℝ) := ∑ i, raw w b i
noncomputable def recover (w b : I → ℝ) (i : I) := raw w b i / normalizer w b

theorem Law.raw_nonneg (W : Law w b) (i : I) : 0 ≤ raw w b i :=
  div_nonneg (W.nonneg _) (abs_nonneg _)

theorem Law.raw_abs (W : Law w b) (i : I) : raw w b i * |b i| = w i := by
  by_cases h : b i = 0
  · simp [h, W.no_zero h]
  · exact div_mul_cancel₀ _ (abs_ne_zero.mpr h)

theorem Law.normalizer_ge_one (W : Law w b) : 1 ≤ normalizer w b := by
  calc
    1 = ∑ i, w i := W.total.symm
    _ ≤ _ := sum_le_sum fun i _ => (W.raw_abs i).symm.le.trans
      (mul_le_of_le_one_right (W.raw_nonneg i) (W.bound i))

theorem Law.normalizer_pos (W : Law w b) : 0 < normalizer w b :=
  lt_of_lt_of_le zero_lt_one W.normalizer_ge_one

theorem Law.raw_center (W : Law w b) : ∑ i, raw w b i * b i = 0 := by
  have h (i : I) : raw w b i * b i = posPart (b i) (w i) - posPart (-b i) (w i) := by
    have hi := part_identity (b i) (raw w b i)
    rw [W.raw_abs] at hi
    rw [hi.1, hi.2]
    ring
  simp only [h, sum_sub_distrib]
  change plus w b - minus w b = 0
  rw [W.plus_eq, W.minus_eq, sub_self]

theorem Law.experiment (W : Law w b) : Experiment (recover w b) b := by
  refine ⟨⟨fun i => div_nonneg (W.raw_nonneg i) W.normalizer_pos.le, ?_⟩, W.bound, ?_⟩
  · unfold recover
    rw [← sum_div]
    exact div_self W.normalizer_pos.ne'
  · simp only [recover, div_mul_eq_mul_div, ← sum_div, W.raw_center, zero_div]

theorem Law.recover_tv (W : Law w b) :
    variation (recover w b) b = 1 / normalizer w b := by
  simp only [variation, recover, div_mul_eq_mul_div, W.raw_abs, ← sum_div, W.total]

/-- Every balanced law is realized by a genuine no-erasure experiment. -/
theorem Law.inverse (W : Law w b) :
    Experiment (recover w b) b ∧ 0 < variation (recover w b) b ∧
    weighted (recover w b) b = w ∧ (∀ i, b i = 0 → recover w b i = 0) := by
  refine ⟨W.experiment, W.recover_tv.symm ▸ one_div_pos.mpr W.normalizer_pos, ?_, ?_⟩
  · funext i
    rw [weighted, W.recover_tv, recover, div_mul_eq_mul_div, W.raw_abs,
      div_div_eq_mul_div, div_mul_cancel₀ _ W.normalizer_pos.ne', div_one]
  · intro i h
    simp [recover, raw, h]

/-- A positive atom at zero is a sharp obstruction to exact finite realization. -/
theorem ClosedLaw.realizable_iff (W : ClosedLaw w b) :
    (∃ a, Experiment a b ∧ 0 < variation a b ∧ weighted a b = w) ↔ atZero w b = 0 := by
  rw [← W.realizable_sides]
  constructor
  · rintro ⟨a, E, hv, rfl⟩
    exact E.weighted_law hv
  · intro L
    exact ⟨recover w b, L.experiment, L.inverse.2.1, L.inverse.2.2.1⟩

/-- The canonical paid mass keeps all and only nonneutral columns. -/
noncomputable def kept (a b : I → ℝ) (i : I) := if b i = 0 then 0 else a i

theorem kept_identity (hv : 0 < variation a b) (i : I) :
    variation a b * raw (weighted a b) b i = kept a b i := by
  by_cases h : b i = 0
  · simp [raw, kept, h]
  · rw [kept, if_neg h, raw, weighted, ← mul_div_assoc, mul_div_cancel₀ _ hv.ne',
      mul_div_cancel_right₀ _ (abs_ne_zero.mpr h)]

/-- Inverting a size-biased experiment conditions its fair law on b ≠ 0.
The missing factor is the probability of a non-erasure under either sign. -/
theorem Experiment.backward (E : Experiment a b) (hv : 0 < variation a b) :
    (∑ i, kept a b i) = variation a b * normalizer (weighted a b) b ∧
    0 < ∑ i, kept a b i ∧
    ∀ i, recover (weighted a b) b i = kept a b i / (∑ j, kept a b j) := by
  have hz := (E.weighted_law hv).normalizer_pos
  have he : (∑ i, kept a b i) = variation a b * normalizer (weighted a b) b := by
    simp only [normalizer, mul_sum, kept_identity hv]
  refine ⟨he, he.symm ▸ mul_pos hv hz, ?_⟩
  intro i
  rw [he, ← kept_identity hv, recover, mul_div_mul_left _ _ hv.ne']

theorem Experiment.no_erasure_inverse (E : Experiment a b) (hv : 0 < variation a b)
    (h : ∀ i, b i = 0 → a i = 0) : recover (weighted a b) b = a := by
  have hk : kept a b = a := by
    funext i
    unfold kept
    split
    · exact (h _ ‹_›).symm
    · rfl
  funext i
  rw [(E.backward hv).2.2, hk, E.total, div_one]

/-! ## Moving a posterior away from zero -/

/-- A signed upward rounding. At a neutral label c is immaterial. -/
structure Outward (b c : I → ℝ) : Prop where
  bound : ∀ i, |c i| ≤ 1
  positive : ∀ i, 0 < b i → b i ≤ c i
  negative : ∀ i, b i < 0 → c i ≤ b i

variable {c : I → ℝ}

theorem Outward.abs_le (R : Outward b c) (i : I) : |b i| ≤ |c i| := by
  rcases lt_trichotomy (b i) 0 with h | h | h
  · rw [abs_of_neg h, abs_of_neg (lt_of_le_of_lt (R.negative i h) h)]
    exact neg_le_neg (R.negative i h)
  · rw [h, abs_zero]
    exact abs_nonneg _
  · rw [abs_of_pos h, abs_of_pos (lt_of_lt_of_le h (R.positive i h))]
    exact R.positive i h

theorem Law.move (W : Law w b) (R : Outward b c) : Law w c := by
  have he (i : I) :
      posPart (c i) (w i) = posPart (b i) (w i) ∧
      posPart (-c i) (w i) = posPart (-b i) (w i) := by
    rcases lt_trichotomy (b i) 0 with h | h | h
    · have t := lt_of_le_of_lt (R.negative i h) h
      simp [posPart, h, t, not_lt_of_ge h.le, not_lt_of_ge t.le]
    · simp [posPart, W.no_zero h]
    · have t := lt_of_lt_of_le h (R.positive i h)
      simp [posPart, h, t, not_lt_of_ge h.le, not_lt_of_ge t.le]
  refine ⟨W.toProb, R.bound, ?_, ?_⟩
  · simpa only [plus, (he _).1] using W.plus_eq
  · simpa only [minus, (he _).2] using W.minus_eq

/-- Unnormalized paid mass on the original labels. -/
noncomputable def moved (a b c : I → ℝ) (i : I) := a i * |b i| / |c i|

theorem Outward.moved_bounds (R : Outward b c) (A : Prob a) (i : I) :
    0 ≤ moved a b c i ∧ moved a b c i ≤ a i := by
  refine ⟨div_nonneg (mul_nonneg (A.nonneg _) (abs_nonneg _)) (abs_nonneg _), ?_⟩
  by_cases h : c i = 0
  · simpa [moved, h] using A.nonneg i
  · exact (div_le_iff (abs_pos.mpr h)).mpr (mul_le_mul_of_nonneg_left (R.abs_le i) (A.nonneg _))

theorem Outward.signed_mass (R : Outward b c) (a : I → ℝ) (i : I) :
    moved a b c i * c i = a i * b i := by
  unfold moved
  rcases lt_trichotomy (b i) 0 with h | h | h
  · have t := lt_of_le_of_lt (R.negative i h) h
    rw [abs_of_neg h, abs_of_neg t, mul_neg, neg_div_neg_eq, div_mul_cancel₀ _ t.ne]
  · simp [h]
  · have t := lt_of_lt_of_le h (R.positive i h)
    rw [abs_of_pos h, abs_of_pos t, div_mul_cancel₀ _ t.ne']

/-- Preserving the column difference forces the same missing mass in both rows. -/
theorem Outward.column (R : Outward b c) (a : I → ℝ) (s : ℝ) (i : I) :
    row (moved a b c) c s i + (a i - moved a b c i) = row a b s i := by
  simp only [row, mul_add, mul_one, mul_left_comm (moved a b c i) s,
    R.signed_mass, mul_left_comm (a i) s]
  ring

theorem moved_eq (hv : 0 < variation a b) (c : I → ℝ) (i : I) :
    moved a b c i = variation a b * raw (weighted a b) c i := by
  rw [moved, raw, weighted, ← mul_div_assoc, mul_div_cancel₀ _ hv.ne']

theorem moved_total (hv : 0 < variation a b) (c : I → ℝ) :
    (∑ i, moved a b c i) = variation a b * normalizer (weighted a b) c := by
  simp only [normalizer, mul_sum, moved_eq hv]

theorem Experiment.budget (E : Experiment a b) (hv : 0 < variation a b) (R : Outward b c) :
    0 < variation a b * normalizer (weighted a b) c ∧
    variation a b * normalizer (weighted a b) c ≤ 1 := by
  refine ⟨mul_pos hv (((E.weighted_law hv).move R).normalizer_pos), ?_⟩
  rw [← moved_total hv]
  exact (sum_le_sum fun i _ => (R.moved_bounds E.toProb i).2).trans_eq E.total

/-! ## Free dilution, including the case of no spare probability -/

/-- Distribution of the free output. When never called it defaults to a. -/
noncomputable def fill (a m : I → ℝ) (i : I) :=
  if (∑ j, m j) = 1 then a i else (a i - m i) / (1 - ∑ j, m j)

theorem Prob.fill_spec (A : Prob a) {m : I → ℝ} (hm : ∀ i, m i ≤ a i) :
    Prob (fill a m) ∧ ∀ i, (1 - ∑ j, m j) * fill a m i = a i - m i := by
  have hn (i : I) (_ : i ∈ univ) : 0 ≤ a i - m i := sub_nonneg.mpr (hm i)
  have ht : (∑ i, (a i - m i)) = 1 - ∑ i, m i := by
    rw [sum_sub_distrib, A.total]
  unfold fill
  by_cases h : (∑ i, m i) = 1
  · have hz : ∑ i, (a i - m i) = 0 := by rw [ht, h, sub_self]
    constructor
    · simpa only [if_pos h] using A
    · intro i
      rw [(sum_eq_zero_iff_of_nonneg hn).mp hz i (mem_univ i), h, sub_self, zero_mul]
  · have hd : 0 < 1 - ∑ i, m i :=
      sub_pos.mpr (lt_of_le_of_ne ((sum_le_sum fun i _ => hm i).trans_eq A.total) h)
    simp only [if_neg h]
    constructor
    · refine ⟨fun i => div_nonneg (hn i (mem_univ i)) hd.le, ?_⟩
      rw [← sum_div, ht, div_self hd.ne']
    · exact fun i => mul_div_cancel₀ _ hd.ne'

theorem Experiment.free_row (E : Experiment a b) (R : Outward b c) :
    Prob (fill a (moved a b c)) ∧ ∀ (s : ℝ) (i : I),
      row (moved a b c) c s i +
        (1 - ∑ j, moved a b c j) * fill a (moved a b c) i = row a b s i := by
  obtain ⟨F, h⟩ := E.toProb.fill_spec fun i => (R.moved_bounds E.toProb i).2
  exact ⟨F, fun s i => by rw [h, R.column]⟩

theorem Law.paid_row (W : Law w b) (v s : ℝ) (i : I) :
    v * normalizer w b * row (recover w b) b s i = v * row (raw w b) b s i := by
  rw [row, row, recover, ← mul_assoc, mul_assoc v, mul_div_cancel₀ _ W.normalizer_pos.ne',
    mul_assoc]

/-- Run the rounded no-erasure experiment with probability r. Otherwise
use just the free output distribution. The same coin works for both signs. -/
theorem Experiment.dilution (E : Experiment a b) (hv : 0 < variation a b) (R : Outward b c) :
    let ν := weighted a b
    let r := variation a b * normalizer ν c
    let d := fill a (moved a b c)
    Experiment (recover ν c) c ∧ 0 < r ∧ r ≤ 1 ∧ Prob d ∧
    ∀ (s : ℝ) (i : I), r * row (recover ν c) c s i + (1 - r) * d i = row a b s i := by
  have L := (E.weighted_law hv).move R
  obtain ⟨h0, h1⟩ := E.budget hv R
  obtain ⟨F, hf⟩ := E.free_row R
  refine ⟨L.experiment, h0, h1, F, ?_⟩
  intro s i
  rw [L.paid_row, ← moved_total hv, ← hf s i]
  simp only [row, moved_eq hv, mul_assoc]

/-- Without rounding the paid branch is precisely the inverse law. -/
theorem Experiment.erasure (E : Experiment a b) (hv : 0 < variation a b) :
    let r := ∑ i, kept a b i
    let d := fill a (kept a b)
    0 < r ∧ r ≤ 1 ∧ Prob d ∧
    ∀ (s : ℝ) (i : I),
      r * row (recover (weighted a b) b) b s i + (1 - r) * d i = row a b s i := by
  have R : Outward b b := ⟨E.bound, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  have hm : moved a b b = kept a b := by
    funext i
    rw [moved_eq hv, kept_identity hv]
  simpa only [hm, (E.backward hv).1] using (E.dilution hv R).2

/-- A converse for one column. A common nonnegative top-up cannot repair
inward rounding of a nonneutral column. Both masses are forced. -/
theorem dilution_necessary {x y p q d : ℝ} (hx : 0 < x) (hy : y ≠ 0)
    (hp : 0 ≤ p) (hd : 0 ≤ d)
    (pos : p * (1 + q) + d = x * (1 + y))
    (neg : p * (1 - q) + d = x * (1 - y)) :
    (0 < y → y ≤ q) ∧ (y < 0 → q ≤ y) ∧ p = x * |y| / |q| ∧ d = x - p := by
  have h : p * q = x * y := by linarith
  have hsum : p + d = x := by linarith
  have hle : p ≤ x := by linarith only [hsum, hd]
  have hp' : 0 < p := hp.lt_of_ne fun hz =>
    (mul_ne_zero hx.ne' hy) (by rw [← h, ← hz, zero_mul])
  have hq : q ≠ 0 := fun hz => (mul_ne_zero hx.ne' hy) (by rw [← h, hz, mul_zero])
  refine ⟨?_, ?_, ?_, by linarith only [hsum]⟩
  · intro t
    apply le_of_mul_le_mul_left _ hp'
    rw [h]
    exact mul_le_mul_of_nonneg_right hle t.le
  · intro t
    apply le_of_mul_le_mul_left _ hp'
    rw [h]
    exact mul_le_mul_of_nonpos_right hle t.le
  · apply (eq_div_iff (abs_ne_zero.mpr hq)).mpr
    simpa only [abs_mul, abs_of_nonneg hp, abs_of_pos hx] using congrArg abs h

/-! ## Merging grid columns and splitting them back -/

section Grid

variable [DecidableEq J] {f : I → J} {g : J → ℝ}

/-- Push label weights onto grid indices. Empty and unused cells are allowed. -/
noncomputable def merge (f : I → J) (w : I → ℝ) (j : J) :=
  ∑ i, if f i = j then w i else 0

theorem merge_test (f : I → J) (w : I → ℝ) (t : J → ℝ) :
    ∑ j, merge f w j * t j = ∑ i, w i * t (f i) := by
  simp only [merge, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]

theorem Prob.merge_prob (W : Prob w) (f : I → J) : Prob (merge f w) := by
  constructor
  · intro j
    apply sum_nonneg
    intro i _
    split
    · exact W.nonneg _
    · exact le_rfl
  · simpa only [mul_one, W.total] using merge_test f w (fun _ => 1)

theorem Law.merge_law (W : Law w (g ∘ f)) (hg : ∀ j, |g j| ≤ 1) :
    Law (merge f w) g := by
  have h (x t : ℝ) : posPart x t = t * (if 0 < x then 1 else 0) := by
    unfold posPart
    split <;> simp
  refine ⟨W.toProb.merge_prob f, hg, ?_, ?_⟩
  · simpa only [plus, h, merge_test, Function.comp_apply] using W.plus_eq
  · simpa only [minus, h, merge_test, Function.comp_apply] using W.minus_eq

theorem merge_normalizer (w : I → ℝ) (f : I → J) (g : J → ℝ) :
    normalizer (merge f w) g = normalizer w (g ∘ f) := by
  simp only [normalizer, raw, div_eq_mul_inv, merge_test, Function.comp_apply]

/-- For every 1-Lipschitz test the explicit coupling costs at most the mesh. -/
theorem Prob.mesh_bound (W : Prob w) {δ : ℝ} (hδ : ∀ i, |g (f i) - b i| ≤ δ)
    (t : ℝ → ℝ) (ht : ∀ x y, |t x - t y| ≤ |x - y|) :
    |(∑ j, merge f w j * t (g j)) - (∑ i, w i * t (b i))| ≤ δ := by
  rw [merge_test f w (fun j => t (g j)), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * δ := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (W.nonneg i)]
      exact mul_le_mul_of_nonneg_left ((ht _ _).trans (hδ i)) (W.nonneg i)
    _ = δ := by rw [← sum_mul, W.total, one_mul]

/-- A stochastic kernel even on an unused grid cell. The fallback is w. -/
noncomputable def splitCell (f : I → J) (w : I → ℝ) (j : J) (i : I) :=
  if merge f w j = 0 then w i else (if f i = j then w i else 0) / merge f w j

theorem Prob.split_prob (W : Prob w) (f : I → J) (j : J) :
    Prob (splitCell f w j) := by
  unfold splitCell
  by_cases h : merge f w j = 0
  · simpa only [if_pos h] using W
  · simp only [if_neg h]
    constructor
    · intro i
      apply div_nonneg _ ((W.merge_prob f).nonneg j)
      split
      · exact W.nonneg i
      · exact le_rfl
    · rw [← sum_div]
      exact div_self h

theorem Prob.split_entry (W : Prob w) (f : I → J) (j : J) (i : I) :
    merge f w j * splitCell f w j i = if f i = j then w i else 0 := by
  by_cases h : merge f w j = 0
  · have hn (k : I) (_ : k ∈ univ) : 0 ≤ if f k = j then w k else 0 := by
      split
      · exact W.nonneg k
      · exact le_rfl
    rw [h, zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg hn).mp h i (mem_univ i)).symm
  · rw [splitCell, if_neg h, mul_div_cancel₀ _ h]

theorem Prob.split_test (W : Prob w) (f : I → J) (t : J → ℝ) (i : I) :
    (∑ j, merge f w j * t j * splitCell f w j i) = w i * t (f i) := by
  simp only [mul_right_comm (merge f w _) (t _), W.split_entry, ite_mul, zero_mul,
    Fintype.sum_ite_eq]

/-- Realizing a merged law and splitting back preserves the full rows
of its unmerged inverse, even with repeated or zero-weight atoms. -/
theorem Prob.split_row (W : Prob w) (f : I → J) (g : J → ℝ) (s : ℝ) (i : I) :
    (∑ j, row (recover (merge f w) g) g s j * splitCell f w j i) =
      row (recover w (g ∘ f)) (g ∘ f) s i := by
  simpa only [row, recover, raw, merge_normalizer, div_eq_mul_inv, Function.comp_apply,
    mul_assoc] using W.split_test f
      (fun j => |g j|⁻¹ * (normalizer w (g ∘ f))⁻¹ * (1 + s * g j)) i

end Grid

/-- Direct finite-grid construction, prior to decomposing the grid law.
All stochasticity conditions and the lottery budget follow from the input. -/
theorem Experiment.grid_dilution [DecidableEq J] (E : Experiment a b)
    (hv : 0 < variation a b) (f : I → J) (g : J → ℝ)
    (hg : ∀ j, |g j| ≤ 1) (R : Outward b (g ∘ f)) :
    let ν := weighted a b
    let μ := merge f ν
    let r := variation a b * normalizer μ g
    let d := fill a (moved a b (g ∘ f))
    Law μ g ∧ Experiment (recover μ g) g ∧ 0 < r ∧ r ≤ 1 ∧
    (∀ j, Prob (splitCell f ν j)) ∧ Prob d ∧
    ∀ (s : ℝ) (i : I),
      r * (∑ j, row (recover μ g) g s j * splitCell f ν j i) +
      (1 - r) * d i = row a b s i := by
  have W := E.weighted_law hv
  have L := (W.move R).merge_law hg
  obtain ⟨_, h0, h1, F, he⟩ := E.dilution hv R
  dsimp only
  rw [merge_normalizer]
  refine ⟨L, L.experiment, h0, h1, W.toProb.split_prob f, F, ?_⟩
  intro s i
  rw [W.toProb.split_row, he]

/-! ## Any finite mixture supplied on the grid -/

variable {q : K → ℝ} {u : K → J → ℝ} {g μ : J → ℝ}

/-- Input decomposition of the grid law, with no assumptions about distances
or prices. A one-element menu suffices for an individual grid law. -/
structure Mixture (q : K → ℝ) (u : K → J → ℝ) (g μ : J → ℝ) : Prop where
  weights : Prob q
  laws : ∀ k, Law (u k) g
  combine : ∀ j, ∑ k, q k * u k j = μ j

/-- Actual menu probabilities v qₖ / vₖ. -/
noncomputable def lottery (v : ℝ) (q : K → ℝ) (u : K → J → ℝ) (g : J → ℝ) (k : K) :=
  v * q k / variation (recover (u k) g) g

theorem Mixture.factor (M : Mixture q u g μ) (v : ℝ) (k : K) :
    lottery v q u g k = v * q k * normalizer (u k) g := by
  rw [lottery, (M.laws k).recover_tv, div_div_eq_mul_div, div_one]

theorem Mixture.total (M : Mixture q u g μ) (v : ℝ) :
    ∑ k, lottery v q u g k = v * normalizer μ g := by
  simp only [M.factor, mul_assoc, ← mul_sum]
  congr 1
  simp only [normalizer, raw, mul_sum, ← mul_div_assoc]
  rw [sum_comm]
  simp only [← sum_div, M.combine]

/-- The paid part of the two rows, before splitting the merged labels. -/
theorem Mixture.paid (M : Mixture q u g μ) (L : Law μ g) (v s : ℝ) (j : J) :
    (∑ k, lottery v q u g k * row (recover (u k) g) g s j) =
      v * normalizer μ g * row (recover μ g) g s j := by
  simp only [M.factor, (M.laws _).paid_row, L.paid_row]
  simp only [row, raw, ← mul_assoc, ← mul_div_assoc, ← sum_mul, ← sum_div]
  rw [show (∑ k, v * q k * u k j) = v * μ j by
    simp only [mul_assoc, ← mul_sum, M.combine]]

/-- Linear bill identity for arbitrary normalized tariffs Hₖ. -/
theorem Mixture.bill (M : Mixture q u g μ) (v : ℝ) (H : K → ℝ) :
    (∑ k, lottery v q u g k * (variation (recover (u k) g) g * H k)) =
      v * ∑ k, q k * H k := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [lottery, ← mul_assoc, div_mul_cancel₀ _ (M.laws k).inverse.2.1.ne', mul_assoc]

/-- Full lottery on original labels. A sample from menu member k yields
a grid cell j, split using one common sign-independent stochastic kernel.
The remaining probability buys nothing and emits the free output. -/
theorem Experiment.menu_dilution [DecidableEq J] (E : Experiment a b)
    (hv : 0 < variation a b) (f : I → J) (g : J → ℝ)
    (hg : ∀ j, |g j| ≤ 1) (R : Outward b (g ∘ f))
    (M : Mixture q u g (merge f (weighted a b))) :
    let p := lottery (variation a b) q u g
    let d := fill a (moved a b (g ∘ f))
    let T := splitCell f (weighted a b)
    (∀ k, Experiment (recover (u k) g) g) ∧ (∀ k, 0 ≤ p k) ∧
    0 < ∑ k, p k ∧ (∑ k, p k) ≤ 1 ∧ (∀ j, Prob (T j)) ∧ Prob d ∧
    ∀ (s : ℝ) (i : I),
      (∑ k, p k * ∑ j, row (recover (u k) g) g s j * T j i) +
      (1 - ∑ k, p k) * d i = row a b s i := by
  obtain ⟨L, _, h0, h1, T, F, he⟩ := E.grid_dilution hv f g hg R
  dsimp only
  rw [M.total]
  refine ⟨fun k => (M.laws k).experiment, ?_, h0, h1, T, F, ?_⟩
  · intro k
    exact div_nonneg (mul_nonneg hv.le (M.weights.nonneg _)) (M.laws k).inverse.2.1.le
  · intro s i
    rw [← he s i]
    congr 1
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, M.paid L]

/-! ## A common finite grid for every alphabet -/

/-- Positive grid magnitudes 1/n, ..., 1, with both signs. -/
noncomputable def level (n : ℕ) (k : Fin n) : ℝ := ((k.val.succ : ℕ) : ℝ) / n

noncomputable def grid (n : ℕ) (j : Bool × Fin n) : ℝ :=
  if j.1 then level n j.2 else -level n j.2

theorem grid_range {n : ℕ} (hn : 0 < n) (j : Bool × Fin n) :
    0 < |grid n j| ∧ |grid n j| ≤ 1 := by
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 < level n j.2 := div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) h
  have hb : level n j.2 ≤ 1 := by
    rw [level, div_le_iff h, one_mul]
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt j.2.isLt)
  unfold grid
  split <;> simpa only [abs_neg, abs_of_pos hp] using And.intro hp hb

/-- Round a positive magnitude to the ceiling. Zero may go to the first
cell since that label will carry zero paid mass. -/
private theorem level_exists {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1) :
    ∃ k : Fin n, x ≤ level n k ∧ level n k - x ≤ 1 / (n : ℝ) := by
  have h : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases hx.eq_or_lt with hx | hx
  · refine ⟨⟨0, hn⟩, ?_⟩
    rw [← hx]
    simp [level, h.le]
  · have hc : ⌈x * n⌉₊ ≤ n :=
      Nat.ceil_le.mpr (mul_le_of_le_one_left h.le hb)
    have ht := Nat.ceil_pos.mpr (mul_pos hx h)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [hk] at hc
    refine ⟨⟨k, Nat.lt_of_succ_le hc⟩, ?_, ?_⟩
    · rw [level, le_div_iff h]
      simpa only [hk] using Nat.le_ceil (x * n)
    · have hu := Nat.ceil_lt_add_one (mul_pos hx h).le
      rw [hk] at hu
      rw [level, sub_le_iff_le_add, div_le_iff h, add_mul, div_mul_cancel₀ _ h.ne']
      exact (hu.trans_eq (add_comm _ _)).le

/-- No mesh or outward-rounding assumption is needed to obtain the map. -/
theorem Experiment.uniform_grid (E : Experiment a b) {n : ℕ} (hn : 0 < n) :
    ∃ f : I → Bool × Fin n,
      Outward b (grid n ∘ f) ∧ ∀ i, |grid n (f i) - b i| ≤ 1 / (n : ℝ) := by
  have he (i : I) := level_exists hn (abs_nonneg _) (E.bound i)
  let k := fun i => Classical.choose (he i)
  have hk (i : I) : |b i| ≤ level n (k i) ∧ level n (k i) - |b i| ≤ 1 / (n : ℝ) :=
    Classical.choose_spec (he i)
  let f := fun i => (decide (0 ≤ b i), k i)
  have hpos (i : I) (h : 0 ≤ b i) : grid n (f i) = level n (k i) := by
    simp [grid, f, h]
  have hneg (i : I) (h : b i < 0) : grid n (f i) = -level n (k i) := by
    simp [grid, f, not_le_of_gt h]
  refine ⟨f, ⟨fun i => (grid_range hn _).2, ?_, ?_⟩, ?_⟩
  · intro i h
    rw [Function.comp_apply, hpos i h.le]
    exact (le_abs_self _).trans (hk i).1
  · intro i h
    rw [Function.comp_apply, hneg i h, neg_le]
    exact (neg_le_abs _).trans (hk i).1
  · intro i
    have ht := hk i
    rcases le_or_lt 0 (b i) with h | h
    · rw [abs_of_nonneg h] at ht
      rw [hpos i h, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact ht.2
    · rw [abs_of_neg h] at ht
      rw [hneg i h, abs_of_nonpos (by linarith [ht.1])]
      linarith [ht.2]

/-! ## Invariance under a change of labels -/

/-- Equality of the finite signed-coordinate laws, tested on all functions. -/
def SameLaw (w b : I → ℝ) (μ g : J → ℝ) : Prop :=
  ∀ t : ℝ → ℝ, ∑ i, w i * t (b i) = ∑ j, μ j * t (g j)

theorem SameLaw.zero_mass (h : SameLaw w b μ g) : atZero w b = atZero μ g := by
  simpa only [atZero, mul_ite, mul_one, mul_zero] using h (fun x => if x = 0 then 1 else 0)

/-- A different output alphabet cannot evade the obstruction at zero. -/
theorem Experiment.zero_obstruction (E : Experiment a b) (hv : 0 < variation a b)
    (h : SameLaw (weighted a b) b μ g) : atZero μ g = 0 := by
  have W := E.weighted_law hv
  rw [← h.zero_mass]
  linarith [W.toProb.partition b, W.plus_eq, W.minus_eq]

/-- The inverse normalization and the posterior law under each recovered
row depend only on the measure. Taking t to be a point indicator amounts
to merging the columns of that posterior. -/
theorem SameLaw.recovered_rows (h : SameLaw w b μ g) :
    normalizer w b = normalizer μ g ∧
    ∀ s, SameLaw (row (recover w b) b s) b (row (recover μ g) g s) g := by
  have hz : normalizer w b = normalizer μ g := by
    simpa only [normalizer, raw, div_eq_mul_inv] using h (fun x => |x|⁻¹)
  refine ⟨hz, ?_⟩
  intro s t
  simpa only [row, recover, raw, hz, div_eq_mul_inv, mul_assoc] using
    h (fun x => |x|⁻¹ * (normalizer μ g)⁻¹ * (1 + s * x) * t x)

/-- End-to-end specialization. A single grid fixed by n works on every
informative alphabet. The cell distribution approximates all 1-Lipschitz
tests, while the final distribution on labels is exact. -/
theorem Experiment.uniform_recovery (E : Experiment a b) (hv : 0 < variation a b)
    {n : ℕ} (hn : 0 < n) :
    ∃ f : I → Bool × Fin n,
      let ν := weighted a b
      let μ := merge f ν
      let r := variation a b * normalizer μ (grid n)
      let d := fill a (moved a b (grid n ∘ f))
      (∀ t : ℝ → ℝ, (∀ x y, |t x - t y| ≤ |x - y|) →
        |(∑ j, μ j * t (grid n j)) - (∑ i, ν i * t (b i))| ≤ 1 / (n : ℝ)) ∧
      Law μ (grid n) ∧ Experiment (recover μ (grid n)) (grid n) ∧
      0 < r ∧ r ≤ 1 ∧ (∀ j, Prob (splitCell f ν j)) ∧ Prob d ∧
      ∀ (s : ℝ) (i : I),
        r * (∑ j, row (recover μ (grid n)) (grid n) s j * splitCell f ν j i) +
        (1 - r) * d i = row a b s i := by
  obtain ⟨f, R, hd⟩ := E.uniform_grid hn
  exact ⟨f, (E.weighted_law hv).toProb.mesh_bound hd,
    E.grid_dilution hv f (grid n) (fun j => (grid_range hn j).2) R⟩

/- Kernel dependency checks for the principal statements. -/
#print axioms of_rows
#print axioms Experiment.prob_row
#print axioms Experiment.tv
#print axioms Experiment.zero_iff
#print axioms ClosedLaw.split_origin
#print axioms ClosedLaw.conditionals
#print axioms ClosedLaw.glue
#print axioms Experiment.weighted_law
#print axioms Law.inverse
#print axioms ClosedLaw.realizable_iff
#print axioms Experiment.backward
#print axioms Experiment.no_erasure_inverse
#print axioms Experiment.erasure
#print axioms SameLaw.recovered_rows
#print axioms Experiment.zero_obstruction
#print axioms dilution_necessary
#print axioms Experiment.dilution
#print axioms Prob.split_row
#print axioms Experiment.grid_dilution
#print axioms Experiment.menu_dilution
#print axioms Mixture.bill
#print axioms Experiment.uniform_recovery

end ClAtom