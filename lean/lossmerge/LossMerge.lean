import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring

/-!
# Merging active losses for a single question

All frequencies include singleton coordinates. The support inequality
uses differences of pairings, so it also describes the projected problem.
-/

noncomputable section

open Finset

namespace LossMerge

variable {I Y J : Type*} [DecidableEq I] [Fintype I] [Fintype Y] [Nonempty Y]
  [Fintype J]

/-- A finite collection of possible classes. Omitted classes have zero mass. -/
abbrev Classes (I : Type*) := Finset (Finset I)

def pair (C : Classes I) (f q : Finset I → ℝ) : ℝ :=
  ∑ S ∈ C, q S * f S

/-- The class marginals of a plan lottery obey these two identities.
No claim is made that they suffice for realizability. -/
structure Frequency (C : Classes I) (q : Finset I → ℝ) : Prop where
  nonneg : ∀ S ∈ C, 0 ≤ q S
  cover : ∀ i : I, (∑ S ∈ C, if i ∈ S then q S else 0) = 1

/-- The decoder need only be a probability law on observed classes. -/
structure Decoder (C : Classes I) (q : Finset I → ℝ)
    (D : Finset I → Y → ℝ) : Prop where
  nonneg : ∀ S ∈ C, 0 < q S → ∀ y, 0 ≤ D S y
  unitMass : ∀ S ∈ C, 0 < q S → ∑ y, D S y = 1

def answer (C : Classes I) (q : Finset I → ℝ)
    (D : Finset I → Y → ℝ) (i : I) (y : Y) : ℝ :=
  ∑ S ∈ C, if i ∈ S then q S * D S y else 0

def cost (L : I → Y → ℝ) (S : Finset I) (y : Y) : ℝ :=
  ∑ i ∈ S, L i y

def phi (L : I → Y → ℝ) (S : Finset I) : ℝ :=
  univ.inf' univ_nonempty (cost L S)

def normalize (f : Finset I → ℝ) (S : Finset I) : ℝ :=
  f S - ∑ i ∈ S, f {i}

def g (L : I → Y → ℝ) := normalize (phi L)

def d (L p : I → Y → ℝ) : ℝ :=
  (∑ i, ∑ y, L i y * p i y) - ∑ i, phi L {i}

def Tight (C : Classes I) (q : Finset I → ℝ) (p L : I → Y → ℝ) : Prop :=
  pair C (g L) q = d L p

variable {C : Classes I} {q r : Finset I → ℝ} {D : Finset I → Y → ℝ}

theorem phi_le (L : I → Y → ℝ) (S : Finset I) (y : Y) :
    phi L S ≤ cost L S y :=
  inf'_le _ (mem_univ y)

theorem attained (L : I → Y → ℝ) (S : Finset I) :
    ∃ y, cost L S y = phi L S := by
  obtain ⟨y, _, hy⟩ := exists_mem_eq_inf' univ_nonempty (cost L S)
  exact ⟨y, hy.symm⟩

theorem singleton_zero (L : I → Y → ℝ) (i : I) : g L {i} = 0 := by
  simp [g, normalize]

/-! ## Pairing and the decoder's expected loss -/

theorem pair_normalize (hq : Frequency C q) (f : Finset I → ℝ) :
    pair C (normalize f) q = pair C f q - ∑ i, f {i} := by
  have h : (∑ S ∈ C, q S * ∑ i ∈ S, f {i}) = ∑ i, f {i} := by
    calc
      _ = ∑ i, (∑ S ∈ C, if i ∈ S then q S else 0) * f {i} := by
        simp only [sum_mul, ite_mul, zero_mul]
        rw [sum_comm (s := univ) (t := C)]
        simp only [sum_ite_mem, univ_inter, mul_sum]
      _ = _ := by simp only [hq.cover, one_mul]
  simp only [pair, normalize, mul_sub, sum_sub_distrib, h]

theorem answer_loss (L : I → Y → ℝ) :
    (∑ i, ∑ y, L i y * answer C q D i y) =
      ∑ S ∈ C, q S * ∑ y, D S y * cost L S y := by
  calc
    _ = ∑ y, ∑ S ∈ C, q S * (D S y * cost L S y) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      simp only [answer, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_ite_mem, univ_inter, cost, ← sum_mul]
      ac_rfl
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

theorem answer_stochastic (hq : Frequency C q) (hD : Decoder C q D) (i : I) :
    (∀ y, 0 ≤ answer C q D i y) ∧ (∑ y, answer C q D i y) = 1 := by
  constructor
  · intro y
    refine sum_nonneg fun S hS => ?_
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      rcases (hq.nonneg S hS).eq_or_lt with hz | hp
      · rw [← hz, zero_mul]
      · exact mul_nonneg hp.le (hD.nonneg S hS hp y)
    · rw [if_neg hi]
  · unfold answer
    rw [sum_comm, ← hq.cover i]
    refine sum_congr rfl fun S hS => ?_
    rw [sum_ite_irrel, sum_const_zero, ← mul_sum]
    rcases (hq.nonneg S hS).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [hD.unitMass S hS hp, mul_one]

/-- Both layers of randomization may have zero weights. -/
private theorem term_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < a → 0 ≤ b) :
    0 ≤ a * b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul]
  · exact mul_nonneg ha (hb h)

private theorem weighted_zero_iff {A : Type*} (s : Finset A) (w f : A → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 < w i → 0 ≤ f i) :
    (∑ i ∈ s, w i * f i) = 0 ↔ ∀ i ∈ s, 0 < w i → f i = 0 := by
  rw [sum_eq_zero_iff_of_nonneg (fun i hi => term_nonneg (hw i hi) (hf i hi))]
  constructor
  · exact fun h i hi hp => (mul_eq_zero.mp (h i hi)).resolve_left hp.ne'
  · intro h i hi
    rcases (hw i hi).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [h i hi hp, mul_zero]

def regret (D : Finset I → Y → ℝ) (L : I → Y → ℝ) (S : Finset I) : ℝ :=
  ∑ y, D S y * (cost L S y - phi L S)

theorem raw_gap (hq : Frequency C q) (p l : I → Y → ℝ) :
    d l p - pair C (g l) q = (∑ i, ∑ y, l i y * p i y) - pair C (phi l) q := by
  rw [d, g, pair_normalize hq, sub_sub_sub_cancel_right]

theorem gap (hq : Frequency C q) (hD : Decoder C q D) (L : I → Y → ℝ) :
    d L (answer C q D) - pair C (g L) q = pair C (regret D L) q := by
  rw [raw_gap hq, answer_loss]
  unfold pair
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun S hS => ?_
  rcases (hq.nonneg S hS).eq_or_lt with hz | hp
  · simp only [← hz, zero_mul, sub_self]
  · simp only [regret, mul_sub, sum_sub_distrib, ← sum_mul, hD.unitMass S hS hp, one_mul]

theorem regret_nonneg (hD : Decoder C q D) (L : I → Y → ℝ)
    (S : Finset I) (hS : S ∈ C) (hp : 0 < q S) : 0 ≤ regret D L S :=
  sum_nonneg fun y _ =>
    mul_nonneg (hD.nonneg S hS hp y) (sub_nonneg.mpr (phi_le L S y))

theorem test_necessary (hq : Frequency C q) (hD : Decoder C q D) (L : I → Y → ℝ) :
    pair C (g L) q ≤ d L (answer C q D) := by
  rw [← sub_nonneg, gap hq hD]
  exact sum_nonneg fun S hS =>
    term_nonneg (hq.nonneg S hS) (regret_nonneg hD L S hS)

/-- Equality in (1) pins down every action used with positive probability
on every class with positive frequency, for any decoder of the question. -/
theorem tight_iff (hq : Frequency C q) (hD : Decoder C q D) (L : I → Y → ℝ) :
    Tight C q (answer C q D) L ↔
      ∀ S ∈ C, 0 < q S → ∀ y, 0 < D S y → cost L S y = phi L S := by
  rw [Tight, eq_comm, ← sub_eq_zero, gap hq hD, pair,
    weighted_zero_iff C q _ hq.nonneg (regret_nonneg hD L)]
  have local_iff (S : Finset I) (hS : S ∈ C) (hp : 0 < q S) :
      regret D L S = 0 ↔ ∀ y, 0 < D S y → cost L S y = phi L S := by
    rw [regret, weighted_zero_iff univ (D S) _
      (fun y _ => hD.nonneg S hS hp y)
      (fun y _ _ => sub_nonneg.mpr (phi_le L S y))]
    simp only [mem_univ, true_implies, sub_eq_zero]
  exact ⟨fun h S hS hp => (local_iff S hS hp).mp (h S hS hp),
    fun h S hS hp => (local_iff S hS hp).mpr (h S hS hp)⟩

/-! ## Weighted losses and equality on observed classes -/

variable {w : J → ℝ} {L : J → I → Y → ℝ}

def combine {A : Type*} (w : J → ℝ) (f : J → A → ℝ) (x : A) : ℝ :=
  ∑ j, w j * f j x

def merge (w : J → ℝ) (L : J → I → Y → ℝ) (i : I) (y : Y) : ℝ :=
  ∑ j, w j * L j i y

def surplus (w : J → ℝ) (L : J → I → Y → ℝ) (S : Finset I) : ℝ :=
  phi (merge w L) S - combine w (fun j => phi (L j)) S

/-- Zero multipliers impose no restriction on the action. -/
def Common (w : J → ℝ) (L : J → I → Y → ℝ) (S : Finset I) (y : Y) : Prop :=
  ∀ j, 0 < w j → cost (L j) S y = phi (L j) S

theorem cost_merge (w : J → ℝ) (L : J → I → Y → ℝ) (S : Finset I) (y : Y) :
    cost (merge w L) S y = ∑ j, w j * cost (L j) S y := by
  simp only [cost, merge, mul_sum]
  rw [sum_comm]

theorem surplus_nonneg (hw : ∀ j, 0 ≤ w j) (L : J → I → Y → ℝ) (S : Finset I) :
    0 ≤ surplus w L S := by
  obtain ⟨y, hy⟩ := attained (merge w L) S
  rw [surplus, ← hy, cost_merge, sub_nonneg]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (phi_le (L j) S y) (hw j)

/-- Characterizes equality before taking the minimum of the merged loss. -/
theorem cost_eq_iff_common (hw : ∀ j, 0 ≤ w j) (L : J → I → Y → ℝ)
    (S : Finset I) (y : Y) :
    cost (merge w L) S y = combine w (fun j => phi (L j)) S ↔ Common w L S y := by
  rw [cost_merge, combine, ← sub_eq_zero, ← sum_sub_distrib]
  simp only [← mul_sub]
  rw [weighted_zero_iff univ w _ (fun j _ => hw j)
    (fun j _ _ => sub_nonneg.mpr (phi_le (L j) S y))]
  simp only [Common, mem_univ, true_implies, sub_eq_zero]

theorem surplus_zero_iff (hw : ∀ j, 0 ≤ w j) (L : J → I → Y → ℝ)
    (S : Finset I) : surplus w L S = 0 ↔ ∃ y, Common w L S y := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := attained (merge w L) S
    exact ⟨y, (cost_eq_iff_common hw L S y).mp (hy.trans (sub_eq_zero.mp h))⟩
  · rintro ⟨y, hy⟩
    exact le_antisymm (sub_nonpos.mpr
      ((phi_le (merge w L) S y).trans_eq ((cost_eq_iff_common hw L S y).mpr hy)))
      (surplus_nonneg hw L S)

def Active (C : Classes I) (q : Finset I → ℝ) (p : I → Y → ℝ)
    (w : J → ℝ) (L : J → I → Y → ℝ) : Prop :=
  ∀ j, 0 < w j → Tight C q p (L j)

theorem used_common (hq : Frequency C q) (hD : Decoder C q D)
    (ha : Active C q (answer C q D) w L)
    (S : Finset I) (hS : S ∈ C) (hp : 0 < q S) (y : Y) (hy : 0 < D S y) :
    Common w L S y :=
  fun j hj => (tight_iff hq hD (L j)).mp (ha j hj) S hS hp y hy

theorem common_on_positive (hq : Frequency C q) (hD : Decoder C q D)
    (ha : Active C q (answer C q D) w L)
    (S : Finset I) (hS : S ∈ C) (hp : 0 < q S) :
    ∃ y, 0 < D S y ∧ Common w L S y := by
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero
    ((hD.unitMass S hS hp).trans_ne one_ne_zero)
  have hy' := lt_of_le_of_ne (hD.nonneg S hS hp y) (Ne.symm hy)
  exact ⟨y, hy', used_common hq hD ha S hS hp y hy'⟩

theorem surplus_on_positive (hq : Frequency C q) (hD : Decoder C q D)
    (hw : ∀ j, 0 ≤ w j) (ha : Active C q (answer C q D) w L)
    (S : Finset I) (hS : S ∈ C) (hp : 0 < q S) : surplus w L S = 0 := by
  obtain ⟨y, _, hy⟩ := common_on_positive hq hD ha S hS hp
  exact (surplus_zero_iff hw L S).mpr ⟨y, hy⟩

theorem tight_merge (hq : Frequency C q) (hD : Decoder C q D)
    (hw : ∀ j, 0 ≤ w j) (ha : Active C q (answer C q D) w L) :
    Tight C q (answer C q D) (merge w L) := by
  apply (tight_iff hq hD _).mpr
  intro S hS hp y hy
  exact ((cost_eq_iff_common hw L S y).mpr (used_common hq hD ha S hS hp y hy)).trans
    (sub_eq_zero.mp (surplus_on_positive hq hD hw ha S hS hp)).symm

/-! ## The supporting inequality before and after normalization -/

/-- Increment of a linear form from the anchor q to the competitor r. -/
def increment (C : Classes I) (f q r : Finset I → ℝ) : ℝ :=
  pair C f r - pair C f q

/-- Membership in the negative subdifferential, with a real-valued price
on Q and the supporting inequality restricted to Q. -/
def Supports (C : Classes I) (Q : Set (Finset I → ℝ)) (F : (Finset I → ℝ) → ℝ)
    (q f : Finset I → ℝ) : Prop :=
  q ∈ Q ∧ ∀ r ∈ Q, F q - increment C f q r ≤ F r

theorem increment_normalize (hq : Frequency C q) (hr : Frequency C r)
    (f : Finset I → ℝ) : increment C (normalize f) q r = increment C f q r := by
  rw [increment, pair_normalize hr, pair_normalize hq, sub_sub_sub_cancel_right]
  rfl

theorem normalize_combine (w : J → ℝ) (f : J → Finset I → ℝ) :
    normalize (combine w f) = combine w (fun j => normalize (f j)) := by
  funext S
  simp only [normalize, combine, mul_sub, mul_sum, sum_sub_distrib]
  rw [sum_comm (s := S)]

/-- The pointwise normalized difference need not be nonnegative. -/
theorem g_merge_diff (w : J → ℝ) (L : J → I → Y → ℝ) (S : Finset I) :
    g (merge w L) S - combine w (fun j => g (L j)) S =
      surplus w L S - ∑ i ∈ S, surplus w L {i} := by
  unfold g
  rw [← normalize_combine w (fun j => phi (L j))]
  simp only [normalize, surplus, sum_sub_distrib]
  exact sub_sub_sub_comm _ _ _ _

theorem pair_merge (C : Classes I) (w : J → ℝ) (L : J → I → Y → ℝ)
    (r : Finset I → ℝ) :
    pair C (phi (merge w L)) r =
      pair C (combine w (fun j => phi (L j))) r + pair C (surplus w L) r := by
  rw [pair, pair, pair, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_add, surplus, add_comm, sub_add_cancel]

theorem pair_surplus_zero (hq : Frequency C q) (hD : Decoder C q D)
    (hw : ∀ j, 0 ≤ w j) (ha : Active C q (answer C q D) w L) :
    pair C (surplus w L) q = 0 :=
  (weighted_zero_iff C q (surplus w L) hq.nonneg
    (fun S _ _ => surplus_nonneg hw L S)).mpr (surplus_on_positive hq hD hw ha)

/-- No cover or sign assumptions on r are needed for the raw identity. -/
theorem raw_shift (hq : Frequency C q) (hD : Decoder C q D)
    (hw : ∀ j, 0 ≤ w j) (ha : Active C q (answer C q D) w L) (r : Finset I → ℝ) :
    increment C (phi (merge w L)) q r =
      increment C (combine w (fun j => phi (L j))) q r + pair C (surplus w L) r := by
  rw [increment, pair_merge, pair_merge, pair_surplus_zero hq hD hw ha, add_zero,
    add_sub_right_comm]
  rfl

/-- Proposition 1. The difference of the two increments is exactly the
competitor's weighted raw surplus, including the unused singleton classes. -/
theorem normalized_shift (hq : Frequency C q) (hr : Frequency C r)
    (hD : Decoder C q D) (hw : ∀ j, 0 ≤ w j) (ha : Active C q (answer C q D) w L) :
    increment C (g (merge w L)) q r =
      increment C (combine w (fun j => g (L j))) q r + pair C (surplus w L) r := by
  unfold g
  rw [← normalize_combine w (fun j => phi (L j)), increment_normalize hq hr,
    increment_normalize hq hr]
  exact raw_shift hq hD hw ha r

theorem pair_surplus_nonneg (hr : ∀ S ∈ C, 0 ≤ r S) (hw : ∀ j, 0 ≤ w j)
    (L : J → I → Y → ℝ) : 0 ≤ pair C (surplus w L) r :=
  sum_nonneg fun S hS => mul_nonneg (hr S hS) (surplus_nonneg hw L S)

variable {Q : Set (Finset I → ℝ)} {F : (Finset I → ℝ) → ℝ}

theorem Supports.of_increment_le {f f' : Finset I → ℝ}
    (hs : Supports C Q F q f) (h : ∀ r ∈ Q, increment C f q r ≤ increment C f' q r) :
    Supports C Q F q f' :=
  ⟨hs.1, fun r hr => (sub_le_sub_left (h r hr) _).trans (hs.2 r hr)⟩

theorem supports_merge_raw (hq : Frequency C q) (hD : Decoder C q D)
    (hw : ∀ j, 0 ≤ w j) (ha : Active C q (answer C q D) w L)
    (hQ : ∀ r ∈ Q, ∀ S ∈ C, 0 ≤ r S)
    (hs : Supports C Q F q (combine w (fun j => phi (L j)))) :
    Supports C Q F q (phi (merge w L)) := by
  apply hs.of_increment_le
  intro r hr
  rw [raw_shift hq hD hw ha r]
  exact le_add_of_nonneg_right (pair_surplus_nonneg (hQ r hr) hw L)

theorem supports_merge (hQ : ∀ r ∈ Q, Frequency C r) (hD : Decoder C q D)
    (hw : ∀ j, 0 ≤ w j) (ha : Active C q (answer C q D) w L)
    (hs : Supports C Q F q (combine w (fun j => g (L j)))) :
    Supports C Q F q (g (merge w L)) := by
  apply hs.of_increment_le
  intro r hr
  rw [normalized_shift (hQ q hs.1) (hQ r hr) hD hw ha]
  exact le_add_of_nonneg_right (pair_surplus_nonneg (hQ r hr).nonneg hw L)

/-! ## Several questions, each with its own finite family of losses -/

theorem pair_combine (C : Classes I) (w : J → ℝ) (f : J → Finset I → ℝ)
    (r : Finset I → ℝ) :
    pair C (combine w f) r = ∑ j, w j * pair C (f j) r := by
  simp only [pair, combine, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun S _ => mul_left_comm _ _ _

private theorem loss_merge_linear (w : J → ℝ) (L : J → I → Y → ℝ)
    (p : I → Y → ℝ) :
    (∑ i, ∑ y, merge w L i y * p i y) = ∑ j, w j * ∑ i, ∑ y, L j i y * p i y := by
  simp only [merge, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset I))]
  exact sum_congr rfl fun i _ => sum_comm

/-- Exact accounting for both sides of (1), for any target matrix p.
This algebraic identity does not require feasibility, activity or signs of w. -/
theorem merge_test_gap (hr : Frequency C r) (w : J → ℝ) (L : J → I → Y → ℝ)
    (p : I → Y → ℝ) :
    (d (merge w L) p - pair C (g (merge w L)) r) + pair C (surplus w L) r =
      ∑ j, w j * (d (L j) p - pair C (g (L j)) r) := by
  simp only [raw_gap hr, mul_sub, sum_sub_distrib]
  rw [pair_merge, ← sub_sub, sub_add_cancel, pair_combine, loss_merge_linear]

/-- To recover activity of every positive summand from activity of the
merge one must also account for the surplus at the anchor. -/
theorem active_iff (hq : Frequency C q) (hD : Decoder C q D)
    (hw : ∀ j, 0 ≤ w j) (L : J → I → Y → ℝ) :
    Active C q (answer C q D) w L ↔
      Tight C q (answer C q D) (merge w L) ∧ pair C (surplus w L) q = 0 := by
  constructor
  · exact fun ha => ⟨tight_merge hq hD hw ha, pair_surplus_zero hq hD hw ha⟩
  · rintro ⟨ht, hz⟩
    have h := (merge_test_gap hq w L (answer C q D)).symm
    unfold Tight at ht
    rw [ht, sub_self, hz, add_zero] at h
    intro j hj
    have hj0 := (weighted_zero_iff univ w _
      (fun k _ => hw k)
      (fun k _ _ => sub_nonneg.mpr (test_necessary hq hD (L k)))).mp h j (mem_univ j) hj
    exact (sub_eq_zero.mp hj0).symm

theorem increment_combine (C : Classes I) (w : J → ℝ) (f : J → Finset I → ℝ)
    (q r : Finset I → ℝ) :
    increment C (combine w f) q r = ∑ j, w j * increment C (f j) q r := by
  simp only [increment, pair_combine, mul_sub, sum_sub_distrib]

/-- Only the aggregate needs to support F. Neither a single loss nor a
single question's contribution needs to support F separately. -/
theorem supports_menu {B : Type*} [Fintype B] {A : B → Type*} [∀ b, Fintype (A b)]
    {dec : B → Finset I → Y → ℝ} {u : (b : B) → A b → ℝ}
    {loss : (b : B) → A b → I → Y → ℝ}
    (hQ : ∀ r ∈ Q, Frequency C r) (hd : ∀ b, Decoder C q (dec b))
    (hu : ∀ b j, 0 ≤ u b j)
    (ha : ∀ b, Active C q (answer C q (dec b)) (u b) (loss b))
    (hs : Supports C Q F q
      (combine (fun _ : B => 1) fun b => combine (u b) fun j => g (loss b j))) :
    Supports C Q F q (combine (fun _ : B => 1) fun b => g (merge (u b) (loss b))) := by
  apply hs.of_increment_le
  intro r hr
  rw [increment_combine, increment_combine]
  refine sum_le_sum fun b _ => ?_
  rw [one_mul, one_mul, normalized_shift (hQ q hs.1) (hQ r hr) (hd b) (hu b) (ha b)]
  exact le_add_of_nonneg_right (pair_surplus_nonneg (hQ r hr).nonneg (hu b) (loss b))

/-! ## Local replacement in Theorem 2 -/

section Canonical

variable [DecidableEq Y]

def minimizers (l : I → Y → ℝ) (S : Finset I) : Finset Y :=
  univ.filter fun y => cost l S y = phi l S

theorem mem_minimizers (l : I → Y → ℝ) (S : Finset I) (y : Y) :
    y ∈ minimizers l S ↔ cost l S y = phi l S := by
  simp only [minimizers, mem_filter, mem_univ, true_and]

theorem card_pos_real (l : I → Y → ℝ) (S : Finset I) :
    (0 : ℝ) < (minimizers l S).card := by
  obtain ⟨y, hy⟩ := attained l S
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨y, (mem_minimizers l S y).mpr hy⟩)

def uniform (l : I → Y → ℝ) (S : Finset I) (y : Y) : ℝ :=
  if y ∈ minimizers l S then ((minimizers l S).card : ℝ)⁻¹ else 0

theorem uniform_decoder (C : Classes I) (q : Finset I → ℝ) (l : I → Y → ℝ) :
    Decoder C q (uniform l) := by
  constructor
  · intro S _ _ y
    exact ite_nonneg (inv_pos.mpr (card_pos_real l S)).le le_rfl
  · intro S _ _
    unfold uniform
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel (card_pos_real l S).ne']

theorem uniform_pos (l : I → Y → ℝ) (S : Finset I) (y : Y) :
    0 < uniform l S y ↔ y ∈ minimizers l S := by
  by_cases hy : y ∈ minimizers l S
  · rw [uniform, if_pos hy]
    exact iff_of_true (inv_pos.mpr (card_pos_real l S)) hy
  · rw [uniform, if_neg hy]
    exact iff_of_false (lt_irrefl _) hy

theorem canonical_tight_iff (hq : Frequency C q) (l m : I → Y → ℝ) :
    Tight C q (answer C q (uniform l)) m ↔
      ∀ S ∈ C, 0 < q S → minimizers l S ⊆ minimizers m S := by
  rw [tight_iff hq (uniform_decoder C q l)]
  constructor
  · intro h S hS hp y hy
    exact (mem_minimizers m S y).mpr (h S hS hp y ((uniform_pos l S y).mpr hy))
  · intro h S hS hp y hy
    exact (mem_minimizers m S y).mp (h S hS hp ((uniform_pos l S y).mp hy))

/-- Canonical replacement can only lose active constraints. Conversely,
the canonical question itself witnesses necessity of the transfer test. -/
theorem replacement_iff (hq : Frequency C q) (l m : I → Y → ℝ) :
    Tight C q (answer C q (uniform l)) m ↔
      ∀ E : Finset I → Y → ℝ, Decoder C q E →
        Tight C q (answer C q E) l → Tight C q (answer C q E) m := by
  constructor
  · intro hm E hE hl
    apply (tight_iff hq hE m).mpr
    intro S hS hp y hy
    have hmin := (tight_iff hq hE l).mp hl S hS hp y hy
    exact (mem_minimizers m S y).mp
      (((canonical_tight_iff hq l m).mp hm S hS hp) ((mem_minimizers l S y).mpr hmin))
  · intro h
    exact h (uniform l) (uniform_decoder C q l)
      ((canonical_tight_iff hq l l).mpr (fun _ _ _ => Subset.rfl))

end Canonical

/-! ## A two-input counterexample with genuine active losses

The two plans reveal either nothing (price 0) or the input (price 2).
At the first plan both losses are tight for the same constant answer.
The last column is zero. The first columns are opposites.
-/

namespace Example

def whole : Finset Bool := {true, false}
def cells : Classes Bool := {whole, {true}, {false}}

def pooled (S : Finset Bool) : ℝ := if S = whole then 1 else 0
def separate (S : Finset Bool) : ℝ := if S = {true} ∨ S = {false} then 1 else 0
def chooseLast (_ : Finset Bool) (y : Bool) : ℝ := if y then 1 else 0

def losses (j i y : Bool) : ℝ :=
  if y then 0 else if i = j then 1 else -1

def weights (_ : Bool) : ℝ := 1
def oldNormal := combine weights (fun j => g (losses j))
def newNormal := g (merge weights losses)

private theorem distinct_cells (i : Bool) : whole ≠ {i} := by
  cases i <;> decide

theorem pooled_frequency : Frequency cells pooled := by
  constructor
  · intro S _
    exact ite_nonneg zero_le_one le_rfl
  · intro i
    have h (b : Bool) : ({b} : Finset Bool) ≠ whole := (distinct_cells b).symm
    have hi : i ∈ whole := by cases i <;> decide
    cases i <;> simp [cells, pooled, distinct_cells, h, hi]

theorem separate_frequency : Frequency cells separate := by
  constructor
  · intro S _
    exact ite_nonneg zero_le_one le_rfl
  · intro i
    cases i <;> simp [cells, separate, distinct_cells]

theorem valid_decoder {freq : Finset Bool → ℝ} : Decoder cells freq chooseLast := by
  constructor
  · intro S _ _ y
    exact ite_nonneg zero_le_one le_rfl
  · intro S _ _
    simp [chooseLast]

private theorem whole_cost (j y : Bool) : cost (losses j) whole y = 0 := by
  cases j <;> cases y <;> simp [cost, whole, losses]

private theorem whole_min (j : Bool) : phi (losses j) whole = 0 := by
  obtain ⟨y, hy⟩ := attained (losses j) whole
  exact hy.symm.trans (whole_cost j y)

theorem active_losses :
    Active cells pooled (answer cells pooled chooseLast) weights losses := by
  intro j _
  apply (tight_iff pooled_frequency valid_decoder _).mpr
  intro S _ hp y _
  by_cases h : S = whole
  · rw [h, whole_cost, whole_min]
  · simp [pooled, h] at hp

private theorem singleton_min (j i : Bool) :
    phi (losses j) {i} = if i = j then 0 else -1 := by
  have h : ∀ y, cost (losses j) {i} (decide (i = j)) ≤ cost (losses j) {i} y := by
    intro y
    cases j <;> cases i <;> cases y <;> simp [cost, losses]
  obtain ⟨y, hy⟩ := attained (losses j) {i}
  rw [le_antisymm (phi_le (losses j) {i} (decide (i = j))) ((h y).trans_eq hy)]
  cases j <;> cases i <;> simp [cost, losses]

private theorem merged_loss (i y : Bool) : merge weights losses i y = 0 := by
  cases i <;> cases y <;> simp [merge, weights, losses]

private theorem merged_min (S : Finset Bool) : phi (merge weights losses) S = 0 := by
  obtain ⟨y, hy⟩ := attained (merge weights losses) S
  rw [← hy]
  simp [cost, merged_loss]

theorem singleton_surplus (i : Bool) : surplus weights losses {i} = 1 := by
  cases i <;> simp [surplus, merged_min, combine, weights, singleton_min]

theorem old_coefficient (j : Bool) : g (losses j) whole = 1 := by
  rw [g, normalize, whole_min]
  cases j <;> simp [whole, singleton_min]

theorem new_zero (S : Finset Bool) : newNormal S = 0 := by
  simp [newNormal, g, normalize, merged_min]

private theorem weights_nonneg (j : Bool) : 0 ≤ weights j := zero_le_one

/-- A zero-mass class can fail to have a common action. Even at the
positive class the normalized coefficient drops from two to zero. -/
theorem zero_class :
    {false} ∈ cells ∧ pooled {false} = 0 ∧ separate {false} = 1 ∧
    surplus weights losses {false} = 1 ∧
    (¬ ∃ y, Common weights losses {false} y) ∧
    whole ∈ cells ∧ pooled whole = 1 ∧ surplus weights losses whole = 0 ∧
    oldNormal whole = 2 ∧ newNormal whole = 0 := by
  have h0 : pooled {false} = 0 := if_neg (distinct_cells false).symm
  have h1 : pooled whole = 1 := if_pos rfl
  have hm : whole ∈ cells := by simp [cells]
  refine ⟨by simp [cells], h0, by simp [separate], singleton_surplus false, ?_,
    hm, h1, surplus_on_positive pooled_frequency valid_decoder weights_nonneg
      active_losses whole hm (h1.symm ▸ zero_lt_one), ?_, new_zero whole⟩
  · intro h
    exact one_ne_zero ((singleton_surplus false).symm.trans
      ((surplus_zero_iff weights_nonneg losses {false}).mpr h))
  · simp [oldNormal, combine, weights, old_coefficient, one_add_one_eq_two]

/-- With the other plan, merged activity alone cannot recover the original
activity. Both singleton surpluses now have positive weight. -/
theorem converse_fails :
    Tight cells separate (answer cells separate chooseLast) (merge weights losses) ∧
    pair cells (surplus weights losses) separate = 2 ∧
    ¬ Active cells separate (answer cells separate chooseLast) weights losses := by
  have h2 : pair cells (surplus weights losses) separate = 2 := by
    simp [pair, cells, separate, distinct_cells, singleton_surplus, one_add_one_eq_two]
  refine ⟨?_, h2, ?_⟩
  · apply (tight_iff separate_frequency valid_decoder _).mpr
    intro S _ _ y _
    simp [cost, merged_loss, merged_min]
  · intro ha
    have hz := (active_iff separate_frequency valid_decoder weights_nonneg losses).mp ha
    exact two_ne_zero (h2.symm.trans hz.2)

def domain : Set (Finset Bool → ℝ) := {r | Frequency cells r}
def price (r : Finset Bool → ℝ) : ℝ := 2 - r whole * 2

private theorem old_pair (r : Finset Bool → ℝ) :
    pair cells oldNormal r = r whole * 2 := by
  have h (i : Bool) : oldNormal {i} = 0 := by
    simp [oldNormal, combine, singleton_zero]
  have hw : oldNormal whole = 2 := by
    simp [oldNormal, combine, weights, old_coefficient, one_add_one_eq_two]
  simp [pair, cells, distinct_cells, h, hw]

theorem old_exact (r : Finset Bool → ℝ) :
    price pooled - increment cells oldNormal pooled r = price r := by
  rw [price, increment, old_pair, old_pair, sub_sub_sub_cancel_right]
  rfl

/-- The old supporting plane is exact everywhere. The new plane still
supports the price, with a strict gap at the other deterministic plan. -/
theorem strict_change :
    Supports cells domain price pooled oldNormal ∧
    Supports cells domain price pooled newNormal ∧ separate ∈ domain ∧
    price pooled - increment cells newNormal pooled separate < price separate := by
  have hs : Supports cells domain price pooled oldNormal :=
    ⟨pooled_frequency, fun r _ => (old_exact r).le⟩
  refine ⟨hs, supports_merge (fun _ hr => hr) valid_decoder weights_nonneg active_losses hs,
    separate_frequency, ?_⟩
  simp [price, pooled, separate, distinct_cells, increment, pair, new_zero]

end Example

#print axioms answer_stochastic
#print axioms test_necessary
#print axioms tight_iff
#print axioms surplus_zero_iff
#print axioms common_on_positive
#print axioms tight_merge
#print axioms g_merge_diff
#print axioms raw_shift
#print axioms normalized_shift
#print axioms supports_merge_raw
#print axioms supports_merge
#print axioms merge_test_gap
#print axioms active_iff
#print axioms supports_menu
#print axioms canonical_tight_iff
#print axioms replacement_iff
#print axioms Example.active_losses
#print axioms Example.zero_class
#print axioms Example.strict_change
#print axioms Example.converse_fails

end LossMerge
