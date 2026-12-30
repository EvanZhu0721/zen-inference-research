import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A coin for a scaled tail

Finite sums on one fixed input. A selector is an ordered tuple sampled with
replacement. A collision rejects the whole branch. The simulation records
logical query counts even when a pre-read can answer a query from memory.
-/

noncomputable section
open Finset
open scoped Classical

namespace TailTilt

variable {G Ω : Type*} {r : ℕ} {b d : ℝ}

/-- The groups whose labels are read before sampling the tapes. -/
def selected [DecidableEq G] (I : Fin r → G) : Finset G := univ.image I

/-- Count every ordering, with zero weight on a collision. -/
def weight (x : G → ℝ) (I : Fin r → G) : ℝ :=
  if Function.Injective I then ∏ k, x (I k) else 0

def numerator [Fintype G] (r : ℕ) (x : G → ℝ) : ℝ :=
  ∑ I : Fin r → G, weight x I

def Q [Fintype G] (r : ℕ) (b : ℝ) (x : G → ℝ) : ℝ :=
  numerator r x / (2 * (r * b)) ^ r

theorem weight_nonneg {x : G → ℝ} (hx : ∀ i, 0 ≤ x i) (I : Fin r → G) :
    0 ≤ weight x I := by
  unfold weight
  split
  · exact prod_nonneg fun k _ => hx (I k)
  · exact le_rfl

section Counting

variable [DecidableEq G]

theorem selected_card_le (I : Fin r → G) : (selected I).card ≤ r := by
  simpa using (card_image_le (s := univ) (f := I))

theorem weight_cons (x : G → ℝ) (I : Fin r → G) (j : G) :
    weight x (Fin.cons j I : Fin (r+1) → G) =
      if j ∉ selected I then x j * weight x I else 0 := by
  have hj : j ∈ selected I ↔ j ∈ Set.range I := by simp [selected, Set.mem_range]
  unfold weight
  simp only [Fin.cons_injective_iff, Fin.prod_univ_succ]
  by_cases hi : Function.Injective I <;> simp [hi, hj]

variable [Fintype G]

/-- Add one new position by summing over all groups outside the old tuple. -/
theorem numerator_succ (r : ℕ) (x : G → ℝ) :
    numerator (r+1) x =
      ∑ I : Fin r → G, (∑ j ∈ univ \ selected I, x j) * weight x I := by
  let e : G × (Fin r → G) ≃ (Fin (r+1) → G) :=
    { toFun := fun z => Fin.cons z.1 z.2
      invFun := fun J => (J 0, Fin.tail J)
      left_inv := fun z => by simp
      right_inv := fun J => Fin.cons_self_tail J }
  unfold numerator
  rw [← e.sum_comp (weight x), Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun I _ => ?_
  change (∑ j : G, weight x (Fin.cons j I : Fin (r+1) → G)) = _
  have hf : univ \ selected I = univ.filter (fun j => j ∉ selected I) := by
    ext j
    simp
  rw [hf, sum_mul, sum_filter]
  exact sum_congr rfl fun j _ => weight_cons x I j

/-- A lower bound on ordered products from a total and a per-group cap. -/
theorem numerator_lower (r : ℕ) {x : G → ℝ} {L : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hub : ∀ i, x i ≤ b) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (ht : r * b + L ≤ ∑ i, x i) : L ^ r ≤ numerator r x := by
  induction r with
  | zero =>
    have hi : ∀ I : Fin 0 → G, Function.Injective I :=
      fun _ a => Fin.elim0 a
    simp [numerator, weight, hi]
  | succ k ih =>
    rw [Nat.cast_succ] at ht
    have hprev : (k : ℝ) * b + L ≤ ∑ i, x i := by linarith
    rw [pow_succ', numerator_succ]
    refine (mul_le_mul_of_nonneg_left (ih hprev) hL).trans ?_
    unfold numerator
    rw [mul_sum]
    refine sum_le_sum fun I _ => mul_le_mul_of_nonneg_right ?_ (weight_nonneg hx I)
    have hsel : ∑ j ∈ selected I, x j ≤ (k : ℝ) * b := by
      have hc : ((selected I).card : ℝ) ≤ k := Nat.cast_le.mpr (selected_card_le I)
      refine (sum_le_sum (s := selected I) (fun j _ => hub j)).trans ?_
      simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hc hb
    rw [sum_sdiff_eq_sub (subset_univ _)]
    linarith

/-- The correction's normalizer is large enough on every exhausted path. -/
theorem one_le_Q (hr : 0 < r) (hb : 0 < b) {x : G → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hub : ∀ i, x i ≤ b)
    (ht : 3 * (r * b) ≤ ∑ i, x i) : 1 ≤ Q r b x := by
  have h : 0 < 2 * (r * b) := mul_pos zero_lt_two (mul_pos (Nat.cast_pos.mpr hr) hb)
  exact (one_le_div (pow_pos h r)).mpr (numerator_lower r hx hub hb.le h.le (by linarith))

end Counting

/-- What the capped simulation reveals, with no full costs attached. -/
structure Trace (G : Type*) where
  used : G → ℝ
  failed : Prop

/-- A trace contract. Failure means the next logical query was refused.
The success identity needs only exhaustion on failure, even for a general event. -/
structure Capped [Fintype G] (r : ℕ) (b : ℝ) (X : G → ℝ) (t : Trace G) : Prop where
  nonneg : ∀ i, 0 ≤ t.used i
  le_full : ∀ i, t.used i ≤ X i
  full_le : ∀ i, X i ≤ b
  budget : (∑ i, t.used i) ≤ 3 * (r * b)
  exhausted : t.failed → (∑ i, t.used i) = 3 * (r * b)

/-- Here d is the per-group first-moment allowance ηb. -/
structure Rates (G : Type*) [Fintype G] (r : ℕ) (b d : ℝ) : Prop where
  rpos : 0 < r
  bpos : 0 < b
  dpos : 0 < d
  balance : (Fintype.card G : ℝ) * d = r * b

theorem Rates.card_pos [Fintype G] (h : Rates G r b d) :
    0 < (Fintype.card G : ℝ) := by
  have hprod : 0 < (Fintype.card G : ℝ) * d :=
    h.balance.symm ▸ mul_pos (Nat.cast_pos.mpr h.rpos) h.bpos
  exact pos_of_mul_pos_left hprod h.dpos.le

/-- An explicit rejection on a zero denominator. -/
def fraction (x X : ℝ) : ℝ := if X = 0 then 0 else x / X

theorem fraction_unit {x X : ℝ} (hx : 0 ≤ x) (hle : x ≤ X) :
    0 ≤ fraction x X ∧ fraction x X ≤ 1 := by
  by_cases h : X = 0
  · simp [fraction, h]
  have hp := lt_of_le_of_ne (hx.trans hle) (Ne.symm h)
  rw [fraction, if_neg h]
  exact ⟨div_nonneg hx hp.le, (div_le_one hp).mpr hle⟩

theorem fraction_cancel {x X : ℝ} (hx : 0 ≤ x) (hle : x ≤ X) :
    X * fraction x X = x := by
  by_cases h : X = 0
  · have hz := le_antisymm (hle.trans_eq h) hx
    simp [hz, h]
  rw [fraction, if_neg h, mul_div_cancel₀ _ h]

/-- Tape mass conditional on the selector, before the capped simulation.
A collision leaves the entire unit mass for immediate rejection. -/
def proposal (p : Ω → ℝ) (X : Ω → G → ℝ) (d : ℝ) (I : Fin r → G) (w : Ω) : ℝ :=
  p w * weight (X w) I / d ^ r

/-- Only the already observed trace and the full costs at I are used.
The coin is never reached on a collision. -/
def correction [Fintype G] (b : ℝ) (I : Fin r → G) (t : Trace G) (X : G → ℝ) : ℝ :=
  if t.failed then (∏ k, fraction (t.used (I k)) (X (I k))) / Q r b t.used
  else 0

theorem collision_reject (p : Ω → ℝ) (X : Ω → G → ℝ) (d : ℝ) {I : Fin r → G}
    (hi : ¬Function.Injective I) (w : Ω) : proposal p X d I w = 0 := by
  simp [proposal, weight, hi]

theorem zero_full_reject (p : Ω → ℝ) {X : Ω → G → ℝ} (d : ℝ)
    (I : Fin r → G) (w : Ω) (k : Fin r) (h : X w (I k) = 0) :
    proposal p X d I w = 0 := by
  have hz : (∏ j, X w (I j)) = 0 := prod_eq_zero (mem_univ k) h
  simp [proposal, weight, hz]

theorem proposal_local (p : Ω → ℝ) {X Y : Ω → G → ℝ} (d : ℝ)
    (I : Fin r → G) (h : ∀ w k, X w (I k) = Y w (I k)) :
    proposal p X d I = proposal p Y d I := by
  funext w
  simp only [proposal, weight, h]

section Correction

variable [Fintype G] {X : G → ℝ} {t : Trace G}

theorem correction_local (b : ℝ) (I : Fin r → G) (t : Trace G) {X Y : G → ℝ}
    (h : ∀ k, X (I k) = Y (I k)) :
    correction b I t X = correction b I t Y := by
  simp only [correction, h]

theorem zero_used_reject (b : ℝ) (I : Fin r → G) (t : Trace G) (X : G → ℝ)
    (k : Fin r) (h : t.used (I k) = 0) : correction b I t X = 0 := by
  have hz : (∏ j, fraction (t.used (I j)) (X (I j))) = 0 :=
    prod_eq_zero (mem_univ k) (by simp [h, fraction])
  simp [correction, hz]

theorem Capped.q_bound (c : Capped r b X t) (hr : 0 < r) (hb : 0 < b)
    (hf : t.failed) : 1 ≤ Q r b t.used :=
  one_le_Q hr hb c.nonneg (fun i => (c.le_full i).trans (c.full_le i)) (c.exhausted hf).ge

theorem correction_unit (hr : 0 < r) (hb : 0 < b) (I : Fin r → G)
    (c : Capped r b X t) :
    0 ≤ correction b I t X ∧ correction b I t X ≤ 1 := by
  by_cases hf : t.failed
  · have hq := c.q_bound hr hb hf
    have hq' : 0 < Q r b t.used := lt_of_lt_of_le zero_lt_one hq
    have h := fun k => fraction_unit (c.nonneg (I k)) (c.le_full (I k))
    rw [correction, if_pos hf]
    exact ⟨div_nonneg (prod_nonneg fun k _ => (h k).1) hq'.le,
      (div_le_one hq').mpr
        ((prod_le_one (fun k _ => (h k).1) (fun k _ => (h k).2)).trans hq)⟩
  simp [correction, hf]

/-- Cancellation is pointwise, including selected coordinates with zero cost. -/
theorem corrected_weight (I : Fin r → G) (c : Capped r b X t) :
    weight X I * (∏ k, fraction (t.used (I k)) (X (I k))) = weight t.used I := by
  by_cases hi : Function.Injective I
  · simp only [weight, if_pos hi, ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => fraction_cancel (c.nonneg (I k)) (c.le_full (I k))
  simp [weight, hi]

end Correction

/-- The omitted mass is the probability of rejecting before the next stage. -/
structure Subprob [Fintype Ω] (p : Ω → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ p w
  mass : (∑ w, p w) ≤ 1

theorem Subprob.remainder [Fintype Ω] {p : Ω → ℝ} (h : Subprob p) :
    0 ≤ 1 - ∑ w, p w ∧ 1 - ∑ w, p w ≤ 1 :=
  ⟨sub_nonneg.mpr h.mass, sub_le_self _ (sum_nonneg fun i _ => h.nonneg i)⟩

section TotalProbability

variable [Fintype G]

/-- Uniform draw with replacement. The mass is assigned before collision testing. -/
def selector (_I : Fin r → G) : ℝ := 1 / (Fintype.card G : ℝ) ^ r

theorem selector_law (h : Rates G r b d) :
    (∀ I : Fin r → G, 0 ≤ selector I) ∧ (∑ I : Fin r → G, selector I) = 1 := by
  have hp := pow_pos h.card_pos r
  refine ⟨fun _ => div_nonneg zero_le_one hp.le, ?_⟩
  simp only [selector, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  exact mul_div_cancel₀ _ hp.ne'

variable [Fintype Ω]

def originalTail (p : Ω → ℝ) (trace : Ω → Trace G) : ℝ :=
  ∑ w, if (trace w).failed then p w else 0

/-- Total probability in execution order. The missing proposal mass rejects. -/
def success (r : ℕ) (b d : ℝ) (p : Ω → ℝ) (X : Ω → G → ℝ)
    (trace : Ω → Trace G) : ℝ :=
  ∑ I : Fin r → G, selector I *
    ∑ w, proposal p X d I w * correction b I (trace w) (X w)

variable {p : Ω → ℝ} {X : Ω → G → ℝ} {trace : Ω → Trace G}

/-- This version covers a general finite joint law when the mixed moment
bound is supplied directly. Independence is discharged below for product tapes. -/
theorem proposal_subprob (hd : 0 < d) (hp : ∀ w, 0 ≤ p w)
    (hx : ∀ w i, 0 ≤ X w i) (I : Fin r → G)
    (hm : (∑ w, p w * weight (X w) I) ≤ d ^ r) : Subprob (proposal p X d I) := by
  have hpow := pow_pos hd r
  refine ⟨fun w => div_nonneg (mul_nonneg (hp w) (weight_nonneg (hx w) I)) hpow.le, ?_⟩
  unfold proposal
  rw [← sum_div]
  exact (div_le_one hpow).mpr hm

/-- For one fixed tape the trace is shared by all selectors. -/
theorem accepted_atom (h : Rates G r b d) (w : Ω)
    (c : Capped r b (X w) (trace w)) :
    (∑ I : Fin r → G, selector I *
      (proposal p X d I w * correction b I (trace w) (X w))) =
      2 ^ r * (if (trace w).failed then p w else 0) := by
  by_cases hf : (trace w).failed
  · have hq : 0 < Q r b (trace w).used :=
      lt_of_lt_of_le zero_lt_one (c.q_bound h.rpos h.bpos hf)
    have hn : numerator r (trace w).used =
        Q r b (trace w).used * (2 * (r * b)) ^ r := by
      have ht := mul_pos zero_lt_two (mul_pos (Nat.cast_pos.mpr h.rpos) h.bpos)
      exact (div_mul_cancel₀ _ (pow_pos ht r).ne').symm
    rw [if_pos hf]
    calc
      _ = ∑ I : Fin r → G, p w * weight (trace w).used I /
          (((Fintype.card G : ℝ) * d) ^ r * Q r b (trace w).used) := by
        refine sum_congr rfl fun I _ => ?_
        rw [selector, proposal, correction, if_pos hf, ← corrected_weight I c, mul_pow]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = p w * numerator r (trace w).used /
          (((Fintype.card G : ℝ) * d) ^ r * Q r b (trace w).used) := by
        rw [← sum_div, ← mul_sum, numerator]
      _ = 2 ^ r * p w := by
        rw [hn, h.balance, mul_pow]
        have hrb := mul_pos (Nat.cast_pos.mpr h.rpos) h.bpos
        rw [div_eq_iff (mul_pos (pow_pos hrb r) hq).ne']
        ring
  simp [correction, hf]

/-- The scaling identity alone is algebraic. A sampler also needs legal masses. -/
theorem success_eq (h : Rates G r b d) (p : Ω → ℝ)
    (c : ∀ w, Capped r b (X w) (trace w)) :
    success r b d p X trace = 2 ^ r * originalTail p trace := by
  unfold success originalTail
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => accepted_atom h w (c w)

/-- A finite experiment with a collision or a subprobability deficit rejecting,
followed by an ordinary Bernoulli coin. -/
theorem success_unit (h : Rates G r b d)
    (c : ∀ w, Capped r b (X w) (trace w))
    (laws : ∀ I : Fin r → G, Subprob (proposal p X d I)) :
    0 ≤ success r b d p X trace ∧ success r b d p X trace ≤ 1 := by
  have hs := selector_law h
  have hc := fun (I : Fin r → G) w => correction_unit h.rpos h.bpos I (c w)
  constructor
  · exact sum_nonneg fun I _ => mul_nonneg (hs.1 I)
      (sum_nonneg fun w _ => mul_nonneg ((laws I).nonneg w) (hc I w).1)
  refine le_trans ?_ hs.2.le
  refine sum_le_sum fun I _ => mul_le_of_le_one_right (hs.1 I) ?_
  refine le_trans ?_ (laws I).mass
  exact sum_le_sum fun w _ => mul_le_of_le_one_right ((laws I).nonneg w) (hc I w).2

end TotalProbability

section LocalTapes

variable {A : Type*}

/-- One ordinary tape law and its full cost table on the fixed input. -/
structure LocalLaw [Fintype A] (b d : ℝ) (p C : A → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  total : (∑ a, p a) = 1
  cost_nonneg : ∀ a, 0 ≤ C a
  cost_le : ∀ a, C a ≤ b
  mean : (∑ a, p a * C a) ≤ d

def tilt (d : ℝ) (p C : A → ℝ) (a : A) : ℝ := p a * C a / d

theorem LocalLaw.tilt_subprob [Fintype A] {p C : A → ℝ} (h : LocalLaw b d p C)
    (hd : 0 < d) : Subprob (tilt d p C) := by
  refine ⟨fun a => div_nonneg (mul_nonneg (h.nonneg a) (h.cost_nonneg a)) hd.le, ?_⟩
  unfold tilt
  rw [← sum_div]
  exact (div_le_one hd).mpr h.mean

end LocalTapes

section Independent

variable [Fintype G] [DecidableEq G] {A : G → Type*}
variable (p C : ∀ i, A i → ℝ)

/-- A joint atom of independent tapes, allowing different spaces for each group. -/
def joint (w : ∀ i, A i) : ℝ := ∏ i, p i (w i)

def full (w : ∀ i, A i) (i : G) : ℝ := C i (w i)

/-- Given the selector, only selected groups need a cost table for sampling. -/
def mixed (d : ℝ) (I : Fin r → G) (i : G) : A i → ℝ :=
  if i ∈ selected I then tilt d (p i) (C i) else p i

theorem mixed_local (d : ℝ) (I : Fin r → G) {D : ∀ i, A i → ℝ}
    (h : ∀ i ∈ selected I, C i = D i) : mixed p C d I = mixed p D d I := by
  funext i
  by_cases hi : i ∈ selected I
  · simp only [mixed, if_pos hi, h i hi]
  simp only [mixed, if_neg hi]

/-- The actual product draw has exactly the proposed mass. No division by
the original atom probability, even on a null tape. -/
theorem product_atom (d : ℝ) (I : Fin r → G) (w : ∀ i, A i) :
    proposal (joint p) (full C) d I w =
      if Function.Injective I then joint (mixed p C d I) w else 0 := by
  by_cases hi : Function.Injective I
  · have factor : joint (mixed p C d I) w = ∏ i, p i (w i) *
        (if i ∈ selected I then full C w i / d else 1) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hm : i ∈ selected I <;> simp [mixed, hm, tilt, full, mul_div_assoc]
    rw [if_pos hi, factor, prod_mul_distrib, prod_ite_mem, univ_inter, selected,
      prod_image (fun _ _ _ _ he => hi he), prod_div_distrib]
    simp [proposal, joint, weight, hi, mul_div_assoc]
  rw [if_neg hi, collision_reject _ _ _ hi]

variable [∀ i, Fintype (A i)]

theorem joint_total (hl : ∀ i, LocalLaw b d (p i) (C i)) :
    (∑ w, joint p w) = 1 := by
  unfold joint
  rw [← Fintype.prod_sum]
  simp [fun i => (hl i).total]

theorem mixed_subprob (hd : 0 < d) (hl : ∀ i, LocalLaw b d (p i) (C i))
    (I : Fin r → G) (i : G) : Subprob (mixed p C d I i) := by
  unfold mixed
  split
  · exact (hl i).tilt_subprob hd
  exact ⟨(hl i).nonneg, (hl i).total.le⟩

theorem joint_subprob (hl : ∀ i, Subprob (p i)) : Subprob (joint p) := by
  refine ⟨fun w => prod_nonneg fun i _ => (hl i).nonneg (w i), ?_⟩
  unfold joint
  rw [← Fintype.prod_sum]
  exact prod_le_one (fun i _ => sum_nonneg fun a _ => (hl i).nonneg a)
    (fun i _ => (hl i).mass)

/-- First moments suffice before any conditioning on the observed trace. -/
theorem independent_proposal (hd : 0 < d) (hl : ∀ i, LocalLaw b d (p i) (C i))
    (I : Fin r → G) : Subprob (proposal (joint p) (full C) d I) := by
  by_cases hi : Function.Injective I
  · have eq : proposal (joint p) (full C) d I = joint (mixed p C d I) :=
      funext fun w => (product_atom p C d I w).trans (if_pos hi)
    rw [eq]
    exact joint_subprob _ (mixed_subprob p C hd hl I)
  constructor <;> simp [collision_reject _ _ _ hi]

/-- Draw the selector, reject collisions, then draw a tape independently
at each group. Any missing local mass stops the experiment with rejection. -/
def experiment (r : ℕ) (b d : ℝ) (trace : (∀ i, A i) → Trace G) : ℝ :=
  ∑ I : Fin r → G, selector I *
    (if Function.Injective I then
      ∑ w, joint (mixed p C d I) w * correction b I (trace w) (full C w)
    else 0)

theorem experiment_eq (r : ℕ) (b d : ℝ) (trace : (∀ i, A i) → Trace G) :
    experiment p C r b d trace = success r b d (joint p) (full C) trace := by
  refine sum_congr rfl fun I _ => ?_
  by_cases hi : Function.Injective I <;> simp only [product_atom, hi, if_true, if_false,
    zero_mul, sum_const_zero]

end Independent

section Accounting

variable [Fintype G] [DecidableEq G]

/-- The charge up to tape sampling. A repeated index stops before any read. -/
def preReads (b : ℝ) (I : Fin r → G) : ℝ :=
  if Function.Injective I then (selected I).card * b else 0

/-- After a tape draw, only simulation queries outside the pre-read groups
are charged again. The logical trace used in Q is unchanged. -/
def charge (b : ℝ) (I : Fin r → G) (t : Trace G) : ℝ :=
  preReads b I + if Function.Injective I then ∑ j ∈ univ \ selected I, t.used j else 0

theorem preReads_eq (b : ℝ) {I : Fin r → G} (hi : Function.Injective I) :
    preReads b I = r * b := by
  simp [preReads, hi, selected, card_image_of_injective _ hi]

theorem preReads_le (hb : 0 ≤ b) (I : Fin r → G) : preReads b I ≤ r * b := by
  by_cases hi : Function.Injective I
  · exact (preReads_eq b hi).le
  simpa [preReads, hi] using mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hb

theorem charge_eq (b : ℝ) {I : Fin r → G} (hi : Function.Injective I) (t : Trace G) :
    charge b I t + ∑ i ∈ selected I, t.used i = r * b + ∑ i, t.used i := by
  rw [charge, preReads_eq b hi, if_pos hi, add_assoc, sum_sdiff (subset_univ _)]

theorem charge_le (hb : 0 ≤ b) (I : Fin r → G) {X : G → ℝ} {t : Trace G}
    (c : Capped r b X t) : charge b I t ≤ 4 * (r * b) := by
  by_cases hi : Function.Injective I
  · have hs : 0 ≤ ∑ i ∈ selected I, t.used i := sum_nonneg fun i _ => c.nonneg i
    linarith [charge_eq b hi t, c.budget]
  simp only [charge, preReads, if_neg hi, add_zero]
  exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg r) hb)

end Accounting

/-!
## Sequential simulation

A bounded call either finishes with its logical cost or signals the need
for another query. In the latter case it has spent the available budget.
The scan has no access to the vector of full costs. That vector appears in
the specification of the calls and in the proof of the stopping event.
-/

section Scan

variable {n : ℕ}

/-- A counterfactual description of a bounded procedure on a fixed tape. -/
def Honest (X : G → ℝ) (run : G → ℝ → Option ℝ) : Prop :=
  ∀ i T, 0 ≤ T → run i T = if X i ≤ T then some (X i) else none

def scan : {n : ℕ} → (Fin n → ℝ → Option ℝ) → ℝ → Trace (Fin n)
  | 0, _, _ => ⟨fun _ => 0, False⟩
  | n+1, run, T =>
    match run 0 T with
    | none => ⟨Fin.cons T (fun _ => 0), True⟩
    | some c =>
      let rest := scan (n := n) (fun i => run i.succ) (T - c)
      ⟨Fin.cons c rest.used, rest.failed⟩

structure Accounting [Fintype G] (T : ℝ) (X : G → ℝ) (t : Trace G) : Prop where
  nonneg : ∀ i, 0 ≤ t.used i
  le_full : ∀ i, t.used i ≤ X i
  tally : (∑ i, t.used i) = min T (∑ i, X i)
  fails : t.failed ↔ T < ∑ i, X i

/-- In particular an exact fit succeeds, even with trailing zero-cost groups. -/
theorem scan_correct {T : ℝ} {X : Fin n → ℝ} {run : Fin n → ℝ → Option ℝ}
    (ht : 0 ≤ T) (hx : ∀ i, 0 ≤ X i) (hrun : Honest X run) :
    Accounting T X (scan run T) := by
  induction n generalizing T with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_⟩
    · simp [min_eq_right ht]
    simp [scan, not_lt.mpr ht]
  | succ n ih =>
    rw [scan, hrun 0 T ht]
    by_cases hfit : X 0 ≤ T
    · have h := ih (X := fun i => X i.succ) (run := fun i => run i.succ)
        (sub_nonneg.mpr hfit) (fun i => hx i.succ) (fun i => hrun i.succ)
      rw [if_pos hfit]
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hx 0
        | succ j => simpa using h.nonneg j
      · intro i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simpa using h.le_full j
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [h.tally, min_def, min_def]
        split_ifs <;> linarith
      · rw [Fin.sum_univ_succ]
        exact h.fails.trans (by constructor <;> intro <;> linarith)
    · rw [if_neg hfit]
      have hgt : T < ∑ i, X i := by
        rw [Fin.sum_univ_succ]
        exact (lt_of_not_ge hfit).trans_le
          (le_add_of_nonneg_right (sum_nonneg fun i _ => hx i.succ))
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => simpa using ht
        | succ j => simp
      · intro i
        cases i using Fin.cases with
        | zero => simpa using (lt_of_not_ge hfit).le
        | succ j => simpa using hx j.succ
      · rw [min_eq_left hgt.le, Fin.sum_univ_succ]
        simp
      · exact iff_of_true trivial hgt

theorem Accounting.capped [Fintype G] {X : G → ℝ} {t : Trace G}
    (a : Accounting (3 * (r * b)) X t) (hub : ∀ i, X i ≤ b) : Capped r b X t :=
  ⟨a.nonneg, a.le_full, hub, a.tally.trans_le (min_le_left _ _),
    fun hf => a.tally.trans (min_eq_left (a.fails.mp hf).le)⟩

end Scan


section Certificate

variable [Fintype G] [DecidableEq G] {A : G → Type*} [∀ i, Fintype (A i)]
variable (p C : ∀ i, A i → ℝ)

/-- The original tail is defined without invoking the tilted sampler. -/
def tailMass (T : ℝ) : ℝ :=
  ∑ w, if T < ∑ i, C i (w i) then joint p w else 0

/-- All claims below are conclusions, including the legality of the local
draws and the cost of paths that reject before the simulation. -/
structure Guarantees (r : ℕ) (b d : ℝ) (trace : (∀ i, A i) → Trace G) : Prop where
  original : (∑ w, joint p w) = 1
  uniform : (∀ I : Fin r → G, 0 ≤ selector I) ∧ (∑ I : Fin r → G, selector I) = 1
  localDraw : ∀ (I : Fin r → G) i, Subprob (mixed p C d I i)
  tapeDraw : ∀ I : Fin r → G, Subprob (proposal (joint p) (full C) d I)
  coin : ∀ (I : Fin r → G) w,
    0 ≤ correction b I (trace w) (full C w) ∧ correction b I (trace w) (full C w) ≤ 1
  early : ∀ I : Fin r → G, preReads b I ≤ r * b
  budget : ∀ (I : Fin r → G) w, charge b I (trace w) ≤ 4 * (r * b)
  unit : 0 ≤ experiment p C r b d trace ∧ experiment p C r b d trace ≤ 1
  exactRate : experiment p C r b d trace = 2 ^ r * tailMass p C (3 * (r * b))

theorem independent_sampler (h : Rates G r b d) (hl : ∀ i, LocalLaw b d (p i) (C i))
    (trace : (∀ i, A i) → Trace G)
    (a : ∀ w, Accounting (3 * (r * b)) (full C w) (trace w)) :
    Guarantees p C r b d trace := by
  have hc : ∀ w, Capped r b (full C w) (trace w) :=
    fun w => (a w).capped fun i => (hl i).cost_le (w i)
  have laws := independent_proposal p C h.dpos hl (r := r)
  refine ⟨joint_total p C hl, selector_law h, mixed_subprob p C h.dpos hl, laws,
    fun I w => correction_unit h.rpos h.bpos I (hc w), preReads_le h.bpos.le,
    fun I w => charge_le h.bpos.le I (hc w), ?_, ?_⟩
  · rw [experiment_eq]
    exact success_unit h hc laws
  rw [experiment_eq, success_eq h _ hc]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  simp only [(a w).fails, full]

end Certificate

section Sequential

variable {n : ℕ} {η : ℝ} {A : Fin n → Type*} [∀ i, Fintype (A i)]

theorem rates_of_eta (hr : 0 < r) (hb : 0 < b) (he : (r : ℝ) = η * n) :
    Rates (Fin n) r b (η * b) := by
  have hp : 0 < η * n := he ▸ Nat.cast_pos.mpr hr
  have hη := pos_of_mul_pos_left hp (Nat.cast_nonneg _)
  refine ⟨hr, hb, mul_pos hη hb, ?_⟩
  rw [Fintype.card_fin, he]
  ring

/-- The simulation is parameterized by bounded calls on local tapes. -/
def simulate (run : ∀ i, A i → ℝ → Option ℝ) (T : ℝ) (w : ∀ i, A i) : Trace (Fin n) :=
  scan (fun i => run i (w i)) T

/-- Section 2, with the strict tail event, independent finite tape spaces,
the original per-group moment assumptions and no mixed-moment hypothesis. -/
theorem sample_scaled_tail (p C : ∀ i, A i → ℝ) (run : ∀ i, A i → ℝ → Option ℝ)
    (hr : 0 < r) (hb : 0 < b) (he : (r : ℝ) = η * n)
    (hl : ∀ i, LocalLaw b (η * b) (p i) (C i))
    (honest : ∀ i a T, 0 ≤ T → run i a T = if C i a ≤ T then some (C i a) else none) :
    Guarantees p C r b (η * b) (simulate run (3 * (r * b))) := by
  refine independent_sampler p C (rates_of_eta hr hb he) hl _ fun w => ?_
  have ht : 0 ≤ 3 * (r * b) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hb.le)
  exact scan_correct ht (fun i => (hl i).cost_nonneg (w i)) (fun i => honest i (w i))

end Sequential

/-!
## Why the first moments need a joint-law condition

Seven groups share one Bernoulli tape. They either cost one each or all
cost zero. Every marginal obeys the required bound, but the target exceeds
one and every collision-free tilted proposal has mass greater than one.
-/

namespace SharedTape

def law (w : Bool) : ℝ := if w then 2 / 7 else 5 / 7

def cost (w : Bool) (_ : Fin 7) : ℝ := if w then 1 else 0

theorem obstruction :
    Rates (Fin 7) 2 1 (2 / 7) ∧
    (∀ i, LocalLaw 1 (2 / 7) law (fun w => cost w i)) ∧
    (2 : ℝ) ^ 2 * (∑ w, if 3 * (2 * 1) < ∑ i, cost w i then law w else 0) = 8 / 7 ∧
    (∀ I : Fin 2 → Fin 7, Function.Injective I →
      (∑ w, proposal law cost (2 / 7) I w) = 7 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · intro i
    constructor
    · intro w
      cases w <;> norm_num [law]
    · norm_num [Fintype.sum_bool, law]
    · intro w
      cases w <;> norm_num [cost]
    · intro w
      cases w <;> norm_num [cost]
    · norm_num [Fintype.sum_bool, law, cost]
  · norm_num [Fintype.sum_bool, law, cost]
  · intro I hi
    norm_num [Fintype.sum_bool, proposal, weight, hi, law, cost]

end SharedTape

/-!
## A hidden suffix

Here r = 1 and b = 2. The first three groups spend six queries. The
fourth needs another query. The fifth, never simulated, can have either
cost one or cost two. The pre-read group is group zero.
-/

theorem numerator_one [Fintype G] (x : G → ℝ) : numerator 1 x = ∑ i, x i := by
  have hi : ∀ I : Fin 0 → G, Function.Injective I := fun _ a => Fin.elim0 a
  rw [show 1 = 0 + 1 from rfl, numerator_succ]
  simp [weight, hi, selected]

namespace HiddenSuffix

def costs (a : ℝ) (i : Fin 5) : ℝ := if i.val = 4 then a else 2

def bounded (a : ℝ) (i : Fin 5) (T : ℝ) : Option ℝ :=
  if costs a i ≤ T then some (costs a i) else none

theorem honest (a : ℝ) : Honest (costs a) (bounded a) := fun _ _ _ => rfl

def law (_ : Fin 5) (w : Bool) : ℝ := if w then 1 / 5 else 4 / 5

def table (a : ℝ) (i : Fin 5) (w : Bool) : ℝ := if w then costs a i else 0

/-- Both suffixes occur on the very same positive-mass tape tuple under
legal independent laws. Even the entire pre-read table is identical. -/
theorem realizable (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 2) :
    (∀ i, LocalLaw 2 (2 / 5) (law i) (table a i)) ∧
    0 < joint law (fun _ => true) ∧
    full (table a) (fun _ => true) = costs a ∧ table a 0 = table 1 0 := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro i
    have h : 0 ≤ costs a i ∧ costs a i ≤ 2 := by
      unfold costs
      split <;> constructor <;> linarith
    constructor
    · intro w
      cases w <;> norm_num [law]
    · norm_num [law, Fintype.sum_bool]
    · intro w
      cases w <;> simp [table, h.1]
    · intro w
      cases w <;> simp [table, h.2]
    · norm_num [law, table, Fintype.sum_bool]
      linarith [h.2]
  · exact prod_pos fun i _ => by norm_num [law]
  funext w
  norm_num [table, costs]

theorem hidden :
    costs 1 0 = costs 2 0 ∧
    scan (bounded 1) 6 = scan (bounded 2) 6 ∧
    (scan (bounded 1) 6).failed ∧
    Q 1 2 (scan (bounded 1) 6).used = 3 / 2 ∧
    Q 1 2 (costs 1) = 9 / 4 ∧ Q 1 2 (costs 2) = 5 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [costs]
  · norm_num [scan, bounded, costs, Fin.val_succ]
  · norm_num [scan, bounded, costs, Fin.val_succ]
  · norm_num [Q, numerator_one, Fin.sum_univ_succ, scan, bounded, costs, Fin.val_succ]
  · norm_num [Q, numerator_one, Fin.sum_univ_succ, costs, Fin.val_succ]
  · norm_num [Q, numerator_one, Fin.sum_univ_succ, costs, Fin.val_succ]

end HiddenSuffix

end TailTilt

#print axioms TailTilt.numerator_lower
#print axioms TailTilt.one_le_Q
#print axioms TailTilt.fraction_cancel
#print axioms TailTilt.correction_unit
#print axioms TailTilt.success_eq
#print axioms TailTilt.success_unit
#print axioms TailTilt.independent_proposal
#print axioms TailTilt.charge_le
#print axioms TailTilt.scan_correct
#print axioms TailTilt.independent_sampler
#print axioms TailTilt.sample_scaled_tail
#print axioms TailTilt.SharedTape.obstruction
#print axioms TailTilt.HiddenSuffix.realizable
#print axioms TailTilt.HiddenSuffix.hidden
