import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One message, one optional truthful read

The device and the answering party use independent coins. A front end
chooses either an answer or a read given just the message. A continuation
can use the message and the revealed record. All entries are probabilities,
including those in the examples counted in fifty-fourths in Chapter 15.
-/

noncomputable section

open scoped BigOperators

namespace ClockOffer

variable {I M Y Z : Type} [Fintype M] [Fintype Y] [Fintype Z]

/-- A family of probability distributions indexed by the record. -/
structure Law (p : I → Y → ℝ) : Prop where
  nonneg : ∀ i y, 0 ≤ p i y
  total : ∀ i, ∑ y, p i y = 1

/-- No dependence on the record is permitted at this stage. -/
structure Front (M Y : Type) [Fintype Y] where
  stop : M → Y → ℝ
  ask : M → ℝ
  stop_nn : ∀ m y, 0 ≤ stop m y
  ask_nn : ∀ m, 0 ≤ ask m
  budget : ∀ m, (∑ y, stop m y) + ask m = 1

/-- The last kernel is conditional on having asked. -/
structure Rule (I M Y : Type) [Fintype Y] extends Front M Y where
  resume : M → I → Y → ℝ
  valid : ∀ m, Law (resume m)

variable {w : I → M → ℝ} {p : I → Y → ℝ}

def Front.free (a : Front M Y) (w : I → M → ℝ) (i : I) (y : Y) :=
  ∑ m, w i m * a.stop m y

def Front.cost (a : Front M Y) (w : I → M → ℝ) (i : I) :=
  ∑ m, w i m * a.ask m

def Rule.paid (k : Rule I M Y) (w : I → M → ℝ) (i : I) (y : Y) :=
  ∑ m, w i m * (k.ask m * k.resume m i y)

def Exact (w : I → M → ℝ) (p : I → Y → ℝ) (k : Rule I M Y) : Prop :=
  ∀ i y, k.free w i y + k.paid w i y = p i y

lemma Front.free_nn (a : Front M Y) (hw : Law w) (i : I) (y : Y) :
    0 ≤ a.free w i y :=
  Finset.sum_nonneg fun m _ => mul_nonneg (hw.nonneg i m) (a.stop_nn m y)

lemma Front.cost_nn (a : Front M Y) (hw : Law w) (i : I) : 0 ≤ a.cost w i :=
  Finset.sum_nonneg fun m _ => mul_nonneg (hw.nonneg i m) (a.ask_nn m)

lemma Rule.paid_nn (k : Rule I M Y) (hw : Law w) (i : I) (y : Y) :
    0 ≤ k.paid w i y :=
  Finset.sum_nonneg fun m _ =>
    mul_nonneg (hw.nonneg i m) (mul_nonneg (k.ask_nn m) ((k.valid m).nonneg i y))

lemma Front.balance (a : Front M Y) (hw : Law w) (i : I) :
    (∑ y, a.free w i y) + a.cost w i = 1 := by
  unfold free cost
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, ← mul_add, a.budget, mul_one]
  exact hw.total i

lemma Rule.paid_total (k : Rule I M Y) (w : I → M → ℝ) (i : I) :
    ∑ y, k.paid w i y = k.cost w i := by
  unfold paid Front.cost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum, ← Finset.mul_sum, (k.valid m).total, mul_one]

lemma Rule.paid_event_le (k : Rule I M Y) (hw : Law w) (s : Finset Y) (i : I) :
    ∑ y ∈ s, k.paid w i y ≤ k.cost w i := by
  rw [← k.paid_total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    fun y _ _ => k.paid_nn hw i y

/-! ## Completion after a read, including a zero-cost row -/

def Fits (a : Front M Y) (w : I → M → ℝ) (p : I → Y → ℝ) : Prop :=
  ∀ i y, a.free w i y ≤ p i y

lemma Front.remainder (a : Front M Y) (hw : Law w) (hp : Law p) (i : I) :
    ∑ y, (p i y - a.free w i y) = a.cost w i := by
  rw [Finset.sum_sub_distrib, hp.total]
  linarith only [a.balance hw i]

open Classical in
noncomputable def Front.rest (a : Front M Y) (w : I → M → ℝ) (p : I → Y → ℝ)
    (i : I) (y : Y) : ℝ :=
  if a.cost w i = 0 then p i y else (p i y - a.free w i y) / a.cost w i

noncomputable def Front.finish (a : Front M Y) (hw : Law w) (hp : Law p)
    (hf : Fits a w p) : Rule I M Y where
  toFront := a
  resume := fun _ => a.rest w p
  valid := by
    intro _
    constructor
    · intro i y
      change 0 ≤ a.rest w p i y
      unfold rest
      split
      · exact hp.nonneg i y
      · exact div_nonneg (sub_nonneg.mpr (hf i y)) (a.cost_nn hw i)
    · intro i
      by_cases h : a.cost w i = 0
      · simp [rest, h, hp.total]
      · simp only [rest, if_neg h, ← Finset.sum_div, a.remainder hw hp, div_self h]

theorem Front.finish_paid (a : Front M Y) (hw : Law w) (hp : Law p)
    (hf : Fits a w p) (i : I) (y : Y) :
    (a.finish hw hp hf).paid w i y = p i y - a.free w i y := by
  change (∑ m, w i m * (a.ask m * a.rest w p i y)) = _
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  change a.cost w i * a.rest w p i y = _
  unfold rest
  split
  · rename_i h
    rw [h, zero_mul]
    refine le_antisymm (sub_nonneg.mpr (hf i y)) ?_
    rw [← h, ← a.remainder hw hp]
    exact Finset.single_le_sum (f := fun z => p i z - a.free w i z)
      (fun z _ => sub_nonneg.mpr (hf i z)) (Finset.mem_univ y)
  · rename_i h
    exact mul_div_cancel₀ _ h

theorem Front.finish_exact (a : Front M Y) (hw : Law w) (hp : Law p)
    (hf : Fits a w p) : Exact w p (a.finish hw hp hf) := by
  intro i y
  rw [a.finish_paid]
  change a.free w i y + (p i y - a.free w i y) = _
  ring

theorem Front.completable (a : Front M Y) (hw : Law w) (hp : Law p) :
    (∃ k : Rule I M Y, k.toFront = a ∧ Exact w p k) ↔ Fits a w p := by
  constructor
  · rintro ⟨k, rfl, he⟩ i y
    rw [← he i y]
    exact le_add_of_nonneg_right (k.paid_nn hw i y)
  · intro h
    exact ⟨a.finish hw hp h, rfl, a.finish_exact hw hp h⟩

/-! ## The price forced by an event of answers -/

lemma Front.stop_mass (a : Front M Y) (m : M) (s : Finset Y) :
    0 ≤ ∑ y ∈ s, a.stop m y ∧ ∑ y ∈ s, a.stop m y ≤ 1 := by
  refine ⟨Finset.sum_nonneg (fun y _ => a.stop_nn m y), ?_⟩
  have h : (∑ y ∈ s, a.stop m y) ≤ ∑ y, a.stop m y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun y _ _ => a.stop_nn m y
  exact h.trans ((le_add_of_nonneg_right (a.ask_nn m)).trans_eq (a.budget m))

lemma weighted_part (x t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    x * t ≤ max x 0 := by
  calc
    x * t ≤ max x 0 * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1
    _ ≤ max x 0 := mul_le_of_le_one_right (le_max_right _ _) ht.2

theorem Front.gap (a : Front M Y) (w : I → M → ℝ) (s : Finset Y)
    (i j : I) (c : ℝ) :
    (∑ y ∈ s, a.free w i y) - c * (∑ y ∈ s, a.free w j y) ≤
      ∑ m, max (w i m - c * w j m) 0 := by
  unfold free
  rw [Finset.sum_comm, Finset.sum_comm (s := s), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro m _
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, ← sub_mul]
  exact weighted_part _ _ (a.stop_mass m s)

/-- Any record pair, event and nonnegative multiplier give a lower bound.
The two examples use different events and different multipliers. -/
theorem event_bound {k : Rule I M Y} (hw : Law w) (he : Exact w p k)
    (s : Finset Y) (i j : I) {c : ℝ} (hc : 0 ≤ c) :
    (∑ y ∈ s, p i y) - c * (∑ y ∈ s, p j y) -
      (∑ m, max (w i m - c * w j m) 0) ≤ k.cost w i := by
  unfold Exact at he
  simp_rw [← he, Finset.sum_add_distrib]
  have hj := mul_nonneg hc (Finset.sum_nonneg (s := s) (fun y _ => k.paid_nn hw j y))
  linarith only [k.toFront.gap w s i j c, k.paid_event_le hw s i, hj]

/-! ## What can be simulated from an answer? -/

/-- A single stochastic kernel, with no record argument. -/
def Simulates {O : Type} [Fintype O] (p : I → Y → ℝ) (joint : I → Y → O → ℝ) : Prop :=
  ∃ draw : Y → O → ℝ, Law draw ∧ ∀ i y o, joint i y o = p i y * draw y o

/-- On common support a simulated observation impossible in one row
is impossible in every row at the same answer. -/
theorem Simulates.transfer_zero {O : Type} [Fintype O] {joint : I → Y → O → ℝ}
    (hs : Simulates p joint) {i : I} {y : Y} {o : O}
    (hi : 0 < p i y) (hz : joint i y o = 0) (j : I) : joint j y o = 0 := by
  obtain ⟨d, _, hd⟩ := hs
  rw [hd] at hz
  rw [hd, (mul_eq_zero.mp hz).resolve_left hi.ne', mul_zero]

section Transcript

variable [Fintype I] [DecidableEq I]

/-- The request is visible exactly when the second component is 'some'.
Its value then contains the actual reply. -/
def Rule.transcript (k : Rule I M Y) (w : I → M → ℝ) (i : I) (y : Y)
    (t : M × Option I) : ℝ :=
  w i t.1 * match t.2 with
    | none => k.stop t.1 y
    | some b => if b = i then k.ask t.1 * k.resume t.1 i y else 0

theorem Rule.transcript_total (k : Rule I M Y) (w : I → M → ℝ) (i : I) (y : Y) :
    ∑ t, k.transcript w i y t = k.free w i y + k.paid w i y := by
  rw [Fintype.sum_prod_type]
  unfold Front.free paid
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.sum_option]
  simp [transcript, mul_ite]

/-- A visible truthful reply is incompatible with a positive read bill
whenever every answer is possible on an alternative record. -/
theorem transcript_zero_cost {k : Rule I M Y}
    (hs : Simulates p (k.transcript w)) (i j : I) (hne : i ≠ j)
    (hp : ∀ y, 0 < p j y) : k.cost w i = 0 := by
  rw [← k.paid_total]
  apply Finset.sum_eq_zero
  intro y _
  apply Finset.sum_eq_zero
  intro m _
  have hz : k.transcript w j y (m, some i) = 0 := by simp [Rule.transcript, hne]
  simpa [Rule.transcript] using hs.transfer_zero (hp y) hz i

end Transcript

/-- False is one tick, true is two ticks. No padding. -/
def Rule.time (k : Rule I M Y) (w : I → M → ℝ) (i : I) (y : Y) (b : Bool) :=
  if b then k.paid w i y else k.free w i y

/-- Simulating the two ticks is equivalent to exactness and a common
fraction of one-tick answers, with no division by answer probabilities. -/
theorem clock_iff (k : Rule I M Y) (w : I → M → ℝ) (p : I → Y → ℝ) :
    Simulates p (k.time w) ↔ Exact w p k ∧
      ∃ f : Y → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧
        ∀ i y, k.free w i y = p i y * f y := by
  constructor
  · rintro ⟨d, hd, h⟩
    have total (y : Y) : d y false + d y true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using hd.total y
    refine ⟨?_, fun y => d y false, fun y => ⟨hd.nonneg y false, ?_⟩, fun i y => h i y false⟩
    · intro i y
      change k.time w i y false + k.time w i y true = _
      rw [h, h, ← mul_add, total, mul_one]
    · linarith only [total y, hd.nonneg y true]
  · rintro ⟨he, f, hf, h⟩
    refine ⟨fun y b => if b then 1 - f y else f y, ⟨?_, ?_⟩, ?_⟩
    · intro y b
      cases b
      · exact (hf y).1
      · exact sub_nonneg.mpr (hf y).2
    · intro y
      simp [Fintype.sum_bool]
    · intro i y b
      cases b
      · exact h i y
      · change k.paid w i y = p i y * (1 - f y)
        linarith only [he i y, h i y]

theorem Front.ratio (a : Front M Y) (i j : I) (c : ℝ)
    (h : ∀ m, w i m ≤ c * w j m) (y : Y) :
    a.free w i y ≤ c * a.free w j y := by
  unfold free
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h m) (a.stop_nn m y)

/-- A common clock excludes every free delivery of an answer whose
likelihood ratio exceeds that of every device message. -/
theorem clock_excludes {k : Rule I M Y} (hs : Simulates p (k.time w))
    (i j : I) (c : ℝ) (h : ∀ m, w i m ≤ c * w j m)
    (y : Y) (hy : c * p j y < p i y) (l : I) : k.free w l y = 0 := by
  obtain ⟨_, f, hf, he⟩ := (clock_iff _ _ _).mp hs
  have hr := k.toFront.ratio i j c h y
  rw [he, he, ← mul_assoc] at hr
  have hz : f y = 0 := by
    by_contra hne
    exact (not_lt_of_ge hr) (mul_lt_mul_of_pos_right hy (lt_of_le_of_ne (hf y).1 (Ne.symm hne)))
  rw [he, hz, mul_zero]

/-! ## Independent draws and forgetting a final coordinate -/

def product (p : I → Y → ℝ) (q : I → Z → ℝ) (i : I) (u : Y × Z) :=
  p i u.1 * q i u.2

theorem Law.product {q : I → Z → ℝ} (hp : Law p) (hq : Law q) :
    Law (ClockOffer.product p q) := by
  constructor
  · exact fun i u => mul_nonneg (hp.nonneg i u.1) (hq.nonneg i u.2)
  · intro i
    simp only [Fintype.sum_prod_type, ClockOffer.product, ← Finset.mul_sum, hq.total,
      mul_one, hp.total]

/-- The product is on ordered strings. Each conditional draw uses a fresh coin. -/
theorem product_events (p : I → Y → ℝ) (q : I → Z → ℝ) (i : I)
    (s : Finset Y) (t : Finset Z) :
    (∑ y ∈ s, ∑ z ∈ t, product p q i (y, z)) =
      (∑ y ∈ s, p i y) * (∑ z ∈ t, q i z) := by
  simp only [product, ← Finset.mul_sum, Finset.sum_mul]

def dropLast (f : I → Y × Z → ℝ) (i : I) (y : Y) := ∑ z, f i (y, z)

lemma drop_product (p : I → Y → ℝ) {q : I → Z → ℝ} (hq : Law q) :
    dropLast (product p q) = p := by
  funext i y
  simp only [dropLast, product, ← Finset.mul_sum, hq.total, mul_one]

/-- Apply the erasure to both ways of answering, leaving the request
decision and message channel untouched. -/
def Rule.prefix (k : Rule I M (Y × Z)) : Rule I M Y where
  stop := dropLast k.stop
  ask := k.ask
  stop_nn := fun m y => Finset.sum_nonneg fun z _ => k.stop_nn m (y, z)
  ask_nn := k.ask_nn
  budget := by
    intro m
    simpa only [Fintype.sum_prod_type, dropLast] using k.budget m
  resume := fun m => dropLast (k.resume m)
  valid := by
    intro m
    constructor
    · exact fun i y => Finset.sum_nonneg fun z _ => (k.valid m).nonneg i (y, z)
    · intro i
      simpa only [Fintype.sum_prod_type, dropLast] using (k.valid m).total i

lemma Rule.prefix_cost (k : Rule I M (Y × Z)) (w : I → M → ℝ) (i : I) :
    k.prefix.cost w i = k.cost w i := rfl

lemma Rule.prefix_free (k : Rule I M (Y × Z)) (w : I → M → ℝ) (i : I) (y : Y) :
    k.prefix.free w i y = ∑ z, k.free w i (y, z) := by
  change (∑ m, w i m * (∑ z, k.stop m (y, z))) = _
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma Rule.prefix_paid (k : Rule I M (Y × Z)) (w : I → M → ℝ) (i : I) (y : Y) :
    k.prefix.paid w i y = ∑ z, k.paid w i (y, z) := by
  change (∑ m, w i m * (k.ask m * (∑ z, k.resume m i (y, z)))) = _
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem Rule.prefix_time (k : Rule I M (Y × Z)) (w : I → M → ℝ)
    (i : I) (y : Y) (b : Bool) :
    k.prefix.time w i y b = ∑ z, k.time w i (y, z) b := by
  cases b
  · exact k.prefix_free w i y
  · exact k.prefix_paid w i y

theorem Exact.prefix {k : Rule I M (Y × Z)} {q : I → Z → ℝ}
    (he : Exact w (product p q) k) (hq : Law q) : Exact w p k.prefix := by
  intro i y
  rw [k.prefix_free, k.prefix_paid, ← Finset.sum_add_distrib]
  unfold Exact at he
  simp_rw [he]
  exact congrFun (congrFun (drop_product p hq) i) y

/-- When the one-tick fraction already depends only on the prefix,
the same fraction simulates both displays. This sufficient condition
is used only for the construction, never assumed in the lower bound. -/
theorem clocks_from_prefix {k : Rule I M (Y × Z)} {q : I → Z → ℝ}
    (he : Exact w (product p q) k) (hq : Law q)
    (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (h : ∀ i u, k.free w i u = product p q i u * f u.1) :
    Simulates (product p q) (k.time w) ∧ Simulates p (k.prefix.time w) := by
  constructor
  · exact (clock_iff ..).mpr ⟨he, fun u => f u.1, fun u => hf u.1, h⟩
  · refine (clock_iff ..).mpr ⟨he.prefix hq, f, hf, ?_⟩
    intro i y
    rw [k.prefix_free]
    simp_rw [h, ← Finset.sum_mul]
    change dropLast (product p q) i y * f y = _
    rw [drop_product p hq]

/-! ## The device and the fair public first bit -/

abbrev Msg := Option Bool
abbrev Pair := Bool × Bool
abbrev Triple := Pair × Bool
abbrev Policy (Y : Type) [Fintype Y] := Bool → Rule Bool Msg Y
abbrev Target (Y : Type) := Bool → Bool → Y → ℝ

def device (i : Bool) : Msg → ℝ
  | none => 1 / 2
  | some b => if b = i then 1 / 3 else 1 / 6

theorem device_law : Law device := by
  constructor
  · rintro i (_ | b)
    · norm_num [device]
    · cases i <;> cases b <;> norm_num [device]
  · intro i
    cases i <;> norm_num [device, Fintype.sum_option, Fintype.sum_bool]

def bit (h i b : Bool) : ℝ :=
  if h then (if b = i then 2 / 3 else 1 / 3) else 1 / 2

def pair (h : Bool) := product (bit h) (bit h)
def triple (h : Bool) := product (pair h) (bit h)

theorem bit_law (h : Bool) : Law (bit h) := by
  constructor
  · intro i b
    cases h <;> cases i <;> cases b <;> norm_num [bit]
  · intro i
    cases h <;> cases i <;> norm_num [Fintype.sum_bool, bit]

theorem pair_law (h : Bool) : Law (pair h) := (bit_law h).product (bit_law h)
theorem triple_law (h : Bool) : Law (triple h) := (pair_law h).product (bit_law h)

theorem bit_pos (h i b : Bool) : 0 < bit h i b := by
  cases h <;> cases i <;> cases b <;> norm_num [bit]

theorem pair_pos (h i : Bool) (y : Pair) : 0 < pair h i y :=
  mul_pos (bit_pos h i y.1) (bit_pos h i y.2)

theorem triple_pos (h i : Bool) (y : Triple) : 0 < triple h i y :=
  mul_pos (pair_pos h i y.1) (bit_pos h i y.2)

def Answers (t : Target Y) (k : Policy Y) : Prop :=
  ∀ h, Exact device (t h) (k h)

def bill (k : Policy Y) (i : Bool) :=
  ((k false).cost device i + (k true).cost device i) / 2

/-- The two lower bounds are per record. A single policy attains both. -/
def Optimum (ok : Policy Y → Prop) (v : ℝ) : Prop :=
  (∀ k, ok k → ∀ i, v ≤ bill k i) ∧
  ∃ k, ok k ∧ ∀ i, bill k i = v

def publicAnswer (t : Target Y) (i : Bool) (a : Bool × Y) :=
  (1 / 2 : ℝ) * t a.1 i a.2

theorem public_law {t : Target Y} (ht : ∀ h, Law (t h)) : Law (publicAnswer t) := by
  constructor
  · exact fun i a => mul_nonneg (by norm_num) ((ht a.1).nonneg i a.2)
  · intro i
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [publicAnswer, ← Finset.mul_sum, (ht true).total, (ht false).total]
    norm_num

theorem answers_iff (t : Target Y) (k : Policy Y) :
    Answers t k ↔ ∀ i (a : Bool × Y),
      (1 / 2 : ℝ) * ((k a.1).free device i a.2 + (k a.1).paid device i a.2) =
        publicAnswer t i a := by
  constructor
  · intro he i a
    rw [he a.1]
    rfl
  · intro he h i y
    exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) (he i (h, y))

/-- Conditional simulators for both values of H amount to one simulator
that sees the public answer (H, string), including H. -/
theorem public_simulation_iff {O : Type} [Fintype O] (t : Target Y)
    (g : Bool → Bool → Y → O → ℝ) :
    Simulates (publicAnswer t) (fun i a o => (1 / 2 : ℝ) * g a.1 i a.2 o) ↔
      ∀ h, Simulates (t h) (g h) := by
  constructor
  · rintro ⟨d, hd, he⟩ h
    refine ⟨fun y => d (h, y), ⟨fun y => hd.nonneg (h, y), fun y => hd.total (h, y)⟩, ?_⟩
    intro i y o
    apply mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [← mul_assoc]
    exact he i (h, y) o
  · intro hs
    unfold Simulates at hs
    choose d hd using hs
    refine ⟨fun a => d a.1 a.2, ⟨fun a => (hd a.1).1.nonneg a.2,
      fun a => (hd a.1).1.total a.2⟩, ?_⟩
    intro i a o
    simp only [publicAnswer, (hd a.1).2, mul_assoc]

lemma half_bound {k : Policy Y} {v : ℝ} (i : Bool)
    (h : v ≤ (k true).cost device i) : v / 2 ≤ bill k i := by
  unfold bill
  linarith only [h, (k false).toFront.cost_nn device_law i]

/-- This branch does not require the device or the record. -/
def idle {p : Bool → Y → ℝ} (hp : Law p) : Rule Bool Msg Y where
  stop := fun _ => p false
  ask := fun _ => 0
  stop_nn := fun _ => hp.nonneg false
  ask_nn := fun _ => le_rfl
  budget := fun _ => by rw [add_zero]; exact hp.total false
  resume := fun _ => p
  valid := fun _ => hp

lemma idle_free {p : Bool → Y → ℝ} (hp : Law p) (i : Bool) (y : Y) :
    (idle hp).free device i y = p false y := by
  change (∑ m, device i m * p false y) = _
  rw [← Finset.sum_mul, device_law.total, one_mul]

lemma idle_exact {p : Bool → Y → ℝ} (hp : Law p) (hi : ∀ i y, p false y = p i y) :
    Exact device p (idle hp) := by
  intro i y
  rw [idle_free, hi i]
  simp [Rule.paid, idle]

def joinBranches {t : Target Y} (ht : ∀ h, Law (t h)) (k : Rule Bool Msg Y) : Policy Y
  | false => idle (ht false)
  | true => k

theorem join_exact {t : Target Y} (ht : ∀ h, Law (t h)) {k : Rule Bool Msg Y}
    (hi : ∀ i y, t false false y = t false i y) (he : Exact device (t true) k) :
    Answers t (joinBranches ht k) := by
  rintro (_ | _)
  · exact idle_exact (ht false) hi
  · exact he

theorem join_bill {t : Target Y} (ht : ∀ h, Law (t h)) (k : Rule Bool Msg Y) (i : Bool) :
    bill (joinBranches ht k) i = k.cost device i / 2 := by
  simp [bill, joinBranches, Front.cost, idle]

/-! ## Answer alone: two and three tosses -/

def majorityEvent (i : Bool) : Finset Triple :=
  {((i, i), i), ((i, i), !i), ((i, !i), i), ((!i, i), i)}

theorem pair_bound {k : Policy Pair} (he : Answers pair k) (i : Bool) :
    1 / 9 ≤ bill k i := by
  have h := event_bound device_law (he true) {(i, i)} i (!i) (by norm_num : (0 : ℝ) ≤ 2)
  have b : 2 / 9 ≤ (k true).cost device i := by
    cases i <;> norm_num [device, Fintype.sum_option, Fintype.sum_bool, pair, product, bit,
      max_def] at h ⊢ <;> exact h
  linarith only [half_bound i b]

theorem triple_bound {k : Policy Triple} (he : Answers triple k) (i : Bool) :
    17 / 108 ≤ bill k i := by
  have h := event_bound device_law (he true) (majorityEvent i) i (!i)
    (by norm_num : (0 : ℝ) ≤ 1)
  have b : 17 / 54 ≤ (k true).cost device i := by
    cases i <;> norm_num [device, Fintype.sum_option, Fintype.sum_bool, majorityEvent,
      triple, pair, product, bit, max_def] at h ⊢ <;> exact h
  linarith only [half_bound i b]

/-- For 01 or 10 each nonblank message supplies half the remaining third.
A blank supplies five eighteenths for each and asks with probability 4/9. -/
def pairFront : Front Msg Pair where
  stop := fun m y => if y.1 = y.2 then (if m = some y.1 then 2 / 3 else 0)
    else if m = none then 5 / 18 else 1 / 6
  ask := fun m => if m = none then 4 / 9 else 0
  stop_nn := by
    intro m y
    dsimp only
    split_ifs <;> norm_num
  ask_nn := by
    intro m
    dsimp only
    split <;> norm_num
  budget := by
    rintro (_ | (_ | _)) <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

def pairDue (i : Bool) (y : Pair) : ℝ := if y = (i, i) then 12 / 54 else 0

theorem pair_quotas (i : Bool) (y : Pair) :
    pairFront.free device i y + pairDue i y = pair true i y := by
  rcases y with ⟨a, b⟩
  cases i <;> cases a <;> cases b <;>
    norm_num [Front.free, pairFront, device, Fintype.sum_option, Fintype.sum_bool,
      pair, product, bit, pairDue]

def unanimous (y : Triple) := y.1.1 = y.1.2 ∧ y.1.2 = y.2

instance (y : Triple) : Decidable (unanimous y) := by
  unfold unanimous
  infer_instance

def majority (y : Triple) := if y.1.1 = y.1.2 then y.1.1 else y.2

/-- The odd position is uniform among three positions on a nonblank message. -/
def tripleFront : Front Msg Triple where
  stop := fun m y => if m = none then
      (if unanimous y then 2 / 27 else 1 / 27)
    else if ¬unanimous y ∧ m = some (majority y) then 1 / 3 else 0
  ask := fun m => if m = none then 17 / 27 else 0
  stop_nn := by
    intro m y
    dsimp only
    split_ifs <;> norm_num
  ask_nn := by
    intro m
    dsimp only
    split <;> norm_num
  budget := by
    rintro (_ | (_ | _)) <;>
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, unanimous, majority]

def tripleDue (i : Bool) (y : Triple) : ℝ :=
  if majority y = i then (if unanimous y then 14 / 54 else 1 / 54) else 0

theorem triple_quotas (i : Bool) (y : Triple) :
    tripleFront.free device i y + tripleDue i y = triple true i y := by
  rcases y with ⟨⟨a, b⟩, c⟩
  cases i <;> cases a <;> cases b <;> cases c <;>
    norm_num [Front.free, tripleFront, device, Fintype.sum_option, Fintype.sum_bool,
      triple, pair, product, bit, tripleDue, unanimous, majority]

lemma pair_fits : Fits pairFront device (pair true) := by
  intro i y
  rw [← pair_quotas]
  apply le_add_of_nonneg_right
  unfold pairDue
  split <;> norm_num

lemma triple_fits : Fits tripleFront device (triple true) := by
  intro i y
  rw [← triple_quotas]
  apply le_add_of_nonneg_right
  unfold tripleDue
  split_ifs <;> norm_num

def pairRule := pairFront.finish device_law (pair_law true) pair_fits
def tripleRule := tripleFront.finish device_law (triple_law true) triple_fits

lemma pair_cost (i : Bool) : pairRule.cost device i = 12 / 54 := by
  change pairFront.cost device i = _
  cases i <;> norm_num [Front.cost, device, pairFront, Fintype.sum_option, Fintype.sum_bool]

lemma triple_cost (i : Bool) : tripleRule.cost device i = 17 / 54 := by
  change tripleFront.cost device i = _
  cases i <;> norm_num [Front.cost, device, tripleFront, Fintype.sum_option, Fintype.sum_bool]

/-- Recover the conditional continuation from a per-string ticket identity. -/
theorem Front.resume_quota (a : Front M Y) (hw : Law w) (hp : Law p)
    (hf : Fits a w p) (m : M) (i : I) (y : Y) {r c : ℝ}
    (hr : a.free w i y + r = p i y) (hc : a.cost w i = c) (hpos : 0 < c) :
    (a.finish hw hp hf).resume m i y = r / c := by
  change a.rest w p i y = _
  have hz : p i y - a.free w i y = r := by linarith only [hr]
  simp [rest, hc, hpos.ne', hz]

theorem pair_resume (i : Bool) (y : Pair) :
    pairRule.resume none i y = if y = (i, i) then 1 else 0 := by
  unfold pairRule
  rw [Front.resume_quota _ _ _ _ _ _ _ (pair_quotas i y) (pair_cost i) (by norm_num)]
  unfold pairDue
  split <;> norm_num

theorem triple_resume (i : Bool) (y : Triple) :
    tripleRule.resume none i y =
      if majority y = i then (if unanimous y then 14 / 17 else 1 / 17) else 0 := by
  unfold tripleRule
  rw [Front.resume_quota _ _ _ _ _ _ _ (triple_quotas i y) (triple_cost i) (by norm_num)]
  unfold tripleDue
  split_ifs <;> norm_num

theorem pair_optimum : Optimum (Answers pair) (1 / 9) := by
  refine ⟨fun _ h => pair_bound h, joinBranches pair_law pairRule, ?_, ?_⟩
  · exact join_exact pair_law (fun _ _ => rfl) (pairFront.finish_exact _ _ pair_fits)
  · intro i
    rw [join_bill, pair_cost]
    norm_num

theorem triple_optimum : Optimum (Answers triple) (17 / 108) := by
  refine ⟨fun _ h => triple_bound h, joinBranches triple_law tripleRule, ?_, ?_⟩
  · exact join_exact triple_law (fun _ _ => rfl) (tripleFront.finish_exact _ _ triple_fits)
  · intro i
    rw [join_bill, triple_cost]
    norm_num

/-! ## Whole conversation -/

def Conversation (t : Target Y) (k : Policy Y) : Prop :=
  ∀ h, Simulates (t h) ((k h).transcript device)

theorem Conversation.answers {t : Target Y} {k : Policy Y}
    (hs : Conversation t k) : Answers t k := by
  intro h i y
  obtain ⟨d, hd, he⟩ := hs h
  rw [← Rule.transcript_total]
  simp_rw [he, ← Finset.mul_sum, hd.total, mul_one]

theorem Conversation.zero_bill {t : Target Y} {k : Policy Y}
    (hs : Conversation t k) (hp : ∀ h i y, 0 < t h i y) (i : Bool) :
    bill k i = 0 := by
  have hz (h : Bool) : (k h).cost device i = 0 :=
    transcript_zero_cost (hs h) i (!i) (by cases i <;> decide) (hp h (!i))
  rw [bill, hz, hz]
  norm_num

theorem pair_conversation_impossible : ¬ ∃ k, Conversation pair k := by
  rintro ⟨k, hs⟩
  linarith only [pair_bound hs.answers false, hs.zero_bill pair_pos false]

theorem triple_conversation_impossible : ¬ ∃ k, Conversation triple k := by
  rintro ⟨k, hs⟩
  linarith only [triple_bound hs.answers false, hs.zero_bill triple_pos false]

/-! ## Two visible clocks, each simulated from the answer its reader retains -/

def Clocked (t : Target Y) (k : Policy Y) : Prop :=
  ∀ h, Simulates (t h) ((k h).time device)

theorem Clocked.answers {t : Target Y} {k : Policy Y} (hs : Clocked t k) :
    Answers t k := fun h => ((clock_iff ..).mp (hs h)).1

def cut (k : Policy Triple) : Policy Pair := fun h => (k h).prefix

def BothClocks (k : Policy Triple) : Prop := Clocked triple k ∧ Clocked pair (cut k)

theorem cut_answers {k : Policy Triple} (he : Answers triple k) : Answers pair (cut k) :=
  fun h => Exact.prefix (p := pair h) (he h) (bit_law h)

theorem cut_bill (k : Policy Triple) (i : Bool) : bill (cut k) i = bill k i := rfl

lemma device_ratio (b : Bool) (m : Msg) : device b m ≤ 2 * device (!b) m := by
  rcases m with _ | x
  · norm_num [device]
  · cases b <;> cases x <;> norm_num [device]

theorem diagonal_paid {k : Policy Pair} (hs : Clocked pair k) (i b : Bool) :
    (k true).paid device i (b, b) = pair true i (b, b) := by
  have h : 2 * pair true (!b) (b, b) < pair true b (b, b) := by
    cases b <;> norm_num [pair, product, bit]
  have hz := clock_excludes (hs true) b (!b) 2 (device_ratio b) (b, b) h i
  simpa only [hz, zero_add] using hs.answers true i (b, b)

theorem pair_clock_bound {k : Policy Pair} (hs : Clocked pair k) (i : Bool) :
    5 / 18 ≤ bill k i := by
  have h := (k true).paid_event_le device_law {(false, false), (true, true)} i
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
      diagonal_paid hs, diagonal_paid hs] at h
  have b : 5 / 9 ≤ (k true).cost device i := by
    cases i <;> norm_num [pair, product, bit] at h ⊢ <;> exact h
  linarith only [half_bound i b]

/-- The projected clock alone already forces the bound. -/
theorem prefix_clock_bound {k : Policy Triple} (hs : Clocked pair (cut k)) (i : Bool) :
    5 / 18 ≤ bill k i := by
  rw [← cut_bill]
  exact pair_clock_bound hs i

/-- This obstruction does not assume any particular three-toss optimizer. -/
theorem quarter_cannot_project {k : Policy Triple} {i : Bool} (hc : bill k i ≤ 1 / 4) :
    ¬ Clocked pair (cut k) := by
  intro hs
  linarith only [prefix_clock_bound hs i, hc]

/-! ## Meeting the bound without reading on a mixed prefix -/

/-- On a bit message use each mixed prefix with probability 4/9,
appending that message. Ask on the remaining ninth and on every blank. -/
def prefixFront : Front Msg Triple where
  stop := fun m y => if y.1.1 ≠ y.1.2 ∧ m = some y.2 then 4 / 9 else 0
  ask := fun m => if m = none then 1 else 1 / 9
  stop_nn := by
    intro m y
    dsimp only
    split <;> norm_num
  ask_nn := by
    intro m
    dsimp only
    split <;> norm_num
  budget := by
    rintro (_ | (_ | _)) <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

def quick (y : Pair) : ℝ := if y.1 = y.2 then 0 else 1

lemma quick_range (y : Pair) : 0 ≤ quick y ∧ quick y ≤ 1 := by
  unfold quick
  split <;> norm_num

lemma device_bit (i b : Bool) : device i (some b) = bit true i b / 2 := by
  cases i <;> cases b <;> norm_num [device, bit]

lemma mixed_pair (i : Bool) (y : Pair) (h : y.1 ≠ y.2) : pair true i y = 2 / 9 := by
  rcases y with ⟨a, b⟩
  cases a <;> cases b <;> cases i <;> norm_num [pair, product, bit] at h ⊢

/-- Appending the message fills *every* mixed-prefix quota exactly. -/
theorem prefix_free (i : Bool) (u : Triple) :
    prefixFront.free device i u = triple true i u * quick u.1 := by
  by_cases h : u.1.1 = u.1.2
  · simp [Front.free, prefixFront, quick, h]
  · have he : prefixFront.free device i u = device i (some u.2) * (4 / 9) := by
      simp [Front.free, prefixFront, h, mul_ite]
    rw [he, device_bit]
    change bit true i u.2 / 2 * (4 / 9) = pair true i u.1 * bit true i u.2 * quick u.1
    rw [mixed_pair i u.1 h, quick, if_neg h]
    ring

lemma prefix_fits : Fits prefixFront device (triple true) := by
  intro i u
  rw [prefix_free]
  exact mul_le_of_le_one_right ((triple_law true).nonneg i u) (quick_range u.1).2

def prefixRule := prefixFront.finish device_law (triple_law true) prefix_fits

lemma prefix_cost (i : Bool) : prefixRule.cost device i = 5 / 9 := by
  change prefixFront.cost device i = _
  cases i <;> norm_num [Front.cost, device, prefixFront, Fintype.sum_option, Fintype.sum_bool]

theorem prefix_paid (i : Bool) (u : Triple) :
    prefixRule.paid device i u = if u.1.1 = u.1.2 then triple true i u else 0 := by
  unfold prefixRule
  rw [Front.finish_paid, prefix_free, quick]
  split <;> ring

/-- Distribution of the first two bits on opening the record. -/
def equalPair (i : Bool) (y : Pair) : ℝ :=
  if y.1 = y.2 then (if y.1 = i then 4 / 5 else 1 / 5) else 0

theorem equalPair_law : Law equalPair := by
  constructor
  · intro i y
    unfold equalPair
    split_ifs <;> norm_num
  · intro i
    cases i <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, equalPair]

lemma equalPair_quota (i : Bool) (y : Pair) :
    pair true i y * quick y + (5 / 9) * equalPair i y = pair true i y := by
  rcases y with ⟨a, b⟩
  cases i <;> cases a <;> cases b <;> norm_num [pair, product, bit, quick, equalPair]

/-- Even conditional on the message and a read, the last bit is a fresh
copy of the biased coin, independent of the equal prefix. -/
theorem prefix_resume (m : Msg) : prefixRule.resume m = product equalPair (bit true) := by
  funext i u
  have hr : prefixFront.free device i u + 5 / 9 * product equalPair (bit true) i u =
      triple true i u := by
    rw [prefix_free]
    unfold triple product
    linarith only [congrArg (fun x : ℝ => x * bit true i u.2) (equalPair_quota i u.1)]
  unfold prefixRule
  rw [Front.resume_quota _ _ _ _ _ _ _ hr (prefix_cost i) (by norm_num)]
  ring

def offer : Policy Triple := joinBranches triple_law prefixRule

theorem offer_clocks : BothClocks offer := by
  have both (h : Bool) : Simulates (triple h) ((offer h).time device) ∧
      Simulates (pair h) ((cut offer h).time device) := by
    cases h
    · apply clocks_from_prefix (p := pair false) (q := bit false)
        (idle_exact (triple_law false) (fun _ _ => rfl)) (bit_law false)
        (fun _ => 1) (fun _ => by norm_num)
      intro i u
      rw [idle_free, mul_one]
      rfl
    · exact clocks_from_prefix (p := pair true)
        (prefixFront.finish_exact device_law (triple_law true) prefix_fits)
        (bit_law true) quick quick_range prefix_free
  exact ⟨fun h => (both h).1, fun h => (both h).2⟩

theorem offer_bill (i : Bool) : bill offer i = 5 / 18 := by
  rw [offer, join_bill, prefix_cost]
  norm_num

theorem both_clocks_optimum : Optimum BothClocks (5 / 18) :=
  ⟨fun _ hs => prefix_clock_bound hs.2, offer, offer_clocks, offer_bill⟩

/-- Projecting the same witness also attains the two-toss clock price. -/
theorem pair_clock_optimum : Optimum (Clocked pair) (5 / 18) :=
  ⟨fun _ hs => pair_clock_bound hs, cut offer, offer_clocks.2,
    fun i => (cut_bill offer i).trans (offer_bill i)⟩

/-! ## Checks on the meaning of the output and on the scope of erasure -/

/-- Independence concerns the delivered bits given H and the record.
There is no conditioning on the message or time in this statement. -/
theorem pair_independent {k : Policy Pair} (he : Answers pair k) (h i : Bool)
    (s t : Finset Bool) :
    (∑ a ∈ s, ∑ b ∈ t, ((k h).free device i (a, b) + (k h).paid device i (a, b))) =
      (∑ a ∈ s, bit h i a) * (∑ b ∈ t, bit h i b) := by
  have e := he h
  unfold Exact at e
  simp_rw [e]
  exact product_events _ _ _ _ _

theorem triple_independent {k : Policy Triple} (he : Answers triple k) (h i : Bool)
    (s t u : Finset Bool) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u,
      ((k h).free device i ((a, b), c) + (k h).paid device i ((a, b), c))) =
      (∑ a ∈ s, bit h i a) * (∑ b ∈ t, bit h i b) * (∑ c ∈ u, bit h i c) := by
  have e := he h
  unfold Exact at e
  simp only [e, triple, product, ← Finset.mul_sum, ← Finset.sum_mul]
  exact congrArg (fun x : ℝ => x * ∑ c ∈ u, bit h i c)
    (product_events (bit h) (bit h) i s t)

/-- Keep positions two and three, still observing the original time. -/
def eraseFirstTime (k : Policy Triple) (h i : Bool) (y : Pair) (b : Bool) :=
  ∑ a, (k h).time device i ((a, y.1), y.2) b

lemma erase_first_mass (i : Bool) :
    eraseFirstTime offer true i (false, false) false =
      triple true i ((true, false), false) := by
  rw [eraseFirstTime, Fintype.sum_bool]
  change prefixFront.free device i ((true, false), false) +
    prefixFront.free device i ((false, false), false) = _
  rw [prefix_free, prefix_free]
  simp [quick]

/-- A guard against silently strengthening the promise. On retaining 00,
the one-tick fraction is 1/3 in row zero and 2/3 in row one. -/
theorem offer_cannot_erase_first :
    ¬ Simulates (pair true) (eraseFirstTime offer true) := by
  rintro ⟨d, _, hd⟩
  have h₀ := hd false (false, false) false
  have h₁ := hd true (false, false) false
  rw [erase_first_mass] at h₀ h₁
  norm_num [triple, pair, product, bit] at h₀ h₁
  linarith only [h₀, h₁]

#print axioms Front.completable
#print axioms event_bound
#print axioms pair_optimum
#print axioms triple_optimum
#print axioms pair_conversation_impossible
#print axioms triple_conversation_impossible
#print axioms pair_clock_optimum
#print axioms quarter_cannot_project
#print axioms both_clocks_optimum
#print axioms Rule.prefix_time
#print axioms pair_resume
#print axioms triple_resume
#print axioms prefix_paid
#print axioms prefix_resume
#print axioms pair_independent
#print axioms triple_independent
#print axioms offer_cannot_erase_first
#print axioms public_simulation_iff

end ClockOffer

end
