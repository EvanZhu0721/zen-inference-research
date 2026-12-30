import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditioning and the cost of an early digit read

A deterministic tree records exactly the questions it asks and their answers.
Under a finite product law, the untouched coordinates retain their joint law
at every such record. A second tree may continue from a fixed first record.
We price its early exits by conditioning on each exit record separately.

All costs and probabilities are real. Counts used in the residue test are natural
numbers. The final estimates retain explicit errors for the primary, digit and
pass calculations.
-/

noncomputable section

namespace GroupEarly

open Finset
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

abbrev World (ι : Type*) := ι → Bool
abbrev Event (ι : Type*) := World ι → Prop
abbrev Payoff (ι : Type*) := World ι → ℝ

/-- The parameter is the probability of a true answer. -/
def coin (b : ℝ) (x : Bool) : ℝ := if x then b else 1 - b

def Interior (p : ι → ℝ) : Prop := ∀ i, 0 < p i ∧ p i < 1

def weight (p : ι → ℝ) (w : World ι) : ℝ := ∏ i, coin (p i) (w i)

def flag (D : Event ι) (w : World ι) : ℝ := if D w then 1 else 0

def total (p : ι → ℝ) (D : Event ι) (f : Payoff ι) : ℝ :=
  ∑ w ∈ univ.filter D, weight p w * f w

def mass (p : ι → ℝ) (D : Event ι) : ℝ := total p D (fun _ => 1)

def mean (p : ι → ℝ) (D : Event ι) (f : Payoff ι) : ℝ :=
  total p D f / mass p D

def prob (p : ι → ℝ) (D F : Event ι) : ℝ := mean p D (flag F)

/-- A cell of a partition, restricted to a given event. -/
def cell {β : Type*} (D : Event ι) (key : World ι → β) (v : World ι) : Event ι :=
  fun w => D w ∧ key w = key v

variable {p : ι → ℝ} {D : Event ι} {f g : Payoff ι} {v : World ι}

theorem coin_pos (hp : Interior p) (i : ι) (x : Bool) : 0 < coin (p i) x := by
  cases x
  · exact sub_pos.mpr (hp i).2
  · exact (hp i).1

theorem weight_pos (hp : Interior p) (w : World ι) : 0 < weight p w :=
  prod_pos fun i _ => coin_pos hp i (w i)

theorem mass_univ (p : ι → ℝ) : mass p (fun _ => True) = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i x => coin (p i) x)
  simpa [mass, total, weight, Fintype.sum_bool, coin] using h.symm

theorem mass_pos (hp : Interior p) (hv : D v) : 0 < mass p D := by
  apply sum_pos
  · exact fun w _ => mul_pos (weight_pos hp w) zero_lt_one
  · exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩

theorem mean_const (hp : Interior p) (hv : D v) (a : ℝ) :
    mean p D (fun _ => a) = a := by
  apply (div_eq_iff (mass_pos hp hv).ne').mpr
  simp [mass, total, mul_sum, mul_comm]

theorem mean_scale (p : ι → ℝ) (D : Event ι) (a : ℝ) (f : Payoff ι) :
    mean p D (fun w => a * f w) = a * mean p D f := by
  unfold mean total
  rw [← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_add (p : ι → ℝ) (D : Event ι) (f g : Payoff ι) :
    mean p D (fun w => f w + g w) = mean p D f + mean p D g := by
  simp only [mean, total, mul_add, sum_add_distrib, add_div]

theorem mean_sub (p : ι → ℝ) (D : Event ι) (f g : Payoff ι) :
    mean p D (fun w => f w - g w) = mean p D f - mean p D g := by
  simp only [mean, total, mul_sub, sum_sub_distrib, sub_div]

theorem mean_mono (hp : Interior p) (hv : D v) (h : ∀ w, D w → f w ≤ g w) :
    mean p D f ≤ mean p D g := by
  apply div_le_div_of_nonneg_right _ (mass_pos hp hv).le
  exact sum_le_sum fun w hw =>
    mul_le_mul_of_nonneg_left (h w (mem_filter.mp hw).2) (weight_pos hp w).le

theorem mean_eq (h : ∀ w, D w → f w = g w) : mean p D f = mean p D g := by
  unfold mean total
  congr 1
  exact sum_congr rfl fun w hw => congrArg _ (h w (mem_filter.mp hw).2)

/-- Compare conditional means by checking every nonempty cell. The key may be
a whole transcript and several cells may end in the same decision. -/
theorem mean_le_of_cells {β : Type*} (hp : Interior p) (hv : D v)
    (key : World ι → β)
    (h : ∀ u, D u → mean p (cell D key u) f ≤ mean p (cell D key u) g) :
    mean p D f ≤ mean p D g := by
  apply div_le_div_of_nonneg_right _ (mass_pos hp hv).le
  let s := univ.filter D
  have hm : ∀ w ∈ s, key w ∈ s.image key := fun _ hw => mem_image_of_mem key hw
  unfold total
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm (fun w => weight p w * g w)]
  apply sum_le_sum
  intro y hy
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
  have hu' : D u := (mem_filter.mp hu).2
  have hpos := mass_pos (D := cell D key u) hp (v := u) ⟨hu', rfl⟩
  have hc := h u hu'
  unfold mean at hc
  replace hc := (div_le_div_right hpos).mp hc
  have he : s.filter (fun w => key w = key u) = univ.filter (cell D key u) := by
    ext w
    simp [s, cell]
  rw [he]
  exact hc

/-! ## What conditioning leaves free -/

def flip (i : ι) (w : World ι) : World ι :=
  fun j => if j = i then !(w i) else w j

@[simp] theorem flip_self (i : ι) (w : World ι) : flip i w i = !(w i) := by
  simp [flip]

theorem flip_other {i j : ι} (w : World ι) (h : j ≠ i) : flip i w j = w j :=
  if_neg h

theorem flip_twice (i : ι) : Function.Involutive (flip i) := by
  intro w
  funext j
  by_cases h : j = i <;> simp [flip, h]

/-- An event leaves a coordinate free if toggling it preserves membership. -/
def Free (D : Event ι) (i : ι) : Prop := ∀ w, D w → D (flip i w)

theorem flip_weight (p : ι → ℝ) (i : ι) (w : World ι) :
    weight p w * coin (p i) (!(w i)) = weight p (flip i w) * coin (p i) (w i) := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j =>
    coin (p j) (flip i w j)) (mem_univ i), flip_self]
  have h : (∏ j ∈ univ.erase i, coin (p j) (flip i w j)) =
      ∏ j ∈ univ.erase i, coin (p j) (w j) := by
    apply prod_congr rfl
    intro j hj
    rw [flip_other w (mem_erase.mp hj).1]
  rw [h]
  ring

/-- Resample a free coordinate at its original bias inside a conditional mean.
The two weights in a pair need not be equal. -/
theorem resample {i : ι} (hi : Free D i) (p : ι → ℝ) (f : Payoff ι) :
    mean p D f = mean p D (fun w =>
      coin (p i) (w i) * f w + coin (p i) (!(w i)) * f (flip i w)) := by
  have hs : mean p D (fun w => coin (p i) (!(w i)) * f (flip i w)) =
      mean p D (fun w => coin (p i) (!(w i)) * f w) := by
    unfold mean total
    congr 1
    rw [sum_filter, sum_filter]
    apply Fintype.sum_bijective (flip i) (flip_twice i).bijective
    intro w
    have he : D (flip i w) ↔ D w :=
      ⟨fun h => (flip_twice i w) ▸ hi _ h, hi w⟩
    simp only [he, flip_self, Bool.not_not, ← mul_assoc, flip_weight p i w]
  rw [mean_add, hs, ← mean_add]
  apply mean_eq
  intro w _
  cases w i <;> simp [coin] <;> ring

/-- The cylinder that fixes the coordinates in a finite set. -/
def agrees (s : Finset ι) (v : World ι) : Event ι :=
  fun w => ∀ i ∈ s, w i = v i

theorem free_split (hp : Interior p) (hv : D v) {i : ι} (hi : Free D i)
    (x : Bool) : prob p D (fun w => w i = x) = coin (p i) x := by
  unfold prob
  rw [resample hi, ← mean_const hp hv (coin (p i) x)]
  apply mean_eq
  intro w _
  cases hx : w i <;> cases x <;> simp [flag, hx]

/-- Full joint factorization for any collection of free coordinates. -/
theorem free_product (hp : Interior p) (hv : D v) (s : Finset ι) (z : World ι)
    (hs : ∀ i ∈ s, Free D i) :
    prob p D (agrees s z) = ∏ i ∈ s, coin (p i) (z i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, ← mean_const hp hv 1]
    apply mean_eq
    intro w _
    simp [flag, agrees]
  | @insert i s hi ih =>
    rw [prod_insert hi, ← ih (fun j hj => hs j (mem_insert_of_mem hj))]
    unfold prob
    rw [resample (hs i (mem_insert_self _ _)) p (flag (agrees (insert i s) z)),
      ← mean_scale]
    apply mean_eq
    intro w _
    have ht : agrees s z (flip i w) ↔ agrees s z w := by
      unfold agrees
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [flip_other w (show j ≠ i from fun e => hi (e ▸ hj))]
    have he (u : World ι) : agrees (insert i s) z u ↔ u i = z i ∧ agrees s z u := by
      simp [agrees]
    cases hw : w i <;> cases hz : z i <;> simp [flag, he, ht, hw, hz]

/-! ## Records of adaptive stopping rules -/

/-- A leaf reports a decision. The two subtrees of a query can stop at
different depths, and can choose different coordinates at every step. -/
inductive Tree (ι : Type*) where
  | stop (decision : Bool)
  | ask (i : ι) (next : Bool → Tree ι)

namespace Tree

def trace : Tree ι → World ι → List (ι × Bool)
  | .stop _, _ => []
  | .ask i next, w => (i, w i) :: (next (w i)).trace w

def reads : Tree ι → World ι → Finset ι
  | .stop _, _ => ∅
  | .ask i next, w => insert i ((next (w i)).reads w)

def result : Tree ι → World ι → Bool
  | .stop decision, _ => decision
  | .ask i next, w => (next (w i)).result w

def history (T : Tree ι) (v : World ι) : Event ι := fun w => T.trace w = T.trace v

theorem trace_iff (T : Tree ι) (v w : World ι) :
    T.trace w = T.trace v ↔ agrees (T.reads v) v w := by
  induction T with
  | stop => simp [trace, reads, agrees]
  | ask i next ih =>
    simp only [trace, List.cons.injEq, Prod.mk.injEq, true_and, reads, agrees,
      forall_mem_insert]
    constructor
    · rintro ⟨he, ht⟩
      rw [he] at ht
      exact ⟨he, (ih (v i)).mp ht⟩
    · rintro ⟨he, hs⟩
      rw [he]
      exact ⟨rfl, (ih (v i)).mpr hs⟩

theorem result_eq (T : Tree ι) {u w : World ι} (h : T.trace w = T.trace u) :
    T.result w = T.result u := by
  induction T with
  | stop => rfl
  | ask i next ih =>
    simp only [trace, List.cons.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨he, ht⟩ := h
    rw [he] at ht
    simp only [result, he, ih _ ht]

theorem history_free (T : Tree ι) {i : ι} (hi : i ∉ T.reads v) :
    Free (T.history v) i := by
  intro w hw
  apply (T.trace_iff v _).mpr
  intro j hj
  rw [flip_other w (show j ≠ i from fun e => hi (e ▸ hj))]
  exact (T.trace_iff v w).mp hw j hj

theorem cell_free (T : Tree ι) {i : ι} (hD : Free D i) (hi : i ∉ T.reads v) :
    Free (cell D T.trace v) i :=
  fun w hw => ⟨hD w hw.1, T.history_free hi w hw.2⟩

/-- Conditioning on an actual record leaves every unqueried subfamily
independent, with the original coordinate biases. -/
theorem conditional_product (T : Tree ι) (hp : Interior p) (v z : World ι)
    (s : Finset ι) (hs : Disjoint s (T.reads v)) :
    prob p (T.history v) (agrees s z) = ∏ i ∈ s, coin (p i) (z i) :=
  free_product hp (v := v) (show T.history v v from rfl) s z
    (fun _ hi => T.history_free (disjoint_left.mp hs hi))

end Tree

/-! ## The residue test and the first early reach -/

def countOnes (P : Finset ι) (w : World ι) : ℕ := ∑ i ∈ P, (w i).toNat

/-- Membership in the designated residues modulo twice the square of the step. -/
def active (P : Finset ι) (t : ℕ) : Event ι :=
  fun w => ∃ k < 2 * t, countOnes P w % (2 * t ^ 2) = k * t

variable {P : Finset ι} {t : ℕ}

theorem active_dvd {w : World ι} (h : active P t w) : t ∣ countOnes P w := by
  obtain ⟨k, _, hk⟩ := h
  apply (Nat.dvd_mod_iff (m := countOnes P w) (n := 2 * t ^ 2)
    (show t ∣ 2 * t ^ 2 from ⟨2 * t, by ring⟩)).mp
  rw [hk]
  exact dvd_mul_left _ _

theorem no_adjacent (ht : 2 ≤ t) {n : ℕ} (h : t ∣ n) : ¬ t ∣ n + 1 := by
  intro hs
  have h1 := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_iff_right h).mpr hs)
  exact (Nat.not_succ_le_self 1) (ht.trans h1)

theorem active_exclusive (ht : 2 ≤ t) {i : ι} (hi : i ∈ P) (w : World ι) :
    ¬ (active P t w ∧ active P t (flip i w)) := by
  rintro ⟨ha, hb⟩
  have h := active_dvd ha
  have k := active_dvd hb
  have he : countOnes P (flip i w) =
      (!(w i)).toNat + ∑ j ∈ P.erase i, (w j).toNat := by
    unfold countOnes
    rw [← add_sum_erase _ _ hi, flip_self]
    congr 1
    exact sum_congr rfl fun j hj => congrArg Bool.toNat (flip_other w (mem_erase.mp hj).1)
  rw [he] at k
  unfold countOnes at h
  rw [← add_sum_erase _ _ hi] at h
  cases hw : w i <;> simp [hw] at h k
  · exact no_adjacent ht h (by rw [add_comm]; exact k)
  · exact no_adjacent ht k (by rw [add_comm]; exact h)

theorem coin_floor (b : ℝ) (x : Bool) : min b (1 - b) ≤ coin b x := by
  cases x
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- For any event with at most one accepting member per free pair, rejection
has conditional probability at least the smaller atom of that coordinate. -/
theorem rejection_floor (hp : Interior p) (hv : D v) {i : ι} (hi : Free D i)
    {A : Event ι} (hex : ∀ w, ¬ (A w ∧ A (flip i w))) :
    min (p i) (1 - p i) ≤ prob p D (fun w => ¬ A w) := by
  unfold prob
  rw [resample hi, ← mean_const hp hv (min (p i) (1 - p i))]
  apply mean_mono hp hv
  intro w _
  by_cases ha : A w
  · have hb : ¬ A (flip i w) := fun h => hex w ⟨ha, h⟩
    simpa [flag, ha, hb] using coin_floor (p i) (!(w i))
  · have hn : 0 ≤ coin (p i) (!(w i)) * flag (fun u => ¬ A u) (flip i w) :=
      mul_nonneg (coin_pos hp i _).le (by unfold flag; split <;> simp)
    apply (coin_floor (p i) (w i)).trans
    simpa [flag, ha] using le_add_of_nonneg_right (a := coin (p i) (w i)) hn

/-- The continuation stops with a true decision at the first qualifying digit
reach and a false decision if no such reach occurs. -/
def early (T : Tree ι) : Event ι := fun w => T.result w = true

/-- Each positive exit leaves at least one primary coordinate unqueried by
both stages. Its identity can depend on the entire record. -/
def HasUnread (D : Event ι) (P : Finset ι) (T : Tree ι) : Prop :=
  ∀ u, D u → early T u → ∃ i ∈ P, Free D i ∧ i ∉ T.reads u

variable {T : Tree ι} {b : ℝ}

/-- Equation (6) at a particular positive exit of a continuation tree. -/
theorem at_reach (hp : Interior p) (ht : 2 ≤ t) (hb : ∀ i ∈ P, p i = b)
    (hu : HasUnread D P T) (hv : D v) (he : early T v) :
    min b (1 - b) ≤ prob p (cell D T.trace v) (fun w => ¬ active P t w) := by
  obtain ⟨i, hi, hf, hn⟩ := hu v hv he
  rw [← hb i hi]
  exact rejection_floor hp (v := v) ⟨hv, rfl⟩ (T.cell_free hf hn) (active_exclusive ht hi)

/-- Aggregate (6) over the exit records. No division by the probability of
an early read is necessary, even when there are no positive exits. -/
theorem early_joint (hp : Interior p) (ht : 2 ≤ t) (hb : ∀ i ∈ P, p i = b)
    (hu : HasUnread D P T) (hv : D v) :
    min b (1 - b) * prob p D (early T) ≤
      prob p D (fun w => ¬ active P t w ∧ early T w) := by
  unfold prob
  rw [← mean_scale]
  apply mean_le_of_cells hp hv T.trace
  intro u hD
  have he (w) (hw : cell D T.trace u w) : early T w ↔ early T u := by
    unfold early
    rw [T.result_eq hw.2]
  have hm : cell D T.trace u u := ⟨hD, rfl⟩
  by_cases h : early T u
  · refine le_trans ?_ (le_trans (at_reach hp ht hb hu hD h) ?_)
    · refine le_of_eq (Eq.trans ?_ (mean_const hp hm _))
      exact mean_eq fun w hw => by simp [flag, he w hw, h]
    · exact le_of_eq (mean_eq fun w hw => by
        by_cases ha : active P t w <;> simp [flag, he w hw, h, ha])
  · exact le_of_eq (mean_eq fun w hw => by simp [flag, he w hw, h])

theorem prob_nonneg (hp : Interior p) (hv : D v) (A : Event ι) : 0 ≤ prob p D A := by
  rw [← mean_const hp hv 0]
  apply mean_mono hp hv
  intro w _
  unfold flag
  split <;> simp

/-- The two early-read terms of (7) have nonnegative combined expectation. -/
theorem early_repayment (hp : Interior p) (ht : 2 ≤ t) (hb : ∀ i ∈ P, p i = b)
    (hu : HasUnread D P T) (hv : D v) {r L : ℝ} (hL : 0 ≤ L)
    (hr : r ≤ L * min b (1 - b)) :
    r * prob p D (early T) ≤ L * prob p D (fun w => ¬ active P t w ∧ early T w) := by
  calc
    _ ≤ L * min b (1 - b) * prob p D (early T) :=
      mul_le_mul_of_nonneg_right hr (prob_nonneg hp hv _)
    _ = L * (min b (1 - b) * prob p D (early T)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (early_joint hp ht hb hu hv) hL

/-! ## The label and the pass term -/

/-- The reciprocal prior is charged only on a wrong guess. -/
def penalty (a : Bool) (prior : ℝ) (y : Bool) : ℝ :=
  if y = a then 0 else 1 / coin prior y

def wrong (p : ι → ℝ) (x : ι) (a : Bool) : Payoff ι :=
  fun w => penalty a (p x) (w x)

/-- A guess fixed by the record has expected penalty one if the label
has not been queried. The prior can differ from every auxiliary bias. -/
theorem unread_penalty (hp : Interior p) (hv : D v) {x : ι} (hx : Free D x)
    (a : Bool) : mean p D (wrong p x a) = 1 := by
  calc
    _ = mean p D (fun w =>
        (1 / coin (p x) (!a)) * flag (fun u => u x = !a) w) := by
      apply mean_eq
      intro w _
      cases a <;> cases hw : w x <;> simp [wrong, penalty, flag, hw]
    _ = 1 := by
      rw [mean_scale, ← prob, free_split hp hv hx, div_mul_cancel₀ _ (coin_pos hp x _).ne']

theorem penalty_nonneg (hp : Interior p) (hv : D v) (x : ι) (a : Bool) :
    0 ≤ mean p D (wrong p x a) := by
  rw [← mean_const hp hv 0]
  apply mean_mono hp hv
  intro w _
  unfold wrong penalty
  split
  · exact le_rfl
  · exact (div_pos zero_lt_one (coin_pos hp _ _)).le

theorem penalty_upper (hp : Interior p) (hv : D v) (x : ι) (a : Bool) :
    mean p D (wrong p x a) ≤ 1 / min (p x) (1 - p x) := by
  have hm := lt_min (hp x).1 (sub_pos.mpr (hp x).2)
  refine le_trans ?_ (mean_const hp hv (1 / min (p x) (1 - p x))).le
  apply mean_mono hp hv
  intro w _
  unfold wrong penalty
  split
  · exact (div_pos zero_lt_one hm).le
  · exact one_div_le_one_div_of_le hm (coin_floor _ _)

/-- One-sided input from (3), with the probability error multiplied by n.
Only labels compatible with the record occur in the premise. -/
def PassEstimate (p : ι → ℝ) (D C : Event ι) (x : ι) (a : Bool) (n c ε : ℝ) : Prop :=
  ∀ y : Bool, (∃ w, D w ∧ w x = y) →
    c * penalty a (p x) y - ε ≤ n * prob p (fun w => D w ∧ w x = y) C

theorem pass_mean (hp : Interior p) (hv : D v) {C : Event ι} {x : ι} {a : Bool}
    {n c ε : ℝ} (h : PassEstimate p D C x a n c ε) :
    c * mean p D (wrong p x a) - ε ≤ n * prob p D C := by
  have he : c * mean p D (wrong p x a) - ε =
      mean p D (fun w => c * wrong p x a w - ε) := by
    rw [mean_sub, mean_scale, mean_const hp hv]
  unfold prob
  rw [he, ← mean_scale]
  apply mean_le_of_cells hp hv (fun w => w x)
  intro u hu
  have hm : cell D (fun w => w x) u u := ⟨hu, rfl⟩
  have hk : mean p (cell D (fun w => w x) u) (wrong p x a) =
      penalty a (p x) (u x) := by
    refine Eq.trans ?_ (mean_const hp hm _)
    exact mean_eq fun w hw => congrArg (penalty a (p x)) hw.2
  rw [mean_sub, mean_scale, hk, mean_const hp hm, mean_scale]
  exact h (u x) ⟨u, hu, rfl⟩

/-! ## Unresolved parities -/

/-- The sign is positive for an even number of ones. -/
def paritySign (S : Finset ι) : Payoff ι := fun w => (-1 : ℝ) ^ countOnes S w

def zeroDigit (S : Finset ι) : Event ι := fun w => Even (countOnes S w)

theorem parity_identity (S : Finset ι) (w : World ι) :
    paritySign S w = 2 * flag (zeroDigit S) w - 1 := by
  unfold paritySign flag zeroDigit
  rcases Nat.even_or_odd (countOnes S w) with he | ho
  · rw [if_pos he, he.neg_one_pow]
    ring
  · have hn : ¬ Even (countOnes S w) := by
      intro he
      have h : (1 : ℝ) = -1 := he.neg_one_pow.symm.trans ho.neg_one_pow
      linarith
    rw [if_neg hn, ho.neg_one_pow]
    ring

theorem sign_factor {S : Finset ι} {i : ι} (hi : i ∈ S) (hf : Free D i) (p : ι → ℝ) :
    mean p D (paritySign S) = (1 - 2 * p i) * mean p D (paritySign (S.erase i)) := by
  rw [resample hf, ← mean_scale]
  apply mean_eq
  intro w _
  have hs (u : World ι) : paritySign S u =
      (-1 : ℝ) ^ (u i).toNat * paritySign (S.erase i) u := by
    unfold paritySign countOnes
    rw [← add_sum_erase _ _ hi, pow_add]
  have hrest : paritySign (S.erase i) (flip i w) = paritySign (S.erase i) w := by
    unfold paritySign countOnes
    congr 1
    exact sum_congr rfl fun j hj => congrArg Bool.toNat (flip_other w (mem_erase.mp hj).1)
  rw [hs w, hs (flip i w), hrest, flip_self]
  cases w i <;> simp [coin] <;> ring

theorem sign_bound (hp : Interior p) (hv : D v) (S : Finset ι) :
    |mean p D (paritySign S)| ≤ 1 := by
  have h (w : World ι) : -1 ≤ paritySign S w ∧ paritySign S w ≤ 1 := by
    apply abs_le.mp
    simp [paritySign, abs_pow]
  apply abs_le.mpr
  constructor
  · exact (mean_const hp hv (-1)).symm.le.trans (mean_mono hp hv fun w _ => (h w).1)
  · exact le_trans (mean_mono hp hv fun w _ => (h w).2) (mean_const hp hv 1).le

/-- It suffices to exhibit a subset of free bits. The other coordinates of
the digit may already be partly known. -/
theorem parity_bias (hp : Interior p) (hv : D v) {R S : Finset ι}
    (hsub : R ⊆ S) (hr : ∀ i ∈ R, p i = b ∧ Free D i) :
    |mean p D (paritySign S)| ≤ |1 - 2 * b| ^ R.card := by
  induction R using Finset.induction_on generalizing S with
  | empty => simpa using sign_bound hp hv S
  | @insert i R hi ih =>
    have hi' := hr i (mem_insert_self _ _)
    have hs : R ⊆ S.erase i := subset_erase.mpr ⟨(insert_subset_iff.mp hsub).2, hi⟩
    rw [sign_factor (hsub (mem_insert_self _ _)) hi'.2, hi'.1, abs_mul,
      card_insert_of_not_mem hi, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih hs (fun j hj => hr j (mem_insert_of_mem hj)))
      (abs_nonneg _)

theorem parity_floor (hp : Interior p) (hv : D v) {R S : Finset ι}
    (hsub : R ⊆ S) (hr : ∀ i ∈ R, p i = b ∧ Free D i) :
    (1 - |1 - 2 * b| ^ R.card) / 2 ≤ prob p D (zeroDigit S) := by
  have h := (abs_le.mp (parity_bias hp hv hsub hr)).1
  have he : mean p D (paritySign S) = 2 * prob p D (zeroDigit S) - 1 := by
    unfold prob
    rw [← mean_const hp hv 1, ← mean_scale, ← mean_sub]
    exact mean_eq fun w _ => parity_identity S w
  linarith

/-! ## Adaptive order of the reached digits -/

/-- Stage k stops at the crossing of digit k in the order of discovery.
The digit itself is selected by the observed transcript. -/
structure DigitPlan (ι : Type*) where
  stage : ℕ → Tree ι
  pick : ℕ → List (ι × Bool) → Finset ι

namespace DigitPlan

def digit (M : DigitPlan ι) (k : ℕ) (w : World ι) : Finset ι :=
  M.pick k ((M.stage k).trace w)

def survives (M : DigitPlan ι) (k : ℕ) : Event ι :=
  fun w => ∀ j < k, zeroDigit (M.digit j w) w

/-- Count the first one as a read, with a cap of d reads. -/
def readsToOne (M : DigitPlan ι) (d : ℕ) : Payoff ι :=
  fun w => ∑ j ∈ range d, flag (M.survives j) w

/-- The analyst can record all bits of each previous digit. At a new
crossing at least q bits of the selected digit are still free, including
after conditioning on the initial event D. -/
structure Valid (M : DigitPlan ι) (p : ι → ℝ) (D : Event ι) (d q : ℕ) (b : ℝ) : Prop where
  past : ∀ k < d, ∀ u, D u → ∀ j < k,
    (M.stage j).reads u ∪ M.digit j u ⊆ (M.stage k).reads u
  fresh : ∀ k < d, ∀ u, D u → ∃ R ⊆ M.digit k u, R.card = q ∧
    ∀ i ∈ R, p i = b ∧ Free D i ∧ i ∉ (M.stage k).reads u

variable {M : DigitPlan ι} {d q k : ℕ}

theorem survives_succ (M : DigitPlan ι) (k : ℕ) (w : World ι) :
    M.survives (k + 1) w ↔ M.survives k w ∧ zeroDigit (M.digit k w) w := by
  unfold survives
  constructor
  · exact fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self _)⟩
  · rintro ⟨h, he⟩ j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hj'
    · exact he
    · exact h j hj'

theorem previous_fixed (h : M.Valid p D d q b) (hk : k < d) (hv : D v)
    {w : World ι} (hw : (M.stage k).history v w) :
    M.survives k w ↔ M.survives k v := by
  have he := ((M.stage k).trace_iff v w).mp hw
  unfold survives
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hs := h.past k hk v hv j hj
  have hj' : (M.stage j).trace w = (M.stage j).trace v :=
    ((M.stage j).trace_iff v w).mpr fun i hi => he i (hs (mem_union_left _ hi))
  have hd : M.digit j w = M.digit j v := congrArg (M.pick j) hj'
  have hc : countOnes (M.digit j v) w = countOnes (M.digit j v) v := by
    exact sum_congr rfl fun i hi => congrArg Bool.toNat (he i (hs (mem_union_right _ hi)))
  unfold zeroDigit
  rw [hd, hc]

/-- Each surviving path gets the same lower bound, even if the algorithm
partly explored several digits before choosing this one. -/
theorem survival_step (hp : Interior p) (hv : D v) (h : M.Valid p D d q b) (hk : k < d) :
    ((1 - |1 - 2 * b| ^ q) / 2) * prob p D (M.survives k) ≤
      prob p D (M.survives (k + 1)) := by
  unfold prob
  rw [← mean_scale]
  apply mean_le_of_cells hp hv (M.stage k).trace
  intro u hu
  have hm : cell D (M.stage k).trace u u := ⟨hu, rfl⟩
  have he (w) (hw : cell D (M.stage k).trace u w) :=
    previous_fixed h hk hu (w := w) hw.2
  by_cases ha : M.survives k u
  · obtain ⟨R, hs, hq, hf⟩ := h.fresh k hk u hu
    have hb := parity_floor (b := b) hp hm hs (fun i hi =>
      ⟨(hf i hi).1, (M.stage k).cell_free (hf i hi).2.1 (hf i hi).2.2⟩)
    rw [hq] at hb
    refine le_trans ?_ (le_trans hb ?_)
    · refine le_of_eq (Eq.trans ?_ (mean_const hp hm _))
      exact mean_eq fun w hw => by simp [flag, he w hw, ha]
    · apply le_of_eq
      apply mean_eq
      intro w hw
      have hd : M.digit k w = M.digit k u := congrArg (M.pick k) hw.2
      simp [flag, survives_succ, he w hw, ha, hd]
  · exact le_of_eq (mean_eq fun w hw => by simp [flag, survives_succ, he w hw, ha])

/-- The finite geometric lower bound in (4), including d = 0. -/
theorem geometric_count (hp : Interior p) (hv : D v) (h : M.Valid p D d q b)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ (1 - |1 - 2 * b| ^ q) / 2) :
    ∑ j ∈ range d, a ^ j ≤ mean p D (M.readsToOne d) := by
  have tail (k : ℕ) (hk : k ≤ d) : a ^ k ≤ prob p D (M.survives k) := by
    induction k with
    | zero =>
      rw [pow_zero]
      refine le_of_eq (Eq.trans (mean_const hp hv 1).symm ?_)
      exact mean_eq fun w _ => by simp [flag, survives]
    | succ k ih =>
      rw [pow_succ']
      exact le_trans (mul_le_mul hb (ih (Nat.le_of_succ_le hk))
        (pow_nonneg ha _) (ha.trans hb)) (survival_step hp hv h hk)
  calc
    _ ≤ ∑ j ∈ range d, prob p D (M.survives j) :=
      sum_le_sum fun j hj => tail j (mem_range.mp hj).le
    _ = _ := by
      unfold prob mean total readsToOne
      rw [← sum_div, sum_comm]
      simp only [mul_sum]

end DigitPlan

/-- The geometric sum loses at most four times the single-step bias
and twice the fair tail probability. -/
theorem geometric_lower {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1 / 2) (d : ℕ) :
    2 - (4 * δ + 2 * (1 / 2 : ℝ) ^ d) ≤ ∑ j ∈ range d, (1 / 2 - δ) ^ j := by
  induction d with
  | zero => simp; linarith
  | succ d ih =>
    have h : 0 ≤ δ * (1 / 2 : ℝ) ^ d := mul_nonneg hd (pow_nonneg (by norm_num) _)
    have he : (∑ j ∈ range (d + 1), (1 / 2 - δ) ^ j) =
        1 + (1 / 2 - δ) * ∑ j ∈ range d, (1 / 2 - δ) ^ j := by
      rw [sum_range_succ', mul_sum, pow_zero, add_comm]
      simp only [pow_succ']
    rw [he, pow_succ]
    apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu)) 1)
    linarith only [h, sq_nonneg δ]

/-- The values of a fixed set of coordinates, used for conditioning on
both primary strings and the label. -/
def observe (S : Finset ι) (w : World ι) : ↥S → Bool := fun i => w i

/-- On active inputs the count comes from a valid order of discovery after
fixing the primary strings and label. Each cell may use a different plan. -/
def DigitEvidence (p : ι → ℝ) (D : Event ι) (P S : Finset ι) (t d q : ℕ)
    (b : ℝ) (Z : Payoff ι) : Prop :=
  P ⊆ S ∧ ∀ u, D u → active P t u →
    ∃ M : DigitPlan ι, M.Valid p (cell D (observe S) u) d q b ∧
      ∀ w, cell D (observe S) u w → Z w = M.readsToOne d w

variable {S : Finset ι} {d q : ℕ} {Z : Payoff ι} {δ : ℝ}

theorem digit_mean (hp : Interior p) (hv : D v) (hz : DigitEvidence p D P S t d q b Z)
    (hu : δ ≤ 1 / 2) (hb : |1 - 2 * b| ^ q ≤ 2 * δ) :
    (∑ j ∈ range d, (1 / 2 - δ) ^ j) * prob p D (active P t) ≤
      mean p D (fun w => flag (active P t) w * Z w) := by
  unfold prob
  rw [← mean_scale]
  apply mean_le_of_cells hp hv (observe S)
  intro u hD
  have hm : cell D (observe S) u u := ⟨hD, rfl⟩
  have he (w) (hw : cell D (observe S) u w) : active P t w ↔ active P t u := by
    have hcount : countOnes P w = countOnes P u := by
      exact sum_congr rfl fun i hi =>
        congrArg Bool.toNat (congrFun hw.2 ⟨i, hz.1 hi⟩)
    unfold active
    rw [hcount]
  by_cases ha : active P t u
  · obtain ⟨M, hM, hZ⟩ := hz.2 u hD ha
    have h := DigitPlan.geometric_count hp hm hM (sub_nonneg.mpr hu) (by linarith only [hb])
    refine le_trans ?_ (le_trans h ?_)
    · refine le_of_eq (Eq.trans ?_ (mean_const hp hm _))
      exact mean_eq fun w hw => by simp [flag, he w hw, ha]
    · exact le_of_eq (mean_eq fun w hw => by simp [flag, he w hw, ha, hZ w hw])
  · exact le_of_eq (mean_eq fun w hw => by simp [flag, he w hw, ha])

/-- Explicit loss on the digit term in (8). -/
def digitLoss (H γ εA δ : ℝ) (q d : ℕ) : ℝ :=
  2 * H * εA + γ * (2 * q + H * (4 * δ + 2 * (1 / 2 : ℝ) ^ d))

theorem digit_payment (hp : Interior p) (hv : D v)
    (hz : DigitEvidence p D P S t d q b Z)
    (hu : δ ≤ 1 / 2) (hb : |1 - 2 * b| ^ q ≤ 2 * δ)
    {H γ εA : ℝ} (hq : (q : ℝ) ≤ H) (he : 0 ≤ εA) (hg : εA ≤ γ)
    (hA : γ - εA ≤ prob p D (active P t)) :
    2 * H * γ - digitLoss H γ εA δ q d ≤
      (H - q) * mean p D (fun w => flag (active P t) w * Z w) := by
  have hd : 0 ≤ δ := by linarith only [hb, pow_nonneg (abs_nonneg (1 - 2 * b)) q]
  have hL := sub_nonneg.mpr hq
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have htail : 0 ≤ 4 * δ + 2 * (1 / 2 : ℝ) ^ d :=
    add_nonneg (mul_nonneg (by norm_num) hd)
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  have hsum : 0 ≤ ∑ j ∈ range d, (1 / 2 - δ) ^ j :=
    sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr hu) _
  have hc := mul_le_mul (geometric_lower hd hu d) hA (sub_nonneg.mpr hg) hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc.trans (digit_mean hp hv hz hu hb)) hL)
  unfold digitLoss
  linarith only [mul_nonneg (mul_nonneg hq0 htail) (he.trans hg),
    mul_nonneg hq0 he, mul_nonneg (mul_nonneg hL htail) he]

/-! ## Conditioning on further observations -/

theorem prob_as_mass (p : ι → ℝ) (D A : Event ι) :
    prob p D A = mass p (fun w => D w ∧ A w) / mass p D := by
  unfold prob mean
  congr 1
  unfold mass total
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases hd : D w <;> by_cases ha : A w <;> simp [flag, hd, ha]

theorem prob_chain (hp : Interior p) {E A : Event ι} (hv : D v) (he : E v) :
    prob p D E * prob p (fun w => D w ∧ E w) A =
      prob p D (fun w => E w ∧ A w) := by
  have hpos := mass_pos (D := fun w => D w ∧ E w) hp (v := v) ⟨hv, he⟩
  simp only [prob_as_mass, and_assoc]
  rw [div_mul_div_comm, mul_comm (mass p D), mul_div_mul_left _ _ hpos.ne']

/-- A continuation can choose each new coordinate from all preceding
answers. The initial record and any deterministic completion rule can be
incorporated into the choice function. -/
def answers (choose : List Bool → ι) (w : World ι) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let x := w (choose [])
    x :: answers (fun past => choose (x :: past)) w k

/-- Coordinates along a prescribed sequence of answers. -/
def queries (choose : List Bool → ι) : List Bool → List ι
  | [] => []
  | x :: xs => choose [] :: queries (fun past => choose (x :: past)) xs

/-- The answer string in any adaptive ordering of fresh coordinates has the
product probability. Freshness need only hold on the prescribed branch. -/
theorem adaptive_answers (hp : Interior p) (hv : D v) (choose : List Bool → ι)
    (xs : List Bool) (hn : (queries choose xs).Nodup)
    (hf : ∀ i ∈ queries choose xs, p i = b ∧ Free D i) :
    prob p D (fun w => answers choose w xs.length = xs) = (xs.map (coin b)).prod := by
  induction xs generalizing choose D v with
  | nil =>
    simp only [List.length_nil, List.map_nil, List.prod_nil]
    refine Eq.trans ?_ (mean_const hp hv 1)
    exact mean_eq fun w _ => by simp [flag, answers]
  | cons x xs ih =>
    let i := choose []
    let next := fun past => choose (x :: past)
    have hi := hf i (by simp [queries, i])
    have hx : ∃ u, D u ∧ u i = x := by
      by_cases he : v i = x
      · exact ⟨v, hv, he⟩
      · exact ⟨flip i v, hi.2 v hv, by cases h : v i <;> cases x <;> simp_all only
          [flip_self, Bool.not_true, Bool.not_false, not_true_eq_false]⟩
    obtain ⟨u, hD, hu⟩ := hx
    have he : (fun w => answers choose w (x :: xs).length = x :: xs) =
        (fun w => w i = x ∧ answers next w xs.length = xs) := by
      funext w
      by_cases hw : w i = x
      · simp [answers, i, show w (choose []) = x from hw, next]
      · simp [answers, i, show w (choose []) ≠ x from hw]
    rw [he, ← prob_chain hp hD hu, free_split hp hD hi.2, hi.1]
    simp only [queries, List.nodup_cons] at hn
    have hf' : ∀ j ∈ queries next xs, p j = b ∧ Free (fun w => D w ∧ w i = x) j := by
      intro j hj
      have hj' := hf j (List.mem_cons_of_mem _ hj)
      have hne : i ≠ j := by
        intro e
        subst j
        exact hn.1 hj
      exact ⟨hj'.1, fun w hw => ⟨hj'.2 w hw.1, (flip_other w hne).trans hw.2⟩⟩
    rw [ih (v := u) (D := fun w => D w ∧ w i = x) ⟨hD, hu⟩ next hn.2 hf']
    simp

theorem count_unchanged {i : ι} (hi : i ∉ P) (w : World ι) :
    countOnes P (flip i w) = countOnes P w :=
  sum_congr rfl fun _ hj => congrArg Bool.toNat
    (flip_other w (fun e => hi (e ▸ hj)))

/-- Fixing a compatible label after the crossing preserves the activation
law, whether the tree has already read the label or left it free. -/
theorem label_activation (F : Tree ι) (hp : Interior p) {x : ι} (hx : x ∉ P)
    {u : World ι} (hu : F.history v u) (t : ℕ) :
    prob p (fun w => F.history v w ∧ w x = u x) (active P t) =
      prob p (F.history v) (active P t) := by
  by_cases hk : x ∈ F.reads v
  · have h : (fun w => F.history v w ∧ w x = u x) = F.history v := by
      funext w
      apply propext
      exact ⟨And.left, fun hw => ⟨hw,
        ((F.trace_iff v w).mp hw x hk).trans ((F.trace_iff v u).mp hu x hk).symm⟩⟩
    rw [h]
  · have hf := F.history_free hk
    have h := free_split hp hu hf (u x)
    apply mul_left_cancel₀ (coin_pos hp x (u x)).ne'
    rw [← h, prob_chain hp hu (show u x = u x from rfl), h]
    unfold prob
    rw [resample hf p (flag (fun w => w x = u x ∧ active P t w)), ← mean_scale]
    apply mean_eq
    intro w _
    have he : active P t (flip x w) ↔ active P t w := by
      unfold active
      rw [count_unchanged hx]
    cases hw : w x <;> cases hy : u x <;> simp [flag, hw, hy, he]

/-- A payoff determined on D by the free coordinates in R is independent
of any payoff invariant under changing each of them. -/
theorem factor_mean (hp : Interior p) (hv : D v) (R : Finset ι)
    (hf : ∀ w u, D w → D u → agrees R u w → f w = f u)
    (hg : ∀ i ∈ R, Free D i ∧ ∀ w, g (flip i w) = g w) :
    mean p D (fun w => f w * g w) = mean p D f * mean p D g := by
  induction R using Finset.induction_on generalizing f with
  | empty =>
    have he (w) (hw : D w) := hf w v hw hv (by simp [agrees])
    have hc : mean p D f = f v := (mean_eq (g := fun _ => f v) he).trans (mean_const hp hv _)
    rw [hc, ← mean_scale]
    exact mean_eq fun w hw => by rw [he w hw]
  | @insert i R hi ih =>
    let m : Payoff ι := fun w =>
      coin (p i) (w i) * f w + coin (p i) (!(w i)) * f (flip i w)
    obtain ⟨hD, he⟩ := hg i (mem_insert_self _ _)
    have hm (w u) (hw : D w) (hu : D u) (hr : agrees R u w) : m w = m u := by
      have hn (j) (hj : j ∈ R) : j ≠ i := fun e => hi (e ▸ hj)
      dsimp only [m]
      by_cases h : w i = u i
      · have h1 : f w = f u := hf w u hw hu ((forall_mem_insert _ _ _).mpr ⟨h, hr⟩)
        have h2 : f (flip i w) = f (flip i u) := by
          apply hf _ _ (hD w hw) (hD u hu)
          unfold agrees
          rw [forall_mem_insert]
          exact ⟨by simp [h], fun j hj => by rw [flip_other w (hn j hj),
            flip_other u (hn j hj), hr j hj]⟩
        rw [h, h1, h2]
      · have h' : w i = !(u i) := by
          cases hw' : w i <;> cases hu' : u i <;> simp [hw', hu'] at h ⊢
        have h1 : f w = f (flip i u) := by
          apply hf _ _ hw (hD u hu)
          unfold agrees
          rw [forall_mem_insert]
          exact ⟨by simp [h'], fun j hj => by rw [flip_other u (hn j hj), hr j hj]⟩
        have h2 : f (flip i w) = f u := by
          apply hf _ _ (hD w hw) hu
          unfold agrees
          rw [forall_mem_insert]
          exact ⟨by simp [h'], fun j hj => by rw [flip_other w (hn j hj), hr j hj]⟩
        rw [h', Bool.not_not, h1, h2, add_comm]
    rw [resample hD p f, resample hD p (fun w => f w * g w)]
    refine Eq.trans ?_ (ih hm (fun j hj => hg j (mem_insert_of_mem hj)))
    apply mean_eq
    intro w _
    dsimp only [m]
    rw [he w, add_mul, mul_assoc, mul_assoc]

def parityBit (S : Finset ι) (w : World ι) : Bool := if zeroDigit S w then false else true

theorem parity_atom (hp : Interior p) (hv : D v) {R : Finset ι} (y : Bool)
    (hsub : R ⊆ S) (hr : ∀ i ∈ R, p i = b ∧ Free D i) :
    (1 - |1 - 2 * b| ^ R.card) / 2 ≤ prob p D (fun w => parityBit S w = y) := by
  cases y
  · refine le_trans (parity_floor hp hv hsub hr) (le_of_eq ?_)
    exact mean_eq fun w _ => by by_cases he : zeroDigit S w <;> simp [flag, parityBit, he]
  · have he : mean p D (paritySign S) =
        1 - 2 * prob p D (fun w => parityBit S w = true) := by
      unfold prob
      rw [← mean_const hp hv 1, ← mean_scale, ← mean_sub]
      apply mean_eq
      intro w _
      rw [parity_identity]
      by_cases h : zeroDigit S w <;> simp [flag, parityBit, h] <;> ring
    linarith only [he, (abs_le.mp (parity_bias hp hv hsub hr)).2]

variable {κ : Type*}

/-- Each digit has q free bits outside every other digit. The inspected
parts of the digits need no further distributional assumption. -/
def FreshDigits (p : ι → ℝ) (D : Event ι) (U : κ → Finset ι) (q : ℕ) (b : ℝ) : Prop :=
  ∀ j, ∃ R ⊆ U j, R.card = q ∧
    ∀ i ∈ R, p i = b ∧ Free D i ∧ ∀ k, k ≠ j → i ∉ U k

def word (U : κ → Finset ι) (w : World ι) : κ → Bool := fun j => parityBit (U j) w

/-- Exact conditional independence of the parities of disjoint digits.
A bit can already be fixed by the record. Every other bit must be free. -/
theorem parity_product [DecidableEq κ] (hp : Interior p) (hv : D v)
    (U : κ → Finset ι) (z : κ → Bool) (s : Finset κ)
    (hd : ∀ j k, j ≠ k → Disjoint (U j) (U k))
    (hbits : ∀ j, ∀ i ∈ U j, Free D i ∨ ∀ w, D w → w i = v i) :
    prob p D (fun w => ∀ j ∈ s, word U w j = z j) =
      ∏ j ∈ s, prob p D (fun w => word U w j = z j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    refine Eq.trans ?_ (mean_const hp hv 1)
    exact mean_eq fun w _ => by simp [flag]
  | @insert j s hj ih =>
    rw [prod_insert hj, ← ih]
    let A : Event ι := fun w => word U w j = z j
    let B : Event ι := fun w => ∀ k ∈ s, word U w k = z k
    let R := (U j).filter (Free D)
    have hf (w u) (hw : D w) (hu : D u) (hr : agrees R u w) :
        flag A w = flag A u := by
      have hc : countOnes (U j) w = countOnes (U j) u := by
        apply sum_congr rfl
        intro i hi
        apply congrArg Bool.toNat
        rcases hbits j i hi with h | h
        · exact hr i (mem_filter.mpr ⟨hi, h⟩)
        · exact (h w hw).trans (h u hu).symm
      have hbit : word U w j = word U u j := by
        unfold word parityBit zeroDigit
        rw [hc]
      by_cases hb : word U u j = z j <;> simp [flag, A, hbit, hb]
    have hg (i) (hi : i ∈ R) : Free D i ∧ ∀ w, flag B (flip i w) = flag B w := by
      refine ⟨(mem_filter.mp hi).2, fun w => ?_⟩
      have hb : B (flip i w) ↔ B w := by
        refine forall_congr' fun k => forall_congr' fun hk => ?_
        have hn := disjoint_left.mp (hd j k (fun e => hj (e.symm ▸ hk))) (mem_filter.mp hi).1
        unfold word parityBit zeroDigit
        rw [count_unchanged hn]
      unfold flag
      by_cases he : B w
      · rw [if_pos (hb.mpr he), if_pos he]
      · rw [if_neg (mt hb.mp he), if_neg he]
    refine Eq.trans ?_ (factor_mean hp hv R hf hg)
    apply mean_eq
    intro w _
    by_cases ha : word U w j = z j <;> simp [flag, A, B, ha]

/-! ## Conditional pass probabilities -/

/-- A lower bound for every prescribed parity string, even after a partial
inspection of the selected array. -/
theorem word_bound [DecidableEq κ] [Fintype κ] (hp : Interior p) (hv : D v)
    {U : κ → Finset ι} (hf : FreshDigits p D U q b) (z : κ → Bool)
    (hu : δ ≤ 1 / 2) (hb : |1 - 2 * b| ^ q ≤ 2 * δ) :
    (1 / 2 - δ) ^ Fintype.card κ ≤ prob p D (fun w => word U w = z) := by
  let matchesSet := fun (s : Finset κ) (w : World ι) => ∀ k ∈ s, word U w k = z k
  have h (s : Finset κ) : (1 / 2 - δ) ^ s.card ≤ prob p D (matchesSet s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [card_empty, pow_zero]
      refine le_of_eq (Eq.trans (mean_const hp hv 1).symm ?_)
      exact mean_eq fun w _ => by simp [flag, matchesSet]
    | @insert j s hj ih =>
      rw [card_insert_of_not_mem hj, pow_succ']
      refine le_trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hu)) ?_
      unfold prob
      rw [← mean_scale]
      apply mean_le_of_cells hp hv (matchesSet s)
      intro u hu'
      have hm : cell D (matchesSet s) u u := ⟨hu', rfl⟩
      have ht (w) (hw : cell D (matchesSet s) u w) : matchesSet s w ↔ matchesSet s u :=
        iff_of_eq hw.2
      have hi (w) : matchesSet (insert j s) w ↔ parityBit (U j) w = z j ∧ matchesSet s w :=
        forall_mem_insert j s (fun k => word U w k = z k)
      by_cases hsu : matchesSet s u
      · obtain ⟨R, hs, hq, hr⟩ := hf j
        have hfree (i) (hri : i ∈ R) : Free (cell D (matchesSet s) u) i := by
          intro w hw
          refine ⟨(hr i hri).2.1 w hw.1, Eq.trans ?_ hw.2⟩
          apply propext
          refine forall_congr' fun k => forall_congr' fun hk => ?_
          have hn := (hr i hri).2.2 k (fun e => hj (e ▸ hk))
          by_cases h : Even (countOnes (U k) w) <;>
            simp [word, parityBit, zeroDigit, count_unchanged hn, h]
        have ha := parity_atom hp hm (z j) hs
          (fun i hri => ⟨(hr i hri).1, hfree i hri⟩)
        rw [hq] at ha
        refine le_trans ?_ (le_trans ha ?_)
        · refine le_trans (le_of_eq (Eq.trans ?_ (mean_const hp hm (1 / 2 - δ)))) ?_
          · exact mean_eq fun w hw => by rw [flag, if_pos ((ht w hw).mpr hsu), mul_one]
          · linarith only [hb]
        · apply le_of_eq
          apply mean_eq
          intro w hw
          have he : matchesSet (insert j s) w ↔ parityBit (U j) w = z j :=
            (hi w).trans (and_iff_left ((ht w hw).mpr hsu))
          by_cases ht' : parityBit (U j) w = z j <;> simp [flag, he, ht']
      · apply le_of_eq
        apply mean_eq
        intro w hw
        have hn := mt (ht w hw).mp hsu
        have hi' : ¬ matchesSet (insert j s) w := fun e => hn ((hi w).mp e).2
        simp only [flag, if_neg hn, if_neg hi', mul_zero]
  have he : matchesSet univ = (fun w => word U w = z) := by
    funext w
    exact propext ⟨fun h => funext fun i => h i (mem_univ _),
      fun h i _ => congrFun h i⟩
  rw [← he]
  exact h univ

theorem accepted_words [DecidableEq κ] [Fintype κ] (hp : Interior p) (hv : D v)
    {U : κ → Finset ι} (hf : FreshDigits p D U q b)
    (hu : δ ≤ 1 / 2) (hb : |1 - 2 * b| ^ q ≤ 2 * δ)
    (good : Finset (κ → Bool)) {C : Event ι}
    (hc : ∀ w, D w → word U w ∈ good → C w) :
    good.card * (1 / 2 - δ) ^ Fintype.card κ ≤ prob p D C := by
  calc
    _ = ∑ _z ∈ good, (1 / 2 - δ) ^ Fintype.card κ := by simp
    _ ≤ ∑ z ∈ good, prob p D (fun w => word U w = z) :=
      sum_le_sum fun z _ => word_bound hp hv hf z hu hb
    _ = mean p D (fun w => ∑ z ∈ good, flag (fun u => word U u = z) w) := by
      unfold prob mean total
      rw [← sum_div, sum_comm]
      simp only [mul_sum]
    _ ≤ _ := by
      apply mean_mono hp hv
      intro w hw
      by_cases h : word U w ∈ good
      · rw [sum_eq_single_of_mem (word U w) h]
        · simp [flag, hc w hw h]
        · exact fun z _ hz => if_neg (Ne.symm hz)
      · have hz : ∀ z ∈ good, flag (fun u => word U u = z) w = 0 :=
          fun z hz => if_neg (show word U w ≠ z from fun he => h (he.symm ▸ hz))
        rw [sum_eq_zero hz]
        by_cases ha : C w <;> simp [flag, ha]

/-- Full primary information and the label fix the selected array. -/
def arrayCell (D : Event ι) (P : Finset ι) (x : ι) (u : World ι) : Event ι :=
  cell (fun w => D w ∧ w x = u x) (observe P) u

theorem array_free (F : Tree ι) {i x : ι} (u : World ι)
    (hf : i ∉ F.reads v) (hx : i ≠ x) (hi : i ∉ P) :
    Free (arrayCell (F.history v) P x u) i := by
  intro w hw
  refine ⟨⟨F.history_free hf _ hw.1.1, (flip_other w hx.symm).trans hw.1.2⟩, ?_⟩
  funext j
  exact (flip_other w (show j.val ≠ i from fun e => hi (e ▸ j.property))).trans
    (congrFun hw.2 j)

/-- Each active address has at least j acceptable words of length m. -/
def ArrayEvidence (p : ι → ℝ) (D C : Event ι) (P : Finset ι)
    (t m q : ℕ) (x : ι) (j : Bool → ℕ) (b : ℝ) : Prop :=
  ∀ u, D u → active P t u →
    ∃ (U : Fin m → Finset ι) (good : Finset (Fin m → Bool)),
      FreshDigits p (arrayCell D P x u) U q b ∧ good.card = j (u x) ∧
      ∀ w, arrayCell D P x u w → word U w ∈ good → C w

/-- Reduce the lower half of (3) to a count of passing words and a scalar
rounding inequality. The length m here counts digits in the selected array. -/
theorem pass_from_arrays (F : Tree ι) (v : World ι) (hp : Interior p)
    {x : ι} (hx : x ∉ P) {C : Event ι} {m : ℕ} {j : Bool → ℕ}
    {n γ εA c εC : ℝ} {a : Bool}
    (hn : 0 < n) (hu : δ ≤ 1 / 2) (hb : |1 - 2 * b| ^ q ≤ 2 * δ)
    (hA : γ - εA ≤ prob p (F.history v) (active P t))
    (ha : ArrayEvidence p (F.history v) C P t m q x j b)
    (hscale : ∀ y, c * penalty a (p x) y - εC ≤
      n * (j y * (1 / 2 - δ) ^ m * (γ - εA))) :
    PassEstimate p (F.history v) C x a n c εC := by
  intro y hy
  obtain ⟨u, hu', rfl⟩ := hy
  let D' : Event ι := fun w => F.history v w ∧ w x = u x
  have hD : D' u := ⟨hu', rfl⟩
  have hA' : γ - εA ≤ prob p D' (active P t) := by
    dsimp only [D']
    rw [label_activation F hp hx hu']
    exact hA
  have h0 := pow_nonneg (sub_nonneg.mpr hu) m
  refine le_trans (hscale (u x)) (mul_le_mul_of_nonneg_left ?_ hn.le)
  refine le_trans (mul_le_mul_of_nonneg_left hA' (mul_nonneg (Nat.cast_nonneg (j (u x))) h0)) ?_
  unfold prob
  rw [← mean_scale]
  apply mean_le_of_cells hp hD (observe P)
  intro z hz
  have hm : cell D' (observe P) z z := ⟨hz, rfl⟩
  have he (w) (hw : cell D' (observe P) z w) : active P t w ↔ active P t z := by
    have hcount : countOnes P w = countOnes P z := by
      exact sum_congr rfl fun i hi => congrArg Bool.toNat (congrFun hw.2 ⟨i, hi⟩)
    unfold active
    rw [hcount]
  by_cases h : active P t z
  · obtain ⟨U, good, hf, hj, hc⟩ := ha z hz.1 h
    have hz' : arrayCell (F.history v) P x z z := ⟨⟨hz.1, rfl⟩, rfl⟩
    have hpass := accepted_words hp hz' hf hu hb good hc
    unfold arrayCell at hpass
    rw [hj, Fintype.card_fin, hz.2] at hpass
    refine le_trans ?_ hpass
    refine le_of_eq (Eq.trans ?_ (mean_const hp hm _))
    exact mean_eq fun w hw => by simp [flag, he w hw, h]
  · refine le_trans ?_ (prob_nonneg hp hm C)
    refine le_of_eq (Eq.trans ?_ (mean_const hp hm 0))
    exact mean_eq fun w hw => by simp [flag, he w hw, h]

/-! ## The conditional bill -/

/-- The two subtractions from n are the missing r reads in the other
group's minimum bill and the allowance r + dH on passing paths. -/
def passLoss (n r H c prior εC : ℝ) (d : ℕ) : ℝ :=
  εC + (2 * r + d * H) / n * c * (1 / min prior (1 - prior))

theorem pass_payment (hp : Interior p) (hv : D v) {C : Event ι} {x : ι} {a : Bool}
    {n r H c εC : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hH : 0 ≤ H) (hc : 0 ≤ c)
    (hsize : 2 * r + d * H ≤ n) (he : 0 ≤ εC) (h : PassEstimate p D C x a n c εC) :
    c * mean p D (wrong p x a) - passLoss n r H c (p x) εC d ≤
      (n - (2 * r + d * H)) * prob p D C := by
  let k := (2 * r + d * H) / n
  have hk : 0 ≤ k := div_nonneg (add_nonneg (mul_nonneg (by norm_num) hr)
    (mul_nonneg (Nat.cast_nonneg _) hH)) hn.le
  have hk' : k ≤ 1 := (div_le_iff hn).mpr (by simpa using hsize)
  have heq : (1 - k) * n = n - (2 * r + d * H) := by
    rw [sub_mul, one_mul, show k * n = _ from div_mul_cancel₀ _ hn.ne']
  have hpay := mul_le_mul_of_nonneg_left (pass_mean hp hv h) (sub_nonneg.mpr hk')
  rw [← mul_assoc (1 - k) n, heq] at hpay
  refine le_trans ?_ hpay
  have hcap := mul_le_mul_of_nonneg_left (penalty_upper hp hv x a) (mul_nonneg hk hc)
  unfold passLoss
  dsimp [k] at *
  linarith only [hcap, mul_nonneg hk he]

/-- Equation (7) restricted to the crossing record. The residual primary
length is r and the first crossing takes place at n − r primary reads. -/
def Pathwise (D A C E : Event ι) (σ Z U : Payoff ι) (n r H : ℝ) (q d : ℕ) : Prop :=
  ∀ w, D w →
    σ w + (H - q) * (flag A w * Z w) + (n - r) * flag C w - r * flag E w +
      (H - q) * flag (fun u => ¬ A u ∧ E u) w - (r + d * H) * flag C w ≤ U w

/-- Exact finite accounting before applying the primary, pass or parity
estimates. The early-read terms disappear by aggregation over exit records. -/
theorem conditional_bill (hp : Interior p) (hv : D v) (ht : 2 ≤ t)
    (hb : ∀ i ∈ P, p i = b) (hu : HasUnread D P T)
    {C : Event ι} {σ U : Payoff ι} {n r H : ℝ}
    (hq : (q : ℝ) ≤ H) (hr : r ≤ (H - q) * min b (1 - b))
    (hpath : Pathwise D (active P t) C (early T) σ Z U n r H q d) :
    mean p D σ + (H - q) * mean p D (fun w => flag (active P t) w * Z w) +
      (n - (2 * r + d * H)) * prob p D C ≤ mean p D U := by
  have hE := early_repayment hp ht hb hu hv (sub_nonneg.mpr hq) hr
  unfold Pathwise at hpath
  have h := mean_mono hp hv hpath
  simp only [mean_sub, mean_add, mean_scale] at h
  unfold prob at hE ⊢
  linarith only [h, hE]

/-- Equation (8) with explicit finite errors. F stops at the first primary
crossing, v specifies its observed record, and T is the continuation stopped
at the first early digit reach or at termination. The guess a is fixed on
this record. The label coordinate x has its own prior p x.

The primary estimates and a scalar threshold bound are inputs. The parity
and pass estimates follow from the available bits at the relevant records. -/
theorem crossing_bound (F : Tree ι) (v : World ι) (hp : Interior p) (ht : 2 ≤ t)
    (hb : ∀ i ∈ P, p i = b)
    (hexit : ∀ u, F.history v u → early T u →
      ∃ i ∈ P, i ∉ F.reads v ∧ i ∉ T.reads u)
    {C : Event ι} {σ U : Payoff ι} {x : ι} {a : Bool}
    {n r H c B γ εσ εA εC : ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (hq : (q : ℝ) ≤ H) (hc : 0 ≤ c)
    (hsize : 2 * r + d * H ≤ n) (hcover : r ≤ (H - q) * min b (1 - b))
    (he : 0 ≤ εA) (hg : εA ≤ γ) (heC : 0 ≤ εC)
    (hu : δ ≤ 1 / 2) (hbias : |1 - 2 * b| ^ q ≤ 2 * δ)
    (hσ : B - εσ ≤ mean p (F.history v) σ)
    (hA : γ - εA ≤ prob p (F.history v) (active P t))
    {s : ℕ} {j : Bool → ℕ} (hx : x ∉ P)
    (ha : ArrayEvidence p (F.history v) C P t (d + s) q x j b)
    (hscale : ∀ y, c * penalty a (p x) y - εC ≤
      n * (j y * (1 / 2 - δ) ^ (d + s) * (γ - εA)))
    (hz : DigitEvidence p (F.history v) P S t d q b Z)
    (hpath : Pathwise (F.history v) (active P t) C (early T) σ Z U n r H q d) :
    B + 2 * H * γ + c * mean p (F.history v) (wrong p x a) -
      (εσ + digitLoss H γ εA δ q d + passLoss n r H c (p x) εC d) ≤
      mean p (F.history v) U := by
  have hv : F.history v v := rfl
  have hfree : HasUnread (F.history v) P T := by
    intro u hw hE
    obtain ⟨i, hi, hf, hu'⟩ := hexit u hw hE
    exact ⟨i, hi, F.history_free hf, hu'⟩
  have hbill := conditional_bill hp hv ht hb hfree hq hcover hpath
  have hdigit := digit_payment hp hv hz hu hbias hq he hg hA
  have hC := pass_from_arrays F v hp hx hn hu hbias hA ha hscale
  have hpass := pass_payment hp hv hn hr ((Nat.cast_nonneg _).trans hq) hc hsize heC hC
  linarith only [hσ, hdigit, hpass, hbill]

/-- Add the price already paid for the label. If it was still unread,
the average wrong-guess penalty supplies the full price instead. -/
theorem include_label (F : Tree ι) (v : World ι) (hp : Interior p)
    {x : ι} {a : Bool} {c base loss : ℝ} (hc : 0 ≤ c) {U : Payoff ι}
    (h : base + c * mean p (F.history v) (wrong p x a) - loss ≤ mean p (F.history v) U) :
    base + c - loss ≤ mean p (F.history v) U + (if x ∈ F.reads v then c else 0) := by
  have hv : F.history v v := rfl
  split
  · linarith only [h, mul_nonneg hc (penalty_nonneg hp hv x a)]
  · next hx =>
      rw [unread_penalty hp hv (F.history_free hx), mul_one] at h
      simpa using h

/-! ## Boundary cases for the conditional rejection bound -/

theorem active_zero (ht : 2 ≤ t) {w : World ι} (h : ∀ j ∈ P, w j = false) :
    active P t w := by
  have h0 : countOnes P w = 0 := sum_eq_zero fun j hj => by simp [h j hj]
  exact ⟨0, Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide : 0 < 2) ht),
    by simp [h0]⟩

/-- With all other primaries fixed at zero, rejection occurs exactly when
the last bit is true. This attains (6) for a bias at most one half. -/
theorem last_bit (hp : Interior p) (hv : D v) (ht : 2 ≤ t) {i : ι}
    (hi : i ∈ P) (hf : Free D i)
    (h0 : ∀ w, D w → ∀ j ∈ P, j ≠ i → w j = false) :
    prob p D (fun w => ¬ active P t w) = p i := by
  have he : mean p D (flag (fun w => ¬ active P t w)) =
      prob p D (fun w => w i = true) := by
    apply mean_eq
    intro w hw
    cases hx : w i with
    | false =>
      have ha : active P t w := by
        apply active_zero ht
        intro j hj
        by_cases h : j = i
        · exact h.symm ▸ hx
        · exact h0 w hw j hj h
      simp [flag, ha, hx]
    | true =>
      have ha : active P t (flip i w) := by
        apply active_zero ht
        intro j hj
        by_cases h : j = i
        · simp [h, hx]
        · exact (flip_other w h).trans (h0 w hw j hj h)
      have hn : ¬ active P t w := fun h => active_exclusive ht hi w ⟨h, ha⟩
      simp [flag, hn, hx]
  exact he.trans (free_split hp hv hf true)

/-- A record that fixes every primary at zero has zero rejection probability.
Dropping the unread-coordinate condition in (6) would permit this record. -/
theorem fully_read_zero (F : Tree ι) (hp : Interior p) (ht : 2 ≤ t)
    (hs : P ⊆ F.reads v) (h0 : ∀ i ∈ P, v i = false) :
    prob p (F.history v) (fun w => ¬ active P t w) = 0 := by
  have hv : F.history v v := rfl
  refine Eq.trans ?_ (mean_const hp hv 0)
  apply mean_eq
  intro w hw
  have ha : active P t w := active_zero ht fun i hi =>
    ((F.trace_iff v w).mp hw i (hs hi)).trans (h0 i hi)
  simp [flag, ha]

end GroupEarly

end

#print axioms GroupEarly.mass_univ
#print axioms GroupEarly.Tree.conditional_product
#print axioms GroupEarly.adaptive_answers
#print axioms GroupEarly.at_reach
#print axioms GroupEarly.early_joint
#print axioms GroupEarly.early_repayment
#print axioms GroupEarly.unread_penalty
#print axioms GroupEarly.DigitPlan.geometric_count
#print axioms GroupEarly.digit_payment
#print axioms GroupEarly.label_activation
#print axioms GroupEarly.factor_mean
#print axioms GroupEarly.parity_product
#print axioms GroupEarly.pass_from_arrays
#print axioms GroupEarly.conditional_bill
#print axioms GroupEarly.crossing_bound
#print axioms GroupEarly.include_label
#print axioms GroupEarly.last_bit
#print axioms GroupEarly.fully_read_zero
