import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A lower bound for free-termination binary signals

Lemma 1 of `review/structure/principal/reversal.md`. All masses are real.
Indices of a signal can have identical supports. A zero-mass support is legal.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace RevCharge

/-! ## The charge per unit mass -/

/-- The three upper bounds are simultaneously active constraints. -/
def c (x : ℝ) : ℝ :=
  min x (min (x / 3 + 1 / 12) (max 0 (1 / 2 - 2 * x / 3)))

theorem c_le_self (x : ℝ) : c x ≤ x := min_le_left _ _

theorem c_le_middle (x : ℝ) : c x ≤ x / 3 + 1 / 12 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem c_le_last (x : ℝ) : c x ≤ max 0 (1 / 2 - 2 * x / 3) :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem c_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ c x :=
  le_min hx (le_min (by linarith) (le_max_left _ _))

@[simp] theorem c_zero : c 0 = 0 := le_antisymm (c_le_self 0) (c_nonneg le_rfl)

theorem c_vanishes {x : ℝ} (hx : 3 / 4 ≤ x) : c x = 0 := by
  apply le_antisymm _ (c_nonneg (by linarith))
  exact (c_le_last x).trans (max_le le_rfl (by linarith))

/-- A cross-multiplied version that includes the origin. -/
theorem cross {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : c y * x ≤ c x * y := by
  have hy := hx.trans hxy
  conv_rhs => unfold c
  rw [min_mul_of_nonneg _ _ hy, min_mul_of_nonneg _ _ hy]
  refine le_min ?_ (le_min ?_ ?_)
  · rw [mul_comm x y]
    exact mul_le_mul_of_nonneg_right (c_le_self y) hx
  · linarith only [mul_le_mul_of_nonneg_right (c_le_middle y) hx, hxy]
  · refine (mul_le_mul_of_nonneg_right (c_le_last y) hx).trans ?_
    rw [max_mul_of_nonneg _ _ hx, max_mul_of_nonneg _ _ hy, zero_mul, zero_mul]
    exact max_le_max le_rfl (by linarith only [hxy])

/-- The value at zero is a bookkeeping convention, outside the monotonicity claim. -/
def rate (x : ℝ) : ℝ := c x / x

theorem rate_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : rate y ≤ rate x :=
  (div_le_div_iff (hx.trans_le hxy) hx).mpr (cross hx.le hxy)

@[simp] theorem mass_mul_rate (x : ℝ) : x * rate x = c x := by
  by_cases h : x = 0
  · simp [h]
  · unfold rate
    rw [mul_comm, div_mul_cancel₀ _ h]

/-- The form used for transporting flow, valid even when the source has mass zero. -/
theorem reprice {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x * rate y ≤ c x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  · exact (mul_le_mul_of_nonneg_left (rate_antitone h hxy) hx).trans_eq (mass_mul_rate x)

theorem c_subadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : c (x + y) ≤ c x + c y := by
  calc
    c (x + y) = (x + y) * rate (x + y) := (mass_mul_rate _).symm
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (reprice hx (le_add_of_nonneg_right hy))
        (reprice hy (le_add_of_nonneg_left hx))

/-! ## Paying the charges in a single codebook -/

section Code

variable {α κ : Type*} [DecidableEq κ]

private theorem one_key (s : Finset α) (key : α → κ) (hk : Set.InjOn key ↑s)
    (t : κ) {p : ℝ} (hp : 0 ≤ p) :
    (∑ i ∈ s, if key i = t then p else 0) ≤ p := by
  calc
    _ = ∑ j ∈ s.image key, if j = t then p else 0 := (sum_image hk).symm
    _ ≤ _ := by
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · exact hp

/-- There is room for only one empty word and two one-bit words. This also
applies to ranks, using their own injective keys. No ordering of masses is needed.

When the empty word has mass at most 3/4, add a surcharge of 2x/3 everywhere.
A credit of 1/2 at the empty word and 1/12 at each one-bit word suffices.
Their sum is exactly the total surcharge. -/
theorem charge_le_length (s : Finset α) (x : α → ℝ) (len : α → ℕ)
    (key : α → κ) (hk : Set.InjOn key ↑s) (e l r : κ)
    (he : ∀ i ∈ s, len i = 0 → key i = e)
    (ho : ∀ i ∈ s, len i = 1 → key i = l ∨ key i = r)
    (hx : ∀ i ∈ s, 0 ≤ x i) (ht : ∑ i ∈ s, x i = 1) :
    ∑ i ∈ s, c (x i) ≤ ∑ i ∈ s, x i * (len i : ℝ) := by
  by_cases h : ∀ i ∈ s, len i = 0 → x i ≤ 3 / 4
  · have local_bound (i : α) (hi : i ∈ s) :
        c (x i) + 2 / 3 * x i ≤ x i * (len i : ℝ) +
          (if key i = e then 1 / 2 else 0) +
          (if key i = l then 1 / 12 else 0) +
          (if key i = r then 1 / 12 else 0) := by
      have nonneg (t : κ) (a : ℝ) (ha : 0 ≤ a) :
          0 ≤ if key i = t then a else 0 := by split <;> first | exact ha | exact le_rfl
      have ne := nonneg e (1 / 2) (by norm_num)
      have nl := nonneg l (1 / 12) (by norm_num)
      have nr := nonneg r (1 / 12) (by norm_num)
      by_cases h0 : len i = 0
      · have hc := c_le_last (x i)
        rw [max_eq_right (by linarith only [h i hi h0] : 0 ≤ 1 / 2 - 2 * x i / 3)] at hc
        rw [if_pos (he i hi h0), h0, Nat.cast_zero]
        linarith only [hc, nl, nr]
      by_cases h1 : len i = 1
      · rw [h1, Nat.cast_one]
        rcases ho i hi h1 with hl | hr
        · rw [if_pos hl]
          linarith only [c_le_middle (x i), ne, nr]
        · rw [if_pos hr]
          linarith only [c_le_middle (x i), ne, nl]
      · have large : (2 : ℝ) ≤ len i := by exact_mod_cast (show 2 ≤ len i by omega)
        linarith only [mul_le_mul_of_nonneg_left large (hx i hi), c_le_self (x i),
          hx i hi, ne, nl, nr]
    have total := sum_le_sum local_bound
    simp only [sum_add_distrib, ← mul_sum, ht] at total
    linarith only [total, one_key s key hk e (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      one_key s key hk l (show (0 : ℝ) ≤ 1 / 12 by norm_num),
      one_key s key hk r (show (0 : ℝ) ≤ 1 / 12 by norm_num)]
  · push_neg at h
    obtain ⟨i, hi, h0, hbig⟩ := h
    refine sum_le_sum fun j hj => ?_
    by_cases hz : len j = 0
    · have eq : j = i := hk hj hi ((he j hj hz).trans (he i hi h0).symm)
      subst j
      rw [c_vanishes hbig.le, h0, Nat.cast_zero, mul_zero]
    · have one : (1 : ℝ) ≤ len j := by exact_mod_cast (show 1 ≤ len j by omega)
      exact (c_le_self _).trans (le_mul_of_one_le_right (hx j hj) one)

end Code

/-- Ranks start at zero in Lean. In particular this pays the charges of
decreasing block masses in the manuscript's sorted length formula. -/
theorem sorted_charge {k : ℕ} (x : Fin k → ℝ) (hx : ∀ j, 0 ≤ x j)
    (ht : ∑ j, x j = 1) :
    ∑ j, c (x j) ≤ ∑ j, x j * (Nat.log 2 (j.val + 1) : ℝ) := by
  refine charge_le_length univ x (fun j => Nat.log 2 (j.val + 1)) Fin.val
    (fun _ _ _ _ h => Fin.ext h) 0 1 2 ?_ ?_ (fun i _ => hx i) ht
  · intro i _ h
    have h' := Nat.log_eq_zero_iff.mp h
    omega
  · intro i _ h
    have h' := Nat.log_eq_one_iff'.mp h
    omega

/-- Actual words have no prefix or delimiter constraint. -/
theorem binary_charge (s : Finset (List Bool)) (x : List Bool → ℝ)
    (hx : ∀ w ∈ s, 0 ≤ x w) (ht : ∑ w ∈ s, x w = 1) :
    ∑ w ∈ s, c (x w) ≤ ∑ w ∈ s, x w * (w.length : ℝ) := by
  refine charge_le_length s x List.length id (fun _ _ _ _ h => h)
    [] [false] [true] ?_ ?_ hx ht
  · intro w _ h
    exact List.length_eq_zero.mp h
  · rintro (_ | ⟨b, tail⟩) _ h
    · simp at h
    · have htail : tail = [] := by simpa using h
      subst tail
      cases b <;> simp

/-! ## Flow and finite signals -/

section Flow

variable {α β I : Type*} [Fintype β]

/-- Each source can spend at most its available weight. Only positive flow
requires a comparison of masses. The column weights need not sum to one. -/
theorem transport (s : Finset α) (x r : α → ℝ) (y : β → ℝ) (z : α → β → ℝ)
    (hx : ∀ a ∈ s, 0 ≤ x a) (hz : ∀ a ∈ s, ∀ b, 0 ≤ z a b)
    (hrow : ∀ a ∈ s, ∑ b, z a b ≤ r a)
    (hsize : ∀ a ∈ s, ∀ b, 0 < z a b → x a ≤ y b) :
    ∑ b, (∑ a ∈ s, z a b * x a) * rate (y b) ≤ ∑ a ∈ s, r a * c (x a) := by
  calc
    _ = ∑ a ∈ s, ∑ b, z a b * (x a * rate (y b)) := by
      simp_rw [sum_mul, mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun a ha => ?_
      calc
        _ ≤ ∑ b, z a b * c (x a) := by
          refine sum_le_sum fun b _ => ?_
          rcases (hz a ha b).eq_or_lt with h | h
          · simp [← h]
          · exact mul_le_mul_of_nonneg_left (reprice (hx a ha) (hsize a ha b h)) h.le
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hrow a ha) (c_nonneg (hx a ha))

/-- A block's prior mass. -/
def mass (v : I → ℝ) (A : Finset I) : ℝ := ∑ i ∈ A, v i

theorem mass_nonneg {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) (A : Finset I) :
    0 ≤ mass v A := sum_nonneg fun i _ => hv i

theorem mass_mono {v : I → ℝ} (hv : ∀ i, 0 ≤ v i) {A B : Finset I} (h : A ⊆ B) :
    mass v A ≤ mass v B := sum_le_sum_of_subset_of_nonneg h fun i _ _ => hv i

/-- The charge of a labelled family with frequencies r. -/
def J (v : I → ℝ) (s : Finset α) (A : α → Finset I) (r : α → ℝ) : ℝ :=
  ∑ a ∈ s, r a * c (mass v (A a))

variable [Fintype I] [DecidableEq I]

/-- Conditional probabilities of a class signal. -/
def classLaw (B : β → Finset I) (q : β → ℝ) (i : I) (b : β) : ℝ :=
  if i ∈ B b then q b else 0

/-- An arbitrary signal is priced by its output probabilities under v and
the mass of a support for each output. Supports may be supersets. -/
def signalCharge (v : I → ℝ) (B : β → Finset I) (g : I → β → ℝ) : ℝ :=
  ∑ b, (∑ i, v i * g i b) * rate (mass v (B b))

private theorem incidence (v : I → ℝ) (A : Finset I) (t : ℝ) :
    (∑ i, v i * (if i ∈ A then t else 0)) = t * mass v A := by
  have hA : univ.filter (fun i => i ∈ A) = A := by ext i; simp
  simp only [mul_ite, mul_zero, ← sum_filter, hA, mass, ← sum_mul, mul_comm t]

theorem class_charge (v : I → ℝ) (B : β → Finset I) (q : β → ℝ) :
    signalCharge v B (classLaw B q) = J v univ B q := by
  unfold signalCharge classLaw J
  simp_rw [incidence, mul_assoc, mass_mul_rate]

/-- Reordering finite sums gives the weighted column identity. -/
theorem column_mass (v : I → ℝ) (s : Finset α) (A : α → Finset I)
    (z : α → ℝ) (g : I → ℝ)
    (h : ∀ i, (∑ a ∈ s, if i ∈ A a then z a else 0) = g i) :
    (∑ a ∈ s, z a * mass v (A a)) = ∑ i, v i * g i := by
  simp_rw [← h, mul_sum]
  rw [sum_comm (s := univ) (t := s)]
  exact sum_congr rfl fun a _ => (incidence v (A a) (z a)).symm

/-- Nonnegative flows imply support inclusion, even if the prior has zeros. -/
theorem signal_charge_le (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (s : Finset α) (A : α → Finset I) (r : α → ℝ)
    (B : β → Finset I) (g : I → β → ℝ) (z : α → β → ℝ)
    (hz : ∀ a ∈ s, ∀ b, 0 ≤ z a b) (hrow : ∀ a ∈ s, ∑ b, z a b ≤ r a)
    (hcol : ∀ i b, (∑ a ∈ s, if i ∈ A a then z a b else 0) = g i b)
    (hsupp : ∀ i b, i ∉ B b → g i b = 0) :
    signalCharge v B g ≤ J v s A r := by
  have sizes (a : α) (ha : a ∈ s) (b : β) (hp : 0 < z a b) :
      mass v (A a) ≤ mass v (B b) := by
    apply mass_mono hv
    intro i hi
    by_contra h
    have hzero := (hcol i b).trans (hsupp i b h)
    have hnn (a' : α) (ha' : a' ∈ s) : 0 ≤ if i ∈ A a' then z a' b else 0 := by
      split
      · exact hz a' ha' b
      · exact le_rfl
    have heq := (sum_eq_zero_iff_of_nonneg hnn).mp hzero a ha
    rw [if_pos hi] at heq
    exact hp.ne' heq
  have cols (b : β) : (∑ a ∈ s, z a b * mass v (A a)) = ∑ i, v i * g i b :=
    column_mass v s A (fun a => z a b) (fun i => g i b) (fun i => hcol i b)
  unfold signalCharge
  simp_rw [← cols]
  exact transport s (fun a => mass v (A a)) r (fun b => mass v (B b)) z
    (fun a _ => mass_nonneg hv (A a)) hz hrow sizes

/-- The manuscript's refinement constraints require the column equations
only inside each target block. No realizability or normalization is needed. -/
theorem fractional_refinement (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (s : Finset α) (A : α → Finset I) (r : α → ℝ)
    (B : β → Finset I) (q : β → ℝ) (z : α → β → ℝ)
    (hz : ∀ a ∈ s, ∀ b, 0 ≤ z a b)
    (hs : ∀ a ∈ s, ∀ b, 0 < z a b → A a ⊆ B b)
    (hrow : ∀ a ∈ s, ∑ b, z a b = r a)
    (hcol : ∀ b, ∀ i ∈ B b, (∑ a ∈ s, if i ∈ A a then z a b else 0) = q b) :
    J v univ B q ≤ J v s A r := by
  rw [← class_charge]
  refine signal_charge_le v hv s A r B _ z hz (fun a ha => (hrow a ha).le) ?_ ?_
  · intro i b
    unfold classLaw
    split
    · exact hcol b i ‹_›
    · rename_i hi
      refine sum_eq_zero fun a ha => ?_
      split
      · rename_i hia
        exact (hz a ha b).eq_or_lt.elim Eq.symm fun hp => (hi (hs a ha b hp hia)).elim
      · rfl
  · intro i b hi
    exact if_neg hi

end Flow

/-! ## Finite public randomness and stochastic decoding -/

/-- Fixing the public draw leaves a deterministic encoder. The receiver has
access to that draw and the word, and can randomize further. -/
structure Protocol (I β Ω : Type*) [Fintype β] [Fintype Ω] where
  p : Ω → ℝ
  send : Ω → I → List Bool
  decode : Ω → List Bool → β → ℝ
  p_nonneg : ∀ ω, 0 ≤ p ω
  p_total : ∑ ω, p ω = 1
  decode_nonneg : ∀ ω w b, 0 ≤ decode ω w b
  decode_total : ∀ ω w, ∑ b, decode ω w b = 1

namespace Protocol

variable {I β Ω : Type*} [Fintype β] [Fintype Ω] (P : Protocol I β Ω)

def law (i : I) (b : β) : ℝ := ∑ ω, P.p ω * P.decode ω (P.send ω i) b

def cost (i : I) : ℝ := ∑ ω, P.p ω * ((P.send ω i).length : ℝ)

variable [Fintype I]

/-- A common finite codebook, including words unused on a particular draw. -/
def words : Finset (List Bool) := univ.biUnion fun ω => univ.image (P.send ω)

theorem sent_mem (ω : Ω) (i : I) : P.send ω i ∈ P.words :=
  mem_biUnion.mpr ⟨ω, mem_univ _, mem_image_of_mem (P.send ω) (mem_univ i)⟩

def fiber (ω : Ω) (w : List Bool) : Finset I := univ.filter fun i => P.send ω i = w

/-- Group inputs by equality of the word on a given draw. -/
theorem by_word (v : I → ℝ) (ω : Ω) (f : List Bool → ℝ) :
    ∑ w ∈ P.words, mass v (P.fiber ω w) * f w = ∑ i, v i * f (P.send ω i) := by
  unfold mass fiber
  simp_rw [sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, if_pos (P.sent_mem ω i)]

/-- Charges of all the message classes before decoding, averaged over draws. -/
theorem code_charge_le (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1) :
    J v (univ ×ˢ P.words) (fun t => P.fiber t.1 t.2) (fun t => P.p t.1) ≤
      ∑ i, v i * P.cost i := by
  unfold J cost
  rw [sum_product]
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_le_sum fun ω _ => ?_
  have hmass : ∑ w ∈ P.words, mass v (P.fiber ω w) = 1 := by
    simpa only [mul_one, ht] using P.by_word v ω (fun _ => 1)
  have cut := binary_charge P.words (fun w => mass v (P.fiber ω w))
    (fun _ _ => mass_nonneg hv _) hmass
  rw [P.by_word v ω (fun w => (w.length : ℝ))] at cut
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left cut (P.p_nonneg ω)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

variable [DecidableEq I]

/-- The output law of any finite protocol satisfies the weighted lower bound.
The left side permits arbitrary output probabilities on each support. -/
theorem weighted (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (B : β → Finset I) (hs : ∀ i b, i ∉ B b → P.law i b = 0) :
    signalCharge v B P.law ≤ ∑ i, v i * P.cost i := by
  refine le_trans ?_ (P.code_charge_le v hv ht)
  refine signal_charge_le v hv _ _ _ B P.law
    (fun t b => P.p t.1 * P.decode t.1 t.2 b)
    (fun t _ b => mul_nonneg (P.p_nonneg _) (P.decode_nonneg _ _ _)) ?_ ?_ hs
  · intro t _
    rw [← mul_sum, P.decode_total, mul_one]
  · intro i b
    rw [sum_product]
    unfold law
    refine sum_congr rfl fun ω _ => ?_
    simp only [fiber, mem_filter, mem_univ, true_and, sum_ite_eq, if_pos (P.sent_mem ω i)]

theorem weighted_class (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (B : β → Finset I) (q : β → ℝ) (h : P.law = classLaw B q) :
    J v univ B q ≤ ∑ i, v i * P.cost i := by
  rw [← class_charge, ← h]
  apply P.weighted v hv ht B
  intro i b hi
  rw [h, classLaw, if_neg hi]

theorem average_le_budget (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    {L : ℝ} (hL : ∀ i, P.cost i ≤ L) : ∑ i, v i * P.cost i ≤ L := by
  calc
    _ ≤ ∑ i, v i * L := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL i) (hv i)
    _ = L := by rw [← sum_mul, ht, one_mul]

/-- A common upper bound on expected lengths (in particular their maximum)
dominates the charge. -/
theorem le_budget (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (B : β → Finset I) (q : β → ℝ) (h : P.law = classLaw B q)
    {L : ℝ} (hL : ∀ i, P.cost i ≤ L) : J v univ B q ≤ L := by
  exact (P.weighted_class v hv ht B q h).trans (P.average_le_budget v hv ht hL)

/-- Probability that a nonempty block occurs as a whole message class.
The existential counts the draw once, regardless of the size of the block. -/
def frequency (D : Finset I) : ℝ :=
  ∑ ω, if ∃ j ∈ D, P.fiber ω (P.send ω j) = D then P.p ω else 0

/-- Keep the code and replace the decoder by a report of the message class. -/
def report : Protocol I (Finset I) Ω where
  p := P.p
  send := P.send
  decode := fun ω w D => if P.fiber ω w = D then 1 else 0
  p_nonneg := P.p_nonneg
  p_total := P.p_total
  decode_nonneg := by
    intro ω w D
    by_cases h : P.fiber ω w = D <;> simp [h]
  decode_total := by intro ω w; simp

theorem report_law : P.report.law = classLaw id P.frequency := by
  funext i D
  have occurs (ω : Ω) : P.fiber ω (P.send ω i) = D ↔
      i ∈ D ∧ ∃ j ∈ D, P.fiber ω (P.send ω j) = D := by
    constructor
    · intro h
      have hi : i ∈ D := by rw [← h]; simp [fiber]
      exact ⟨hi, i, hi, h⟩
    · rintro ⟨hi, j, _, hj⟩
      rw [← hj] at hi
      have same : P.send ω i = P.send ω j := (mem_filter.mp hi).2
      rw [same, hj]
  unfold law classLaw frequency
  change (∑ ω, P.p ω * (if P.fiber ω (P.send ω i) = D then (1 : ℝ) else 0)) = _
  by_cases hi : i ∈ D
  · simp only [id_eq, hi, if_true, occurs, true_and, mul_ite, mul_one, mul_zero]
  · simp [hi, occurs]

/-- The weighted bound before taking the constrained infimum F(r). -/
theorem frequency_weighted (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1) :
    J v univ id P.frequency ≤ ∑ i, v i * P.cost i :=
  P.report.weighted_class v hv ht id P.frequency P.report_law

end Protocol

/-! ## The infimum over protocols -/

section Price

variable {I β : Type*} [Fintype β]

/-- A budget bounds the expected number of bits for *each* input.
The public alphabet ranges over all finite types in the first universe. -/
def budgets (g : I → β → ℝ) : Set ℝ :=
  {L | ∃ (Ω : Type) (_ : Fintype Ω) (P : Protocol I β Ω),
    P.law = g ∧ ∀ i, P.cost i ≤ L}

def price (g : I → β → ℝ) : ℝ := sInf (budgets g)

variable [Fintype I] [Nonempty I]

/-- Feasibility follows just from stochastic rows. Send the input index
in unary and sample the row. No minimizer or compactness is needed. -/
theorem budgets_nonempty (g : I → β → ℝ) (hn : ∀ i b, 0 ≤ g i b)
    (ht : ∀ i, ∑ b, g i b = 1) : (budgets g).Nonempty := by
  let f := Fintype.equivFin I
  let enc (i : I) := List.replicate (f i).val false
  have inj : Function.Injective enc := by
    intro i j h
    apply f.injective
    apply Fin.ext
    simpa only [enc, List.length_replicate] using congrArg List.length h
  let P : Protocol I β Unit :=
    { p := fun _ => 1
      send := fun _ => enc
      decode := fun _ w => g (Function.invFun enc w)
      p_nonneg := fun _ => zero_le_one
      p_total := by simp
      decode_nonneg := fun _ _ _ => hn _ _
      decode_total := fun _ _ => ht _ }
  refine ⟨(Fintype.card I : ℝ), Unit, inferInstance, P, ?_, ?_⟩
  · funext i b
    have back := Function.leftInverse_invFun inj i
    simp [Protocol.law, P, back]
  · intro i
    simp only [Protocol.cost, P, Fintype.sum_unique, one_mul, enc, List.length_replicate]
    exact_mod_cast (f i).isLt.le

variable [DecidableEq I]

/-- Weighted lower bound for any row-stochastic finite output law. -/
theorem signal_price (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (B : β → Finset I) (g : I → β → ℝ) (hn : ∀ i b, 0 ≤ g i b)
    (hg : ∀ i, ∑ b, g i b = 1) (hs : ∀ i b, i ∉ B b → g i b = 0) :
    signalCharge v B g ≤ price g := by
  apply le_csInf (budgets_nonempty g hn hg)
  rintro L ⟨Ω, inst, P, rfl, hL⟩
  exact (P.weighted v hv ht B hs).trans (P.average_le_budget v hv ht hL)

/-- Lemma 1 for free termination. For realizable frequencies the row
normalization says that exactly one reported class contains each input. -/
theorem lemma1 (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (B : β → Finset I) (q : β → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hcover : ∀ i, ∑ b, classLaw B q i b = 1) :
    J v univ B q ≤ price (classLaw B q) := by
  rw [← class_charge]
  refine signal_price v hv ht B _ ?_ hcover (fun i b hi => if_neg hi)
  intro i b
  unfold classLaw
  split
  · exact hq b
  · exact le_rfl

end Price

/-! ## Stress test of the nonnegativity assumption -/

namespace Signed

/-- The full block and the two singletons. -/
def block : Option Bool → Finset Bool
  | none => univ
  | some i => {i}

def prior (_ : Bool) : ℝ := 1 / 2
def r (a : Option Bool) : ℝ := if a = none then 1 else 0
def q (a : Option Bool) : ℝ := if a = none then 0 else 1

/-- Each singleton sends one unit to itself and minus one to the full set. -/
def z (a b : Option Bool) : ℝ :=
  if a = b then 1 else if b = none then -1 else 0

/-- Even support inclusion for every *nonzero* entry and all row and column
equations are insufficient if negative entries are allowed. -/
theorem counterexample :
    z (some true) none = -1 ∧
    (∀ a b, z a b ≠ 0 → block a ⊆ block b) ∧
    (∀ a, ∑ b, z a b = r a) ∧
    (∀ i b, (∑ a, if i ∈ block a then z a b else 0) = classLaw block q i b) ∧
    J prior univ block r = 0 ∧ J prior univ block q = 1 / 3 ∧
    J prior univ block r < J prior univ block q := by
  have costs : J prior univ block r = 0 ∧ J prior univ block q = 1 / 3 := by
    norm_num [J, Fintype.sum_option, Fintype.sum_bool, r, q, block, mass, prior,
      c, min_def, max_def]
  refine ⟨by simp [z], ?_, ?_, ?_, costs.1, costs.2, ?_⟩
  · intro a b h
    by_cases hab : a = b
    · exact hab ▸ Subset.rfl
    by_cases hb : b = none
    · subst b
      exact subset_univ _
    · simp [z, hab, hb] at h
  · rintro (_ | (_ | _)) <;> norm_num [Fintype.sum_option, Fintype.sum_bool, z, r]
  · rintro (_ | _) (_ | (_ | _)) <;>
      norm_num [Fintype.sum_option, Fintype.sum_bool, z, block, q, classLaw]
  · rw [costs.1, costs.2]
    norm_num

end Signed

#print axioms rate_antitone
#print axioms sorted_charge
#print axioms binary_charge
#print axioms fractional_refinement
#print axioms signal_charge_le
#print axioms Protocol.weighted
#print axioms Protocol.frequency_weighted
#print axioms Protocol.le_budget
#print axioms budgets_nonempty
#print axioms signal_price
#print axioms lemma1
#print axioms Signed.counterexample

end RevCharge
