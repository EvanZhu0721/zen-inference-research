import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Finset

set_option autoImplicit false

open Finset
noncomputable section
namespace PageFlow

/-!
# One page reader for every table

The key identity is a signed identity. Nonnegativity enters only when
turning the weights into conditional choices and in the converse.
All page sets are finsets. Replies may vary in type from page to page.
-/

variable {I Y : Type*} {R : I → Type*}

section BooleanLattice
variable [DecidableEq I]

/-- Equation (3), for an arbitrary real function on the Boolean lattice. -/
def mob (f : Finset I → ℝ) (S : Finset I) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * f T

theorem mob_insert (f : Finset I → ℝ) {S : Finset I} {j : I} (hj : j ∉ S) :
    mob f (insert j S) = mob (fun T ↦ f (insert j T) - f T) S := by
  unfold mob
  rw [sum_powerset_insert hj, ← sum_add_distrib]
  refine sum_congr rfl fun T hT ↦ ?_
  have h := mem_powerset.mp hT
  have hjT : j ∉ T := fun ht ↦ hj (h ht)
  rw [card_insert_of_not_mem hj, card_insert_of_not_mem hjT, Nat.add_sub_add_right,
    Nat.succ_sub (card_le_card h), pow_succ, mul_neg_one, neg_mul, mul_sub,
    sub_eq_add_neg, add_comm]

theorem zeta_mob (f : Finset I → ℝ) (A : Finset I) :
    ∑ S ∈ A.powerset, mob f S = f A := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [mob]
  | @insert j A hj ih =>
    rw [sum_powerset_insert hj, ih]
    have h : (∑ S ∈ A.powerset, mob f (insert j S)) =
        ∑ S ∈ A.powerset, mob (fun T ↦ f (insert j T) - f T) S := by
      refine sum_congr rfl fun S hS ↦ mob_insert f ?_
      exact fun hjs ↦ hj (mem_powerset.mp hS hjs)
    rw [h, ih, add_sub_cancel]

theorem zeta_injective {f g : Finset I → ℝ}
    (h : ∀ A : Finset I, ∑ S ∈ A.powerset, f S = ∑ S ∈ A.powerset, g S) (A : Finset I) :
    f A = g A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have ha : A ∈ A.powerset := mem_powerset.mpr (Subset.refl _)
    have he : ∑ S ∈ A.powerset.erase A, f S = ∑ S ∈ A.powerset.erase A, g S := by
      refine sum_congr rfl fun S hS ↦ ih S ?_
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨mem_powerset.mp (mem_erase.mp hS).2, (mem_erase.mp hS).1⟩
    have ht := h A
    rw [← sum_erase_add _ f ha, ← sum_erase_add _ g ha, he] at ht
    exact add_left_cancel ht

end BooleanLattice

abbrev Table (R : I → Type*) := (i : I) → R i

/-- Agreement on precisely the coordinates that the reader may use. -/
def Agree (x z : Table R) (S : Finset I) : Prop := ∀ j ∈ S, x j = z j

theorem Agree.restrict {x z : Table R} {A S : Finset I}
    (h : Agree x z A) (hs : S ⊆ A) : Agree x z S := fun j hj ↦ h j (hs hj)

/-- Public target laws on the full Cartesian product of replies. -/
structure Law (R : I → Type*) (Y : Type*) [Fintype Y] where
  prob : Table R → Y → ℝ
  nonneg : ∀ x y, 0 ≤ prob x y
  total : ∀ x, ∑ y, prob x y = 1

variable [Fintype Y]

/-- The actual lower envelope (1). The completion set always contains x. -/
def b (P : Law R Y) (x : Table R) (y : Y) (A : Finset I) : ℝ :=
  sInf {r | ∃ z, Agree x z A ∧ P.prob z y = r}

theorem b_local (P : Law R Y) (y : Y) {x z : Table R} {S : Finset I}
    (h : Agree x z S) : b P x y S = b P z y S := by
  have he : ∀ w, Agree x w S ↔ Agree z w S := fun w ↦
    ⟨fun hw j hj ↦ (h j hj).symm.trans (hw j hj),
      fun hw j hj ↦ (h j hj).trans (hw j hj)⟩
  simp only [b, he]

theorem b_full [Fintype I] (P : Law R Y) (x : Table R) (y : Y) :
    b P x y univ = P.prob x y := by
  have he : {r | ∃ z, Agree x z univ ∧ P.prob z y = r} = {P.prob x y} := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hx : x = z := funext fun j ↦ hz j (mem_univ j)
      exact congrArg (fun w ↦ P.prob w y) hx.symm
    · rintro (rfl : r = P.prob x y)
      exact ⟨x, fun _ _ ↦ rfl, rfl⟩
  rw [b, he, csInf_singleton]

variable [DecidableEq I]

/-- Equation (7). An output may have no exceptional page. -/
def Distinguished (P : Law R Y) (u : Table R) : Prop :=
  ∀ y, ∃ g : Option I, ∀ (j : I), g ≠ some j → ∀ x : Table R, x j = u j →
    ∀ A : Finset I, j ∉ A → b P x y (insert j A) = b P x y A

def m (P : Law R Y) (x : Table R) (y : Y) := mob (b P x y)

def p (P : Law R Y) (x : Table R) (S : Finset I) := ∑ y, m P x y S

theorem m_local (P : Law R Y) (y : Y) {x z : Table R} {S : Finset I}
    (h : Agree x z S) : m P x y S = m P z y S := by
  unfold m mob
  refine sum_congr rfl fun T ht ↦ ?_
  rw [b_local P y (h.restrict (mem_powerset.mp ht))]

theorem p_local (P : Law R Y) {x z : Table R} {S : Finset I}
    (h : Agree x z S) : p P x S = p P z S :=
  sum_congr rfl fun y _ ↦ m_local P y h

theorem p_total [Fintype I] (P : Law R Y) (x : Table R) :
    ∑ S ∈ (univ : Finset I).powerset, p P x S = 1 := by
  unfold p m
  rw [sum_comm]
  simp only [zeta_mob, b_full, P.total]

/-- Pair cancellation for one nonexceptional coordinate in (3). -/
theorem m_zero (P : Law R Y) (x : Table R) (y : Y) {S : Finset I} {j : I}
    (hj : j ∈ S)
    (hb : ∀ A : Finset I, j ∉ A → b P x y (insert j A) = b P x y A) :
    m P x y S = 0 := by
  unfold m
  rw [← insert_erase hj, mob_insert _ (not_mem_erase _ _)]
  refine sum_eq_zero fun A ha ↦ ?_
  have hn : j ∉ A := fun h ↦ not_mem_erase _ _ (mem_powerset.mp ha h)
  simp only [hb A hn, sub_self, mul_zero]

/-- Support condition on aggregate coefficients. Even signed coefficients
are allowed here. -/
def OneDefault (P : Law R Y) (u : Table R) : Prop :=
  ∀ {x : Table R} {S : Finset I} {i j : I}, i ∈ S → j ∈ S → i ≠ j →
    x i = u i → x j = u j → p P x S = 0

theorem Distinguished.oneDefault {P : Law R Y} {u : Table R}
    (h : Distinguished P u) : OneDefault P u := by
  intro x S j k hj hk hne hxj hxk
  refine sum_eq_zero fun y _ ↦ ?_
  obtain ⟨g, hg⟩ := h y
  by_cases he : g = some j
  · have hn : g ≠ some k := by simpa [he] using hne
    exact m_zero P x y hk (hg k hn x hxk)
  · exact m_zero P x y hj (hg j he x hxj)

/-- Expand a sum when terms meeting B twice are zero. -/
theorem at_most_one (f : Finset I → ℝ) (A B : Finset I)
    (hd : ∀ j ∈ B, j ∉ A)
    (hz : ∀ S : Finset I, ∀ j ∈ B, ∀ k ∈ B, j ≠ k → j ∈ S → k ∈ S → f S = 0) :
    ∑ S ∈ (B ∪ A).powerset, f S =
      (∑ S ∈ A.powerset, f S) + ∑ j ∈ B, ∑ S ∈ A.powerset, f (insert j S) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert j B hj ih =>
    have hn : j ∉ B ∪ A := not_mem_union.mpr ⟨hj, hd j (mem_insert_self _ _)⟩
    have ht := ih (fun k hk ↦ hd k (mem_insert_of_mem hk))
      (fun S k hk l hl ↦ hz S k (mem_insert_of_mem hk) l (mem_insert_of_mem hl))
    have he : (∑ S ∈ A.powerset, f (insert j S)) =
        ∑ S ∈ (B ∪ A).powerset, f (insert j S) := by
      refine sum_subset (powerset_mono.mpr (subset_union_right)) fun S hs hna ↦ ?_
      obtain ⟨k, hk, hka⟩ := Finset.not_subset.mp (mt mem_powerset.mpr hna)
      have hkb := (mem_union.mp (mem_powerset.mp hs hk)).resolve_right hka
      exact hz _ j (mem_insert_self _ _) k (mem_insert_of_mem hkb)
        (fun e ↦ hj (e.symm ▸ hkb)) (mem_insert_self _ _) (mem_insert_of_mem hk)
    rw [insert_union, sum_powerset_insert hn, ht, ← he, sum_insert hj]
    ac_rfl

def fill (u x : Table R) (A : Finset I) : Table R := fun i ↦ if i ∈ A then x i else u i

def reset (u x : Table R) (j : I) : Table R := fun i ↦ if i = j then u i else x i

theorem agree_reset (u x : Table R) {S : Finset I} {j : I} (hj : j ∉ S) :
    Agree x (reset u x j) S := by
  intro k hk
  have hn : k ≠ j := fun he ↦ hj (he ▸ hk)
  simp [reset, hn]

/-- Equation (8). Only fresh j are legal actions. -/
def q (P : Law R Y) (u x : Table R) (S : Finset I) (j : I) :=
  p P (reset u x j) (insert j S)

theorem q_local (P : Law R Y) (u : Table R) (j : I) {x z : Table R} {S : Finset I}
    (h : Agree x z S) : q P u x S j = q P u z S j := by
  apply p_local
  intro i hi
  by_cases e : i = j
  · simp [reset, e]
  · simp [reset, e, h i ((mem_insert.mp hi).resolve_left e)]

variable [Fintype I]

section FiniteReplies
variable [∀ i, Fintype (R i)]

/-- Enumerate completions using arbitrary fillers. No equality test on
replies is needed, and duplicate probabilities do not affect the minimum. -/
def candidates (P : Law R Y) (x : Table R) (y : Y) (A : Finset I) : Finset ℝ :=
  univ.image (fun z : Table R ↦ P.prob (fill z x A) y)

theorem candidates_nonempty (P : Law R Y) (x : Table R) (y : Y) (A : Finset I) :
    (candidates P x y A).Nonempty :=
  ⟨_, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩

theorem b_finite (P : Law R Y) (x : Table R) (y : Y) (A : Finset I) :
    b P x y A = (candidates P x y A).min' (candidates_nonempty P x y A) := by
  rw [← Finset.Nonempty.csInf_eq_min', b]
  congr 1
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    have he : fill z x A = z := by
      funext i
      by_cases hi : i ∈ A
      · exact (if_pos hi).trans (hz i hi)
      · exact if_neg hi
    exact mem_image.mpr ⟨z, mem_univ _, by rw [he]⟩
  · intro hr
    obtain ⟨z, _, rfl⟩ := mem_image.mp (show r ∈ candidates P x y A from hr)
    exact ⟨fill z x A, fun _ hi ↦ (if_pos hi).symm, rfl⟩

end FiniteReplies

/-- Complete the table with u off A. Only sets inside A and sets
crossing its boundary at exactly one page can contribute. -/
theorem cut {P : Law R Y} {u : Table R} (h : OneDefault P u)
    (x : Table R) (A : Finset I) :
    (∑ S ∈ A.powerset, p P x S) +
      (∑ j ∈ univ \ A, ∑ S ∈ A.powerset, q P u x S j) = 1 := by
  let w := fill u x A
  have hw : ∀ i ∈ univ \ A, w i = u i :=
    fun i hi ↦ if_neg (mem_sdiff.mp hi).2
  have ht := at_most_one (p P w) A (univ \ A) (fun _ hi ↦ (mem_sdiff.mp hi).2)
    (fun _ j hj k hk hne hjs hks ↦ h hjs hks hne (hw j hj) (hw k hk))
  rw [sdiff_union_of_subset (subset_univ A), p_total] at ht
  rw [ht]
  congr 1
  · refine sum_congr rfl fun S hs ↦ p_local P ?_
    exact fun i hi ↦ (if_pos (mem_powerset.mp hs hi)).symm
  · refine sum_congr rfl fun j hj ↦ sum_congr rfl fun S hs ↦ p_local P ?_
    intro i hi
    by_cases e : i = j
    · subst i
      simp [reset, hw j hj]
    · have ha := mem_powerset.mp hs ((mem_insert.mp hi).resolve_left e)
      simp [reset, e, w, fill, ha]

section Edges

/-- For a fixed page, pair each internal edge with its other endpoint. -/
theorem edge_cancel (e : Finset I → I → ℝ) (A : Finset I) (j : I) :
    (∑ S ∈ A.powerset, if j ∉ S then e S j else 0) =
      (if j ∉ A then ∑ S ∈ A.powerset, e S j else 0) +
        ∑ S ∈ A.powerset, if j ∈ S then e (S.erase j) j else 0 := by
  by_cases hj : j ∈ A
  · have hn := not_mem_erase j A
    rw [if_neg (not_not.mpr hj), zero_add, ← insert_erase hj,
      sum_powerset_insert hn, sum_powerset_insert hn]
    simp only [mem_insert_self, not_true_eq_false, if_false, if_true,
      sum_const_zero, add_zero]
    rw [sum_eq_zero (f := fun S ↦ if j ∈ S then e (S.erase j) j else 0)
      (fun S hs ↦ if_neg (fun hjs ↦ hn (mem_powerset.mp hs hjs))), zero_add]
    refine sum_congr rfl fun S hs ↦ ?_
    have hjs : j ∉ S := fun hjs ↦ hn (mem_powerset.mp hs hjs)
    simp [hjs]
  · rw [if_pos hj, sum_eq_zero (f := fun S ↦ if j ∈ S then e (S.erase j) j else 0)
      (fun S hs ↦ if_neg (fun hjs ↦ hj (mem_powerset.mp hs hjs))), add_zero]
    exact sum_congr rfl fun S hs ↦ if_pos (fun hjs ↦ hj (mem_powerset.mp hs hjs))

/-- The Boolean lattice boundary formula, valid for arbitrary signed edge values. -/
theorem boundary (e : Finset I → I → ℝ) (A : Finset I) :
    (∑ S ∈ A.powerset, ∑ j ∈ univ \ S, e S j) =
      (∑ j ∈ univ \ A, ∑ S ∈ A.powerset, e S j) +
        ∑ S ∈ A.powerset, ∑ j ∈ S, e (S.erase j) j := by
  simp only [sdiff_eq_filter, sum_filter]
  rw [sum_comm]
  simp_rw [edge_cancel e A]
  rw [sum_add_distrib, sum_comm (s := univ) (t := A.powerset)]
  simp only [sum_ite_mem, univ_inter]

def source (S : Finset I) : ℝ := if S = ∅ then 1 else 0

def incoming (e : Finset I → I → ℝ) (S : Finset I) : ℝ :=
  source S + ∑ j ∈ S, e (S.erase j) j

theorem source_sum (A : Finset I) : ∑ S ∈ A.powerset, source S = 1 := by
  simp [source]

/-- Recover pointwise balances from all down-set cuts. -/
theorem balance_of_cuts (t : Finset I → ℝ) (e : Finset I → I → ℝ)
    (hc : ∀ A : Finset I,
      (∑ S ∈ A.powerset, t S) + (∑ j ∈ univ \ A, ∑ S ∈ A.powerset, e S j) = 1)
    (S : Finset I) : t S + ∑ j ∈ univ \ S, e S j = incoming e S := by
  refine zeta_injective (f := fun T ↦ t T + ∑ j ∈ univ \ T, e T j)
    (g := incoming e) (fun A ↦ ?_) S
  unfold incoming
  rw [sum_add_distrib, sum_add_distrib, boundary e A, ← add_assoc, hc A, source_sum]

end Edges

/-- The aggregate support condition already suffices for (9). -/
theorem balance_of_support {P : Law R Y} {u : Table R} (h : OneDefault P u)
    (x : Table R) (S : Finset I) :
    p P x S + ∑ j ∈ univ \ S, q P u x S j =
      source S + ∑ j ∈ S, q P u x (S.erase j) j :=
  balance_of_cuts (p P x) (q P u x) (cut h x) S

/-- Equation (7) implies (9), without a sign hypothesis on (3). -/
theorem conservation {P : Law R Y} {u : Table R} (h : Distinguished P u)
    (x : Table R) (S : Finset I) :
    p P x S + ∑ j ∈ univ \ S, q P u x S j =
      source S + ∑ j ∈ S, q P u x (S.erase j) j :=
  balance_of_support h.oneDefault x S

/-! ### Testing the converse for the specific edge formula (8)

Let D be a certified subset of the default replies in S. Resetting any
further page enlarges D, whether that page belongs to S or not. Working
backwards from D = univ, balance reduces to p = card D * p.
-/

theorem reset_agree {D : Finset I} {x u : Table R} (h : Agree x u D) (j : I) :
    Agree (reset u x j) u (insert j D) := by
  intro i hi
  by_cases he : i = j
  · simp [reset, he]
  · simp [reset, he, h i ((mem_insert.mp hi).resolve_left he)]

theorem zero_of_balance {P : Law R Y} {u : Table R}
    (hb : ∀ x S, p P x S + ∑ j ∈ univ \ S, q P u x S j =
      source S + ∑ j ∈ S, q P u x (S.erase j) j)
    (x : Table R) (S D : Finset I) (hs : D ⊆ S) (hd : 2 ≤ D.card) (hx : Agree x u D) :
    p P x S = 0 := by
  have more (j : I) : 2 ≤ (insert j D).card :=
    hd.trans (card_le_card (subset_insert _ _))
  have ho : ∀ j ∈ univ \ S, q P u x S j = 0 := by
    intro j hj
    have _hn : j ∉ D := fun h ↦ (mem_sdiff.mp hj).2 (hs h)
    exact zero_of_balance hb (reset u x j) (insert j S) (insert j D)
      (insert_subset_insert j hs) (more j) (reset_agree hx j)
  have hi : ∀ j ∈ S \ D, q P u x (S.erase j) j = 0 := by
    intro j hj
    obtain ⟨hm, _hn⟩ := mem_sdiff.mp hj
    rw [q, insert_erase hm]
    exact zero_of_balance hb (reset u x j) S (insert j D)
      (insert_subset_iff.mpr ⟨hm, hs⟩) (more j) (reset_agree hx j)
  have he (j : I) (hj : j ∈ D) : q P u x (S.erase j) j = p P x S := by
    have hr : reset u x j = x := by
      funext i
      by_cases h : i = j
      · subst i
        simp [reset, hx j hj]
      · exact if_neg h
    rw [q, hr, insert_erase (hs hj)]
  have hne : S ≠ ∅ := by
    have h := hd.trans (card_le_card hs)
    intro e
    simp [e] at h
  have h := hb x S
  rw [sum_eq_zero ho, add_zero, source, if_neg hne, zero_add, ← sum_sdiff hs,
    sum_eq_zero hi, zero_add, sum_congr rfl he, sum_const, nsmul_eq_mul] at h
  by_contra hp
  have hc : (D.card : ℝ) = 1 :=
    mul_right_cancel₀ hp (h.symm.trans (one_mul _).symm)
  have h1 : D.card = 1 := by exact_mod_cast hc
  omega
termination_by Fintype.card I - D.card
decreasing_by
  all_goals
    change Fintype.card I - (insert j D).card < Fintype.card I - D.card
    have ht := card_le_univ (insert j D)
    rw [card_insert_of_not_mem _hn] at ht ⊢
    omega

/-- The exact condition for this edge formula, with no positivity premise. -/
theorem conservation_iff (P : Law R Y) (u : Table R) :
    (∀ x S, p P x S + ∑ j ∈ univ \ S, q P u x S j =
      source S + ∑ j ∈ S, q P u x (S.erase j) j) ↔ OneDefault P u := by
  refine ⟨fun h ↦ ?_, balance_of_support⟩
  intro x S i j hi hj hn hxi hxj
  refine zero_of_balance h x S {i, j} ?_ ?_ ?_
  · simp [insert_subset_iff, hi, hj]
  · simp [hn]
  · intro k hk
    rcases mem_insert.mp hk with h | h
    · exact h ▸ hxi
    · exact (mem_singleton.mp h) ▸ hxj

/-! ## Operational semantics

At a state S the available actions are a stop for each y and a read
for each j outside S. The two vectors form one probability law.
Locality makes the same choice available on all completions. A read
moves to insert j S, so paths have at most card I reads.
-/

structure Reader (R : I → Type*) (Y : Type*) [Fintype I] [DecidableEq I] [Fintype Y] where
  stop : Table R → Finset I → Y → ℝ
  read : Table R → Finset I → I → ℝ
  stop_nonneg : ∀ x S y, 0 ≤ stop x S y
  read_nonneg : ∀ x S j, j ∉ S → 0 ≤ read x S j
  unit : ∀ x S, (∑ y, stop x S y) + (∑ j ∈ univ \ S, read x S j) = 1
  stop_local : ∀ {x z S}, Agree x z S → ∀ y, stop x S y = stop z S y
  read_local : ∀ {x z S}, Agree x z S → ∀ j, j ∉ S → read x S j = read z S j

namespace Reader

variable (K : Reader R Y)

/-- Forward evaluation, grouped by the last read. The initial mass is at ∅.
The membership guard supplies the strict decrease for recursion. -/
def reach (x : Table R) (S : Finset I) : ℝ :=
  source S + ∑ j ∈ S, if _hj : j ∈ S then
    reach x (S.erase j) * K.read x (S.erase j) j else 0
termination_by S.card
decreasing_by exact card_lt_card (erase_ssubset _hj)

def flow (x : Table R) (S : Finset I) (j : I) := K.reach x S * K.read x S j

def terminal (x : Table R) (S : Finset I) (y : Y) := K.reach x S * K.stop x S y

def contained (x : Table R) (A : Finset I) (y : Y) :=
  ∑ S ∈ A.powerset, K.terminal x S y

def exactLaw (P : Law R Y) : Prop :=
  ∀ x y, K.contained x univ y = P.prob x y

theorem reach_eq (x : Table R) (S : Finset I) : K.reach x S = incoming (K.flow x) S := by
  rw [reach, incoming]
  exact congrArg (source S + ·) (sum_congr rfl fun j hj ↦ dif_pos hj)

theorem reach_nonneg (x : Table R) (S : Finset I) : 0 ≤ K.reach x S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [reach_eq, incoming]
    have hs : 0 ≤ source S := by
      unfold source
      split <;> simp
    exact add_nonneg hs (sum_nonneg fun j hj ↦
      mul_nonneg (ih _ (erase_ssubset hj)) (K.read_nonneg x _ _ (not_mem_erase _ _)))

theorem terminal_nonneg (x : Table R) (S : Finset I) (y : Y) :
    0 ≤ K.terminal x S y := mul_nonneg (K.reach_nonneg x S) (K.stop_nonneg x S y)

theorem reach_local {x z : Table R} {S : Finset I} (h : Agree x z S) :
    K.reach x S = K.reach z S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [reach_eq, reach_eq, incoming, incoming]
    refine congrArg (source S + ·) (sum_congr rfl fun j hj ↦ ?_)
    have he := h.restrict (erase_subset j S)
    rw [flow, flow, ih _ (erase_ssubset hj) he, K.read_local he j (not_mem_erase _ _)]

theorem contained_local {x z : Table R} {A : Finset I} (h : Agree x z A) (y : Y) :
    K.contained x A y = K.contained z A y := by
  refine sum_congr rfl fun S hs ↦ ?_
  have he := h.restrict (mem_powerset.mp hs)
  rw [terminal, terminal, K.reach_local he, K.stop_local he]

/-- This balance follows from the recursion and the local probability law.
It does not identify any of the reader's masses with the proposed weights. -/
theorem forward_balance (x : Table R) (S : Finset I) :
    (∑ y, K.terminal x S y) + (∑ j ∈ univ \ S, K.flow x S j) =
      incoming (K.flow x) S := by
  unfold terminal flow
  rw [← mul_sum, ← mul_sum, ← mul_add, K.unit, mul_one]
  exact K.reach_eq x S

/-- Terminal mass inside a down-set plus all first exits equals one. -/
theorem exit_balance (x : Table R) (A : Finset I) :
    (∑ S ∈ A.powerset, ∑ y, K.terminal x S y) +
      (∑ j ∈ univ \ A, ∑ S ∈ A.powerset, K.flow x S j) = 1 := by
  have h := sum_congr (rfl : A.powerset = A.powerset)
    (fun S _ ↦ K.forward_balance x S)
  unfold incoming at h
  rw [sum_add_distrib, sum_add_distrib, boundary, ← add_assoc, source_sum] at h
  exact add_right_cancel h

/-- Every such reader terminates with total mass one. -/
theorem total (x : Table R) :
    ∑ S ∈ (univ : Finset I).powerset, ∑ y, K.terminal x S y = 1 := by
  simpa using K.exit_balance x univ

/-- Sets that meet B, written as the complement of the avoidance event. -/
def hits (B : Finset I) : Finset (Finset I) := univ.powerset \ (univ \ B).powerset

theorem mem_hits (B S : Finset I) : S ∈ hits B ↔ ∃ j ∈ S, j ∈ B := by
  simp only [hits, mem_sdiff, mem_powerset, subset_univ, true_and, Finset.not_subset,
    mem_univ, not_not]

def touches (x : Table R) (B : Finset I) :=
  ∑ S ∈ hits B, ∑ y, K.terminal x S y

theorem touches_eq (x : Table R) (B : Finset I) :
    K.touches x B = 1 - ∑ y, K.contained x (univ \ B) y := by
  unfold touches hits contained
  rw [sum_sdiff_eq_sub (powerset_mono.mpr (subset_univ _)), K.total, sum_comm]

/-- An independent way to count the same event, by its first read in B. -/
theorem first_read (x : Table R) (B : Finset I) :
    K.touches x B = ∑ j ∈ B, ∑ S ∈ (univ \ B).powerset, K.flow x S j := by
  have h := K.exit_balance x (univ \ B)
  rw [Finset.sdiff_sdiff_eq_self (subset_univ B)] at h
  rw [touches_eq, sub_eq_iff_eq_add, ← h, add_comm]
  unfold contained
  rw [sum_comm (s := (univ \ B).powerset) (t := (univ : Finset Y))]

/-- For each answer the mass delivered without leaving A is common to
all completions. This is the domination part of (2). -/
theorem contained_le {P : Law R Y} (he : K.exactLaw P)
    (x : Table R) (A : Finset I) (y : Y) : K.contained x A y ≤ b P x y A := by
  unfold b
  refine le_csInf ?_ ?_
  · exact ⟨P.prob x y, x, fun _ _ ↦ rfl, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [K.contained_local hz, ← he z y]
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (subset_univ _))
    (fun S _ _ ↦ K.terminal_nonneg z S y)

theorem lower_bound {P : Law R Y} (he : K.exactLaw P)
    (x : Table R) (B : Finset I) :
    1 - ∑ y, b P x y (univ \ B) ≤ K.touches x B := by
  rw [touches_eq]
  exact sub_le_sub_left (sum_le_sum fun y _ ↦ K.contained_le he x _ y) 1

def attains (P : Law R Y) : Prop :=
  ∀ x B, K.touches x B = 1 - ∑ y, b P x y (univ \ B)

theorem tight_per_answer {P : Law R Y} (he : K.exactLaw P) (ha : K.attains P)
    (x : Table R) (A : Finset I) (y : Y) : K.contained x A y = b P x y A := by
  have h := ha x (univ \ A)
  rw [touches_eq, Finset.sdiff_sdiff_eq_self (subset_univ A)] at h
  exact (sum_eq_sum_iff_of_le (fun i _ ↦ K.contained_le he x A i)).mp
    (sub_right_inj.mp h) y (mem_univ y)

theorem terminal_unique {P : Law R Y} (he : K.exactLaw P) (ha : K.attains P)
    (x : Table R) (S : Finset I) (y : Y) : K.terminal x S y = m P x y S := by
  refine zeta_injective (f := fun T ↦ K.terminal x T y) (g := m P x y) (fun A ↦ ?_) S
  rw [m, zeta_mob]
  exact K.tight_per_answer he ha x A y

end Reader

/-! ## The single policy -/

/-- The sign test of (3) for every table. -/
def Passes (P : Law R Y) : Prop := ∀ x y S, 0 ≤ m P x y S

def weight (P : Law R Y) (u x : Table R) (S : Finset I) : ℝ :=
  p P x S + ∑ j ∈ univ \ S, q P u x S j

variable {P : Law R Y} {u : Table R}

theorem p_nonneg (hp : Passes P) (x : Table R) (S : Finset I) : 0 ≤ p P x S :=
  sum_nonneg fun y _ ↦ hp x y S

theorem q_nonneg (hp : Passes P) (u x : Table R) (S : Finset I) (j : I) :
    0 ≤ q P u x S j := p_nonneg hp _ _

theorem weight_nonneg (hp : Passes P) (u x : Table R) (S : Finset I) :
    0 ≤ weight P u x S :=
  add_nonneg (p_nonneg hp x S) (sum_nonneg fun j _ ↦ q_nonneg hp u x S j)

theorem m_le_weight (hp : Passes P) (u x : Table R) (S : Finset I) (y : Y) :
    m P x y S ≤ weight P u x S := by
  have hm : m P x y S ≤ p P x S :=
    single_le_sum (f := fun i ↦ m P x i S) (fun i _ ↦ hp x i S) (mem_univ y)
  exact hm.trans (le_add_of_nonneg_right (sum_nonneg fun j _ ↦ q_nonneg hp u x S j))

theorem q_le_weight (hp : Passes P) (u x : Table R) (S : Finset I) {j : I} (hj : j ∉ S) :
    q P u x S j ≤ weight P u x S := by
  have hq : q P u x S j ≤ ∑ k ∈ univ \ S, q P u x S k :=
    single_le_sum (f := q P u x S) (fun i _ ↦ q_nonneg hp u x S i)
      (mem_sdiff.mpr ⟨mem_univ _, hj⟩)
  exact hq.trans (le_add_of_nonneg_left (p_nonneg hp x S))

theorem weight_local (P : Law R Y) (u : Table R) {x z : Table R} {S : Finset I}
    (h : Agree x z S) : weight P u x S = weight P u z S :=
  congrArg₂ (· + ·) (p_local P h) (sum_congr rfl fun j _ ↦ q_local P u j h)

/-- Normalize the two sets of weights together. When the weight is zero,
stop with the public law at u. Division by zero in ℝ gives zero read mass. -/
def policy (hp : Passes P) (u : Table R) : Reader R Y where
  stop x S y := if weight P u x S = 0 then P.prob u y else m P x y S / weight P u x S
  read x S j := q P u x S j / weight P u x S
  stop_nonneg x S y := by
    dsimp only
    split
    · exact P.nonneg _ _
    · exact div_nonneg (hp x y S) (weight_nonneg hp u x S)
  read_nonneg x S j _ := div_nonneg (q_nonneg hp u x S j) (weight_nonneg hp u x S)
  unit x S := by
    by_cases hw : weight P u x S = 0
    · simp [hw, P.total]
    · simp only [if_neg hw, ← sum_div, ← add_div]
      exact div_self hw
  stop_local h y := by simp only [weight_local P u h, m_local P y h]
  read_local h j _ := by simp only [weight_local P u h, q_local P u j h]

/-- Convert a normalized action back to its prescribed unconditional
mass, including the case of an unreachable state. -/
theorem recover_mass {d a : ℝ} (hn : 0 ≤ a) (hle : a ≤ d) : d * (a / d) = a := by
  by_cases hd : d = 0
  · have ha := le_antisymm (hle.trans (le_of_eq hd)) hn
    rw [ha, zero_div, mul_zero]
  · exact mul_div_cancel₀ a hd

theorem policy_reach (hd : OneDefault P u) (hp : Passes P) (x : Table R) (S : Finset I) :
    (policy hp u).reach x S = weight P u x S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [Reader.reach_eq, incoming, weight, balance_of_support hd]
    refine congrArg (source S + ·) (sum_congr rfl fun j hj ↦ ?_)
    rw [Reader.flow, ih _ (erase_ssubset hj)]
    exact recover_mass (q_nonneg hp u x _ j) (q_le_weight hp u x _ (not_mem_erase j S))

theorem policy_flow (hd : OneDefault P u) (hp : Passes P) (x : Table R)
    (S : Finset I) {j : I} (hj : j ∉ S) :
    (policy hp u).flow x S j = q P u x S j := by
  rw [Reader.flow, policy_reach hd]
  exact recover_mass (q_nonneg hp u x S j) (q_le_weight hp u x S hj)

theorem policy_terminal (hd : OneDefault P u) (hp : Passes P)
    (x : Table R) (S : Finset I) (y : Y) :
    (policy hp u).terminal x S y = m P x y S := by
  rw [Reader.terminal, policy_reach hd]
  have hle := m_le_weight hp u x S y
  by_cases hw : weight P u x S = 0
  · rw [hw, zero_mul]
    exact le_antisymm (hp x y S) (hle.trans (le_of_eq hw))
  · simp only [policy, if_neg hw]
    exact recover_mass (hp x y S) hle

theorem policy_contained (hd : OneDefault P u) (hp : Passes P)
    (x : Table R) (A : Finset I) (y : Y) :
    (policy hp u).contained x A y = b P x y A := by
  unfold Reader.contained
  simp_rw [policy_terminal hd hp]
  exact zeta_mob _ _

theorem policy_exact (hd : OneDefault P u) (hp : Passes P) :
    (policy hp u).exactLaw P := by
  intro x y
  rw [policy_contained hd, b_full]

theorem policy_attains (hd : OneDefault P u) (hp : Passes P) :
    (policy hp u).attains P := by
  intro x B
  rw [Reader.touches_eq]
  simp_rw [policy_contained hd hp]

/-- In particular this is the read probability of any individual page. -/
theorem policy_inclusion (hd : OneDefault P u) (hp : Passes P)
    (x : Table R) (j : I) :
    (∑ S ∈ (univ \ {j}).powerset, (policy hp u).flow x S j) =
      1 - ∑ y, b P x y (univ \ {j}) := by
  have h := policy_attains hd hp x {j}
  rwa [Reader.first_read, sum_singleton] at h

theorem necessary {K : Reader R Y} (he : K.exactLaw P) (ha : K.attains P) : Passes P := by
  intro x y S
  rw [← K.terminal_unique he ha]
  exact K.terminal_nonneg x S y

/-- A test under the aggregate support condition alone. -/
theorem single_reader_of_support_iff (hd : OneDefault P u) :
    (∃ K : Reader R Y, K.exactLaw P ∧ K.attains P) ↔ Passes P := by
  constructor
  · rintro ⟨K, he, ha⟩
    exact necessary he ha
  · intro hp
    exact ⟨policy hp u, policy_exact hd hp, policy_attains hd hp⟩

/-- Theorem 3 for normalized, local, fresh-page readers. -/
theorem single_reader_iff (hd : Distinguished P u) :
    (∃ K : Reader R Y, K.exactLaw P ∧ K.attains P) ↔ Passes P :=
  single_reader_of_support_iff hd.oneDefault

/-! ## What freedom is left in the order of reading?

A stronger consequence of the support calculation is that even the
unconditional flow on every legal edge is forced. The argument below
works for any reader whose terminal sets contain at most one default.
-/

namespace Reader

variable (K : Reader R Y)

theorem flow_nonneg (x : Table R) (S : Finset I) {j : I} (hj : j ∉ S) :
    0 ≤ K.flow x S j := mul_nonneg (K.reach_nonneg x S) (K.read_nonneg x S j hj)

theorem flow_local {x z : Table R} {S : Finset I} (h : Agree x z S) {j : I} (hj : j ∉ S) :
    K.flow x S j = K.flow z S j := by
  rw [flow, flow, K.reach_local h, K.read_local h j hj]

theorem flow_le_next (x : Table R) (S : Finset I) {j : I} (hj : j ∉ S) :
    K.flow x S j ≤ K.reach x (insert j S) := by
  rw [reach_eq, incoming, source, if_neg (insert_ne_empty _ _), zero_add,
    sum_insert hj, erase_insert hj]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ K.flow_nonneg x _ (not_mem_erase i _))

/-- An unreachable upper cone can be detected from terminal masses alone. -/
theorem reach_zero (x : Table R) (S : Finset I)
    (hz : ∀ T : Finset I, S ⊆ T → (∑ y, K.terminal x T y) = 0) :
    K.reach x S = 0 := by
  have ho : ∀ j ∈ univ \ S, K.flow x S j = 0 := by
    intro j hj
    have hn := (mem_sdiff.mp hj).2
    have ht := reach_zero x (insert j S)
      (fun T hT ↦ hz T (Subset.trans (subset_insert j S) hT))
    exact le_antisymm ((K.flow_le_next x S hn).trans (le_of_eq ht)) (K.flow_nonneg x S hn)
  rw [reach_eq, ← K.forward_balance, hz S (Subset.refl _), sum_eq_zero ho, zero_add]
termination_by Fintype.card I - S.card
decreasing_by
  change Fintype.card I - (insert j S).card < Fintype.card I - S.card
  have ht := card_le_univ (insert j S)
  rw [card_insert_of_not_mem hn] at ht ⊢
  omega

def sparse (u : Table R) : Prop :=
  ∀ (x : Table R) (S : Finset I) (i j : I), i ∈ S → j ∈ S → i ≠ j →
    x i = u i → x j = u j → (∑ y, K.terminal x S y) = 0

/-- A fresh read after a default would also be made if its reply were
a second default. All terminal supersets would then have zero mass. -/
theorem no_further_read (hs : K.sparse u) (x : Table R) (S : Finset I)
    {i j : I} (hi : i ∈ S) (hxi : x i = u i) (hj : j ∉ S) : K.flow x S j = 0 := by
  let z := reset u x j
  have h : Agree x z S := agree_reset u x hj
  have hn : i ≠ j := fun he ↦ hj (he ▸ hi)
  have hz : K.reach z (insert j S) = 0 := by
    refine K.reach_zero z _ fun T ht ↦ hs z T i j
      (ht (mem_insert_of_mem hi)) (ht (mem_insert_self _ _)) hn ((h i hi).symm.trans hxi) ?_
    simp [z, reset]
  rw [K.flow_local h hj]
  exact le_antisymm ((K.flow_le_next z S hj).trans (le_of_eq hz)) (K.flow_nonneg z S hj)

/-- Resetting the next reply identifies the incoming edge from its
destination's terminal mass. No other parent can send mass there. -/
theorem forced_edge (hs : K.sparse u) (x : Table R) (S : Finset I) {j : I} (hj : j ∉ S) :
    K.flow x S j = ∑ y, K.terminal (reset u x j) (insert j S) y := by
  let z := reset u x j
  have h : Agree x z S := agree_reset u x hj
  have hz : z j = u j := by simp [z, reset]
  have ho : ∀ k ∈ univ \ insert j S, K.flow z (insert j S) k = 0 :=
    fun k hk ↦ K.no_further_read hs z _ (mem_insert_self _ _) hz (mem_sdiff.mp hk).2
  have hi : ∀ k ∈ S, K.flow z ((insert j S).erase k) k = 0 := by
    intro k hk
    have hn : j ≠ k := fun he ↦ hj (he.symm ▸ hk)
    exact K.no_further_read hs z _ (mem_erase.mpr ⟨hn, mem_insert_self _ _⟩)
      hz (not_mem_erase _ _)
  have hb := K.forward_balance z (insert j S)
  rw [sum_eq_zero ho, add_zero, incoming, source, if_neg (insert_ne_empty _ _),
    zero_add, sum_insert hj, erase_insert hj, sum_eq_zero hi, add_zero] at hb
  exact (K.flow_local h hj).trans hb.symm

theorem flow_unique (hd : OneDefault P u) (he : K.exactLaw P) (ha : K.attains P)
    (x : Table R) (S : Finset I) {j : I} (hj : j ∉ S) : K.flow x S j = q P u x S j := by
  have hs : K.sparse u := by
    intro z T i k hi hk hn hzi hzk
    simp_rw [K.terminal_unique he ha]
    exact hd hi hk hn hzi hzk
  rw [K.forced_edge hs x S hj]
  simp_rw [K.terminal_unique he ha]
  rfl

end Reader

/-! ## Realizing a step from the observation and a private coin -/

abbrev View (R : I → Type*) (S : Finset I) := (j : I) → j ∈ S → R j

def observe (x : Table R) (S : Finset I) : View R S := fun j _ ↦ x j

/-- Fill only the unobserved entries from a fixed public table. -/
def extend (u : Table R) {S : Finset I} (v : View R S) : Table R :=
  fun j ↦ if h : j ∈ S then v j h else u j

theorem extend_agree (u x : Table R) (S : Finset I) :
    Agree (extend u (observe x S)) x S := fun _ hj ↦ dif_pos hj

abbrev Action (Y : Type*) (S : Finset I) := Y ⊕ ↥(univ \ S)

namespace Reader

variable (K : Reader R Y)

/-- One distribution on a disjoint union. A read action carries a proof
that its page has not been read. The only input-dependent argument is v. -/
def step (u : Table R) (S : Finset I) (v : View R S) : Action Y S → ℝ
  | .inl y => K.stop (extend u v) S y
  | .inr j => K.read (extend u v) S j.val

theorem step_stop (u x : Table R) (S : Finset I) (y : Y) :
    K.step u S (observe x S) (.inl y) = K.stop x S y :=
  K.stop_local (extend_agree u x S) y

theorem step_read (u x : Table R) (S : Finset I) (j : ↥(univ \ S)) :
    K.step u S (observe x S) (.inr j) = K.read x S j.val :=
  K.read_local (extend_agree u x S) j.val (mem_sdiff.mp j.property).2

theorem step_nonneg (u : Table R) (S : Finset I) (v : View R S) :
    ∀ a, 0 ≤ K.step u S v a
  | .inl y => K.stop_nonneg _ S y
  | .inr j => K.read_nonneg _ S j.val (mem_sdiff.mp j.property).2

theorem step_total (u : Table R) (S : Finset I) (v : View R S) :
    ∑ a, K.step u S v a = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [step, sum_coe_sort]
  exact K.unit _ S

end Reader

section Coins

variable {α : Type*}

abbrev Coin := {r : ℝ // 0 ≤ r ∧ r < 1}

/-- Preimages of actions are intervals, including empty intervals
for zero weights. A uniform real coin assigns them their lengths. -/
def Implements (w : α → ℝ) (pick : Coin → α) : Prop :=
  ∀ a, ∃ l : ℝ, 0 ≤ l ∧ l + w a ≤ 1 ∧
    ∀ r : Coin, pick r = a ↔ l ≤ r.val ∧ r.val < l + w a

/-- Place one more interval at the right endpoint of a finite partition. -/
theorem intervals (w : α → ℝ) (hn : ∀ a, 0 ≤ w a) (s : Finset α) :
    ∃ l : α → ℝ, (∀ a ∈ s, 0 ≤ l a ∧ l a + w a ≤ ∑ b ∈ s, w b) ∧
      ∀ r : ℝ, 0 ≤ r → r < ∑ b ∈ s, w b →
        ∃! a, a ∈ s ∧ l a ≤ r ∧ r < l a + w a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0, by simp, fun r hr hlt ↦ ?_⟩
    rw [sum_empty] at hlt
    exact (not_lt_of_ge hr hlt).elim
  | @insert a s ha ih =>
    obtain ⟨l, hb, hc⟩ := ih
    let t := ∑ b ∈ s, w b
    let f := fun b ↦ if b = a then t else l b
    have fa : f a = t := if_pos rfl
    have fs : ∀ b ∈ s, f b = l b :=
      fun b h ↦ if_neg (fun he : b = a ↦ ha (he ▸ h))
    rw [sum_insert ha, add_comm (w a)]
    refine ⟨f, ?_, ?_⟩
    · intro b h
      rcases mem_insert.mp h with rfl | h
      · rw [fa]
        exact ⟨sum_nonneg (fun i _ ↦ hn i), le_rfl⟩
      · rw [fs b h]
        exact ⟨(hb b h).1, (hb b h).2.trans (le_add_of_nonneg_right (hn a))⟩
    · intro r hr hlt
      by_cases he : r < t
      · obtain ⟨b, ⟨h, h₁, h₂⟩, hu⟩ := hc r hr he
        refine ⟨b, ⟨mem_insert_of_mem h, by rw [fs b h]; exact h₁,
          by rw [fs b h]; exact h₂⟩, ?_⟩
        rintro c ⟨hm, hlo, hhi⟩
        rcases mem_insert.mp hm with rfl | hm
        · rw [fa] at hlo
          exact (not_le_of_gt he hlo).elim
        · rw [fs c hm] at hlo hhi
          exact hu c ⟨hm, hlo, hhi⟩
      · refine ⟨a, ⟨mem_insert_self _ _, by rw [fa]; exact le_of_not_gt he,
          by rw [fa]; exact hlt⟩, ?_⟩
        rintro c ⟨hm, _, hhi⟩
        rcases mem_insert.mp hm with e | hm
        · exact e
        · rw [fs c hm] at hhi
          exact (he (lt_of_lt_of_le hhi (hb c hm).2)).elim

theorem private_coin [Fintype α] (w : α → ℝ) (hn : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1) :
    ∃ pick, Implements w pick := by
  obtain ⟨l, hb, hc⟩ := intervals w hn univ
  rw [ht] at hb hc
  have h (r : Coin) := hc r.val r.property.1 r.property.2
  let pick := fun r ↦ Classical.choose (h r).exists
  have hs (r : Coin) : pick r ∈ univ ∧ l (pick r) ≤ r.val ∧ r.val < l (pick r) + w (pick r) :=
    Classical.choose_spec (h r).exists
  refine ⟨pick, fun a ↦ ⟨l a, (hb a (mem_univ a)).1, (hb a (mem_univ a)).2, ?_⟩⟩
  intro r
  constructor
  · rintro rfl
    exact (hs r).2
  · intro hr
    exact (h r).unique (hs r) ⟨mem_univ a, hr⟩

end Coins

/-- Choose one sampler simultaneously for every observation, before the
input is supplied. The coin has the same domain at every step. -/
theorem Reader.step_sampler (K : Reader R Y) (u : Table R) :
    ∃ pick : (S : Finset I) → View R S → Coin → Action Y S,
      ∀ S v, Implements (K.step u S v) (pick S v) := by
  have h (S : Finset I) (v : View R S) :=
    private_coin _ (K.step_nonneg u S v) (K.step_total u S v)
  exact ⟨fun S v ↦ Classical.choose (h S v), fun S v ↦ Classical.choose_spec (h S v)⟩

/-- The same observation-based sampler works for all inputs. The
last two equalities specify its unconditional stops and legal reads. -/
theorem policy_correct (hd : Distinguished P u) (hp : Passes P) :
    let K := policy hp u
    (∃ pick : (S : Finset I) → View R S → Coin → Action Y S,
      ∀ S v, Implements (K.step u S v) (pick S v)) ∧
    K.exactLaw P ∧ K.attains P ∧
    (∀ x S y, K.terminal x S y = m P x y S) ∧
    (∀ x S j, j ∉ S → K.flow x S j = q P u x S j) :=
  ⟨Reader.step_sampler _ u, policy_exact hd.oneDefault hp, policy_attains hd.oneDefault hp,
    policy_terminal hd.oneDefault hp, fun x S _ hj ↦ policy_flow hd.oneDefault hp x S hj⟩

#print axioms b_finite
#print axioms zeta_mob
#print axioms m_zero
#print axioms Distinguished.oneDefault
#print axioms cut
#print axioms conservation
#print axioms conservation_iff
#print axioms Reader.total
#print axioms Reader.first_read
#print axioms Reader.lower_bound
#print axioms Reader.terminal_unique
#print axioms policy_reach
#print axioms policy_flow
#print axioms policy_terminal
#print axioms policy_contained
#print axioms policy_inclusion
#print axioms single_reader_iff
#print axioms Reader.flow_unique
#print axioms Reader.step_stop
#print axioms Reader.step_read
#print axioms Reader.step_sampler
#print axioms policy_correct

end PageFlow
