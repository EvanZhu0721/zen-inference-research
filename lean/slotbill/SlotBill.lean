import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The marked-cell lower bound

A finite decision tree can inspect an arbitrary interleaving of single shares
and headers. The oracle reveals the mark status on a header or the first
completion of a group. No probabilities occur in its operational semantics.
We sum over possible hidden marks, fixing the decision tree throughout.
-/

noncomputable section
open Finset

namespace SlotBill

def U (j : ℕ) : ℝ := ((j : ℝ) + 1) / 2 - 1 / j

@[simp] theorem U_one : U 1 = 0 := by norm_num [U]

theorem U_step {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) + 1) * U (n+1) = (n : ℝ) + 1 + n * U n := by
  unfold U
  push_cast
  field_simp
  ring

theorem U_gap {n : ℕ} (hn : 0 < n) :
    1 / ((n : ℝ) + 1) ≤ U (n+1) - U n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  unfold U
  push_cast
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have a := one_div_le_one_div_of_le h (show (n : ℝ) ≤ n + 1 by linarith)
  have b := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ n + 1 by linarith)
  linarith

theorem U_ge_one {j : ℕ} (hj : 1 < j) : 1 ≤ U j := by
  have h : (2 : ℝ) ≤ j := by exact_mod_cast hj
  unfold U
  have : 1 / (j : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h
  linarith

/-- Mixture with the status of a specified slot under a uniform mark. -/
def mix (j : ℕ) (hit miss : ℝ) := (hit + ((j : ℝ) - 1) * miss) / j

theorem blind_drop {n : ℕ} (hn : 0 < n) (b d f t : ℝ) :
    U (n+1) + b + mix (n+1) d f -
      mix (n+1) (b + d - t) (U n + b + f) = 1 + t / ((n : ℝ) + 1) := by
  have h := U_step hn
  unfold mix
  push_cast
  field_simp
  linarith

theorem blind_le {j : ℕ} (hj : 1 < j) {t : ℝ} (ht : 2 ≤ t) :
    1 + t / j ≤ t := by
  have h : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0 : ℝ) < j := by linarith
  have hd : t / j ≤ t - 1 := by
    rw [div_le_iff hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht)]
  linarith

/-- The proposed descent budget would fail with a one-share blind test. -/
theorem unit_width_obstruction {n : ℕ} (hn : 0 < n) (b d f : ℝ) :
    1 < U (n+1) + b + mix (n+1) d f -
      mix (n+1) (b + d - 1) (U n + b + f) := by
  rw [blind_drop hn]
  exact lt_add_of_pos_right _ (by positivity)

structure Cell where
  M : ℕ
  h : ℕ
  r : ℕ
  slots : 0 < M
  bits : 0 < h
  special : Finset (Fin M)

namespace Cell
variable (c : Cell)

abbrev Slot := Fin c.M
abbrev Group := Fin c.h

def bonus (s : c.Slot) : ℝ := if s ∈ c.special then 1 else 0
def base : ℝ := 2 * (c.h : ℝ) + c.r

def width (s : c.Slot) (g : c.Group) : ℕ :=
  2 + if g = ⟨0, c.bits⟩ then c.r + (if s ∈ c.special then 1 else 0) else 0

theorem width_ge (s : c.Slot) (g : c.Group) : (2 : ℝ) ≤ c.width s g := by
  exact_mod_cast (Nat.le_add_right 2 _ : 2 ≤ c.width s g)

theorem width_sum (s : c.Slot) :
    ∑ g : c.Group, (c.width s g : ℝ) = c.base + c.bonus s := by
  unfold width base bonus
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

def frac (S : Finset c.Slot) : ℝ := (∑ s ∈ S, c.bonus s) / S.card
def price : ℝ := U c.M + c.base + (c.special.card : ℝ) / c.M

theorem bonus_bounds (s : c.Slot) : 0 ≤ c.bonus s ∧ c.bonus s ≤ 1 := by
  unfold bonus
  split <;> norm_num

theorem frac_mul (S : Finset c.Slot) :
    (S.card : ℝ) * c.frac S = ∑ s ∈ S, c.bonus s := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  have h : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  exact mul_div_cancel₀ _ h.ne'

theorem frac_bounds (S : Finset c.Slot) : 0 ≤ c.frac S ∧ c.frac S ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [frac]
  have h : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  constructor
  · exact div_nonneg (sum_nonneg fun s _ => (c.bonus_bounds s).1) h.le
  · rw [frac, div_le_iff h]
    simpa using (sum_le_sum (s := S) fun s _ => (c.bonus_bounds s).2)

theorem frac_univ : c.frac univ = (c.special.card : ℝ) / c.M := by
  simp [frac, bonus, sum_boole, filter_mem_eq_inter]

theorem frac_split {S : Finset c.Slot} {s : c.Slot} (hs : s ∈ S) :
    (S.card : ℝ) * c.frac S =
      c.bonus s + ((S.erase s).card : ℝ) * c.frac (S.erase s) := by
  rw [frac_mul, frac_mul, add_sum_erase S c.bonus hs]

/-- Even removing an ordinary slot cannot increase the search potential. -/
theorem miss_le {S : Finset c.Slot} {s : c.Slot} (hs : s ∈ S)
    (hne : (S.erase s).Nonempty) :
    U (S.erase s).card + c.frac (S.erase s) ≤ U S.card + c.frac S := by
  have e := c.frac_split hs
  rw [← card_erase_add_one hs, Nat.cast_add, Nat.cast_one] at e
  have h := card_pos.mpr hne
  have inc : c.frac (S.erase s) - c.frac S ≤
      1 / (((S.erase s).card : ℝ) + 1) := by
    rw [le_div_iff (by positivity : (0 : ℝ) < (S.erase s).card + 1)]
    linarith [(c.bonus_bounds s).1, (c.frac_bounds (S.erase s)).2]
  rw [← card_erase_add_one hs]
  linarith [U_gap h]

theorem hit_le {S : Finset c.Slot} {s : c.Slot} (hs : s ∈ S) :
    c.bonus s ≤ U S.card + c.frac S := by
  by_cases hj : 1 < S.card
  · linarith [U_ge_one hj, (c.bonus_bounds s).2, (c.frac_bounds S).1]
  have es : S = {s} := eq_singleton_iff_unique_mem.mpr
    ⟨hs, fun m hm => card_le_one.mp (le_of_not_gt hj) m hm s hs⟩
  simp [es, frac]

/-- One set per physical parity group, with width enforced by its type. -/
abbrev Seen := (s : c.Slot) → (g : c.Group) → Finset (Fin (c.width s g))
def blank : c.Seen := fun _ _ => ∅

variable {c}

def leftAt (x : c.Seen) (s : c.Slot) (g : c.Group) : ℝ :=
  if x s g = univ then 0 else c.width s g

def bankAt (x : c.Seen) (s : c.Slot) (g : c.Group) : ℝ :=
  if x s g = univ then 0 else (x s g).card

def left (x : c.Seen) (s : c.Slot) := ∑ g, leftAt x s g
def bank (x : c.Seen) := ∑ s, ∑ g, bankAt x s g

def opened (x : c.Seen) (s : c.Slot) := ∃ g, x s g = univ
def partialRead (x : c.Seen) (s : c.Slot) := opened x s ∧ ∃ g, x s g ≠ univ

theorem bank_nonneg (x : c.Seen) : 0 ≤ bank x := by
  apply sum_nonneg
  intro s _
  apply sum_nonneg
  intro g _
  unfold bankAt
  split <;> positivity

@[simp] theorem bank_blank : bank c.blank = 0 := by
  simp [bank, bankAt, blank]

theorem blank_closed (s : c.Slot) : ¬ opened c.blank s := by
  rintro ⟨g, hg⟩
  have h := congrArg Finset.card hg
  simp [blank, width] at h
  omega

theorem left_closed {x : c.Seen} {s : c.Slot} (h : ¬ opened x s) :
    left x s = c.base + c.bonus s := by
  rw [← width_sum]
  exact sum_congr rfl fun g _ => if_neg (fun hg => h ⟨g, hg⟩)

theorem left_open {x : c.Seen} {s : c.Slot} (h : opened x s) :
    left x s ≤ c.base - 1 := by
  obtain ⟨g, hg⟩ := h
  have hle : left x s + 2 ≤ ∑ i, (c.width s i : ℝ) := by
    unfold left
    rw [← add_sum_erase univ _ (mem_univ g),
        ← add_sum_erase univ (fun i => (c.width s i : ℝ)) (mem_univ g)]
    have other : (∑ i ∈ univ.erase g, leftAt x s i) ≤
        ∑ i ∈ univ.erase g, (c.width s i : ℝ) := by
      apply sum_le_sum
      intro i _
      unfold leftAt
      split <;> simp
    have hz : leftAt x s g = 0 := if_pos hg
    linarith [c.width_ge s g]
  rw [width_sum] at hle
  linarith [(c.bonus_bounds s).2]

theorem left_complete {x : c.Seen} {s : c.Slot} (h : ∀ g, x s g = univ) :
    left x s = 0 :=
  sum_eq_zero fun g _ => if_pos (h g)

/-- Delaying payment never counts the same share twice. -/
theorem deposit {n : ℕ} (A : Finset (Fin n)) (b : Fin n) :
    (if insert b A = univ then (0 : ℝ) else (insert b A).card) +
      (if A ≠ univ ∧ insert b A = univ then (n : ℝ) else 0) ≤
    (if A = univ then (0 : ℝ) else A.card) + 1 := by
  by_cases ha : A = univ
  · simp [ha]
  have h : ((insert b A).card : ℝ) ≤ (A.card : ℝ) + 1 := by
    exact_mod_cast card_insert_le b A
  by_cases hi : insert b A = univ
  · simpa [ha, hi] using h
  · simpa [ha, hi] using h

inductive Probe (c : Cell) where
  | header (s : c.Slot)
  | share (s : c.Slot) (g : c.Group) (b : Fin (c.width s g))

namespace Probe

def slot : c.Probe → c.Slot
  | header s | share s _ _ => s

def next (p : c.Probe) (x : c.Seen) : c.Seen :=
  match p with
  | header _ => x
  | share s g b => Function.update x s (Function.update (x s) g (insert b (x s g)))

def test (p : c.Probe) (x : c.Seen) : Prop :=
  match p with
  | header _ => True
  | share s g b => x s g ≠ univ ∧ insert b (x s g) = univ

open Classical in
def fee (p : c.Probe) (x : c.Seen) : ℝ :=
  match p with
  | header _ => 0
  | share s g _ => if p.test x then c.width s g else 0

open Classical in
/-- A missed test and a non-test can use the same continuation. -/
def reply (p : c.Probe) (x : c.Seen) (m : c.Slot) : Bool :=
  if p.test x ∧ m = p.slot then true else false

theorem unchanged (p : c.Probe) (x : c.Seen) {m : c.Slot} (ne : m ≠ p.slot) :
    p.next x m = x m := by
  cases p with
  | header => rfl
  | share => exact Function.update_noteq ne _ _

theorem keeps_closed (p : c.Probe) (x : c.Seen) {m : c.Slot}
    (hm : ¬ opened x m) (h : ¬(p.test x ∧ m = p.slot)) :
    ¬ opened (p.next x) m := by
  by_cases ne : m ≠ p.slot
  · simpa only [opened, unchanged p x ne] using hm
  have eq := not_not.mp ne
  subst m
  cases p with
  | header => exact hm
  | share s g b =>
    rintro ⟨i, hi⟩
    by_cases e : i = g
    · subst i
      exact h ⟨⟨fun hg => hm ⟨g, hg⟩, by simpa [next, slot] using hi⟩, rfl⟩
    · exact hm ⟨i, by simpa [next, slot, Function.update_noteq e] using hi⟩

theorem no_fee (p : c.Probe) (x : c.Seen) (h : ¬ p.test x) : p.fee x = 0 := by
  cases p <;> simp [fee, h]

theorem left_step (p : c.Probe) (x : c.Seen) :
    left x p.slot = left (p.next x) p.slot + p.fee x := by
  cases p with
  | header => simp [fee, next]
  | share s g b =>
    simp only [slot, left, fee]
    rw [← add_sum_erase univ (leftAt x s) (mem_univ g),
        ← add_sum_erase univ (leftAt ((share s g b).next x) s) (mem_univ g)]
    have rest : (∑ i ∈ univ.erase g, leftAt ((share s g b).next x) s i) =
        ∑ i ∈ univ.erase g, leftAt x s i := by
      apply sum_congr rfl
      intro i hi
      simp [leftAt, next, Function.update_noteq (mem_erase.mp hi).1]
    rw [rest]
    by_cases ha : x s g = univ
    · simp [leftAt, next, test, ha]
    by_cases hi : insert b (x s g) = univ
    · simp [leftAt, next, test, ha, hi, add_comm]
    · simp [leftAt, next, test, ha, hi]

theorem bank_step (p : c.Probe) (x : c.Seen) :
    bank (p.next x) + p.fee x ≤ bank x + 1 := by
  cases p with
  | header => simp [next, fee]
  | share s g b =>
    let y := (share s g b).next x
    have oth : (∑ u ∈ univ.erase s, ∑ i, bankAt y u i) =
        ∑ u ∈ univ.erase s, ∑ i, bankAt x u i := by
      apply sum_congr rfl
      intro u hu
      simp [bankAt, y, next, Function.update_noteq (mem_erase.mp hu).1]
    have rest : (∑ i ∈ univ.erase g, bankAt y s i) =
        ∑ i ∈ univ.erase g, bankAt x s i := by
      apply sum_congr rfl
      intro i hi
      simp [bankAt, y, next, Function.update_noteq (mem_erase.mp hi).1]
    have piece : bankAt y s g + (share s g b).fee x ≤ bankAt x s g + 1 := by
      by_cases ht : x s g ≠ univ ∧ insert b (x s g) = univ <;>
        simpa [bankAt, y, next, test, fee, ht] using deposit (x s g) b
    change bank y + _ ≤ _
    unfold bank
    rw [← add_sum_erase univ (fun u => ∑ i, bankAt y u i) (mem_univ s),
        ← add_sum_erase univ (fun u => ∑ i, bankAt x u i) (mem_univ s),
        ← add_sum_erase univ (bankAt y s) (mem_univ g),
        ← add_sum_erase univ (bankAt x s) (mem_univ g), oth, rest]
    linarith

end Probe

/-- The sum of conditional potentials over all possible marks.
Dividing by the number of candidates gives the potential in the text. -/
def pot (x : c.Seen) (S : Finset c.Slot) : ℝ :=
  (S.card : ℝ) * U S.card + ∑ m ∈ S, left x m

@[simp] theorem pot_known (x : c.Seen) (m : c.Slot) :
    pot x {m} = left x m := by simp [pot]

theorem pot_closed {x : c.Seen} {S : Finset c.Slot}
    (h : ∀ m ∈ S, ¬ opened x m) :
    pot x S = (S.card : ℝ) * (U S.card + c.base + c.frac S) := by
  have e : (∑ m ∈ S, left x m) = ∑ m ∈ S, (c.base + c.bonus m) :=
    sum_congr rfl (fun m hm => left_closed (h m hm))
  rw [pot, e, sum_add_distrib, sum_const, nsmul_eq_mul, mul_add, frac_mul]
  ring

theorem pot_start (c : Cell) : pot c.blank univ = (c.M : ℝ) * c.price := by
  rw [pot_closed (fun m _ => blank_closed m), frac_univ, card_univ, Fintype.card_fin]
  rfl

/-- Empty branches are allowed and have zero mass. -/
structure Good (x : c.Seen) (S : Finset c.Slot) : Prop where
  cap : S.Nonempty → U S.card + c.base + c.frac S ≤ c.price
  closed : 1 < S.card → ∀ m ∈ S, ¬ opened x m

theorem good_start (c : Cell) : Good c.blank univ := by
  constructor
  · intro _
    simp [frac_univ, price]
  · exact fun _ m _ => blank_closed m

namespace Good

variable {x : c.Seen} {S : Finset c.Slot} {m : c.Slot}

theorem hit (h : Good x S) (hm : m ∈ S) (y : c.Seen) : Good y {m} := by
  constructor
  · intro _
    have e := h.cap ⟨m, hm⟩
    have a := c.hit_le hm
    simp only [card_singleton, U_one, zero_add, frac, sum_singleton, Nat.cast_one, div_one]
    linarith
  · simp

theorem miss (h : Good x S) (p : c.Probe) (hm : p.slot ∈ S) :
    Good (p.next x) (S.erase p.slot) := by
  constructor
  · intro he
    linarith [c.miss_le hm he, h.cap ⟨_, hm⟩]
  · intro hj s hs
    have hp := card_erase_add_one hm
    obtain ⟨ne, hmem⟩ := mem_erase.mp hs
    exact p.keeps_closed x (h.closed (by omega) s hmem) (fun he => ne he.2)

theorem quiet (h : Good x S) (p : c.Probe) (hq : ¬ (p.test x ∧ p.slot ∈ S)) :
    Good (p.next x) S :=
  ⟨h.cap, fun hj s hs => p.keeps_closed x (h.closed hj s hs)
    (fun e => hq ⟨e.1, e.2 ▸ hs⟩)⟩

end Good

def searchCharge (j : ℕ) : ℝ := if 1 < j then j else 0

theorem search_split {n : ℕ} :
    ((n+1 : ℕ) : ℝ) * U (n+1) = (n : ℝ) * U n + searchCharge (n+1) := by
  by_cases hn : 0 < n
  · have h : 1 < n+1 := by omega
    rw [searchCharge, if_pos h, Nat.cast_add, Nat.cast_one]
    linarith [U_step hn]
  · have e : n = 0 := by omega
    simp [e, searchCharge]

/-- Algebraic split on the probed slot. Use this identity when a status
test actually occurs. Otherwise use pot_quiet. -/
theorem pot_split (p : c.Probe) (x : c.Seen) {S : Finset c.Slot} (hs : p.slot ∈ S) :
    pot x S = pot (p.next x) {p.slot} + pot (p.next x) (S.erase p.slot) +
      (searchCharge S.card + p.fee x) := by
  have rest : (∑ m ∈ S.erase p.slot, left (p.next x) m) =
      ∑ m ∈ S.erase p.slot, left x m := by
    apply sum_congr rfl
    intro m hm
    simp only [left, leftAt, p.unchanged x (mem_erase.mp hm).1]
  rw [pot_known, pot, pot, rest, ← add_sum_erase S _ hs, p.left_step,
      ← card_erase_add_one hs, search_split]
  ring

def meanPot (x : c.Seen) (S : Finset c.Slot) : ℝ := pot x S / S.card

/-- Descent conditional on a new status test. The fee is zero for a header
and the whole width for a blind completion. -/
theorem test_drop (p : c.Probe) (x : c.Seen) {S : Finset c.Slot}
    (hs : p.slot ∈ S) (hj : 1 < S.card) :
    meanPot x S -
      mix S.card (meanPot (p.next x) {p.slot}) (meanPot (p.next x) (S.erase p.slot)) =
      1 + p.fee x / S.card := by
  have he : ((S.erase p.slot).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [← card_erase_add_one hs, Nat.cast_add, Nat.cast_one]
    ring
  have hn : (S.card : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < S.card := by exact_mod_cast hj
    linarith
  unfold meanPot mix
  rw [pot_split p x hs, searchCharge, if_pos hj, card_singleton, Nat.cast_one,
    div_one, he, mul_div_cancel₀ _ hn]
  field_simp

theorem header_drop (x : c.Seen) {S : Finset c.Slot} {s : c.Slot}
    (hs : s ∈ S) (hj : 1 < S.card) :
    meanPot x S - mix S.card (meanPot x {s}) (meanPot x (S.erase s)) = 1 := by
  simpa [Probe.slot, Probe.next, Probe.fee] using test_drop (.header s) x hs hj

theorem completion_drop (x : c.Seen) {S : Finset c.Slot} {s : c.Slot}
    (g : c.Group) (b : Fin (c.width s g)) (hs : s ∈ S) (hj : 1 < S.card)
    (ht : (Probe.share s g b).test x) :
    let y := (Probe.share s g b).next x
    meanPot x S - mix S.card (meanPot y {s}) (meanPot y (S.erase s)) =
      1 + (c.width s g : ℝ) / S.card := by
  simpa [Probe.slot, Probe.fee, ht] using test_drop (.share s g b) x hs hj

theorem known_drop (x : c.Seen) (s : c.Slot) (g : c.Group) (b : Fin (c.width s g))
    (ht : (Probe.share s g b).test x) :
    pot x {s} - pot ((Probe.share s g b).next x) {s} = c.width s g := by
  have e := (Probe.share s g b).left_step x
  simp only [Probe.slot, Probe.fee, if_pos ht] at e
  rw [pot_known, pot_known, e]
  ring

theorem pot_quiet (p : c.Probe) (x : c.Seen) {S : Finset c.Slot}
    (hq : ¬ (p.test x ∧ p.slot ∈ S)) : pot x S = pot (p.next x) S := by
  unfold pot
  congr 1
  apply sum_congr rfl
  intro m hm
  by_cases e : m = p.slot
  · subst m
    rw [p.left_step, p.no_fee x (fun ht => hq ⟨ht, hm⟩), add_zero]
  · simp only [left, leftAt, p.unchanged x e]

theorem probe_budget (p : c.Probe) (x : c.Seen) {j : ℕ} (hj : 0 < j) (ht : p.test x) :
    searchCharge j + p.fee x ≤ (j : ℝ) * (bank x + 1 - bank (p.next x)) := by
  by_cases h : 1 < j
  · rw [searchCharge, if_pos h]
    cases p with
    | header => simp [Probe.fee, Probe.next]
    | share s g b =>
      have hw : 2 ≤ (Probe.share s g b).fee x := by
        simpa [Probe.fee, ht] using c.width_ge s g
      have hp : (0 : ℝ) < j := by exact_mod_cast hj
      have a := blind_le h hw
      have aux := (div_le_iff hp).mp (show (Probe.share s g b).fee x / (j : ℝ) ≤
        (Probe.share s g b).fee x - 1 by linarith)
      have eb := (Probe.share s g b).bank_step x
      have q := mul_le_mul_of_nonneg_left eb hp.le
      linarith
  · have e : j = 1 := by omega
    rw [searchCharge, if_neg h, e, Nat.cast_one, one_mul]
    linarith [p.bank_step x]

open Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

def bill (L : ℝ) (x : c.Seen) (m : c.Slot) : ℝ :=
  c.price * flag (opened x m) - L * flag (partialRead x m)

theorem terminal_bound (L : ℝ) (hL : c.base - 1 ≤ L) {x : c.Seen}
    {S : Finset c.Slot} (h : Good x S) :
    pot x S + ∑ m ∈ S, bill L x m ≤ (S.card : ℝ) * c.price := by
  by_cases hc : ∀ m ∈ S, ¬ opened x m
  · have z : ∑ m ∈ S, bill L x m = 0 := by
      apply sum_eq_zero
      intro m hm
      simp [bill, flag, partialRead, hc m hm]
    rw [pot_closed hc, z, add_zero]
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    exact mul_le_mul_of_nonneg_left (h.cap hs) (by positivity)
  push_neg at hc
  obtain ⟨m, hm, ho⟩ := hc
  have hc : S.card ≤ 1 := le_of_not_gt fun hj => h.closed hj m hm ho
  have he : S = {m} := eq_singleton_iff_unique_mem.mpr
    ⟨hm, fun s hs => card_le_one.mp hc s hs m hm⟩
  rw [he, pot_known, sum_singleton, card_singleton, Nat.cast_one, one_mul]
  by_cases hp : ∃ g, x m g ≠ univ
  · simp [bill, flag, partialRead, ho, hp]
    linarith [left_open ho]
  push_neg at hp
  have hn : ¬ partialRead x m := by
    rintro ⟨_, g, hg⟩
    exact hg (hp g)
  simp [left_complete hp, bill, flag, ho, hn]

/-- F is the final bill plus unspent shares minus future physical probes. -/
def Covers (x : c.Seen) (S : Finset c.Slot) (F : c.Slot → ℝ) : Prop :=
  pot x S + ∑ m ∈ S, F m ≤ (S.card : ℝ) * (c.price + bank x)

theorem covers_stop (L : ℝ) (hL : c.base - 1 ≤ L)
    {x : c.Seen} {S : Finset c.Slot} (h : Good x S) :
    Covers x S (fun m => bill L x m + bank x) := by
  rw [Covers, sum_add_distrib, sum_const, nsmul_eq_mul, mul_add, ← add_assoc]
  exact add_le_add (terminal_bound L hL h) le_rfl

/-- One-step composition for arbitrary continuation payoffs. -/
theorem covers_step (p : c.Probe) {x : c.Seen} {S : Finset c.Slot}
    (h : Good x S) (F : Bool → c.Slot → ℝ)
    (cont : ∀ b T, Good (p.next x) T → Covers (p.next x) T (F b)) :
    Covers x S (fun m => F (p.reply x m) m - 1) := by
  rw [Covers, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  by_cases ht : p.test x ∧ p.slot ∈ S
  · have yes := cont true {p.slot} (h.hit ht.2 _)
    have no := cont false (S.erase p.slot) (h.miss p ht.2)
    rw [Covers, sum_singleton, card_singleton, Nat.cast_one, one_mul] at yes
    rw [Covers] at no
    have hc : ((S.erase p.slot).card : ℝ) = (S.card : ℝ) - 1 := by
      rw [← card_erase_add_one ht.2, Nat.cast_add, Nat.cast_one]
      ring
    rw [hc] at no
    have e : (∑ m ∈ S, F (p.reply x m) m) =
        F true p.slot + ∑ m ∈ S.erase p.slot, F false m := by
      rw [← add_sum_erase S _ ht.2]
      congr 1
      · simp [Probe.reply, ht.1]
      · apply sum_congr rfl
        intro m hm
        simp [Probe.reply, (mem_erase.mp hm).1]
    rw [e, pot_split p x ht.2]
    have hj := card_pos.mpr (show S.Nonempty from ⟨_, ht.2⟩)
    linarith only [yes, no, probe_budget p x hj ht.1]
  · have still := cont false S (h.quiet p ht)
    have e : (∑ m ∈ S, F (p.reply x m) m) = ∑ m ∈ S, F false m := by
      apply sum_congr rfl
      intro m hm
      have hn : ¬ (p.test x ∧ m = p.slot) := fun he => ht ⟨he.1, he.2 ▸ hm⟩
      simp [Probe.reply, hn]
    have hb : bank (p.next x) ≤ bank x + 1 := by
      have hf : 0 ≤ p.fee x := by
        cases p with
        | header => exact le_rfl
        | share => unfold Probe.fee; split <;> positivity
      linarith [p.bank_step x]
    rw [e, pot_quiet p x ht]
    rw [Covers] at still
    linarith only [still, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) S.card)]

end Cell

open Cell

variable {ι : Type} (C : ι → Cell)

abbrev World := (i : ι) → (C i).Slot
abbrev Memory := (i : ι) → (C i).Seen
def fresh : Memory C := fun i => (C i).blank

/-- Unrestricted deterministic control on the augmented transcript.
The rest of the tree, including which cell to visit next, can depend on the reply.
A leaf can return any bit string, for instance the transcript along its path. -/
inductive Tree where
  | stop (output : List Bool)
  | ask (i : ι) (p : (C i).Probe) (k : Bool → Tree)

structure Outcome where
  memory : Memory C
  count : ι → ℕ
  output : List Bool

variable {C} [DecidableEq ι]

def Outcome.pay (y : Outcome C) (i : ι) : Outcome C :=
  { y with count := fun j => y.count j + if j = i then 1 else 0 }

def Tree.run : Tree C → World C → Memory C → Outcome C
  | .stop o, _, x => ⟨x, (fun _ => 0), o⟩
  | .ask i p k, a, x =>
    ((k (p.reply (x i) (a i))).run a (Function.update x i (p.next (x i)))).pay i

def net (i : ι) (L : ℝ) (m : (C i).Slot) (y : Outcome C) : ℝ :=
  bill L (y.memory i) m + bank (y.memory i) - y.count i

theorem net_pay (i j : ι) (L : ℝ) (m : (C i).Slot) (y : Outcome C) :
    net i L m (y.pay j) = net i L m y - (if i = j then 1 else 0) := by
  by_cases h : i = j <;> simp [net, Outcome.pay, h, sub_add_eq_sub_sub]

/-- Slice the experiment by varying just one hidden mark. Actions elsewhere
have identical replies throughout this slice and may interrupt it arbitrarily. -/
theorem run_covers (t : Tree C) (a : World C) (i : ι) (L : ℝ) (hL : (C i).base - 1 ≤ L)
    (x : Memory C) (S : Finset (C i).Slot) (h : Good (x i) S) :
    Covers (x i) S (fun m => net i L m (t.run (Function.update a i m) x)) := by
  induction t generalizing x S with
  | stop => simpa [net, Tree.run] using covers_stop L hL h
  | ask j p k ih =>
    by_cases e : i = j
    · subst j
      let y := Function.update x i (p.next (x i))
      have step := covers_step p h
        (fun b m => net i L m ((k b).run (Function.update a i m) y))
        (by
          intro b T hg
          have hy : Good (y i) T := by simpa [y] using hg
          simpa [y] using ih b y T hy)
      simpa only [Tree.run, Function.update_same, net_pay, if_true, y] using step
    · let y := Function.update x j (p.next (x j))
      have hy : Good (y i) S := by simpa [y, Function.update_noteq e] using h
      have next := ih (p.reply (x j) (a j)) y S hy
      simpa only [Tree.run, Function.update_noteq (Ne.symm e), Function.update_noteq e,
        net_pay, if_neg e, sub_zero, y] using next

def result (t : Tree C) (a : World C) := t.run a (fresh C)

theorem section_bound (t : Tree C) (a : World C) (i : ι)
    (L : ℝ) (hL : (C i).base - 1 ≤ L) :
    (∑ m, net i L m (result t (Function.update a i m))) ≤ 0 := by
  have h := run_covers t a i L hL (fresh C) univ (good_start (C i))
  rw [Covers, fresh, pot_start, bank_blank, add_zero, card_univ, Fintype.card_fin] at h
  unfold result
  linarith

variable [Fintype ι]

/-- Swapping one coordinate with a spare slot preserves the counting measure. -/
def exchange (C : ι → Cell) (i : ι) :
    World C × (C i).Slot ≃ World C × (C i).Slot where
  toFun u := (Function.update u.1 i u.2, u.1 i)
  invFun u := (Function.update u.1 i u.2, u.1 i)
  left_inv u := by simp [Function.update_idem]
  right_inv u := by simp [Function.update_idem]

theorem sum_sections (i : ι) (f : World C → ℝ) :
    (∑ a : World C, ∑ m : (C i).Slot, f (Function.update a i m)) =
      ((C i).M : ℝ) * ∑ a, f a := by
  have e := (exchange C i).sum_comp (fun u => f u.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simpa [exchange, sum_const, nsmul_eq_mul, ← mul_sum] using e

theorem uniform_net (t : Tree C) (i : ι) (L : ℝ) (hL : (C i).base - 1 ≤ L) :
    (∑ a : World C, net i L (a i) (result t a)) ≤ 0 := by
  let f : World C → ℝ := fun a => net i L (a i) (result t a)
  have hs : ∀ a : World C, (∑ m, f (Function.update a i m)) ≤ 0 := by
    intro a
    simpa [f] using section_bound t a i L hL
  have hn := sum_nonpos (s := univ) (fun a _ => hs a)
  rw [sum_sections] at hn
  have hm : (0 : ℝ) < (C i).M := by exact_mod_cast (C i).slots
  exact nonpos_of_mul_nonpos_right hn hm

def probes (y : Outcome C) : ℝ := ∑ i, (y.count i : ℝ)
def unused (y : Outcome C) : ℝ := ∑ i, bank (y.memory i)

@[simp] theorem probes_pay (y : Outcome C) (i : ι) :
    probes (y.pay i) = probes y + 1 := by
  simp [probes, Outcome.pay, Nat.cast_ite, sum_add_distrib]

@[simp] theorem probes_stop (a : World C) (x : Memory C) (o : List Bool) :
    probes ((Tree.stop o : Tree C).run a x) = 0 := by simp [Tree.run, probes]

/-- An independent finite seed selects a deterministic policy. -/
structure Reader (C : ι → Cell) (Ω : Type) [Fintype Ω] where
  tree : Ω → Tree C
  weight : Ω → ℝ
  nonneg : ∀ z, 0 ≤ weight z
  normalized : ∑ z, weight z = 1

namespace Reader
variable {Ω : Type} [Fintype Ω] (R : Reader C Ω)

def E (f : World C → Outcome C → ℝ) : ℝ :=
  ∑ z, (R.weight z / Fintype.card (World C)) *
    ∑ a, f a (result (R.tree z) a)

def prob (A : World C → Outcome C → Prop) := R.E (fun a y => flag (A a y))

theorem E_one : R.E (fun _ _ => 1) = 1 := by
  haveI : Nonempty (World C) := ⟨fun i => ⟨0, (C i).slots⟩⟩
  have hn : (0 : ℝ) < Fintype.card (World C) := by exact_mod_cast Fintype.card_pos
  simp only [E, sum_const, card_univ, nsmul_eq_mul, mul_one,
    div_mul_cancel₀ _ hn.ne', R.normalized]

theorem E_add (f g : World C → Outcome C → ℝ) :
    R.E (fun a y => f a y + g a y) = R.E f + R.E g := by
  simp only [E, sum_add_distrib, mul_add]

theorem E_sub (f g : World C → Outcome C → ℝ) :
    R.E (fun a y => f a y - g a y) = R.E f - R.E g := by
  simp only [E, sum_sub_distrib, mul_sub]

theorem E_scale (d : ℝ) (f : World C → Outcome C → ℝ) :
    R.E (fun a y => d * f a y) = d * R.E f := by
  unfold E
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum, mul_left_comm]

theorem E_sum (f : ι → World C → Outcome C → ℝ) :
    R.E (fun a y => ∑ i, f i a y) = ∑ i, R.E (f i) := by
  unfold E
  rw [sum_comm (s := univ) (t := (univ : Finset Ω))]
  apply sum_congr rfl
  intro z _
  rw [sum_comm, mul_sum]

theorem E_net (i : ι) (L : ℝ) (hL : (C i).base - 1 ≤ L) :
    R.E (fun a y => net i L (a i) y) ≤ 0 := by
  apply sum_nonpos
  intro z _
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (R.nonneg z) (Nat.cast_nonneg _)) (uniform_net (R.tree z) i L hL)

def anyBit (i : ι) := R.prob (fun a y => opened (y.memory i) (a i))
def someOnly (i : ι) := R.prob (fun a y => partialRead (y.memory i) (a i))

theorem expected_cell (i : ι) (L : ℝ) (hL : (C i).base - 1 ≤ L) :
    (C i).price * R.anyBit i - L * R.someOnly i +
      R.E (fun _ y => bank (y.memory i)) ≤ R.E (fun _ y => (y.count i : ℝ)) := by
  have h := R.E_net i L hL
  unfold net bill at h
  rw [E_sub, E_add, E_sub, E_scale, E_scale] at h
  exact sub_nonpos.mp h

/-- The sharpened bound retains every distinct share left in unfinished
groups, including groups of unmarked slots. -/
theorem expected_total (L : ι → ℝ) (hL : ∀ i, (C i).base - 1 ≤ L i) :
    (∑ i, ((C i).price * R.anyBit i - L i * R.someOnly i)) +
      R.E (fun _ y => unused y) ≤ R.E (fun _ y => probes y) := by
  have h := sum_le_sum (s := univ) (fun i _ => R.expected_cell i (L i) (hL i))
  rw [sum_add_distrib] at h
  unfold unused probes
  rw [E_sum, E_sum]
  exact h

theorem sharp_bound :
    (∑ i, ((C i).price * R.anyBit i - ((C i).base - 1) * R.someOnly i)) +
      R.E (fun _ y => unused y) ≤ R.E (fun _ y => probes y) :=
  R.expected_total _ (fun _ => le_rfl)

/-- Text's loss coefficient, also valid with different denominators per cell. -/
theorem rational_cell (D : ι → ℕ) (hD : ∀ i, (C i).r ≤ D i) :
    (∑ i, ((C i).price * R.anyBit i -
      (2 * ((C i).h : ℝ) + D i) * R.someOnly i)) ≤ R.E (fun _ y => probes y) := by
  have hb : 0 ≤ R.E (fun _ y => unused y) := by
    apply sum_nonneg
    intro z _
    apply mul_nonneg (div_nonneg (R.nonneg z) (Nat.cast_nonneg _))
    apply sum_nonneg
    intro a _
    exact sum_nonneg (fun _ _ => bank_nonneg _)
  have h := R.expected_total (fun i => 2 * ((C i).h : ℝ) + D i)
    (by
      intro i
      have he : ((C i).r : ℝ) ≤ D i := by exact_mod_cast hD i
      dsimp only [base]
      linarith)
  exact (le_add_of_nonneg_right hb).trans h

end Reader
end SlotBill

/-!
## From ordinary parity words to the status tree

In this section a tree branches on the actual bit returned. A fixed independent
tape implements the lazy simulator. An involution argument then compares its
law to the uniform law on legal, fully materialized words.
-/

namespace SlotBill.Physical
open Cell
variable {ι : Type} (C : ι → Cell)

abbrev Names := (i : ι) → (C i).Group → Bool
abbrev Block := (i : ι) × (C i).Group
abbrev Addr := (i : ι) × (s : (C i).Slot) × (g : (C i).Group) × Fin ((C i).width s g)
abbrev Tape := Addr C → Bool

variable {C} [DecidableEq ι]

def visited (x : Memory C) (d : Addr C) : Prop :=
  d.2.2.2 ∈ x d.1 d.2.1 d.2.2.1

def write (x : Memory C) (i : ι) (p : (C i).Probe) : Memory C :=
  Function.update x i (p.next (x i))

def remember (v : Tape C) (i : ι) (p : (C i).Probe) (z : Bool) : Tape C :=
  match p with
  | .header _ => v
  | .share s g b => Function.update v ⟨i, s, g, b⟩ z

def checkBit (N : Names C) (a : World C) (u : Tape C) (B : Block C) : Prop :=
  (∑ b, (u ⟨B.1, a B.1, B.2, b⟩).toNat) % 2 = (N B.1 B.2).toNat

def legal (N : Names C) (a : World C) (u : Tape C) := ∀ B, checkBit N a u B

def raw (a : World C) (u : Tape C) (i : ι) (p : (C i).Probe) : Bool :=
  match p with
  | .header s => decide (a i = s)
  | .share s g b => u ⟨i, s, g, b⟩

def read : Tree C → World C → Tape C → Memory C → Outcome C
  | .stop o, _, _, x => ⟨x, (fun _ => 0), o⟩
  | .ask i p k, a, u, x => (read (k (raw a u i p)) a u (write x i p)).pay i

/-- v stores previously returned bits. Only a positive completion reply on a
data probe accesses the name. An unfinished group needs no name bit. -/
def answer (N : Names C) (u v : Tape C) (x : Memory C)
    (i : ι) (p : (C i).Probe) (hit : Bool) : Bool :=
  match p with
  | .header _ => hit
  | .share s g b =>
    if hit then
      decide ((∑ d ∈ univ.erase b, (v ⟨i, s, g, d⟩).toNat) % 2 ≠ (N i g).toNat)
    else if b ∈ x i s g then v ⟨i, s, g, b⟩ else u ⟨i, s, g, b⟩

def compile (N : Names C) (u : Tape C) : Tree C → Memory C → Tape C → Tree C
  | .stop o, _, _ => .stop o
  | .ask i p k, x, v =>
    .ask i p fun h =>
      let z := answer N u v x i p h
      compile N u (k z) (write x i p) (remember v i p z)

def sim (N : Names C) (a : World C) (u : Tape C) (t : Tree C) (x : Memory C)
    (v : Tape C) := (compile N u t x v).run a x

theorem sim_step (N : Names C) (a : World C) (u : Tape C) (i : ι)
    (p : (C i).Probe) (k : Bool → Tree C) (x : Memory C) (v : Tape C) :
    sim N a u (.ask i p k) x v =
      let z := answer N u v x i p (p.reply (x i) (a i))
      (sim N a u (k z) (write x i p) (remember v i p z)).pay i := by
  simp only [sim, compile, Tree.run, write]

def Agrees (x : Memory C) (v u : Tape C) := ∀ d, visited x d → v d = u d

theorem seen_step (x : Memory C) (i : ι) (s : (C i).Slot) (g : (C i).Group)
    (b : Fin ((C i).width s g)) (d : Addr C) :
    visited (write x i (.share s g b)) d ↔ d = ⟨i, s, g, b⟩ ∨ visited x d := by
  rcases d with ⟨j, s', g', b'⟩
  by_cases hi : j = i
  · subst j
    by_cases hs : s' = s
    · subst s'
      by_cases hg : g' = g
      · subst g'
        simp [visited, write, Probe.next]
      · simp [visited, write, Probe.next, Function.update_noteq hg, hg]
    · simp [visited, write, Probe.next, Function.update_noteq hs, hs]
  · simp [visited, write, Probe.next, Function.update_noteq hi, hi]

theorem seen_mono (x : Memory C) (i : ι) (p : (C i).Probe) (d : Addr C) :
    visited x d → visited (write x i p) d := by
  cases p with
  | header => simp [write, Probe.next]
  | share => rw [seen_step]; exact Or.inr

theorem agrees_step {x : Memory C} {v u : Tape C} (h : Agrees x v u)
    (a : World C) (i : ι) (p : (C i).Probe) :
    Agrees (write x i p) (remember v i p (raw a u i p)) u := by
  cases p with
  | header => simpa [write, Probe.next, remember] using h
  | share s g b =>
    intro d hd
    by_cases he : d = ⟨i, s, g, b⟩
    · subst d; simp [remember, raw]
    · simpa [remember, Function.update_noteq he] using h d ((seen_step ..).mp hd |>.resolve_left he)

theorem recover_bit (z target : Bool) (n : ℕ) (h : (z.toNat + n) % 2 = target.toNat) :
    decide (n % 2 ≠ target.toNat) = z := by
  cases z <;> cases target <;> simp [Bool.toNat] at * <;> omega

theorem answer_legal {N : Names C} {a : World C} {u v : Tape C} {x : Memory C}
    (hu : legal N a u) (hv : Agrees x v u) (i : ι) (p : (C i).Probe) :
    answer N u v x i p (p.reply (x i) (a i)) = raw a u i p := by
  cases p with
  | header s => by_cases ha : a i = s <;> simp [answer, raw, Probe.reply, Probe.slot, Probe.test, ha]
  | share s g b =>
    by_cases hh : (Probe.share s g b).test (x i) ∧ a i = s
    · obtain ⟨ht, rfl⟩ := hh
      have hall : insert b (x i (a i) g) = univ := ht.2
      have e : (∑ d ∈ univ.erase b, (v ⟨i, a i, g, d⟩).toNat) =
          ∑ d ∈ univ.erase b, (u ⟨i, a i, g, d⟩).toNat := by
        apply sum_congr rfl
        intro d hd
        have hm := mem_univ d
        rw [← hall, mem_insert] at hm
        rw [hv ⟨i, a i, g, d⟩ (hm.resolve_left (mem_erase.mp hd).1)]
      have hp := hu ⟨i, g⟩
      dsimp only [checkBit] at hp
      rw [← add_sum_erase univ _ (mem_univ b)] at hp
      simp only [answer, raw, Probe.reply, Probe.slot, ht, and_self, if_true, e]
      exact recover_bit _ _ _ hp
    · simp only [answer, raw, Probe.reply, Probe.slot, if_neg hh, Bool.false_eq_true, if_false]
      split
      · exact hv ⟨i, s, g, b⟩ (by assumption)
      · rfl

theorem sim_legal {N : Names C} {a : World C} {u : Tape C} (hu : legal N a u)
    (t : Tree C) (x : Memory C) (v : Tape C) (hv : Agrees x v u) :
    sim N a u t x v = read t a u x := by
  induction t generalizing x v with
  | stop => simp [sim, compile, Tree.run, read]
  | ask i p k ih =>
    rw [sim_step, answer_legal hu hv, read]
    exact congrArg (fun y => Outcome.pay y i) (ih _ _ _ (agrees_step hv a i p))

def flip (d : Addr C) : Tape C ≃ Tape C where
  toFun u := Function.update u d (!u d)
  invFun u := Function.update u d (!u d)
  left_inv u := by simp [Function.update_idem]
  right_inv u := by simp [Function.update_idem]

@[simp] theorem flip_self (d : Addr C) (u : Tape C) : flip d u d = !u d := by
  simp [flip]

theorem flip_other {d e : Addr C} (hne : e ≠ d) (u : Tape C) :
    flip d u e = u e := Function.update_noteq hne _ _

/-- If the chosen share stays unseen or finishes its marked group now, the
current answer is invariant under a flip of that share on the random tape. -/
theorem invisible (N : Names C) (a : World C) (u v : Tape C)
    (x : Memory C) (j : ι) (p : (C j).Probe) (d : Addr C)
    (hm : d.2.1 = a d.1) (hx : ¬ visited x d)
    (hy : visited (write x j p) d → write x j p d.1 d.2.1 d.2.2.1 = univ) :
    answer N (flip d u) v x j p (p.reply (x j) (a j)) =
      answer N u v x j p (p.reply (x j) (a j)) := by
  cases p with
  | header => rfl
  | share s g b =>
    by_cases he : (⟨j, s, g, b⟩ : Addr C) = d
    · subst d
      have h1 : x j s g ≠ univ := by
        intro h
        exact hx (by simp [visited, h])
      have h2 : insert b (x j s g) = univ := by
        simpa [write, Probe.next] using hy ((seen_step ..).mpr (.inl rfl))
      have ha : a j = s := hm.symm
      simp [answer, Probe.reply, Probe.test, Probe.slot, h1, h2, ha]
    · simp only [answer, flip_other he]

/-- A repeated address is served out of the memo. Its original random
bit cannot affect the continuation once the address has been visited. -/
theorem sim_seen (N : Names C) (a : World C) (u : Tape C) (d : Addr C)
    (t : Tree C) (x : Memory C) (v : Tape C) (hd : visited x d) :
    sim N a (flip d u) t x v = sim N a u t x v := by
  induction t generalizing x v with
  | stop => simp [sim, compile, Tree.run]
  | ask j p k ih =>
    have e : answer N (flip d u) v x j p (p.reply (x j) (a j)) =
        answer N u v x j p (p.reply (x j) (a j)) := by
      cases p with
      | header => rfl
      | share s g b =>
        by_cases he : (⟨j, s, g, b⟩ : Addr C) = d
        · subst d
          have hm : b ∈ x j s g := hd
          simp [answer, hm]
        · simp only [answer, flip_other he]
    rw [sim_step, sim_step, e]
    exact congrArg (fun y => Outcome.pay y j) (ih _ _ _ (seen_mono x j p d hd))

variable [Fintype ι]

theorem flip_cancel (d : Addr C) (f : Tape C → ℝ) (h : ∀ u, f (flip d u) = -f u) :
    ∑ u, f u = 0 := by
  have e := (flip d).sum_comp f
  simp only [h, sum_neg_distrib] at e
  linarith

theorem missing {α : Type} [Fintype α] {A : Finset α} (h : A ≠ univ) :
    ∃ b, b ∉ A := by
  by_contra hn
  push_neg at hn
  exact h (Finset.eq_univ_of_forall hn)

/-- A signed weight odd in every as-yet-unseen share of a marked block
integrates to zero against every observable of the simulated outcome.
The cancelling coordinate can depend on the path. -/
theorem cancel_unseen (N : Names C) (a : World C) (i : ι) (g : (C i).Group)
    (t : Tree C) (x : Memory C) (v : Tape C) (W : Tape C → ℝ) (F : Outcome C → ℝ)
    (hx : x i (a i) g ≠ univ)
    (hw : ∀ b, b ∉ x i (a i) g → ∀ u, W (flip ⟨i, a i, g, b⟩ u) = -W u) :
    ∑ u, W u * F (sim N a u t x v) = 0 := by
  induction t generalizing x v W F with
  | stop =>
    obtain ⟨b, hb⟩ := missing hx
    apply flip_cancel ⟨i, a i, g, b⟩
    intro u
    simp [sim, compile, Tree.run, hw b hb]
  | ask j p k ih =>
    let y := write x j p
    let z := fun u => answer N u v x j p (p.reply (x j) (a j))
    by_cases hy : y i (a i) g = univ
    · obtain ⟨b, hb⟩ := missing hx
      apply flip_cancel ⟨i, a i, g, b⟩
      intro u
      have e := invisible N a u v x j p ⟨i, a i, g, b⟩ rfl hb (fun _ => hy)
      have hd : visited y ⟨i, a i, g, b⟩ := by
        change b ∈ y i (a i) g
        rw [hy]; exact mem_univ _
      simp only [sim_step, hw b hb u, e, neg_mul, sim_seen N a u _
        (k (z u)) y (remember v j p (z u)) hd]
    · let V := fun (r : Bool) (u : Tape C) => if z u = r then W u else 0
      let H := fun (r : Bool) (u : Tape C) =>
        F ((sim N a u (k r) y (remember v j p r)).pay j)
      have branch (r : Bool) : ∑ u, V r u * H r u = 0 := by
        apply ih r y (remember v j p r) (V r) (fun o => F (o.pay j)) hy
        intro b hb u
        have hn : ¬ visited x ⟨i, a i, g, b⟩ :=
          fun h => hb (seen_mono x j p _ h)
        have e : z (flip ⟨i, a i, g, b⟩ u) = z u :=
          invisible N a u v x j p _ rfl hn (fun h => (hb h).elim)
        simp only [V, e, hw b hn u]
        split <;> simp
      calc
        _ = ∑ u, (V false u * H false u + V true u * H true u) := by
          apply sum_congr rfl
          intro u _
          rw [sim_step]
          change W u * H (z u) u = _
          cases he : z u <;> simp [V, he]
        _ = 0 := by rw [sum_add_distrib, branch, branch, add_zero]

theorem flip_parity (N : Names C) (a : World C) (u : Tape C)
    (i : ι) (g : (C i).Group) (b : Fin ((C i).width (a i) g)) :
    checkBit N a (flip ⟨i, a i, g, b⟩ u) ⟨i, g⟩ ↔ ¬ checkBit N a u ⟨i, g⟩ := by
  let d : Addr C := ⟨i, a i, g, b⟩
  have e : (∑ r ∈ univ.erase b, (flip d u ⟨i, a i, g, r⟩).toNat) =
      ∑ r ∈ univ.erase b, (u ⟨i, a i, g, r⟩).toNat := by
    apply sum_congr rfl
    intro r hr
    rw [flip_other (by simp [d, (mem_erase.mp hr).1] : (⟨i, a i, g, r⟩ : Addr C) ≠ d)]
  dsimp only [checkBit]
  rw [← add_sum_erase univ (fun r => (flip d u ⟨i, a i, g, r⟩).toNat) (mem_univ b),
      ← add_sum_erase univ (fun r => (u ⟨i, a i, g, r⟩).toNat) (mem_univ b), e, flip_self]
  cases u ⟨i, a i, g, b⟩ <;> cases N i g <;> simp [Bool.toNat] <;> omega

theorem flip_away (N : Names C) (a : World C) (u : Tape C)
    (i : ι) (g : (C i).Group) (b : Fin ((C i).width (a i) g)) {B : Block C}
    (h : B ≠ ⟨i, g⟩) :
    checkBit N a (flip ⟨i, a i, g, b⟩ u) B ↔ checkBit N a u B := by
  have e (r : Fin ((C B.1).width (a B.1) B.2)) :
      (⟨B.1, a B.1, B.2, r⟩ : Addr C) ≠ ⟨i, a i, g, b⟩ :=
    fun he => h (congrArg (fun d : Addr C => (⟨d.1, d.2.2.1⟩ : Block C)) he)
  simp only [checkBit, flip_other (e _)]

def fits (N : Names C) (a : World C) (S : Finset (Block C)) (u : Tape C) :=
  ∀ B ∈ S, checkBit N a u B

theorem sign_change (N : Names C) (a : World C) (S : Finset (Block C))
    (i : ι) (g : (C i).Group) (h : (⟨i, g⟩ : Block C) ∉ S)
    (b : Fin ((C i).width (a i) g)) (u : Tape C) :
    let W := fun v => 2 * flag (fits N a (insert ⟨i, g⟩ S) v) - flag (fits N a S v)
    W (flip ⟨i, a i, g, b⟩ u) = - W u := by
  have eq : fits N a S (flip ⟨i, a i, g, b⟩ u) ↔ fits N a S u := by
    unfold fits
    apply forall_congr'
    intro B
    apply forall_congr'
    intro hb
    exact flip_away N a u i g b (fun e => h (e ▸ hb))
  have ins (v : Tape C) :
      fits N a (insert ⟨i, g⟩ S) v ↔ checkBit N a v ⟨i, g⟩ ∧ fits N a S v := by
    simp [fits]
  by_cases hc : checkBit N a u ⟨i, g⟩ <;> by_cases hf : fits N a S u <;>
    norm_num [flag, ins, flip_parity, eq, hc, hf]

def emptyMemo (C : ι → Cell) : Tape C := fun _ => false

/-- Conditioning any selection of marked groups on their required parities
multiplies the unnormalized observable by exactly 2^(-number of groups). -/
theorem condition_sum (N : Names C) (a : World C) (t : Tree C) (F : Outcome C → ℝ)
    (S : Finset (Block C)) :
    (∑ u, flag (fits N a S u) * F (sim N a u t (fresh C) (emptyMemo C))) =
      (1 / 2 : ℝ) ^ S.card * ∑ u, F (sim N a u t (fresh C) (emptyMemo C)) := by
  induction S using Finset.induction_on with
  | empty => simp [flag, fits]
  | @insert B S hb ih =>
    rcases B with ⟨i, g⟩
    have hx : fresh C i (a i) g ≠ univ := fun h => blank_closed (a i) ⟨g, h⟩
    have e := cancel_unseen N a i g t (fresh C) (emptyMemo C)
      (fun u => 2 * flag (fits N a (insert ⟨i, g⟩ S) u) - flag (fits N a S u)) F
      hx (fun b _ u => sign_change N a S i g hb b u)
    simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, ih] at e
    rw [card_insert_of_not_mem hb, pow_succ]
    linarith only [e]

open Classical in
def allowed (N : Names C) (a : World C) : Finset (Tape C) :=
  univ.filter (legal N a)

theorem read_sum (N : Names C) (a : World C) (t : Tree C) (F : Outcome C → ℝ) :
    (∑ u ∈ allowed N a, F (read t a u (fresh C))) =
      (1 / 2 : ℝ) ^ Fintype.card (Block C) *
        ∑ u, F (sim N a u t (fresh C) (emptyMemo C)) := by
  have h := condition_sum N a t F univ
  rw [card_univ] at h
  rw [← h, allowed, sum_filter]
  apply sum_congr rfl
  intro u _
  have e : fits N a univ u ↔ legal N a u := by simp [fits, legal]
  by_cases hu : legal N a u
  · have ha : Agrees (fresh C) (emptyMemo C) u := by simp [Agrees, visited, fresh, blank]
    simp [flag, e, hu, sim_legal hu t _ _ ha]
  · simp [flag, e, hu]

theorem allowed_count (N : Names C) (a : World C) :
    ((allowed N a).card : ℝ) = (1 / 2 : ℝ) ^ Fintype.card (Block C) *
      (Fintype.card (Tape C) : ℝ) := by
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using
    read_sum N a (.stop []) (fun _ => 1)

/-- Equality of expectations for every function of the physical outcome. -/
theorem uniform_transfer (N : Names C) (a : World C) (t : Tree C) (F : Outcome C → ℝ) :
    (∑ u ∈ allowed N a, F (read t a u (fresh C))) / (allowed N a).card =
      (∑ u, F (sim N a u t (fresh C) (emptyMemo C))) / Fintype.card (Tape C) := by
  rw [read_sum, allowed_count, mul_div_mul_left _ _ (by positivity)]

variable {Ω : Type} [Fintype Ω]

/-- Fix the names. Average over the independent reader seed, the product of
uniform marks, and the uniform set of legal words for those marks. -/
def E (N : Names C) (R : Reader C Ω) (f : World C → Outcome C → ℝ) :=
  ∑ z, (R.weight z / Fintype.card (World C)) *
    ∑ a, (∑ u ∈ allowed N a, f a (read (R.tree z) a u (fresh C))) / (allowed N a).card

def withTape (N : Names C) (R : Reader C Ω) : Reader C (Ω × Tape C) where
  tree q := compile N q.2 (R.tree q.1) (fresh C) (emptyMemo C)
  weight q := R.weight q.1 / Fintype.card (Tape C)
  nonneg q := div_nonneg (R.nonneg q.1) (Nat.cast_nonneg _)
  normalized := by
    have h : (0 : ℝ) < Fintype.card (Tape C) := by exact_mod_cast Fintype.card_pos
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ h.ne', R.normalized]

theorem E_compile (N : Names C) (R : Reader C Ω) (f : World C → Outcome C → ℝ) :
    E N R f = (withTape N R).E f := by
  unfold E Reader.E
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  simp only [uniform_transfer N _ _ (f _), ← sum_div, withTape, result, sim, ← mul_sum]
  rw [sum_comm]
  ring

def anyBit (N : Names C) (R : Reader C Ω) (i : ι) : ℝ :=
  E N R (fun a y => flag (opened (y.memory i) (a i)))

def someOnly (N : Names C) (R : Reader C Ω) (i : ι) : ℝ :=
  E N R (fun a y => flag (partialRead (y.memory i) (a i)))

theorem physical_total (N : Names C) (R : Reader C Ω) (L : ι → ℝ)
    (hL : ∀ i, (C i).base - 1 ≤ L i) :
    (∑ i, ((C i).price * anyBit N R i - L i * someOnly N R i)) +
      E N R (fun _ y => unused y) ≤ E N R (fun _ y => probes y) := by
  simp only [anyBit, someOnly, E_compile]
  exact (withTape N R).expected_total L hL

theorem physical_sharp (N : Names C) (R : Reader C Ω) :
    (∑ i, ((C i).price * anyBit N R i - ((C i).base - 1) * someOnly N R i)) +
      E N R (fun _ y => unused y) ≤ E N R (fun _ y => probes y) :=
  physical_total N R _ (fun _ => le_rfl)

/-- The rational-cell lower bound for actual header and data-bit readers. -/
theorem physical_rational_cell (N : Names C) (R : Reader C Ω)
    (D : ι → ℕ) (hD : ∀ i, (C i).r ≤ D i) :
    (∑ i, ((C i).price * anyBit N R i -
      (2 * ((C i).h : ℝ) + D i) * someOnly N R i)) ≤ E N R (fun _ y => probes y) := by
  simp only [anyBit, someOnly, E_compile]
  exact (withTape N R).rational_cell D hD

end SlotBill.Physical

#print axioms SlotBill.U_step
#print axioms SlotBill.unit_width_obstruction
#print axioms SlotBill.Cell.miss_le
#print axioms SlotBill.Cell.header_drop
#print axioms SlotBill.Cell.completion_drop
#print axioms SlotBill.Cell.known_drop
#print axioms SlotBill.Cell.covers_step
#print axioms SlotBill.run_covers
#print axioms SlotBill.Reader.expected_total
#print axioms SlotBill.Physical.uniform_transfer
#print axioms SlotBill.Physical.E_compile
#print axioms SlotBill.Physical.physical_total
#print axioms SlotBill.Physical.physical_sharp
#print axioms SlotBill.Physical.physical_rational_cell
