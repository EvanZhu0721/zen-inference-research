import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One horizon of the sealed-envelope recursion

See `monograph/derivations/common-mass.md`, equations (2)–(5).
All stocks and demands are joint masses relative to the fixed unordered
observations and pilots. Only the two draws below use conditional ratios.
The last section derives the incoming capacity inequality from actual
truncated samples, averaging over *labelled* half-subsets.
-/

noncomputable section
open Finset

namespace EnvAlloc

variable {W : Type*}

/-- All entries are available for every candidate before learning the word. -/
structure Stage (W : Type*) where
  tail : ℝ
  current : ℝ
  previous : W → ℝ
  closes : W → Bool

/-- One shared sealed mass and a separate already-open mass for each word. -/
structure Stock (W : Type*) where
  sealed : ℝ
  known : W → ℝ

def Stock.total (a : Stock W) (y : W) := a.sealed + a.known y

structure Stock.Valid (a : Stock W) : Prop where
  sealed_nonneg : 0 ≤ a.sealed
  known_nonneg : ∀ y, 0 ≤ a.known y
  bounded : ∀ y, a.total y ≤ 1

namespace Stage

variable (s : Stage W) (a : Stock W)

def gap (y : W) := s.current - s.previous y

/-- (2), before closure. -/
def need (y : W) := s.tail + |s.gap y|

def keep (y : W) := if s.closes y then s.tail else s.need y

def emit (y : W) := if s.closes y then |s.gap y| else 0

def sign (y : W) : ℝ := if s.gap y < 0 then -1 else if s.gap y = 0 then 0 else 1

/-- (3). This is derived for the initial and doubled samples below. -/
def Covers := ∀ y, s.need y ≤ a.total y

theorem tail_le_keep (y : W) : s.tail ≤ s.keep y := by
  unfold keep need
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right (abs_nonneg _)

theorem emit_nonneg (y : W) : 0 ≤ s.emit y := by
  unfold emit
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem keep_add_emit (y : W) : s.keep y + s.emit y = s.need y := by
  unfold keep emit
  split
  · rfl
  · exact add_zero _

theorem signed_emit (y : W) :
    s.sign y * s.emit y = if s.closes y then s.gap y else 0 := by
  unfold emit
  split
  · unfold sign
    rcases lt_trichotomy (s.gap y) 0 with h | h | h
    · simp [h, abs_of_neg h]
    · simp [h]
    · simp [not_lt_of_ge h.le, ne_of_gt h, abs_of_pos h]
  · exact mul_zero _

theorem sign_on_support (y : W) (h : 0 < s.emit y) :
    s.sign y = -1 ∨ s.sign y = 1 := by
  have hn : s.gap y ≠ 0 := by
    intro he
    simp [emit, he] at h
  unfold sign
  rw [if_neg hn]
  split <;> simp

variable [Fintype W] [Nonempty W]

/-- The common continuation ceiling equals the two cases for d in §3. -/
def ceiling := univ.inf' univ_nonempty s.keep

theorem ceiling_le (y : W) : s.ceiling ≤ s.keep y := inf'_le _ (mem_univ y)

theorem ceiling_of_close {y : W} (h : s.closes y = true) : s.ceiling = s.tail := by
  apply le_antisymm
  · simpa [keep, h] using s.ceiling_le y
  · exact le_inf' _ _ fun z _ => s.tail_le_keep z

theorem ceiling_of_no_close (h : ∀ y, s.closes y = false) :
    s.ceiling = univ.inf' univ_nonempty s.need := by
  have he : s.keep = s.need := by funext y; simp [keep, h]
  rw [ceiling, he]

/-- (4). Both numbers are chosen before the particular word is known. -/
def U := min a.sealed s.ceiling

def r := univ.sup' univ_nonempty (fun y => max (s.need y - s.U a - a.known y) 0)

def next : Stock W := ⟨s.U a, fun y => s.keep y - s.U a⟩

theorem U_nonneg (ht : 0 ≤ s.tail) (ha : a.Valid) : 0 ≤ s.U a :=
  le_min ha.sealed_nonneg (le_inf' _ _ fun y _ => ht.trans (s.tail_le_keep y))

theorem U_le_sealed : s.U a ≤ a.sealed := min_le_left _ _

theorem U_le_keep (y : W) : s.U a ≤ s.keep y :=
  (min_le_right _ _).trans (s.ceiling_le y)

theorem U_greatest {v : ℝ} (hu : v ≤ a.sealed) (hk : ∀ y, v ≤ s.keep y) :
    v ≤ s.U a := le_min hu (le_inf' _ _ fun y _ => hk y)

theorem r_le {b : ℝ} (hb : 0 ≤ b) (h : ∀ y, s.need y - s.U a - a.known y ≤ b) :
    s.r a ≤ b := sup'_le _ _ fun y _ => max_le (h y) hb

theorem deficit_le (y : W) : max (s.need y - s.U a - a.known y) 0 ≤ s.r a :=
  le_sup' (fun z => max (s.need z - s.U a - a.known z) 0) (mem_univ y)

theorem r_nonneg : 0 ≤ s.r a := by
  obtain ⟨y⟩ := ‹Nonempty W›
  exact (le_max_right _ _).trans (s.deficit_le a y)

theorem r_fits (hc : s.Covers a) : s.r a ≤ a.sealed - s.U a := by
  refine s.r_le a (sub_nonneg.mpr (s.U_le_sealed a)) ?_
  intro y
  have h := hc y
  unfold Stock.total at h
  linarith

theorem pool_fits (y : W) :
    (s.next a).known y + s.emit y ≤ a.known y + s.r a := by
  have h := (le_max_left _ _).trans (s.deficit_le a y)
  change s.keep y - s.U a + s.emit y ≤ _
  linarith [s.keep_add_emit y]

theorem next_total (y : W) : (s.next a).total y = s.keep y := by
  exact add_sub_cancel _ _

theorem next_valid (ht : 0 ≤ s.tail) (ha : a.Valid) (hc : s.Covers a) :
    (s.next a).Valid := by
  refine ⟨s.U_nonneg a ht ha, fun y => sub_nonneg.mpr (s.U_le_keep a y), ?_⟩
  intro y
  rw [s.next_total]
  exact le_trans (by linarith [s.keep_add_emit y, s.emit_nonneg y] : s.keep y ≤ s.need y)
    ((hc y).trans (ha.bounded y))

end Stage


/-- The first outcome continues, the second opens or emits, the last stops at zero. -/
structure Draw where
  stay : ℝ
  act : ℝ
  stop : ℝ

structure Draw.Law (p : Draw) : Prop where
  stay_nonneg : 0 ≤ p.stay
  act_nonneg : 0 ≤ p.act
  stop_nonneg : 0 ≤ p.stop
  normalized : p.stay + p.act + p.stop = 1

structure Draw.Delivers (p : Draw) (m x z : ℝ) extends Draw.Law p : Prop where
  stay_mass : m * p.stay = x
  act_mass : m * p.act = z
  stop_mass : m * p.stop = m - x - z

/-- The branch of zero mass is given a total law with no division. -/
def draw (m x z : ℝ) : Draw :=
  if m = 0 then ⟨0, 0, 1⟩ else ⟨x / m, z / m, (m - x - z) / m⟩

theorem draw_delivers {m x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (h : x + z ≤ m) :
    (draw m x z).Delivers m x z := by
  by_cases hm : m = 0
  · have he : x = 0 := by linarith
    have hf : z = 0 := by linarith
    subst m x z
    simp only [draw, if_true]
    constructor
    · constructor <;> simp
    all_goals simp
  · have hp : 0 ≤ m := (add_nonneg hx hz).trans h
    rw [draw, if_neg hm]
    refine ⟨⟨div_nonneg hx hp, div_nonneg hz hp, div_nonneg (by linarith) hp, ?_⟩,
      mul_div_cancel₀ _ hm, mul_div_cancel₀ _ hm, mul_div_cancel₀ _ hm⟩
    change x / m + z / m + (m - x - z) / m = 1
    rw [← add_div, ← add_div, show x + z + (m - x - z) = m by ring, div_self hm]

namespace Stage

variable [Fintype W] [Nonempty W] (s : Stage W) (a : Stock W)

def sealedDraw := draw a.sealed (s.U a) (s.r a)

/-- Incoming mass at the second draw, computed from the first draw itself. -/
def pool (y : W) := a.known y + a.sealed * (s.sealedDraw a).act

def openDraw (y : W) := draw (s.pool a y) ((s.next a).known y) (s.emit y)

def zeroMass (y : W) :=
  a.sealed * (s.sealedDraw a).stop + s.pool a y * (s.openDraw a y).stop

/-- Joint flows of the two draws, expressed in the original incoming units. -/
structure Step : Prop where
  sealed_draw : (s.sealedDraw a).Delivers a.sealed (s.U a) (s.r a)
  pool_eq : ∀ y, s.pool a y = a.known y + s.r a
  open_draw : ∀ y, (s.openDraw a y).Delivers (s.pool a y) ((s.next a).known y) (s.emit y)
  valid : (s.next a).Valid
  active : ∀ y, a.sealed * (s.sealedDraw a).stay +
    s.pool a y * (s.openDraw a y).stay = s.keep y
  signed : ∀ y, s.sign y * (s.pool a y * (s.openDraw a y).act) =
    if s.closes y then s.gap y else 0
  zero : ∀ y, s.zeroMass a y = a.total y - s.need y
  balance : ∀ y, (s.next a).total y + s.pool a y * (s.openDraw a y).act +
    s.zeroMass a y = a.total y

theorem allocate (ht : 0 ≤ s.tail) (ha : a.Valid) (hc : s.Covers a) : s.Step a := by
  have hs : (s.sealedDraw a).Delivers a.sealed (s.U a) (s.r a) :=
    draw_delivers (s.U_nonneg a ht ha) (s.r_nonneg a) (by linarith [s.r_fits a hc])
  have hp (y : W) : s.pool a y = a.known y + s.r a := by
    rw [pool, hs.act_mass]
  have hv := s.next_valid a ht ha hc
  have ho (y : W) : (s.openDraw a y).Delivers (s.pool a y) ((s.next a).known y) (s.emit y) :=
    draw_delivers (hv.known_nonneg y) (s.emit_nonneg y) (by rw [hp]; exact s.pool_fits a y)
  have hz (y : W) : s.zeroMass a y = a.total y - s.need y := by
    rw [zeroMass, hs.stop_mass, (ho y).stop_mass, hp, Stock.total]
    change a.sealed - s.U a - s.r a +
      (a.known y + s.r a - (s.keep y - s.U a) - s.emit y) = _
    linarith [s.keep_add_emit y]
  refine ⟨hs, hp, ho, hv, ?_, ?_, hz, ?_⟩
  · intro y
    rw [hs.stay_mass, (ho y).stay_mass]
    exact s.next_total a y
  · intro y
    rw [(ho y).act_mass, signed_emit]
  · intro y
    rw [s.next_total, (ho y).act_mass, hz, s.keep_add_emit]
    ring

/-- A rival uses a single sealed draw. After opening it may split the old
and new pools differently. Only the combined successful mass matters. -/
structure Rival (p : Draw) (fromOld fromNew : W → ℝ) : Prop where
  law : p.Law
  old_nonneg : ∀ y, 0 ≤ fromOld y
  new_nonneg : ∀ y, 0 ≤ fromNew y
  old_le : ∀ y, fromOld y ≤ a.known y
  new_le : ∀ y, fromNew y ≤ a.sealed * p.act
  active_le : ∀ y, a.sealed * p.stay ≤ s.keep y
  exact_need : ∀ y, a.sealed * p.stay + fromOld y + fromNew y = s.need y

/-- Minimal new opening in the three-action sealed class of §3. -/
theorem least_opening (ha : a.Valid) {p : Draw} {old new : W → ℝ}
    (h : s.Rival a p old new) : s.r a ≤ a.sealed * p.act := by
  have hstay : p.stay ≤ 1 := by
    linarith [h.law.normalized, h.law.act_nonneg, h.law.stop_nonneg]
  have hu := s.U_greatest a (mul_le_of_le_one_right ha.sealed_nonneg hstay) h.active_le
  refine s.r_le a (mul_nonneg ha.sealed_nonneg h.law.act_nonneg) ?_
  intro y
  linarith [h.exact_need y, h.old_le y, h.new_le y]

/-- The constructed draw attains the bound, including when one pool is empty. -/
theorem attained (ha : a.Valid) (hs : s.Step a) :
    ∃ old new, s.Rival a (s.sealedDraw a) old new ∧
      a.sealed * (s.sealedDraw a).act = s.r a := by
  let q := fun y => (s.openDraw a y).stay + (s.openDraw a y).act
  have hlo (y) : 0 ≤ q y :=
    add_nonneg (hs.open_draw y).stay_nonneg (hs.open_draw y).act_nonneg
  have hhi (y) : q y ≤ 1 := by
    dsimp only [q]
    linarith [(hs.open_draw y).normalized, (hs.open_draw y).stop_nonneg]
  refine ⟨fun y => a.known y * q y, fun y => s.r a * q y, ?_, hs.sealed_draw.act_mass⟩
  refine ⟨hs.sealed_draw.toLaw, fun y => mul_nonneg (ha.known_nonneg y) (hlo y),
    fun y => mul_nonneg (s.r_nonneg a) (hlo y),
    fun y => mul_le_of_le_one_right (ha.known_nonneg y) (hhi y), ?_, ?_, ?_⟩
  · intro y
    rw [hs.sealed_draw.act_mass]
    exact mul_le_of_le_one_right (s.r_nonneg a) (hhi y)
  · intro y
    rw [hs.sealed_draw.stay_mass]
    exact s.U_le_keep a y
  · intro y
    rw [add_assoc, ← add_mul, ← hs.pool_eq]
    dsimp only [q]
    rw [mul_add, ← add_assoc, hs.active, (hs.open_draw y).act_mass, keep_add_emit]


/-- An upper bound on all differences between pre- and post-closure
requirements bounds the amount to open. This also handles U = u. -/
theorem opening_le_spread (ha : a.Valid) (hc : s.Covers a) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y z, s.need y - s.keep z ≤ b) : s.r a ≤ b := by
  rcases le_total a.sealed s.ceiling with hu | hd
  · apply le_trans (s.r_fits a hc)
    rwa [U, min_eq_left hu, sub_self]
  · obtain ⟨z, _, hz⟩ := exists_mem_eq_inf' univ_nonempty s.keep
    change s.ceiling = _ at hz
    apply s.r_le a hb
    intro y
    rw [U, min_eq_right hd, hz]
    exact (sub_le_self _ (ha.known_nonneg y)).trans (h y z)

/-- (5). The current mean only needs a bound when at least one word
closes. With no closure it cancels in the reverse triangle inequality. -/
theorem opening_le_twice (ha : a.Valid) (hc : s.Covers a) {Z : ℝ} (hZ : 0 ≤ Z)
    (hp : ∀ y, |s.previous y| ≤ Z)
    (hb : ∀ z, s.closes z = true → |s.current| ≤ Z) : s.r a ≤ 2 * Z := by
  refine s.opening_le_spread a ha hc (by linarith) ?_
  intro y z
  unfold keep
  split
  · next hz =>
      unfold need gap
      linarith [abs_sub s.current (s.previous y), hb z hz, hp y]
  · have hd := abs_sub_abs_le_abs_sub (s.gap y) (s.gap z)
    rw [show s.gap y - s.gap z = s.previous z - s.previous y by unfold gap; ring] at hd
    unfold need
    linarith [abs_sub (s.previous z) (s.previous y), hp y, hp z]

end Stage


section Averages

variable {I : Type*}

/-- The uniform mean. All uses of the constant rule have nonempty support. -/
def avg (S : Finset I) (f : I → ℝ) := (∑ i ∈ S, f i) / S.card

theorem avg_mono {S : Finset I} {f g : I → ℝ} (h : ∀ i ∈ S, f i ≤ g i) :
    avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_nonneg {S : Finset I} {f : I → ℝ} (h : ∀ i ∈ S, 0 ≤ f i) :
    0 ≤ avg S f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem avg_congr {S : Finset I} {f g : I → ℝ} (h : ∀ i ∈ S, f i = g i) :
    avg S f = avg S g := congrArg (fun x : ℝ => x / S.card) (sum_congr rfl h)

theorem avg_add (S : Finset I) (f g : I → ℝ) :
    avg S (fun i => f i + g i) = avg S f + avg S g := by
  rw [avg, sum_add_distrib, add_div]
  rfl

theorem avg_sub (S : Finset I) (f g : I → ℝ) :
    avg S (fun i => f i - g i) = avg S f - avg S g := by
  rw [avg, sum_sub_distrib, sub_div]
  rfl

theorem avg_const {S : Finset I} (h : S.Nonempty) (c : ℝ) :
    avg S (fun _ => c) = c := by
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr h)
  rw [avg, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc.ne']

theorem abs_avg_le (S : Finset I) (f : I → ℝ) :
    |avg S f| ≤ avg S (fun i => |f i|) := by
  unfold avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ S.card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs f S) (Nat.cast_nonneg _)

variable {S : Finset I} {m : ℕ}

theorem halves_nonempty (hn : S.card = m + m) : (S.powersetCard m).Nonempty := by
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq (show m ≤ S.card by
    rw [hn]; exact Nat.le_add_right _ _)
  exact ⟨A, mem_powersetCard.mpr ⟨hA, hcard⟩⟩

/-- Complementation permutes halves. Pairing each half with its complement
proves the averaging identity without assuming distinct observation values. -/
theorem avg_halves (hm : 0 < m) (hn : S.card = m + m) (f : I → ℝ) :
    avg (S.powersetCard m) (fun A => avg A f) = avg S f := by
  classical
  let H := S.powersetCard m
  have hc (A : Finset I) (h : A ∈ H) : S \ A ∈ H := by
    obtain ⟨ha, he⟩ := mem_powersetCard.mp h
    apply mem_powersetCard.mpr
    exact ⟨sdiff_subset, by rw [card_sdiff ha, he, hn, Nat.add_sub_cancel]⟩
  have hi (A : Finset I) (h : A ∈ H) : S \ (S \ A) = A :=
    Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  have he : avg H (fun A => avg (S \ A) f) = avg H (fun A => avg A f) := by
    unfold avg
    congr 1
    exact sum_bij' (fun A _ => S \ A) (fun A _ => S \ A) hc hc hi hi (fun _ _ => rfl)
  have hp (A : Finset I) (h : A ∈ H) : avg (S \ A) f + avg A f = 2 * avg S f := by
    obtain ⟨ha, heA⟩ := mem_powersetCard.mp h
    have heC := (mem_powersetCard.mp (hc A h)).2
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    unfold avg
    rw [heC, heA, ← add_div, sum_sdiff ha, hn, Nat.cast_add, ← mul_div_assoc]
    apply (div_eq_div_iff hm'.ne' (add_pos hm' hm').ne').mpr
    ring
  have hall : avg H (fun A => avg (S \ A) f + avg A f) = 2 * avg S f := by
    calc
      _ = avg H (fun _ => 2 * avg S f) := avg_congr hp
      _ = _ := avg_const (halves_nonempty hn) _
  rw [avg_add, he] at hall
  change avg H (fun A => avg A f) = _
  linarith

end Averages


section Exchangeability

variable {I : Type*} [DecidableEq I] {S : Finset I} {m : ℕ} {p : Finset I → ℝ}

/-- A law of the earlier subset of labels, conditioned on the current
sample and pilots. Its symmetry concerns the virtual sample before any
conditioning on whether a reader actually arrived. -/
structure Exchangeable (S : Finset I) (m : ℕ) (p : Finset I → ℝ) : Prop where
  nonneg : ∀ A ∈ S.powersetCard m, 0 ≤ p A
  norm : ∑ A ∈ S.powersetCard m, p A = 1
  swap : ∀ A ∈ S.powersetCard m, ∀ i ∈ A, ∀ j ∈ S, j ∉ A →
    p (insert j (A.erase i)) = p A

/-- Moving one label at a time joins any two equal-size subsets. -/
theorem Exchangeable.equal (h : Exchangeable S m p) {A B : Finset I}
    (ha : A ∈ S.powersetCard m) (hb : B ∈ S.powersetCard m) : p A = p B := by
  generalize hd : (A \ B).card = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    obtain ⟨hA, heA⟩ := mem_powersetCard.mp ha
    obtain ⟨hB, heB⟩ := mem_powersetCard.mp hb
    by_cases hab : A ⊆ B
    · exact congrArg p (eq_of_subset_of_card_le hab (heB.trans heA.symm).le)
    have hba : ¬ B ⊆ A := by
      intro hsub
      apply hab
      rw [eq_of_subset_of_card_le hsub (heA.trans heB.symm).le]
    obtain ⟨i, hi, hiB⟩ := Finset.not_subset.mp hab
    obtain ⟨j, hj, hjA⟩ := Finset.not_subset.mp hba
    let C := insert j (A.erase i)
    have hC : C ∈ S.powersetCard m := by
      refine mem_powersetCard.mpr ⟨insert_subset (hB hj) ((erase_subset _ _).trans hA), ?_⟩
      have hn : j ∉ A.erase i := fun hh => hjA (erase_subset _ _ hh)
      exact (card_insert_of_not_mem hn).trans ((card_erase_add_one hi).trans heA)
    have he : C \ B = (A \ B).erase i := by
      ext x
      by_cases hx : x = j
      · subst x
        simp [C, hj]
      · simp [C, hx, and_assoc]
    have hlt : (C \ B).card < n := by
      rw [he, ← hd]
      exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨hi, hiB⟩)
    exact (h.swap A ha i hi j (hB hj) hjA).symm.trans (ih _ hlt hC rfl)

theorem Exchangeable.weighted (h : Exchangeable S m p) (hne : (S.powersetCard m).Nonempty)
    (f : Finset I → ℝ) :
    (∑ A ∈ S.powersetCard m, p A * f A) = avg (S.powersetCard m) f := by
  obtain ⟨B, hb⟩ := hne
  have hc : ((S.powersetCard m).card : ℝ) * p B = 1 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_congr rfl fun A ha => h.equal hb ha).trans h.norm
  have hn : (0 : ℝ) < (S.powersetCard m).card := Nat.cast_pos.mpr (card_pos.mpr ⟨B, hb⟩)
  calc
    _ = ∑ A ∈ S.powersetCard m, p B * f A :=
      sum_congr rfl fun A ha => congrArg (fun x => x * f A) (h.equal ha hb)
    _ = _ := by
      rw [← mul_sum, avg, eq_div_iff hn.ne', mul_comm _ (↑(S.powersetCard m).card : ℝ),
        ← mul_assoc, hc, one_mul]

end Exchangeability

section Sampling

variable {I : Type*} (X : I → ℝ) (S : Finset I)

/-- Truncation includes the boundary. The complementary tail is strict. -/
def trunc (B x : ℝ) : ℝ := if |x| ≤ B then x else 0

def outside (B x : ℝ) : ℝ := if |x| ≤ B then 0 else |x|

def b (B : ℝ) := avg S (fun i => trunc B (X i))

def tail (B : ℝ) := avg S (fun i => outside B (X i))

def demand (B c : ℝ) := tail X S B + |b X S B - b X S c|

def observe (B : ℝ) (C : W → ℝ) (close : W → Bool) : Stage W :=
  ⟨tail X S B, b X S B, fun y => b X S (C y), close⟩

def advance (B : ℝ) (C : W → ℝ) (close : W → Bool) (y : W) :=
  if close y then B else C y

theorem need_eq (B : ℝ) (C : W → ℝ) (close : W → Bool) (y : W) :
    (observe X S B C close).need y = demand X S B (C y) := rfl

/-- A closure resets the lower endpoint, leaving only the tail. -/
theorem keep_eq (B : ℝ) (C : W → ℝ) (close : W → Bool) (y : W) :
    (observe X S B C close).keep y = demand X S B (advance B C close y) := by
  cases h : close y <;> simp [Stage.keep, observe, Stage.need, Stage.gap, demand, advance, h]

theorem tail_nonneg (B : ℝ) : 0 ≤ tail X S B := by
  apply avg_nonneg
  intro i _
  unfold outside
  split
  · exact le_rfl
  · exact abs_nonneg _

theorem b_zero : b X S 0 = 0 := by
  have hz (x : ℝ) : trunc 0 x = 0 := by
    unfold trunc
    split
    · next h => exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    · rfl
  simp [b, hz, avg]

theorem b_tail_le (B : ℝ) : tail X S B + |b X S B| ≤ avg S (fun i => |X i|) := by
  apply le_trans (add_le_add_left (abs_avg_le S (fun i => trunc B (X i))) (tail X S B))
  unfold tail
  rw [← avg_add]
  apply avg_mono
  intro i _
  by_cases h : |X i| ≤ B <;> simp [outside, trunc, h]

/-- The new interval is paid for by the old tail, also when B = B'. -/
theorem tail_budget {B' B : ℝ} (hB : B' ≤ B) :
    tail X S B + |b X S B - b X S B'| ≤ tail X S B' := by
  unfold b tail
  rw [← avg_sub]
  apply le_trans (add_le_add_left (abs_avg_le _ _) _)
  rw [← avg_add]
  apply avg_mono
  intro i _
  by_cases h : |X i| ≤ B'
  · simp [trunc, outside, h, h.trans hB]
  · by_cases k : |X i| ≤ B <;> simp [trunc, outside, h, k]

theorem demand_antitone {B' B : ℝ} (hB : B' ≤ B) (c : ℝ) :
    demand X S B c ≤ demand X S B' c := by
  unfold demand
  linarith [tail_budget X S hB, abs_sub_le (b X S B) (b X S B') (b X S c)]

variable {S} {m : ℕ}

/-- Jensen's step for (2), before changing the upper cutoff. -/
theorem demand_halves (hm : 0 < m) (hn : S.card = m + m) (B c : ℝ) :
    demand X S B c ≤ avg (S.powersetCard m) (fun A => demand X A B c) := by
  unfold demand
  rw [avg_add]
  have he := abs_avg_le (S.powersetCard m) (fun A => b X A B - b X A c)
  rw [avg_sub] at he
  unfold b at he
  rw [avg_halves hm hn, avg_halves hm hn] at he
  unfold tail
  rw [avg_halves hm hn]
  exact add_le_add_left he _

def initial (W : Type*) : Stock W := ⟨1, fun _ => 0⟩

theorem initial_valid : (initial W).Valid :=
  ⟨zero_le_one, fun _ => le_rfl, fun _ => by simp [Stock.total, initial]⟩

theorem initial_covers (hne : S.Nonempty) (hx : ∀ i ∈ S, |X i| ≤ 1)
    (B : ℝ) (close : W → Bool) :
    (observe X S B (fun _ => 0) close).Covers (initial W) := by
  intro y
  rw [need_eq, demand, b_zero, sub_zero]
  have h : avg S (fun i => |X i|) ≤ avg S (fun _ => 1) := avg_mono hx
  rw [avg_const hne] at h
  simpa [Stock.total, initial] using (b_tail_le X S B).trans h

/-- Averaging the two incoming coordinates separately preserves a word-blind u. -/
def mix (H : Finset (Finset I)) (a : Finset I → Stock W) : Stock W :=
  ⟨avg H (fun A => (a A).sealed), fun y => avg H (fun A => (a A).known y)⟩

theorem mix_total (H : Finset (Finset I)) (a : Finset I → Stock W) (y : W) :
    (mix H a).total y = avg H (fun A => (a A).total y) :=
  (avg_add H _ _).symm

theorem mix_valid {H : Finset (Finset I)} {a : Finset I → Stock W} (hne : H.Nonempty)
    (ha : ∀ A ∈ H, (a A).Valid) : (mix H a).Valid := by
  refine ⟨avg_nonneg (fun A h => (ha A h).sealed_nonneg),
    fun y => avg_nonneg (fun A h => (ha A h).known_nonneg y), ?_⟩
  intro y
  rw [mix_total]
  exact (avg_mono (g := fun _ => 1) (fun A h => (ha A h).bounded y)).trans_eq
    (avg_const hne 1)

/-- Equation (3) for a doubling. The hypothesis is the previous *post*-closure
identity on each half. The recursive theorem below supplies it. -/
theorem doubling_covers (hm : 0 < m) (hn : S.card = m + m) {B' B : ℝ}
    (hB : B' ≤ B) (C : W → ℝ) (close : W → Bool) (a : Finset I → Stock W)
    (ha : ∀ A ∈ S.powersetCard m, ∀ y, (a A).total y = demand X A B' (C y)) :
    (observe X S B C close).Covers (mix (S.powersetCard m) a) := by
  intro y
  rw [need_eq, mix_total]
  exact (demand_antitone X S hB (C y)).trans
    ((demand_halves X hm hn B' (C y)).trans_eq (avg_congr fun A h => (ha A h y).symm))

end Sampling


section Certificates

variable {I : Type*} (X : I → ℝ) (S : Finset I)

/-- An ended word may keep its terminal lower cutoff once both cutoffs
cover the entire support. This realizes the zero-demand convention of §2. -/
theorem ended_demand (hx : ∀ i ∈ S, |X i| ≤ 1) {B c : ℝ} (hB : 1 ≤ B) (hc : 1 ≤ c) :
    demand X S B c = 0 := by
  have he (D : ℝ) (h : 1 ≤ D) : b X S D = avg S X := by
    apply avg_congr
    intro i hi
    exact if_pos ((hx i hi).trans h)
  have ht : tail X S B = avg S (fun _ => 0) := by
    apply avg_congr
    intro i hi
    exact if_pos ((hx i hi).trans hB)
  rw [demand, he B hB, he c hc, ht]
  simp [avg]

/-- Include zero so that the empty certificate set gives Z = 0.
Every prefix mean uses the *current* sample. -/
def Z (P : Finset ℝ) := (insert 0 P).sup' (insert_nonempty _ _) (fun D => |b X S D|)

theorem Z_empty : Z X S ∅ = 0 := by simp [Z, b_zero]

theorem certified_le {P : Finset ℝ} {D : ℝ} (h : D ∈ insert 0 P) : |b X S D| ≤ Z X S P :=
  le_sup' (fun x => |b X S x|) h

theorem Z_nonneg (P : Finset ℝ) : 0 ≤ Z X S P :=
  (abs_nonneg _).trans (certified_le X S (mem_insert_self 0 P))

end Certificates

/-- A fixed pilot history. Index j means a main sample of size 2^j.
Only entries up to j occur in the proofs or the transition at j. -/
structure Schedule (W : Type*) where
  B : ℕ → ℝ
  close : ℕ → W → Bool

namespace Schedule

variable (q : Schedule W) {I : Type*} (X : I → ℝ)

def lower : ℕ → W → ℝ
  | 0 => fun _ => 0
  | j + 1 => advance (q.B j) (lower j) (q.close j)

def frame (j : ℕ) (S : Finset I) := observe X S (q.B j) (q.lower j) (q.close j)

/-- Certificates may include extra tests that passed without closing.
A forced final closure must be included as well. -/
def Certified (j : ℕ) (P : Finset ℝ) :=
  ∀ i ≤ j, ∀ y, q.close i y = true → q.B i ∈ P

theorem lower_mem {j : ℕ} {P : Finset ℝ} (hp : q.Certified j P) (y : W) :
    q.lower j y ∈ insert 0 P := by
  induction j with
  | zero => exact mem_insert_self _ _
  | succ j ih =>
    rw [lower, advance]
    split
    · next h => exact mem_insert_of_mem (hp j (Nat.le_succ j) y h)
    · exact ih (fun i hi => hp i (hi.trans (Nat.le_succ j)))

variable [Fintype W] [Nonempty W]

def incoming : ℕ → Finset I → Stock W
  | 0, _ => initial W
  | j + 1, S => mix (S.powersetCard (2 ^ j))
      (fun A => (q.frame X j A).next (incoming j A))

def post (j : ℕ) (S : Finset I) := (q.frame X j S).next (q.incoming X j S)

/-- Mass identities at each preceding half are consequences of the
recursive formulas. Feasibility of those formulas is proved separately. -/
theorem post_total (j : ℕ) (S : Finset I) (y : W) :
    (q.post X j S).total y = demand X S (q.B j) (q.lower (j + 1) y) := by
  rw [post, Stage.next_total, lower]
  exact keep_eq X S _ _ _ _

def Increasing (j : ℕ) := ∀ i < j, q.B i ≤ q.B (i + 1)

theorem half_card {S : Finset I} {j : ℕ} (hn : S.card = 2 ^ (j + 1)) :
    S.card = 2 ^ j + 2 ^ j := by rw [hn, pow_succ, Nat.mul_two]

theorem half_positive (j : ℕ) : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _

variable {j : ℕ} {S : Finset I}

/-- If the preceding label set is exchangeable and its conditional
active masses are the previous post stocks, the law of total probability
gives precisely the sealed and opened coordinates used by the recursion. -/
theorem incoming_weighted [DecidableEq I] (hn : S.card = 2 ^ (j + 1))
    {p : Finset I → ℝ} (hp : Exchangeable S (2 ^ j) p) :
    (q.incoming X (j + 1) S).sealed =
      (∑ A ∈ S.powersetCard (2 ^ j), p A * (q.post X j A).sealed) ∧
    ∀ y, (q.incoming X (j + 1) S).known y =
      ∑ A ∈ S.powersetCard (2 ^ j), p A * (q.post X j A).known y := by
  have hne := halves_nonempty (half_card hn)
  exact ⟨(hp.weighted hne (fun A => (q.post X j A).sealed)).symm,
    fun y => (hp.weighted hne (fun A => (q.post X j A).known y)).symm⟩

/-- Full induction for (3), starting at u = 1, k = 0. -/
theorem capacity (hn : S.card = 2 ^ j) (hx : ∀ i ∈ S, |X i| ≤ 1)
    (hm : q.Increasing j) :
    (q.incoming X j S).Valid ∧ (q.frame X j S).Covers (q.incoming X j S) := by
  induction j generalizing S with
  | zero =>
    have hne := card_pos.mp (hn.symm ▸ half_positive 0 : 0 < S.card)
    rw [incoming]
    exact ⟨initial_valid, initial_covers X hne hx _ _⟩
  | succ j ih =>
    have hcard := half_card hn
    change (mix (S.powersetCard (2 ^ j)) (q.post X j)).Valid ∧
      (q.frame X (j + 1) S).Covers (mix (S.powersetCard (2 ^ j)) (q.post X j))
    constructor
    · apply mix_valid (halves_nonempty hcard)
      intro A hA
      obtain ⟨hsub, he⟩ := mem_powersetCard.mp hA
      obtain ⟨ha, hc⟩ := ih he (fun i hi => hx i (hsub hi))
        (fun i hi => hm i (Nat.lt_succ_of_lt hi))
      exact Stage.next_valid _ _ (tail_nonneg X A (q.B j)) ha hc
    · exact doubling_covers X (half_positive j) hcard (hm j (Nat.lt_succ_self j))
        (q.lower (j + 1)) (q.close (j + 1)) (q.post X j) (fun A _ => q.post_total X j A)

/-- Every finite horizon admits the two normalized draws of §3. -/
theorem recursion (hn : S.card = 2 ^ j) (hx : ∀ i ∈ S, |X i| ≤ 1)
    (hm : q.Increasing j) : (q.frame X j S).Step (q.incoming X j S) := by
  obtain ⟨ha, hc⟩ := q.capacity X hn hx hm
  exact Stage.allocate _ _ (tail_nonneg X S (q.B j)) ha hc

/-- Equation (5), with the actual maximum over the supplied passed radii. -/
theorem price (hn : S.card = 2 ^ j) (hx : ∀ i ∈ S, |X i| ≤ 1)
    (hm : q.Increasing j) {P : Finset ℝ} (hp : q.Certified j P) :
    (q.frame X j S).r (q.incoming X j S) ≤ 2 * Z X S P := by
  obtain ⟨ha, hc⟩ := q.capacity X hn hx hm
  apply Stage.opening_le_twice _ _ ha hc (Z_nonneg X S P)
  · exact fun y => certified_le X S (q.lower_mem hp y)
  · exact fun y h => certified_le X S (mem_insert_of_mem (hp j le_rfl y h))


/-- Sum a charge through horizon j, averaging earlier charges over halves.
Charges are joint masses, so no arrival probability multiplies them again. -/
def cumulative (fee : Stage W → Stock W → ℝ) : ℕ → Finset I → ℝ
  | 0, A => fee (q.frame X 0 A) (q.incoming X 0 A)
  | i + 1, A => avg (A.powersetCard (2 ^ i)) (cumulative fee i) +
      fee (q.frame X (i + 1) A) (q.incoming X (i + 1) A)

structure Ledger (paid stopped left : ℝ) : Prop where
  paid_nonneg : 0 ≤ paid
  stopped_nonneg : 0 ≤ stopped
  left_nonneg : 0 ≤ left
  total : paid + stopped + left = 1

/-- Lift a local three-way conservation identity to the entire recursion. -/
theorem conserve (value : Stock W → ℝ) (fee stop : Stage W → Stock W → ℝ)
    (hstart : value (initial W) = 1)
    (havg : ∀ H : Finset (Finset I), ∀ a : Finset I → Stock W,
      value (mix H a) = avg H (fun A => value (a A)))
    (hstep : ∀ (s : Stage W) (a : Stock W), a.Valid → s.Covers a → s.Step a →
      0 ≤ fee s a ∧ 0 ≤ stop s a ∧ 0 ≤ value (s.next a) ∧
      fee s a + stop s a + value (s.next a) = value a)
    (hn : S.card = 2 ^ j) (hx : ∀ i ∈ S, |X i| ≤ 1) (hm : q.Increasing j) :
    Ledger (q.cumulative X fee j S) (q.cumulative X stop j S) (value (q.post X j S)) := by
  induction j generalizing S with
  | zero =>
    obtain ⟨hv, hc⟩ := q.capacity X hn hx hm
    obtain ⟨hf, hz, hp, he⟩ := hstep _ _ hv hc (q.recursion X hn hx hm)
    exact ⟨hf, hz, hp, he.trans hstart⟩
  | succ j ih =>
    let H := S.powersetCard (2 ^ j)
    have prev (A : Finset I) (h : A ∈ H) :
        Ledger (q.cumulative X fee j A) (q.cumulative X stop j A) (value (q.post X j A)) := by
      obtain ⟨hs, he⟩ := mem_powersetCard.mp h
      exact ih he (fun i hi => hx i (hs hi)) (fun i hi => hm i (Nat.lt_succ_of_lt hi))
    have hav : avg H (q.cumulative X fee j) + avg H (q.cumulative X stop j) +
        value (q.incoming X (j + 1) S) = 1 := by
      change _ + value (mix H (q.post X j)) = _
      rw [havg, ← avg_add, ← avg_add]
      exact (avg_congr (g := fun _ => 1) fun A h => (prev A h).total).trans
        (avg_const (halves_nonempty (half_card hn)) 1)
    obtain ⟨hv, hc⟩ := q.capacity X hn hx hm
    obtain ⟨hf, hz, hp, he⟩ := hstep _ _ hv hc (q.recursion X hn hx hm)
    rw [cumulative, cumulative]
    refine ⟨add_nonneg (avg_nonneg fun A h => (prev A h).paid_nonneg) hf,
      add_nonneg (avg_nonneg fun A h => (prev A h).stopped_nonneg) hz, hp, ?_⟩
    change avg H _ + _ + (avg H _ + _) + value ((q.frame X (j + 1) S).next _) = _
    linarith only [he, hav]

/-- Openings are first openings. The residual sealed mass and the mass
stopped while still sealed account for everything that has never opened. -/
theorem sealed_ledger (hn : S.card = 2 ^ j) (hx : ∀ i ∈ S, |X i| ≤ 1)
    (hm : q.Increasing j) :
    Ledger (q.cumulative X (fun s a => s.r a) j S)
      (q.cumulative X (fun s a => a.sealed * (s.sealedDraw a).stop) j S)
      (q.post X j S).sealed := by
  refine q.conserve X Stock.sealed _ _ rfl (fun _ _ => rfl) ?_ hn hx hm
  intro s a ha _ hs
  refine ⟨s.r_nonneg a, mul_nonneg ha.sealed_nonneg hs.sealed_draw.stop_nonneg,
    hs.valid.sealed_nonneg, ?_⟩
  rw [hs.sealed_draw.stop_mass]
  change s.r a + (a.sealed - s.U a - s.r a) + s.U a = a.sealed
  ring

theorem opening_budget (hn : S.card = 2 ^ j) (hx : ∀ i ∈ S, |X i| ≤ 1)
    (hm : q.Increasing j) : q.cumulative X (fun s a => s.r a) j S ≤ 1 := by
  have h := q.sealed_ledger X hn hx hm
  linarith only [h.total, h.left_nonneg, h.stopped_nonneg]

/-- Per word, all nonzero emissions, zero stops and continuing paths sum to one. -/
theorem word_ledger (hn : S.card = 2 ^ j) (hx : ∀ i ∈ S, |X i| ≤ 1)
    (hm : q.Increasing j) (y : W) :
    Ledger (q.cumulative X (fun s _ => s.emit y) j S)
      (q.cumulative X (fun s a => s.zeroMass a y) j S) ((q.post X j S).total y) := by
  refine q.conserve X (fun a => a.total y) _ _ (add_zero 1)
    (fun H a => mix_total H a y) ?_ hn hx hm
  intro s a _ hc hs
  refine ⟨s.emit_nonneg y, ?_, add_nonneg hs.valid.sealed_nonneg (hs.valid.known_nonneg y), ?_⟩
  · rw [hs.zero]
    exact sub_nonneg.mpr (hc y)
  · change s.emit y + s.zeroMass a y + (s.next a).total y = a.total y
    rw [hs.zero, s.next_total]
    linarith [s.keep_add_emit y]

end Schedule


/-! ## Allowing a common signed output before opening

This section changes the sealed action set, while keeping every word's
continuation and signed output law fixed. The additional draw splits an
earmarked mass between direct emission, opening and stopping at zero.
-/

structure Policy (W : Type*) where
  first : Draw
  branch : Draw
  label : ℝ
  pooled : W → Draw

namespace Policy

variable (p : Policy W) (a : Stock W)

def retained := a.sealed * p.first.stay
def routed := a.sealed * p.first.act
def direct := p.routed a * p.branch.stay
def paid := p.routed a * p.branch.act
def available (y : W) := a.known y + p.paid a

/-- The pooled emission uses the known word's sign. Direct emission
must use the same fixed label for every word whenever it has positive mass. -/
structure Implements (s : Stage W) : Prop where
  first_law : p.first.Law
  branch_law : p.branch.Law
  pool_law : ∀ y, (p.pooled y).Law
  active : ∀ y, p.retained a + p.available a y * (p.pooled y).stay = s.keep y
  emitted : ∀ y, p.direct a + p.available a y * (p.pooled y).act = s.emit y
  label_ok : 0 < p.direct a → ∀ y, p.label = s.sign y

theorem paid_nonneg {s : Stage W} (ha : a.Valid) (h : p.Implements a s) :
    0 ≤ p.paid a :=
  mul_nonneg (mul_nonneg ha.sealed_nonneg h.first_law.act_nonneg) h.branch_law.act_nonneg

theorem available_nonneg {s : Stage W} (ha : a.Valid) (h : p.Implements a s) (y : W) :
    0 ≤ p.available a y := add_nonneg (ha.known_nonneg y) (p.paid_nonneg a ha h)

end Policy

namespace Stage

variable [Fintype W] [Nonempty W] (s : Stage W) (a : Stock W)

/-- The largest mass of a single signed output common to every word. -/
def credit : ℝ :=
  if ∀ y z, s.sign y = s.sign z then univ.inf' univ_nonempty s.emit else 0

theorem credit_nonneg : 0 ≤ s.credit := by
  unfold credit
  split
  · exact le_inf' _ _ fun y _ => s.emit_nonneg y
  · exact le_rfl

theorem credit_le (y : W) : s.credit ≤ s.emit y := by
  unfold credit
  split
  · exact inf'_le _ (mem_univ y)
  · exact s.emit_nonneg y

theorem direct_le_credit (ha : a.Valid) {p : Policy W} (h : p.Implements a s) :
    p.direct a ≤ s.credit := by
  rcases le_or_gt (p.direct a) 0 with he | he
  · exact he.trans s.credit_nonneg
  · have hs : ∀ y z, s.sign y = s.sign z :=
      fun y z => (h.label_ok he y).symm.trans (h.label_ok he z)
    rw [credit, if_pos hs]
    refine le_inf' _ _ fun y _ => ?_
    rw [← h.emitted y]
    exact le_add_of_nonneg_right (mul_nonneg (p.available_nonneg a ha h y)
      (h.pool_law y).act_nonneg)

/-- Lower bound even if a competitor changes how much it retains sealed. -/
theorem wider_lower_bound (ha : a.Valid) {p : Policy W} (h : p.Implements a s) :
    max (s.r a - s.credit) 0 ≤ p.paid a := by
  have hpaid := p.paid_nonneg a ha h
  have hstay : p.first.stay ≤ 1 := by
    linarith [h.first_law.normalized, h.first_law.act_nonneg, h.first_law.stop_nonneg]
  have hu : p.retained a ≤ s.U a := by
    apply s.U_greatest a (mul_le_of_le_one_right ha.sealed_nonneg hstay)
    intro y
    rw [← h.active y]
    exact le_add_of_nonneg_right
      (mul_nonneg (p.available_nonneg a ha h y) (h.pool_law y).stay_nonneg)
  have hr : s.r a ≤ s.credit + p.paid a := by
    refine s.r_le a (add_nonneg s.credit_nonneg hpaid) ?_
    intro y
    have hpool : (p.pooled y).stay + (p.pooled y).act ≤ 1 := by
      linarith [(h.pool_law y).normalized, (h.pool_law y).stop_nonneg]
    have hcap := mul_le_of_le_one_right (p.available_nonneg a ha h y) hpool
    rw [mul_add] at hcap
    have he : p.available a y = a.known y + p.paid a := rfl
    linarith only [he, hu, hcap, s.direct_le_credit a ha h, h.active y, h.emitted y,
      s.keep_add_emit y]
  exact max_le (by linarith) hpaid

def redirect := min (s.r a) s.credit

def net := s.r a - s.redirect a

theorem net_eq : s.net a = max (s.r a - s.credit) 0 := by
  unfold net redirect
  rcases le_total (s.r a) s.credit with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

/-- The reference word only picks a label. It is fixed before learning
the actual word. If the label is ambiguous, direct emission has zero mass. -/
def sharedPolicy (reference : W) : Policy W where
  first := s.sealedDraw a
  branch := draw (s.r a) (s.redirect a) (s.net a)
  label := s.sign reference
  pooled := fun y => draw (a.known y + s.net a) ((s.next a).known y)
    (s.emit y - s.redirect a)

/-- The optimum in the wider class is attained without reducing U or
changing the active opened mass of any word. -/
theorem shared_optimum (hs : s.Step a) (reference : W) :
    let p := s.sharedPolicy a reference
    p.Implements a s ∧ p.paid a = max (s.r a - s.credit) 0 ∧
    p.retained a = s.U a ∧
    ∀ y, p.available a y * (p.pooled y).stay = (s.next a).known y := by
  let p := s.sharedPolicy a reference
  have hd : 0 ≤ s.redirect a := le_min (s.r_nonneg a) s.credit_nonneg
  have hn : 0 ≤ s.net a := sub_nonneg.mpr (min_le_left _ _)
  have he : s.redirect a + s.net a = s.r a := add_sub_cancel _ _
  have hb : p.branch.Delivers (s.r a) (s.redirect a) (s.net a) :=
    draw_delivers hd hn he.le
  have hf : p.routed a = s.r a := hs.sealed_draw.act_mass
  have hp : p.paid a = s.net a := by rw [Policy.paid, hf, hb.act_mass]
  have hc : p.direct a = s.redirect a := by rw [Policy.direct, hf, hb.stay_mass]
  have hu : p.retained a = s.U a := hs.sealed_draw.stay_mass
  have ho (y : W) : (p.pooled y).Delivers (p.available a y) ((s.next a).known y)
      (s.emit y - s.redirect a) := by
    rw [Policy.available, hp]
    refine draw_delivers (hs.valid.known_nonneg y)
      (sub_nonneg.mpr ((min_le_right _ _).trans (s.credit_le y))) ?_
    linarith [s.pool_fits a y]
  refine ⟨⟨hs.sealed_draw.toLaw, hb.toLaw, fun y => (ho y).toLaw, ?_, ?_, ?_⟩,
    hp.trans (s.net_eq a), hu, fun y => (ho y).stay_mass⟩
  · intro y
    change p.retained a + p.available a y * (p.pooled y).stay = _
    rw [hu, (ho y).stay_mass]
    exact s.next_total a y
  · intro y
    change p.direct a + p.available a y * (p.pooled y).act = _
    rw [hc, (ho y).act_mass, add_sub_cancel]
  · intro h y
    have hpos : 0 < s.credit := lt_of_lt_of_le (hc ▸ h : 0 < s.redirect a) (min_le_right _ _)
    unfold credit at hpos
    split at hpos
    · next hsign => exact hsign reference y
    · exact (lt_irrefl _ hpos).elim

end Stage


namespace Stage

variable [Fintype W] [Nonempty W] (s : Stage W) (a : Stock W)

/-- If even one word continues without a closure, no common sign can
be emitted. The original opening price is then optimal in both classes. -/
theorem no_saving (ha : a.Valid) {y : W} (hy : s.closes y = false)
    {p : Policy W} (h : p.Implements a s) : s.r a ≤ p.paid a := by
  have he : s.credit = 0 := le_antisymm (by simpa [emit, hy] using s.credit_le y)
    s.credit_nonneg
  have hh := s.wider_lower_bound a ha h
  rwa [he, sub_zero, max_eq_left (s.r_nonneg a)] at hh

/-- A closing word with no already-open mass and opposite extremal
prefix means saturates the factor two in the deterministic bound. -/
theorem sharp_at_extremes (ha : a.Valid) (hc : s.Covers a) {z : ℝ} (hz : 0 ≤ z)
    (hp : ∀ y, |s.previous y| ≤ z) (hb : s.current = z)
    {y : W} (hy : s.closes y = true) (he : s.previous y = -z) (hk : a.known y = 0) :
    s.r a = 2 * z := by
  apply le_antisymm (s.opening_le_twice a ha hc hz hp (fun _ _ => by rw [hb, abs_of_nonneg hz]))
  have h₁ := (le_max_left _ _).trans (s.deficit_le a y)
  have h₂ := s.U_le_keep a y
  rw [need, gap, hb, he, abs_of_nonneg (by linarith : 0 ≤ z - -z), hk] at h₁
  rw [keep, if_pos hy] at h₂
  linarith

end Stage

/-- One labelled observation +1, upper cutoff 1, lower cutoffs 0.
Every word closes. The example is for the local allocation problem. -/
theorem strict_example [Fintype W] [Nonempty W] (reference : W) :
    let s := observe (fun _ : Unit => (1 : ℝ)) {()} 1 (fun _ : W => 0) (fun _ => true)
    s.Step (initial W) ∧ s.r (initial W) = 1 ∧
    ∃ p : Policy W, p.Implements (initial W) s ∧ p.paid (initial W) = 0 := by
  let X := fun _ : Unit => (1 : ℝ)
  let S : Finset Unit := {()}
  let s := observe X S 1 (fun _ : W => 0) (fun _ => true)
  let a := initial W
  have hc : s.Covers a :=
    initial_covers X (singleton_nonempty ()) (fun _ _ => by simp [X]) _ _
  have ht : s.tail = 0 := by simp [s, observe, tail, avg, S, X, outside]
  have hg (y : W) : s.gap y = 1 := by
    change b X S 1 - b X S 0 = 1
    rw [b_zero]
    simp [b, S, X, avg, trunc]
  have hall (y : W) : s.closes y = true := rfl
  have hs := s.allocate a ht.ge initial_valid hc
  have hu : s.U a = 0 := by
    rw [Stage.U, s.ceiling_of_close (hall reference), ht]
    exact min_eq_right zero_le_one
  have hr : s.r a = 1 := by
    apply le_antisymm
    · have hf := s.r_fits a hc
      rw [hu, sub_zero] at hf
      exact hf
    · have hd := s.deficit_le a reference
      rw [Stage.need, ht, hg, hu] at hd
      simpa [a, initial] using hd
  have hc1 : 1 ≤ s.credit := by
    have hsign : ∀ y z, s.sign y = s.sign z := by
      intro y z
      simp [Stage.sign, hg]
    rw [Stage.credit, if_pos hsign]
    exact le_inf' _ _ fun y _ => by simp [Stage.emit, hall, hg]
  obtain ⟨hi, hp, _⟩ := s.shared_optimum a hs reference
  refine ⟨hs, hr, s.sharedPolicy a reference, hi, ?_⟩
  exact hp.trans (max_eq_right (sub_nonpos.mpr (hr.le.trans hc1)))

end EnvAlloc


-- Kernel dependency audit of the main results.
#print axioms EnvAlloc.Stage.ceiling_of_close
#print axioms EnvAlloc.Stage.ceiling_of_no_close
#print axioms EnvAlloc.Stage.U_greatest
#print axioms EnvAlloc.Stage.r_fits
#print axioms EnvAlloc.draw_delivers
#print axioms EnvAlloc.Stage.allocate
#print axioms EnvAlloc.Stage.sign_on_support
#print axioms EnvAlloc.Stage.least_opening
#print axioms EnvAlloc.Stage.attained
#print axioms EnvAlloc.Stage.opening_le_twice
#print axioms EnvAlloc.avg_halves
#print axioms EnvAlloc.Exchangeable.weighted
#print axioms EnvAlloc.Schedule.incoming_weighted
#print axioms EnvAlloc.initial_covers
#print axioms EnvAlloc.doubling_covers
#print axioms EnvAlloc.ended_demand
#print axioms EnvAlloc.Schedule.capacity
#print axioms EnvAlloc.Schedule.recursion
#print axioms EnvAlloc.Schedule.price
#print axioms EnvAlloc.Schedule.sealed_ledger
#print axioms EnvAlloc.Schedule.opening_budget
#print axioms EnvAlloc.Schedule.word_ledger
#print axioms EnvAlloc.Stage.wider_lower_bound
#print axioms EnvAlloc.Stage.shared_optimum
#print axioms EnvAlloc.Stage.no_saving
#print axioms EnvAlloc.Stage.sharp_at_extremes
#print axioms EnvAlloc.strict_example
