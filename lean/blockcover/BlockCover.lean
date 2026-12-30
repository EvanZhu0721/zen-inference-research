import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact fractional covers and the two-input lift

All blocks are finite subsets of an arbitrary ambient type. An action is
chosen once for a whole block. We keep a common cover multiplier so that
integer multiplicities and normalized fractional covers use the same proof.
-/

open Finset
namespace BlockCover

variable {X I J Z : Type}

abbrev Price (X : Type) := Finset X → ℝ

/-- The best total cost of one action on the whole block. -/
noncomputable def loss [Fintype Z] [Nonempty Z] (c : X → Z → ℝ) : Price X :=
  fun S => univ.inf' univ_nonempty (fun z => ∑ x ∈ S, c x z)

noncomputable def mix (K : Finset J) (N : J → Price X) (v : J → ℝ) : Price X :=
  fun S => ∑ j ∈ K, v j * N j S

/-- Different columns may have different finite action alphabets. -/
def Normal (f : Price X) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (_ : Nonempty Z) (c : X → Z → ℝ),
    f = loss c ∧ ∀ x, loss c {x} = 0

/-- Full row rank in coordinates indexed by blocks of size at least two. -/
def Spans (U : Finset X) (K : Finset J) (N : J → Price X) : Prop :=
  ∀ f : Price X, ∃ v : J → ℝ, ∀ B ⊆ U, 2 ≤ B.card → mix K N v B = f B

variable [DecidableEq X]

def hit (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 else 0

structure Cover (X I : Type) [DecidableEq X] where
  target : Finset X
  labels : Finset I
  part : I → Finset X
  weight : I → ℝ
  copies : ℝ
  inside : ∀ i ∈ labels, part i ⊆ target
  nonneg : ∀ i ∈ labels, 0 ≤ weight i
  exactAt : ∀ x ∈ target, (∑ i ∈ labels, weight i * hit (part i) x) = copies

namespace Cover
variable (C : Cover X I)

noncomputable def gap (f : Price X) : ℝ :=
  C.copies * f C.target - ∑ i ∈ C.labels, C.weight i * f (C.part i)

/-- Incidence equations suffice for every additive cost, including signed costs. -/
theorem balance (g : X → ℝ) :
    (∑ i ∈ C.labels, C.weight i * ∑ x ∈ C.part i, g x) =
      C.copies * ∑ x ∈ C.target, g x := by
  have expand (i : I) (hi : i ∈ C.labels) :
      (∑ x ∈ C.part i, g x) = ∑ x ∈ C.target, hit (C.part i) x * g x := by
    have h : C.target.filter (· ∈ C.part i) = C.part i := by
      ext x
      exact mem_filter.trans ⟨And.right, fun hx => ⟨C.inside i hi hx, hx⟩⟩
    simpa only [hit, ite_mul, one_mul, zero_mul, h] using
      sum_filter (s := C.target) (· ∈ C.part i) g
  calc
    _ = ∑ i ∈ C.labels, ∑ x ∈ C.target, (C.weight i * hit (C.part i) x) * g x := by
      apply sum_congr rfl
      intro i hi
      rw [expand i hi, mul_sum]
      simp only [mul_assoc]
    _ = _ := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun x hx => by rw [← sum_mul, C.exactAt x hx]

variable [Fintype Z] [Nonempty Z] (c : X → Z → ℝ)

/-- Exact gap as a sum of regrets, for *any* optimal action on the target. -/
theorem regret (z : Z) (hz : loss c C.target = ∑ x ∈ C.target, c x z) :
    C.gap (loss c) =
      ∑ i ∈ C.labels, C.weight i * ((∑ x ∈ C.part i, c x z) - loss c (C.part i)) := by
  unfold gap
  rw [hz, ← C.balance (fun x => c x z)]
  simp only [mul_sub, sum_sub_distrib]

theorem regret_nonneg (z : Z) (i : I) (hi : i ∈ C.labels) :
    0 ≤ C.weight i * ((∑ x ∈ C.part i, c x z) - loss c (C.part i)) :=
  mul_nonneg (C.nonneg i hi) (sub_nonneg.mpr
    (inf'_le (fun y => ∑ x ∈ C.part i, c x y) (mem_univ z)))

theorem loss_nonneg : 0 ≤ C.gap (loss c) := by
  obtain ⟨z, _, hz⟩ := exists_mem_eq_inf' univ_nonempty (fun z => ∑ x ∈ C.target, c x z)
  rw [C.regret c z hz]
  exact sum_nonneg (C.regret_nonneg c z)

/-- Equality means that a target minimizer works on every active piece. -/
theorem equality_iff (z : Z) (hz : loss c C.target = ∑ x ∈ C.target, c x z) :
    C.gap (loss c) = 0 ↔
      ∀ i ∈ C.labels, 0 < C.weight i → loss c (C.part i) = ∑ x ∈ C.part i, c x z := by
  rw [C.regret c z hz, sum_eq_zero_iff_of_nonneg (C.regret_nonneg c z)]
  constructor
  · intro h i hi hp
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (h i hi)).resolve_left hp.ne')).symm
  · intro h i hi
    rcases (C.nonneg i hi).eq_or_lt with he | hp
    · rw [← he, zero_mul]
    · rw [h i hi hp, sub_self, mul_zero]

theorem gap_mix (K : Finset J) (N : J → Price X) (v : J → ℝ) :
    C.gap (mix K N v) = ∑ j ∈ K, v j * C.gap (N j) := by
  unfold gap mix
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm (s := C.labels)]
  simp only [mul_left_comm]

theorem mix_nonneg {K : Finset J} {N : J → Price X} {v : J → ℝ}
    (hn : ∀ j ∈ K, Normal (N j)) (hv : ∀ j ∈ K, 0 ≤ v j) :
    0 ≤ C.gap (mix K N v) := by
  rw [C.gap_mix]
  apply sum_nonneg
  intro j hj
  obtain ⟨Z', ft, ne, cost, hjc, _⟩ := hn j hj
  rw [hjc]
  exact mul_nonneg (hv j hj) (C.loss_nonneg cost)

theorem gap_congr {f g : Price X} (h : ∀ B ⊆ C.target, f B = g B) :
    C.gap f = C.gap g := by
  unfold gap
  rw [h C.target Subset.rfl]
  exact congrArg (_ - ·) (sum_congr rfl fun i hi => by rw [h _ (C.inside i hi)])

/-- Zero padding on empty and singleton blocks follows from row normalization. -/
theorem small_mix {K : Finset J} {N : J → Price X} (hn : ∀ j ∈ K, Normal (N j))
    (v : J → ℝ) {B : Finset X} (hB : B.card < 2) : mix K N v B = 0 := by
  apply sum_eq_zero
  intro j hj
  obtain ⟨Z', ft, ne, cost, hjc, rows⟩ := hn j hj
  rw [hjc]
  rcases Nat.lt_or_eq_of_le (show B.card ≤ 1 by omega) with he | hs
  · have hem : B = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨z, _, hz⟩ := exists_mem_eq_inf' univ_nonempty (fun z => ∑ x ∈ B, cost x z)
    unfold loss
    rw [hz, hem, sum_empty, mul_zero]
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hs
    rw [rows, mul_zero]

/-- The only pieces that can impose a genuine restriction. -/
def Active : Prop :=
  ∃ i ∈ C.labels, 0 < C.weight i ∧ (C.part i).Nonempty ∧ C.part i ≠ C.target

theorem inactive_zero {f : Price X} (h0 : f ∅ = 0) (h : ¬ C.Active) : C.gap f = 0 := by
  unfold gap
  rcases eq_empty_or_nonempty C.target with he | ⟨x, hx⟩
  · have hem (i : I) (hi : i ∈ C.labels) : C.part i = ∅ :=
      subset_empty.mp (he ▸ C.inside i hi)
    rw [he, h0, mul_zero, sum_eq_zero (fun i hi => by rw [hem i hi, h0, mul_zero]), sub_zero]
  rw [← C.exactAt x hx, sum_mul, sub_eq_zero]
  apply sum_congr rfl
  intro i hi
  rcases (C.nonneg i hi).eq_or_lt with hz | hp
  · simp [← hz]
  rcases eq_empty_or_nonempty (C.part i) with hem | hne
  · simp [hem, hit, h0]
  have he : C.part i = C.target := by
    by_contra hne'
    exact h ⟨i, hi, hp, hne, hne'⟩
  simp [he, hit, hx]

/-- The witness is the coordinate vector of the target, represented using
unrestricted coefficients. The actual price uses strictly positive ones. -/
theorem active_strict {K : Finset J} {N : J → Price X} {v : J → ℝ} {U : Finset X}
    (hu : C.target ⊆ U) (hp : C.Active)
    (hn : ∀ j ∈ K, Normal (N j)) (hs : Spans U K N) (hv : ∀ j ∈ K, 0 < v j) :
    0 < C.gap (mix K N v) := by
  obtain ⟨i, hi, hw, hne, hproper⟩ := hp
  have ht : 2 ≤ C.target.card :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (card_pos.mpr hne)
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨C.inside i hi, hproper⟩)))
  obtain ⟨x, hx⟩ := hne
  have hxt := C.inside i hi hx
  let e : Price X := fun B => if B = C.target then 1 else 0
  obtain ⟨u, hu'⟩ := hs e
  have he : 0 < C.gap (mix K N u) := by
    have agree : ∀ B ⊆ C.target, mix K N u B = e B := by
      intro B hb
      by_cases h : 2 ≤ B.card
      · exact hu' B (Subset.trans hb hu) h
      · have hne : B ≠ C.target := fun hbt => h (hbt.symm ▸ ht)
        rw [small_mix hn u (lt_of_not_ge h)]
        exact (if_neg hne).symm
    rw [C.gap_congr agree, gap, show e C.target = 1 by simp [e], mul_one, sub_pos,
      ← C.exactAt x hxt]
    apply sum_lt_sum
    · intro k hk
      apply mul_le_mul_of_nonneg_left _ (C.nonneg k hk)
      by_cases h : C.part k = C.target
      · simp [e, h, hit, hxt]
      · simp only [e, if_neg h, hit]
        split <;> norm_num
    · exact ⟨i, hi, by simpa [e, hproper, hit, hx] using hw⟩
  have nn (j : J) (hj : j ∈ K) : 0 ≤ C.gap (N j) := by
    obtain ⟨Z', ft, ne, cost, hjc, _⟩ := hn j hj
    rw [hjc]
    exact C.loss_nonneg cost
  have witness : ∃ j ∈ K, 0 < C.gap (N j) := by
    by_contra h
    have hz : C.gap (mix K N u) = 0 := by
      rw [C.gap_mix]
      apply sum_eq_zero
      intro j hj
      have hj0 := (nn j hj).eq_of_not_lt fun hpos => h ⟨j, hj, hpos⟩
      rw [← hj0, mul_zero]
    exact he.ne' hz
  obtain ⟨j, hj, hpos⟩ := witness
  rw [C.gap_mix]
  exact sum_pos' (fun k hk => mul_nonneg (hv k hk).le (nn k hk))
    ⟨j, hj, mul_pos (hv j hj) hpos⟩

/-- A target copy or a zero-weight proper piece alone cannot imply strictness. -/
theorem strict_iff {K : Finset J} {N : J → Price X} {v : J → ℝ} {U : Finset X}
    (hu : C.target ⊆ U) (hn : ∀ j ∈ K, Normal (N j))
    (hs : Spans U K N) (hv : ∀ j ∈ K, 0 < v j) :
    0 < C.gap (mix K N v) ↔ C.Active := by
  refine ⟨?_, fun h => C.active_strict hu h hn hs hv⟩
  intro pos
  by_contra h
  exact pos.ne' (C.inactive_zero (small_mix hn v (by simp)) h)

theorem strict {K : Finset J} {N : J → Price X} {v : J → ℝ} {U : Finset X}
    (hu : C.target ⊆ U) (ht : 2 ≤ C.target.card) (hd : 0 < C.copies)
    (hp : ∀ i ∈ C.labels, C.part i ≠ C.target)
    (hn : ∀ j ∈ K, Normal (N j)) (hs : Spans U K N) (hv : ∀ j ∈ K, 0 < v j) :
    0 < C.gap (mix K N v) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.target.card by omega)
  obtain ⟨i, hi, hpos⟩ := exists_ne_zero_of_sum_ne_zero
    ((C.exactAt x hx).trans_ne hd.ne')
  have hw : 0 < C.weight i :=
    (C.nonneg i hi).lt_of_ne fun hz => hpos (by rw [← hz, zero_mul])
  have hin : x ∈ C.part i := by
    by_contra he
    exact hpos (by simp [hit, he])
  exact C.active_strict hu ⟨i, hi, hw, ⟨x, hin⟩, hp i hi⟩ hn hs hv

end Cover


/-- The two fresh inputs and the retained old block. -/
structure Pair (X : Type) where
  a : X
  b : X
  A : Finset X
  apart : a ≠ b
  freshA : a ∉ A
  freshB : b ∉ A
  two : 2 ≤ A.card

namespace Pair
variable (P : Pair X)

def both (B : Finset X) : Finset X := insert P.a (insert P.b B)

def piece (i : X) : Finset X :=
  if i = P.a then insert P.a P.A
  else if i = P.b then insert P.b P.A
  else P.both {i}

noncomputable def count (i : X) : ℝ := if i ∈ P.A then 1 else (P.A.card : ℝ) - 1
noncomputable def degree : ℝ := 2 * (P.A.card : ℝ) - 1

theorem size : (2 : ℝ) ≤ P.A.card := by exact_mod_cast P.two

theorem degree_pos : 0 < P.degree := by unfold degree; linarith [P.size]

theorem count_pos (i : X) : 0 < P.count i := by
  unfold count
  split
  · exact zero_lt_one
  · linarith [P.size]

theorem old_ne {x : X} (hx : x ∈ P.A) : x ≠ P.a ∧ x ≠ P.b :=
  ⟨fun e => P.freshA (e ▸ hx), fun e => P.freshB (e ▸ hx)⟩

theorem old_mem {x : X} (hx : x ∈ P.A) : x ∈ P.both P.A :=
  mem_insert_of_mem (mem_insert_of_mem hx)

theorem target_card : (P.both P.A).card = P.A.card + 2 := by
  simp [both, card_insert_of_not_mem, P.freshA, P.freshB, P.apart]

theorem parts (i : X) (hi : i ∈ P.both P.A) :
    P.piece i ⊆ P.both P.A ∧ P.piece i ≠ P.both P.A := by
  simp only [both, mem_insert] at hi
  rcases hi with rfl | rfl | hi
  · simp only [piece, if_true]
    exact ⟨insert_subset_insert _ (subset_insert _ _),
      fun h => P.freshB ((mem_insert.mp (h.symm ▸
        (show P.b ∈ P.both P.A by simp [both]))).resolve_left P.apart.symm)⟩
  · simp only [piece, if_neg P.apart.symm, if_true]
    exact ⟨subset_insert _ _, fun h => P.freshA ((mem_insert.mp (h.symm ▸
      (show P.a ∈ P.both P.A by simp [both]))).resolve_left P.apart)⟩
  · obtain ⟨ha, hb⟩ := P.old_ne hi
    simp only [piece, if_neg ha, if_neg hb]
    refine ⟨insert_subset_insert _ (insert_subset_insert _ (singleton_subset_iff.mpr hi)), ?_⟩
    intro h
    have hc : (P.both {i}).card = 3 := by
      simp [both, card_insert_of_not_mem, ha.symm, hb.symm, P.apart]
    rw [h, P.target_card] at hc
    have := P.two
    omega

theorem collect (u : X → ℝ) (f : Price X) :
    (∑ i ∈ P.both P.A, u i * f (P.piece i)) =
      u P.a * f (insert P.a P.A) + u P.b * f (insert P.b P.A) +
        ∑ i ∈ P.A, u i * f (P.both {i}) := by
  have ha : P.a ∉ insert P.b P.A := by simp [P.apart, P.freshA]
  rw [show P.both P.A = insert P.a (insert P.b P.A) from rfl,
    sum_insert ha, sum_insert P.freshB, ← add_assoc]
  have h : P.piece P.b = insert P.b P.A := by simp [piece, P.apart.symm]
  rw [h, show P.piece P.a = insert P.a P.A by simp [piece]]
  congr 1
  exact sum_congr rfl fun i hi => by simp [piece, (P.old_ne hi).1, (P.old_ne hi).2]

noncomputable def load (u : X → ℝ) (x : X) : ℝ :=
  ∑ i ∈ P.both P.A, u i * hit (P.piece i) x

theorem load_a (u : X → ℝ) : P.load u P.a = u P.a + ∑ i ∈ P.A, u i := by
  unfold load
  rw [P.collect u (fun B => hit B P.a)]
  simp [hit, both, P.apart, P.freshA]

theorem load_b (u : X → ℝ) : P.load u P.b = u P.b + ∑ i ∈ P.A, u i := by
  unfold load
  rw [P.collect u (fun B => hit B P.b)]
  simp [hit, both, P.apart.symm, P.freshB]

theorem load_old (u : X → ℝ) {x : X} (hx : x ∈ P.A) :
    P.load u x = u P.a + u P.b + u x := by
  obtain ⟨ha, hb⟩ := P.old_ne hx
  unfold load
  rw [P.collect u (fun B => hit B x)]
  simp [hit, both, ha, hb, hx, mul_ite, sum_ite_eq]

theorem exact_count (x : X) (hx : x ∈ P.both P.A) :
    P.load P.count x = P.degree := by
  have hsum : (∑ i ∈ P.A, P.count i) = (P.A.card : ℝ) := by
    calc
      _ = ∑ _i ∈ P.A, (1 : ℝ) := sum_congr rfl fun i hi => if_pos hi
      _ = _ := by simp
  simp only [both, mem_insert] at hx
  rcases hx with rfl | rfl | hx
  · rw [P.load_a, hsum]
    simp [count, degree, P.freshA]
    ring
  · rw [P.load_b, hsum]
    simp [count, degree, P.freshB]
    ring
  · rw [P.load_old _ hx]
    simp [count, degree, P.freshA, P.freshB, hx]
    ring

/-- The incidence equations alone force all multiplicities up to scale.
For positive degree this also rules out any smaller support. -/
theorem forced (u : X → ℝ) (d : ℝ) (h : ∀ x ∈ P.both P.A, P.load u x = d) :
    ∀ i ∈ P.both P.A, P.degree * u i = d * P.count i := by
  have ha := h P.a (by simp [both])
  have hb := h P.b (by simp [both])
  rw [P.load_a] at ha
  rw [P.load_b] at hb
  have he : u P.b = u P.a := by linarith
  have old (x : X) (hx : x ∈ P.A) : u x = d - 2 * u P.a := by
    have ho := h x (P.old_mem hx)
    rw [P.load_old _ hx] at ho
    linarith
  have hs : (∑ i ∈ P.A, u i) = (P.A.card : ℝ) * (d - 2 * u P.a) := by
    calc
      _ = ∑ _i ∈ P.A, (d - 2 * u P.a) := sum_congr rfl old
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hs] at ha
  intro i hi
  simp only [both, mem_insert] at hi
  unfold degree count
  rcases hi with rfl | rfl | hi
  · rw [if_neg P.freshA]
    linarith
  · rw [if_neg P.freshB, he]
    linarith
  · rw [if_pos hi, old i hi]
    linarith

theorem normalized (x : X) (hx : x ∈ P.both P.A) :
    P.load (fun i => P.count i / P.degree) x = 1 := by
  have h := P.exact_count x hx
  unfold load at *
  simp only [div_mul_eq_mul_div, ← sum_div, h, div_self P.degree_pos.ne']

/-- On the specified support the unit cover exists uniquely, and no
label can be removed by setting its coefficient to zero. -/
theorem unit_support (u : X → ℝ) :
    (∀ x ∈ P.both P.A, P.load u x = 1) ↔
      ∀ i ∈ P.both P.A, u i = P.count i / P.degree ∧ 0 < u i := by
  constructor
  · intro h i hi
    have he : u i = P.count i / P.degree := by
      apply (eq_div_iff P.degree_pos.ne').mpr
      rw [mul_comm, P.forced u 1 h i hi, one_mul]
    exact ⟨he, he.symm ▸ div_pos (P.count_pos i) P.degree_pos⟩
  · intro h x hx
    refine Eq.trans ?_ (P.normalized x hx)
    exact sum_congr rfl fun i hi => by rw [(h i hi).1]

noncomputable def cover : Cover X X where
  target := P.both P.A
  labels := P.both P.A
  part := P.piece
  weight := P.count
  copies := P.degree
  inside i hi := (P.parts i hi).1
  nonneg i _ := (P.count_pos i).le
  exactAt := P.exact_count

/-- The unnormalized linear functional in the short test. -/
noncomputable def D (F : Price X) : ℝ :=
  P.degree * F (P.both P.A) - (∑ i ∈ P.A, F (P.both {i})) -
    ((P.A.card : ℝ) - 1) * (F (insert P.a P.A) + F (insert P.b P.A))

theorem gap_eq (F : Price X) : P.cover.gap F = P.D F := by
  change P.degree * F (P.both P.A) - (∑ i ∈ P.both P.A, P.count i * F (P.piece i)) = _
  rw [P.collect]
  have h : (∑ i ∈ P.A, P.count i * F (P.both {i})) = ∑ i ∈ P.A, F (P.both {i}) :=
    sum_congr rfl fun i hi => by simp [count, hi]
  rw [h]
  simp only [count, if_neg P.freshA, if_neg P.freshB, D]
  ring

theorem loss_test [Fintype Z] [Nonempty Z] (c : X → Z → ℝ) :
    0 ≤ P.D (loss c) := by rw [← P.gap_eq]; exact P.cover.loss_nonneg c

theorem strict_test {K : Finset J} {N : J → Price X} {v : J → ℝ} {U : Finset X}
    (hu : P.both P.A ⊆ U) (hn : ∀ j ∈ K, Normal (N j))
    (hs : Spans U K N) (hv : ∀ j ∈ K, 0 < v j) :
    0 < P.D (mix K N v) := by
  rw [← P.gap_eq]
  have ht : 2 ≤ (P.both P.A).card := by rw [P.target_card]; omega
  exact P.cover.strict hu ht P.degree_pos (fun i hi => (P.parts i hi).2) hn hs hv


/-- Only the entries actually queried by the cover are needed. -/
theorem formula (F : Price X) (g t W p r : ℝ)
    (hT : F (P.both P.A) = g + W + (p + r))
    (hi : ∀ i ∈ P.A, F (P.both {i}) = W + (p + r))
    (ha : F (insert P.a P.A) = g + p + t)
    (hb : F (insert P.b P.A) = g + r + t) :
    P.D F = g - ((P.A.card : ℝ) - 1) * (2 * t - W) := by
  have hsum : (∑ i ∈ P.A, F (P.both {i})) = (P.A.card : ℝ) * (W + (p + r)) := by
    rw [sum_congr rfl hi, sum_const, nsmul_eq_mul]
  unfold D degree
  rw [hsum, hT, ha, hb]
  ring

end Pair

noncomputable def mass (w : X → ℝ) : Price X := fun B => ∑ i ∈ B, w i

/-- The proposed table. The value on the grand coalition is a free
parameter because no proper-block test can see it. -/
noncomputable def lift (a b : X) (M : Finset X) (w : X → ℝ) (G : Price X)
    (p r top : ℝ) : Price X := fun B =>
  let S := (B.erase a).erase b
  if a ∈ B ∧ b ∈ B then
    if S = ∅ then p + r
    else if S = M then top else G S + mass w M + (p + r)
  else if a ∈ B then
    if S = ∅ then 0 else G S + p + mass w S
  else if b ∈ B then
    if S = ∅ then 0 else G S + r + mass w S
  else G B

namespace Pair
variable (P : Pair X) {M : Finset X} (w : X → ℝ) (G : Price X) (p r top : ℝ)

theorem retained : P.A.Nonempty := card_pos.mp (by have := P.two; omega)

theorem lift_both {B : Finset X} (hB : B.Nonempty) (h : B ⊆ P.A) (hm : P.A ⊂ M) :
    lift P.a P.b M w G p r top (P.both B) = G B + mass w M + (p + r) := by
  have ha : P.a ∉ B := fun hx => P.freshA (h hx)
  have hb : P.b ∉ B := fun hx => P.freshB (h hx)
  have he : B ≠ M := fun e => hm.2 (e ▸ h : M ⊆ P.A)
  have haf : P.a ∉ insert P.b B := by simp [P.apart, ha]
  simp [lift, both, erase_insert haf, erase_insert hb, hB.ne_empty, he]

theorem lift_left (M : Finset X) :
    lift P.a P.b M w G p r top (insert P.a P.A) = G P.A + p + mass w P.A := by
  simp [lift, P.apart.symm, P.freshB, erase_insert P.freshA,
    erase_eq_of_not_mem P.freshB, P.retained.ne_empty]

theorem lift_right (M : Finset X) :
    lift P.a P.b M w G p r top (insert P.b P.A) = G P.A + r + mass w P.A := by
  have haf : P.a ∉ insert P.b P.A := by simp [P.apart, P.freshA]
  simp [lift, haf, erase_eq_of_not_mem haf, erase_insert P.freshB, P.retained.ne_empty]

/-- Cancellation of both new weights, with no restriction on their sizes. -/
theorem lift_gap (hm : P.A ⊂ M) (hG : ∀ i ∈ P.A, G {i} = 0) :
    P.D (lift P.a P.b M w G p r top) =
      G P.A - ((P.A.card : ℝ) - 1) * (2 * mass w P.A - mass w M) := by
  refine P.formula _ _ _ _ p r (P.lift_both w G p r top P.retained Subset.rfl hm) ?_
    (P.lift_left w G p r top M) (P.lift_right w G p r top M)
  intro i hi
  rw [P.lift_both w G p r top (singleton_nonempty i) (singleton_subset_iff.mpr hi) hm,
    hG i hi, zero_add]

end Pair


/-! ### The old split bound

One can avoid permutations of a code tree. Fill the two available
depths with a light subset in the deeper positions. The induction below
constructs the required splits using the integer capacity equation.
-/

structure SplitBound (M : Finset X) (w : X → ℝ) (G : Price X) : Prop where
  single : ∀ i ∈ M, G {i} = 0
  split : ∀ S ⊆ M, ∀ B ⊆ S, B.Nonempty → (S \ B).Nonempty →
    G S ≤ mass w S + G B + G (S \ B)

/-- For every prescribed size, some subset has at most the population
average weight. No positivity of individual weights is needed. -/
theorem light_subset (w : X → ℝ) (S : Finset X) (t : ℕ) (ht : t ≤ S.card) :
    ∃ D ⊆ S, D.card = t ∧ (S.card : ℝ) * mass w D ≤ (t : ℝ) * mass w S := by
  by_cases hz : t = 0
  · exact ⟨∅, empty_subset _, by simp [hz], by simp [mass, hz]⟩
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases ht.eq_or_lt with he | hlt
    · exact ⟨S, Subset.rfl, he.symm, by rw [he]⟩
    obtain ⟨x, hx, hmax⟩ := exists_max_image S w (card_pos.mp (by omega))
    have hcard : (S.erase x).card + 1 = S.card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨D, hD, hsize, havg⟩ := ih _ (erase_ssubset hx) (by omega)
    refine ⟨D, Subset.trans hD (erase_subset _ _), hsize, ?_⟩
    have bound : mass w S ≤ (S.card : ℝ) * w x := by
      unfold mass
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hmax
    have drop : (S.card : ℝ) * mass w (S.erase x) ≤ ((S.erase x).card : ℝ) * mass w S := by
      have hc : ((S.erase x).card : ℝ) = (S.card : ℝ) - 1 := by
        apply eq_sub_of_add_eq
        exact_mod_cast hcard
      have hw : mass w (S.erase x) = mass w S - w x := eq_sub_of_add_eq (sum_erase_add S w hx)
      rw [hc, hw]
      linarith
    have hp : (0 : ℝ) < (S.erase x).card := by exact_mod_cast (show 0 < (S.erase x).card by omega)
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg S.card : (0 : ℝ) ≤ _),
      mul_le_mul_of_nonneg_left drop (Nat.cast_nonneg t : (0 : ℝ) ≤ _)]

/-- Split off half the capacity, using either all shallow or all deep leaves. -/
private theorem half_capacity {k : ℕ} {S D : Finset X} (hd : D ⊆ S)
    (cap : 2 * S.card = 2 ^ (k + 1 + 1) + D.card) :
    ∃ B ⊆ S, ∃ E ⊆ D, E ⊆ B ∧ D \ E ⊆ S \ B ∧
      2 * B.card = 2 ^ (k + 1) + E.card := by
  by_cases h : 2 ^ k ≤ (S \ D).card
  · obtain ⟨B, hb, hcard⟩ := exists_subset_card_eq h
    refine ⟨B, Subset.trans hb sdiff_subset, ∅, empty_subset _, empty_subset _, ?_, ?_⟩
    · intro x hx
      have hxd := (mem_sdiff.mp hx).1
      exact mem_sdiff.mpr ⟨hd hxd, fun hxb => (mem_sdiff.mp (hb hxb)).2 hxd⟩
    · rw [hcard, pow_succ, card_empty]
      omega
  · have hc := card_sdiff_add_card_eq_card hd
    have hdeep : 2 ^ (k + 1) ≤ D.card := by
      rw [pow_succ, pow_succ] at cap
      rw [pow_succ]
      omega
    obtain ⟨B, hb, hcard⟩ := exists_subset_card_eq hdeep
    refine ⟨B, Subset.trans hb hd, B, hb, Subset.rfl, ?_, by omega⟩
    intro x hx
    exact mem_sdiff.mpr ⟨hd (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩

namespace SplitBound
variable {M : Finset X} {w : X → ℝ} {G : Price X}

/-- Costs telescope to depths k on S minus D and k+1 on D.
The capacity identity is the complete binary tree condition at these depths. -/
theorem mixed_depth (H : SplitBound M w G) (k : ℕ) {S D : Finset X}
    (hs : S ⊆ M) (hd : D ⊆ S)
    (cap : 2 * S.card = 2 ^ (k + 1) + D.card) :
    G S ≤ (k : ℝ) * mass w S + mass w D := by
  induction k generalizing S D with
  | zero =>
    have hle := card_le_card hd
    norm_num at cap
    rcases (show S.card = 1 ∨ S.card = 2 by omega) with hc | hc
    · have hem : D = ∅ := card_eq_zero.mp (by omega)
      obtain ⟨i, rfl⟩ := card_eq_one.mp hc
      simp [hem, H.single i (hs (mem_singleton_self i)), mass]
    · have he : D = S := eq_of_subset_of_card_le hd (by omega)
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
      have hi' := singleton_subset_iff.mpr hi
      have hrest := card_sdiff_add_card_eq_card hi'
      rw [card_singleton] at hrest
      obtain ⟨j, hj⟩ := card_eq_one.mp (show (S \ {i}).card = 1 by omega)
      have hj' : j ∈ S := sdiff_subset (hj.symm ▸ mem_singleton_self j : j ∈ S \ {i})
      have h := H.split S hs {i} hi' (singleton_nonempty i) (by rw [hj]; simp)
      rw [hj, H.single i (hs hi), H.single j (hs hj')] at h
      simpa [he] using h
  | succ k ih =>
    obtain ⟨B, hb, E, he, heb, hrest, capB⟩ := half_capacity hd cap
    have capS : 2 * (S \ B).card = 2 ^ (k + 1) + (D \ E).card := by
      have := card_sdiff_add_card_eq_card hb
      have := card_sdiff_add_card_eq_card he
      rw [pow_succ] at cap
      omega
    have hp : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
    have h := H.split S hs B hb (card_pos.mp (by omega)) (card_pos.mp (by omega))
    have left := ih (Subset.trans hb hs) heb capB
    have right := ih (Subset.trans sdiff_subset hs) hrest capS
    have hS : mass w (S \ B) = mass w S - mass w B := eq_sub_of_add_eq (sum_sdiff hb)
    have hD : mass w (D \ E) = mass w D - mass w E := eq_sub_of_add_eq (sum_sdiff he)
    rw [hS, hD] at right
    rw [Nat.cast_succ]
    linarith only [h, left, right]

/-- The permutation-average bound with the denominator cleared. -/
theorem depth_bound (H : SplitBound M w G) (k : ℕ)
    (lo : 2 ^ k ≤ M.card) (hi : M.card ≤ 2 ^ (k + 1)) :
    (M.card : ℝ) * G M ≤
      ((M.card : ℝ) * ((k : ℝ) + 2) - ((2 ^ (k + 1) : ℕ) : ℝ)) * mass w M := by
  let t := 2 * M.card - 2 ^ (k + 1)
  have he : 2 * M.card = 2 ^ (k + 1) + t := by
    dsimp [t]
    rw [pow_succ]
    omega
  obtain ⟨D, hd, hc, light⟩ := light_subset w M t (by omega)
  have tree := H.mixed_depth k Subset.rfl hd (by rw [hc]; exact he)
  have ht : (t : ℝ) = 2 * (M.card : ℝ) - ((2 ^ (k + 1) : ℕ) : ℝ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast (show t + 2 ^ (k + 1) = 2 * M.card by omega)
  rw [ht] at light
  linarith only [light, mul_le_mul_of_nonneg_left tree (Nat.cast_nonneg M.card : (0 : ℝ) ≤ _)]

end SplitBound


/-! ### Omitting one old input -/

/-- Slack of a split of the old root. -/
noncomputable def slack (M : Finset X) (w : X → ℝ) (G : Price X) (B : Finset X) : ℝ :=
  mass w M + G B + G (M \ B) - G M

/-- The gap predicted by a tight singleton cut at j. -/
noncomputable def margin (M : Finset X) (w : X → ℝ) (G : Price X) (j : X) : ℝ :=
  G M - mass w M - ((M.card : ℝ) - 2) * (mass w M - 2 * w j)

/-- m times the right side of the dimensionless bound in the short test. -/
noncomputable def factor (m : ℕ) : ℝ :=
  (m : ℝ) * ((Nat.log 2 m : ℝ) + 1) - ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) -
    ((m : ℝ) - 2)^2

theorem factor_four : factor 4 = 0 := by
  rw [factor, show Nat.log 2 4 = 2 from Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)]
  norm_num

theorem factor_five : factor 5 = -2 := by
  rw [factor, show Nat.log 2 5 = 2 from Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)]
  norm_num

theorem factor_large (m : ℕ) (hm : 6 ≤ m) : factor m ≤ -4 := by
  have hpow : m < 2 ^ (m - 3) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [show n + 1 - 3 = (n - 3) + 1 by omega, pow_succ]
      omega
  have hk : Nat.log 2 m + 4 ≤ m := by
    by_contra bad
    have hle : m - 3 ≤ Nat.log 2 m := by omega
    exact (not_le_of_lt hpow) ((Nat.pow_le_pow_right (by decide) hle).trans
      (Nat.pow_log_le_self 2 (by omega)))
  have hk' : (Nat.log 2 m : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast hk
  have hu : (m : ℝ) < ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  unfold factor
  linarith only [hu, mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg m : (0 : ℝ) ≤ _)]

theorem exists_lightest (w : X → ℝ) {M : Finset X} (hm : M.Nonempty) :
    ∃ j ∈ M, (∀ i ∈ M, w j ≤ w i) ∧ (M.card : ℝ) * w j ≤ mass w M := by
  obtain ⟨j, hj, h⟩ := exists_min_image M w hm
  refine ⟨j, hj, h, ?_⟩
  simpa only [mass, sum_const, nsmul_eq_mul] using sum_le_sum h

namespace SplitBound
variable {M : Finset X} {w : X → ℝ} {G : Price X} {j : X}

theorem slack_nonneg (H : SplitBound M w G) {B : Finset X}
    (hb : B.Nonempty) (hs : B ⊂ M) : 0 ≤ slack M w G B :=
  sub_nonneg.mpr (H.split M Subset.rfl B hs.1 hb (sdiff_nonempty.mpr hs.2))

/-- The omitted weight need only be at most the mean. No division by W. -/
theorem margin_bound (H : SplitBound M w G) (hm : 2 ≤ M.card)
    (hj : (M.card : ℝ) * w j ≤ mass w M) :
    (M.card : ℝ) * margin M w G j ≤ factor M.card * mass w M := by
  have dep := H.depth_bound (Nat.log 2 M.card) (Nat.pow_log_le_self _ (by omega))
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have h2 : (2 : ℝ) ≤ M.card := by exact_mod_cast hm
  have hmul := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr h2)
  unfold margin factor
  linarith only [dep, hmul]

theorem margin_sign (H : SplitBound M w G) (hm : 4 ≤ M.card) (hw : 0 < mass w M)
    (hj : (M.card : ℝ) * w j ≤ mass w M) :
    margin M w G j ≤ 0 ∧ (5 ≤ M.card → margin M w G j < 0) := by
  have mb := H.margin_bound (by omega) hj
  have hp : (0 : ℝ) < M.card := by exact_mod_cast (show 0 < M.card by omega)
  by_cases h4 : M.card = 4
  · have he : factor M.card = 0 := by rw [h4, factor_four]
    rw [he, zero_mul] at mb
    exact ⟨le_of_mul_le_mul_left (by simpa using mb : (M.card : ℝ) * margin M w G j ≤
      (M.card : ℝ) * 0) hp, fun h5 => by omega⟩
  have hf : factor M.card < 0 := by
    by_cases h5 : M.card = 5
    · rw [h5, factor_five]
      norm_num
    · linarith [factor_large M.card (by omega)]
  have neg : margin M w G j < 0 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_zero]
    exact lt_of_le_of_lt mb (mul_neg_of_neg_of_pos hf hw)
  exact ⟨neg.le, fun _ => neg⟩

end SplitBound

namespace Pair
variable (P : Pair X) {M : Finset X} {j : X} {w : X → ℝ} {G : Price X}

theorem erase_data (hj : j ∈ M) (he : P.A = M.erase j) (w : X → ℝ) :
    (P.A.card : ℝ) = (M.card : ℝ) - 1 ∧ mass w P.A = mass w M - w j := by
  rw [he]
  constructor
  · apply eq_sub_of_add_eq
    have := card_pos.mpr (show M.Nonempty from ⟨j, hj⟩)
    exact_mod_cast (show (M.erase j).card + 1 = M.card by rw [card_erase_of_mem hj]; omega)
  · exact eq_sub_of_add_eq (sum_erase_add M w hj)

/-- Tightness is needed only for the omitted singleton in this calculation. -/
theorem lift_omit (H : SplitBound M w G) (hj : j ∈ M) (he : P.A = M.erase j)
    (tight : slack M w G {j} = 0) (p r top : ℝ) :
    P.D (lift P.a P.b M w G p r top) = margin M w G j := by
  have hm : P.A ⊂ M := he.symm ▸ erase_ssubset hj
  obtain ⟨hc, hw⟩ := P.erase_data hj he w
  unfold slack at tight
  rw [H.single j hj, sdiff_singleton_eq_erase, ← he] at tight
  rw [P.lift_gap _ _ _ _ _ hm (fun i hi => H.single i (hm.1 hi)), hc, hw]
  unfold margin
  linarith only [tight]

end Pair


/-! ### Screening changes of the old plane -/

/-- Equality at *every* nontrivial split of the enlarged root. -/
structure TightRoot (U : Finset X) (w : X → ℝ) (F : Price X)
    extends SplitBound U w F : Prop where
  root : ∀ B ⊆ U, B.Nonempty → (U \ B).Nonempty →
    F B + F (U \ B) = F U - mass w U

theorem SplitBound.restrict {U M : Finset X} {w : X → ℝ} {F : Price X}
    (H : SplitBound U w F) (hm : M ⊆ U) : SplitBound M w F where
  single i hi := H.single i (hm hi)
  split S hs := H.split S (Subset.trans hs hm)

/-- Split off the new singleton on the complementary side of a root cut. -/
theorem mixed_lower {U M B : Finset X} {a b : X} {w : X → ℝ} {F : Price X}
    (H : TightRoot U w F) (hu : U = insert a (insert b M))
    (ha : a ∉ M) (hb : b ∉ M) (hab : a ≠ b) (hs : B ⊂ M)
    (hr : F U - mass w U = F M + (w a + w b)) :
    F B + w a + mass w B - slack M w F B ≤ F (insert a B) := by
  have hc : U \ insert a B = insert b (M \ B) := by
    rw [hu]
    ext i
    by_cases hia : i = a
    · simp [hia, ha, hab]
    by_cases hib : i = b
    · have hb' : b ∉ B := fun h => hb (hs.1 h)
      simp [hib, hb', hab.symm]
    simp [hia, hib]
  have sub : insert a B ⊆ U := by
    rw [hu]
    exact insert_subset_insert _ (Subset.trans hs.1 (subset_insert _ _))
  have cut := H.root _ sub (insert_nonempty _ _) (by rw [hc]; exact insert_nonempty _ _)
  rw [hc, hr] at cut
  have rest : insert b (M \ B) ⊆ U := hc ▸ sdiff_subset
  have hb' : b ∉ M \ B := fun h => hb (mem_sdiff.mp h).1
  have hd : insert b (M \ B) \ {b} = M \ B := by
    rw [sdiff_singleton_eq_erase, erase_insert hb']
  have upper := H.split _ rest {b} (singleton_subset_iff.mpr (mem_insert_self _ _))
    (singleton_nonempty _) (by rw [hd]; exact sdiff_nonempty.mpr hs.2)
  have hmass : mass w (insert b (M \ B)) = w b + (mass w M - mass w B) := by
    unfold mass
    rw [sum_insert hb', eq_sub_of_add_eq (sum_sdiff (f := w) hs.1)]
  rw [hd, H.single b (rest (mem_insert_self _ _)), hmass] at upper
  unfold slack
  linarith only [cut, upper]

namespace Pair
variable (P : Pair X) {M : Finset X} {w : X → ℝ} {F : Price X} {j : X}

theorem old_subset (M : Finset X) : M ⊆ P.both M :=
  Subset.trans (subset_insert P.b M) (subset_insert P.a _)

theorem complement {B : Finset X} (ha : P.a ∉ M) (hb : P.b ∉ M) :
    P.both M \ P.both B = M \ B := by
  ext i
  by_cases hia : i = P.a
  · simp [both, hia, ha]
  by_cases hib : i = P.b
  · simp [both, hib, hb]
  simp [both, hia, hib]

theorem root_total (H : TightRoot (P.both M) w F) (ha : P.a ∉ M) (hb : P.b ∉ M)
    (hm : M.Nonempty) (hpair : F {P.a, P.b} = w P.a + w P.b) :
    F (P.both M) - mass w (P.both M) = F M + (w P.a + w P.b) := by
  have sub : P.both ∅ ⊆ P.both M :=
    insert_subset_insert _ (insert_subset_insert _ (empty_subset _))
  have hc : P.both M \ P.both ∅ = M := by rw [P.complement ha hb, sdiff_empty]
  have cut := H.root _ sub (insert_nonempty _ _) (by rw [hc]; exact hm)
  rw [hc, show P.both ∅ = {P.a, P.b} by simp [both], hpair] at cut
  linarith only [cut]

theorem both_slack (H : TightRoot (P.both M) w F) (ha : P.a ∉ M) (hb : P.b ∉ M)
    (hr : F (P.both M) - mass w (P.both M) = F M + (w P.a + w P.b))
    {B : Finset X} (hs : B ⊂ M) :
    F (P.both B) = (w P.a + w P.b) + mass w M + F B - slack M w F B := by
  have sub : P.both B ⊆ P.both M :=
    insert_subset_insert _ (insert_subset_insert _ hs.1)
  have cut := H.root _ sub (insert_nonempty _ _) (by
    rw [P.complement ha hb]
    exact sdiff_nonempty.mpr hs.2)
  rw [P.complement ha hb, hr] at cut
  unfold slack
  linarith only [cut]

/-- No old cut is required to be tight. This upper bound is derived from
the enlarged split inequalities, root equalities and the price of ab. -/
theorem screen (H : TightRoot (P.both M) w F) (ha : P.a ∉ M) (hb : P.b ∉ M)
    (hm : P.A ⊂ M) (hpair : F {P.a, P.b} = w P.a + w P.b) :
    P.D F ≤ F P.A - ((P.A.card : ℝ) - 1) * (2 * mass w P.A - mass w M)
      + (∑ i ∈ P.A, slack M w F {i}) - slack M w F P.A := by
  have hr := P.root_total H ha hb (P.retained.mono hm.1) hpair
  have hT := P.both_slack H ha hb hr hm
  have left := mixed_lower H rfl ha hb P.apart hm hr
  have swap : P.both M = insert P.b (insert P.a M) := by
    ext i
    simp only [both, mem_insert, or_left_comm]
  have right := mixed_lower H swap hb ha P.apart.symm hm (by rw [hr, add_comm (w P.a)])
  have tri (i : X) (hi : i ∈ P.A) :
      F (P.both {i}) = (w P.a + w P.b) + mass w M - slack M w F {i} := by
    have hs : {i} ⊂ M := ⟨singleton_subset_iff.mpr (hm.1 hi),
      fun h => hm.2 (Subset.trans h (singleton_subset_iff.mpr hi))⟩
    rw [P.both_slack H ha hb hr hs, H.single i (P.old_subset M (hm.1 hi)), add_zero]
  have scale : 0 ≤ (P.A.card : ℝ) - 1 := by linarith [P.size]
  unfold D degree
  rw [hT, sum_congr rfl tri, sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add left right) scale]

theorem screen_omit (H : TightRoot (P.both M) w F) (ha : P.a ∉ M) (hb : P.b ∉ M)
    (hj : j ∈ M) (he : P.A = M.erase j) (hpair : F {P.a, P.b} = w P.a + w P.b) :
    P.D F ≤ margin M w F j + ∑ i ∈ M.erase j, slack M w F {i} := by
  obtain ⟨hc, hw⟩ := P.erase_data hj he w
  have hm : P.A ⊂ M := he.symm ▸ erase_ssubset hj
  have ht := P.screen H ha hb hm hpair
  have hs : slack M w F P.A = mass w M + F P.A - F M := by
    unfold slack
    rw [he, sdiff_erase_self hj, H.single j (P.old_subset M hj), add_zero]
  rw [hc, hw, hs] at ht
  rw [← he]
  unfold margin
  linarith only [ht]

end Pair


/-! ### Consequences in the original block coordinates -/

/-- No entries outside U and no padding entries are compared. -/
def Agrees (U : Finset X) (F G : Price X) : Prop :=
  ∀ B ⊆ U, 2 ≤ B.card → F B = G B

namespace Pair
variable (P : Pair X) {M : Finset X} {w : X → ℝ} {F G : Price X}

theorem transfer (hm : P.A ⊆ M) (h : Agrees (P.both M) F G) : P.D F = P.D G := by
  have ha : insert P.a P.A ⊆ P.both M :=
    insert_subset_insert _ (Subset.trans hm (subset_insert _ _))
  have hb : insert P.b P.A ⊆ P.both M :=
    Subset.trans (insert_subset_insert _ hm) (subset_insert _ _)
  have ht : P.both P.A ⊆ P.both M := insert_subset_insert _ (insert_subset_insert _ hm)
  have tri (i : X) (hi : i ∈ P.A) : F (P.both {i}) = G (P.both {i}) := by
    apply h _ (insert_subset_insert _ (insert_subset_insert _
      (singleton_subset_iff.mpr (hm hi))))
    obtain ⟨hia, hib⟩ := P.old_ne hi
    simp [both, card_insert_of_not_mem, P.apart, hia.symm, hib.symm]
  unfold D
  rw [h _ ht (by rw [P.target_card]; omega), sum_congr rfl tri,
    h _ ha (P.two.trans (card_le_card (subset_insert _ _))),
    h _ hb (P.two.trans (card_le_card (subset_insert _ _)))]

/-- A realized full-rank positive decomposition must pay this much
total singleton slack, for every choice of omitted old input. -/
theorem necessary_slack {K : Finset J} {N : J → Price X} {v : J → ℝ} {j : X}
    (H : TightRoot (P.both M) w F) (ha : P.a ∉ M) (hb : P.b ∉ M)
    (hj : j ∈ M) (he : P.A = M.erase j) (hpair : F {P.a, P.b} = w P.a + w P.b)
    (hn : ∀ k ∈ K, Normal (N k)) (hs : Spans (P.both M) K N) (hv : ∀ k ∈ K, 0 < v k)
    (fit : Agrees (P.both M) F (mix K N v)) :
    ((M.card : ℝ) - 2) * (mass w M - 2 * w j) - (F M - mass w M) <
      ∑ i ∈ M.erase j, slack M w F {i} := by
  have sub : P.A ⊆ M := he.symm ▸ erase_subset _ _
  have bound := P.screen_omit H ha hb hj he hpair
  rw [P.transfer sub fit] at bound
  have pos := P.strict_test (insert_subset_insert _ (insert_subset_insert _ sub)) hn hs hv
  unfold margin at bound
  linarith only [bound, pos]

def omitOld (M : Finset X) (a b j : X) (ha : a ∉ M) (hb : b ∉ M)
    (hab : a ≠ b) (hm : 3 ≤ M.card) (hj : j ∈ M) : Pair X where
  a := a
  b := b
  A := M.erase j
  apart := hab
  freshA := fun h => ha (erase_subset _ _ h)
  freshB := fun h => hb (erase_subset _ _ h)
  two := by rw [card_erase_of_mem hj]; omega

end Pair

section Obstructions
variable {M : Finset X} {a b : X} {w : X → ℝ} {F G : Price X}
    {K : Finset J} {N : J → Price X} {v : J → ℝ}

/-- Starting at four old inputs, the proposed lift has no strictly
positive spanning decomposition. The two new weights are unrestricted. -/
theorem no_full_lift (H : SplitBound M w G) (ha : a ∉ M) (hb : b ∉ M) (hab : a ≠ b)
    (hm : 4 ≤ M.card) (hw : 0 < mass w M) (tight : ∀ i ∈ M, slack M w G {i} = 0)
    (p r top : ℝ) (hn : ∀ k ∈ K, Normal (N k))
    (hs : Spans (insert a (insert b M)) K N) (hv : ∀ k ∈ K, 0 < v k) :
    ¬ Agrees (insert a (insert b M)) (lift a b M w G p r top) (mix K N v) := by
  intro fit
  obtain ⟨j, hj, _, low⟩ := exists_lightest w (M := M) (card_pos.mp (by omega))
  let P := Pair.omitOld M a b j ha hb hab (by omega) hj
  have sub : P.A ⊆ M := erase_subset _ _
  have h := (P.transfer sub fit).symm.trans (P.lift_omit H hj rfl (tight j hj) p r top)
  have pos := P.strict_test (insert_subset_insert _ (insert_subset_insert _ sub)) hn hs hv
  exact (H.margin_sign hm hw low).1.not_lt (h ▸ pos)

/-- Starting at five, even a rank-deficient nonnegative mixture fails. -/
theorem no_lift (H : SplitBound M w G) (ha : a ∉ M) (hb : b ∉ M) (hab : a ≠ b)
    (hm : 5 ≤ M.card) (hw : 0 < mass w M) (tight : ∀ i ∈ M, slack M w G {i} = 0)
    (p r top : ℝ) (hn : ∀ k ∈ K, Normal (N k)) (hv : ∀ k ∈ K, 0 ≤ v k) :
    ¬ Agrees (insert a (insert b M)) (lift a b M w G p r top) (mix K N v) := by
  intro fit
  obtain ⟨j, hj, _, low⟩ := exists_lightest w (M := M) (card_pos.mp (by omega))
  let P := Pair.omitOld M a b j ha hb hab (by omega) hj
  have sub : P.A ⊆ M := erase_subset _ _
  have h := (P.transfer sub fit).symm.trans (P.lift_omit H hj rfl (tight j hj) p r top)
  rw [← P.gap_eq] at h
  have neg := (H.margin_sign (by omega) hw low).2 hm
  exact neg.not_le (h ▸ P.cover.mix_nonneg hn hv)

/-- The exclusion persists for arbitrary mixed prices when ab costs
the sum of its singleton weights and all old singleton cuts stay tight. -/
theorem no_full_root (H : TightRoot (insert a (insert b M)) w F)
    (ha : a ∉ M) (hb : b ∉ M) (hab : a ≠ b) (hm : 4 ≤ M.card) (hw : 0 < mass w M)
    (tight : ∀ i ∈ M, slack M w F {i} = 0) (hpair : F {a, b} = w a + w b)
    (hn : ∀ k ∈ K, Normal (N k))
    (hs : Spans (insert a (insert b M)) K N) (hv : ∀ k ∈ K, 0 < v k) :
    ¬ Agrees (insert a (insert b M)) F (mix K N v) := by
  intro fit
  obtain ⟨j, hj, _, low⟩ := exists_lightest w (M := M) (card_pos.mp (by omega))
  let P := Pair.omitOld M a b j ha hb hab (by omega) hj
  have need := P.necessary_slack H ha hb hj rfl hpair hn hs hv fit
  have hz : (∑ i ∈ M.erase j, slack M w F {i}) = 0 :=
    sum_eq_zero fun i hi => tight i (erase_subset j M hi)
  have old := H.toSplitBound.restrict (P.old_subset M)
  have nonpos := (old.margin_sign hm hw low).1
  unfold margin at nonpos
  linarith only [hz, need, nonpos]

end Obstructions


/-! ### Unit-weight seeds from the pair plan -/

namespace Seeds

inductive Seed where
  | four
  | five

namespace Seed

def n : Seed → ℕ
  | four => 4
  | five => 5

def table : Seed → ℕ → ℕ
  | four, 2 => 2
  | four, 3 => 4
  | four, 4 => 8
  | five, 2 => 2
  | five, 3 => 5
  | five, 4 => 7
  | five, 5 => 12
  | _, _ => 0

variable (s : Seed)

def M := range s.n
def G : Price ℕ := fun B => (s.table B.card : ℝ)
def unitWeight (_ : ℕ) : ℝ := 1

theorem units (B : Finset ℕ) : mass unitWeight B = (B.card : ℝ) := by
  simp [mass, unitWeight]

theorem size : s.M.card = s.n := card_range _

/-- Check all nonempty split sizes. Equality is also checked for every
old root cut. The finite check uses kernel reduction of natural numbers. -/
theorem table_check : ∀ i j : Fin 6, 0 < i.val → 0 < j.val → i.val + j.val ≤ s.n →
    s.table (i.val + j.val) ≤ i.val + j.val + s.table i.val + s.table j.val ∧
    (i.val + j.val = s.n →
      s.table s.n = s.n + s.table i.val + s.table j.val) := by
  cases s <;> decide

theorem split_sizes {S B : Finset ℕ} (hs : S ⊆ s.M) (hb : B ⊆ S) (hne : B.Nonempty)
    (hc : (S \ B).Nonempty) :
    s.G S ≤ mass unitWeight S + s.G B + s.G (S \ B) ∧
    (S = s.M → slack S unitWeight s.G B = 0) := by
  have h1 := card_pos.mpr hne
  have h2 := card_pos.mpr hc
  have hsum : B.card + (S \ B).card = S.card := by
    rw [add_comm, card_sdiff_add_card_eq_card hb]
  have hle := (card_le_card hs).trans_eq s.size
  have hn : s.n ≤ 5 := by cases s <;> decide
  obtain ⟨bound, equal⟩ := s.table_check ⟨B.card, by omega⟩ ⟨(S \ B).card, by omega⟩
    h1 h2 (hsum.symm ▸ hle : B.card + (S \ B).card ≤ s.n)
  dsimp only at bound equal
  rw [hsum] at bound equal
  constructor
  · rw [units]
    unfold G
    exact_mod_cast bound
  · intro he
    have hcard := (congrArg Finset.card he).trans s.size
    unfold slack G
    rw [units, hcard, equal hcard]
    simp only [Nat.cast_add, sub_self]

theorem split_bound : SplitBound s.M unitWeight s.G where
  single i _ := by cases s <;> simp [G, table]
  split _ hs _ hb hn hc := (s.split_sizes hs hb hn hc).1

theorem root_tight {B : Finset ℕ} (hb : B ⊂ s.M) (hn : B.Nonempty) :
    slack s.M unitWeight s.G B = 0 :=
  (s.split_sizes Subset.rfl hb.1 hn (sdiff_nonempty.mpr hb.2)).2 rfl

def test : Pair ℕ where
  a := s.n
  b := s.n + 1
  A := range (s.n - 1)
  apart := by omega
  freshA := by simp
  freshB := by simp; omega
  two := by rw [card_range]; cases s <;> decide

noncomputable def F : Price ℕ :=
  lift s.test.a s.test.b s.M unitWeight s.G s.n s.n (s.G s.M + 5 * s.n)

theorem proper : s.test.A ⊂ s.M := by
  have hp : 0 < s.n := by cases s <;> decide
  refine ⟨range_mono (by omega), fun h => ?_⟩
  have hc := card_le_card h
  simp only [M, test, card_range] at hc
  omega

theorem retained_size : s.test.A.card = s.n - 1 := card_range _

theorem target : s.F (s.test.both s.test.A) = s.G s.test.A + s.n + (s.n + (s.n : ℝ)) := by
  unfold F
  rw [s.test.lift_both _ _ _ _ _ s.test.retained Subset.rfl s.proper, units, s.size]

theorem triple (i : ℕ) (hi : i ∈ s.test.A) :
    s.F (s.test.both {i}) = (s.n : ℝ) + (s.n + (s.n : ℝ)) := by
  unfold F
  rw [s.test.lift_both _ _ _ _ _ (singleton_nonempty i) (singleton_subset_iff.mpr hi) s.proper,
    s.split_bound.single i (s.proper.1 hi), zero_add, units, s.size]

theorem bill :
    (∑ i ∈ s.test.both s.test.A, s.test.count i * s.F (s.test.piece i)) =
      ((s.n - 1 : ℕ) : ℝ) * (s.n + (s.n + (s.n : ℝ))) +
      (((s.n - 1 : ℕ) : ℝ) - 1) * (2 * (s.G s.test.A + s.n + ((s.n - 1 : ℕ) : ℝ))) := by
  have h := s.test.gap_eq s.F
  change s.test.degree * s.F (s.test.both s.test.A) -
    (∑ i ∈ s.test.both s.test.A, s.test.count i * s.F (s.test.piece i)) = s.test.D s.F at h
  have hl := s.test.lift_left unitWeight s.G s.n s.n (s.G s.M + 5 * s.n) s.M
  have hr := s.test.lift_right unitWeight s.G s.n s.n (s.G s.M + 5 * s.n) s.M
  unfold Pair.D at h
  rw [sum_congr rfl s.triple, sum_const, nsmul_eq_mul] at h
  unfold F at h ⊢
  rw [hl, hr, units, s.retained_size] at h
  linarith only [h]

noncomputable def coverCost : ℝ :=
  (∑ i ∈ s.test.both s.test.A, s.test.count i * s.F (s.test.piece i)) / s.test.degree

theorem eval_gap :
    s.test.D s.F = s.G s.test.A - (((s.n - 1 : ℕ) : ℝ) - 1) *
      (2 * ((s.n - 1 : ℕ) : ℝ) - s.n) := by
  unfold F
  rw [s.test.lift_gap _ _ _ _ _ s.proper (fun i hi => s.split_bound.single i (s.proper.1 hi)),
    units, units, s.size, s.retained_size]

end Seed

open Seed

theorem four_point :
    four.F (four.test.both four.test.A) = 16 ∧ four.coverCost = 16 ∧ four.test.D four.F = 0 := by
  rw [four.target, coverCost, four.bill, four.eval_gap, G, Pair.degree, four.retained_size]
  norm_num [table, n]

theorem five_point :
    five.F (five.test.both five.test.A) = 22 ∧ five.coverCost = 22 + 2 / 7 ∧
      five.test.D five.F = -2 := by
  rw [five.target, coverCost, five.bill, five.eval_gap, G, Pair.degree, five.retained_size]
  norm_num [table, n]

end Seeds


end BlockCover

/- Kernel dependency audit for the main results. -/
#print axioms BlockCover.Cover.balance
#print axioms BlockCover.Cover.regret
#print axioms BlockCover.Cover.loss_nonneg
#print axioms BlockCover.Cover.equality_iff
#print axioms BlockCover.Cover.mix_nonneg
#print axioms BlockCover.Cover.strict_iff
#print axioms BlockCover.Cover.strict
#print axioms BlockCover.Pair.exact_count
#print axioms BlockCover.Pair.forced
#print axioms BlockCover.Pair.normalized
#print axioms BlockCover.Pair.unit_support
#print axioms BlockCover.Pair.loss_test
#print axioms BlockCover.Pair.strict_test
#print axioms BlockCover.Pair.lift_gap
#print axioms BlockCover.Pair.lift_omit
#print axioms BlockCover.light_subset
#print axioms BlockCover.SplitBound.mixed_depth
#print axioms BlockCover.SplitBound.depth_bound
#print axioms BlockCover.SplitBound.margin_bound
#print axioms BlockCover.SplitBound.margin_sign
#print axioms BlockCover.Pair.screen
#print axioms BlockCover.Pair.screen_omit
#print axioms BlockCover.Pair.necessary_slack
#print axioms BlockCover.no_full_lift
#print axioms BlockCover.no_lift
#print axioms BlockCover.no_full_root
#print axioms BlockCover.Seeds.Seed.split_bound
#print axioms BlockCover.Seeds.Seed.root_tight
#print axioms BlockCover.Seeds.four_point
#print axioms BlockCover.Seeds.five_point
