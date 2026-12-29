import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

open Finset
open scoped BigOperators
namespace Zen.Allocation
noncomputable section

/-! Arithmetic of Theorem 4 in fixed.md. Rows are inputs, columns are parents.
All masses are real. The integer grid below gives an explicit family of witnesses. -/

variable {m N b t K : ℕ}

abbrev Table (m N : ℕ) := Fin m → Fin N → ℝ

def positiveRows (A : Table m N) (j : Fin N) : Finset (Fin m) :=
  univ.filter fun i => 0 < A i j

def fullRows (A : Table m N) (j : Fin N) : Finset (Fin m) :=
  univ.filter fun i => A i j = 1

structure Transport (A : Table m N) : Prop where
  nonneg : ∀ i j, 0 ≤ A i j
  row : ∀ i, ∑ j, A i j = 1
  col : ∀ j, ∑ i, A i j = (m : ℝ) / N

/-- The quota counts different row indices. We allow any quota t, including zero. -/
def Feasible (m N b t : ℕ) : Prop :=
  ∃ A : Table m N, Transport A ∧
    (∀ j, (positiveRows A j).card ≤ b) ∧ (∀ j, t ≤ (fullRows A j).card)

theorem Transport.full_elsewhere {A : Table m N} (h : Transport A)
    {i : Fin m} {j : Fin N} (hi : i ∈ fullRows A j) {k : Fin N} (hne : k ≠ j) :
    A i k = 0 := by
  have hf := (mem_filter.mp hi).2
  have hl := sum_le_sum_of_subset_of_nonneg (f := A i)
    (subset_univ ({k, j} : Finset (Fin N))) (fun l _ _ => h.nonneg i l)
  rw [sum_pair hne, h.row, hf] at hl
  exact le_antisymm (le_of_add_le_add_right (hl.trans_eq (zero_add _).symm)) (h.nonneg i k)

section Support

/- A component can be extracted without constructing a graph. Take a largest
   nonempty set U of columns paying for all its incident rows and columns,
   up to one unit. Any further column touching those rows could be added. -/
private theorem extract_block (s : Fin N → Finset (Fin m))
    (T : Finset (Fin N)) (hT : T.Nonempty) :
    ∃ U ⊆ T, U.Nonempty ∧
      (T.biUnion s).card = ((T \ U).biUnion s).card + (U.biUnion s).card ∧
      (U.biUnion s).card + U.card ≤ (∑ j ∈ U, (s j).card) + 1 := by
  let candidates := T.powerset.filter fun U => U.Nonempty ∧
    (U.biUnion s).card + U.card ≤ (∑ j ∈ U, (s j).card) + 1
  obtain ⟨j, hj⟩ := hT
  have hex : candidates.Nonempty := ⟨{j}, by simp [candidates, hj]⟩
  obtain ⟨U, hu, hmax⟩ := exists_max_image candidates card hex
  obtain ⟨huT, hne, hpay⟩ := mem_filter.mp hu
  have hsub := mem_powerset.mp huT
  refine ⟨U, hsub, hne, ?_, hpay⟩
  have hd : Disjoint ((T \ U).biUnion s) (U.biUnion s) := by
    refine disjoint_left.mpr ?_
    intro i hi hiU
    obtain ⟨k, hk, hik⟩ := mem_biUnion.mp hi
    obtain ⟨hkT, hkU⟩ := mem_sdiff.mp hk
    have hbig : insert k U ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hkT hsub),
        insert_nonempty _ _, ?_⟩
      rw [biUnion_insert, card_insert_of_not_mem hkU, sum_insert hkU]
      have he := card_union_add_card_inter (s k) (U.biUnion s)
      have hp : 0 < (s k ∩ U.biUnion s).card := card_pos.mpr ⟨i, mem_inter.mpr ⟨hik, hiU⟩⟩
      omega
    have := hmax _ hbig
    rw [card_insert_of_not_mem hkU] at this
    omega
  have he : T.biUnion s = (T \ U).biUnion s ∪ U.biUnion s := by
    ext i
    simp only [mem_biUnion, mem_union, mem_sdiff]
    constructor
    · rintro ⟨k, hk, hi⟩
      by_cases h : k ∈ U
      · exact Or.inr ⟨k, h, hi⟩
      · exact Or.inl ⟨k, ⟨hk, h⟩, hi⟩
    · rintro (⟨k, ⟨hk, _⟩, hi⟩ | ⟨k, hk, hi⟩)
      · exact ⟨k, hk, hi⟩
      · exact ⟨k, hsub hk, hi⟩
  exact he ▸ card_union_of_disjoint hd

/-- Expansion at the uniform mass ratio suffices for the support bound. -/
theorem support_of_expansion (hN : 0 < N) (s : Fin N → Finset (Fin m))
    (expand : ∀ T : Finset (Fin N), m * T.card ≤ N * (T.biUnion s).card) :
    m + N ≤ (∑ j, (s j).card) + Nat.gcd m N := by
  have aux (T : Finset (Fin N)) (tight : m * T.card = N * (T.biUnion s).card) :
      N * ((T.biUnion s).card + T.card) ≤
        N * (∑ j ∈ T, (s j).card) + Nat.gcd m N * T.card := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases he : T = ∅
      · simp [he]
      obtain ⟨U, hsub, hne, hsplit, hpay⟩ := extract_block s T (nonempty_of_ne_empty he)
      have hc : T.card = (T \ U).card + U.card := by
        simpa using (sum_sdiff (f := fun _ => (1 : ℕ)) hsub).symm
      rw [hsplit, hc, Nat.mul_add, Nat.mul_add] at tight
      have hU := expand U
      have hV := expand (T \ U)
      have eqU : m * U.card = N * (U.biUnion s).card := by omega
      have eqV : m * (T \ U).card = N * ((T \ U).biUnion s).card := by omega
      -- For a tight block, N divides both m·|U| and N·|U|. Thus the
      -- one-unit deficit of this block costs at most gcd(m,N)·|U|/N.
      have hd : N ∣ Nat.gcd m N * U.card := by
        rw [← Nat.gcd_mul_right]
        exact Nat.dvd_gcd (by rw [eqU]; exact Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
      have hcharge := Nat.le_of_dvd
        (Nat.mul_pos (Nat.gcd_pos_of_pos_right m hN) (card_pos.mpr hne)) hd
      have hrest := ih _ (sdiff_ssubset hsub hne) eqV
      have hblock := Nat.mul_le_mul_left N hpay
      rw [hsplit, hc, ← sum_sdiff (f := fun j => (s j).card) hsub]
      simp only [Nat.mul_add, Nat.mul_one] at hrest hblock ⊢
      omega
  have hcard : (univ.biUnion s).card = m := by
    have lo := expand univ
    rw [card_univ, Fintype.card_fin, Nat.mul_comm m] at lo
    exact le_antisymm (by simpa using card_le_univ (univ.biUnion s))
      (Nat.le_of_mul_le_mul_left lo hN)
  have allT := aux univ (by simp [hcard, Nat.mul_comm])
  rw [hcard, card_univ, Fintype.card_fin, Nat.mul_comm (Nat.gcd m N), ← Nat.mul_add] at allT
  exact Nat.le_of_mul_le_mul_left allT hN

/-- The classical lower bound applies to arbitrary real transportation plans. -/
theorem Transport.support_lower {A : Table m N} (h : Transport A) (hN : 0 < N) :
    m + N - Nat.gcd m N ≤ ∑ j, (positiveRows A j).card := by
  apply Nat.sub_le_iff_le_add.mpr
  apply support_of_expansion hN
  intro T
  let S := T.biUnion (positiveRows A)
  have hin (j) (hj : j ∈ T) : ∑ i ∈ S, A i j = (m : ℝ) / N := by
    rw [← h.col j]
    apply sum_subset (subset_univ S)
    intro i _ hi
    exact le_antisymm (le_of_not_gt fun hp =>
      hi (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, hp⟩⟩)) (h.nonneg i j)
  have mass : (T.card : ℝ) * ((m : ℝ) / N) ≤ S.card := calc
    _ = ∑ j ∈ T, ∑ i ∈ S, A i j := by rw [sum_congr rfl hin, sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ S, ∑ j ∈ T, A i j := sum_comm
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      rw [← h.row i]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun j _ _ => h.nonneg i j)
    _ = S.card := by simp
  rw [← mul_div_assoc, div_le_iff (by exact_mod_cast hN : (0 : ℝ) < N),
    mul_comm (T.card : ℝ), mul_comm (S.card : ℝ)] at mass
  exact_mod_cast mass

end Support

section Grid

/-- Length of the intersection [a,b) ∩ [c,d) on the grid scaled by N. -/
def overlap (a b c d : ℕ) : ℝ := ↑(min b d - max a c : ℕ)

private theorem overlap_sum (a b x n : ℕ) (hab : a ≤ b) (hb : b ≤ n * x) :
    (∑ j : Fin n, overlap a b (j.val * x) ((j.val + 1) * x)) = ↑(b - a : ℕ) := by
  let F (k : ℕ) : ℝ := ↑(min b (k * x) - a : ℕ)
  have step (k : ℕ) : overlap a b (k * x) ((k + 1) * x) = F (k + 1) - F k := by
    have hle : k * x ≤ (k + 1) * x := Nat.mul_le_mul_right x (Nat.le_succ k)
    have hn : min b (k * x) - a ≤ min b ((k + 1) * x) - a :=
      Nat.sub_le_sub_right (min_le_min_left b hle) a
    have len : min b ((k + 1) * x) - max a (k * x) =
        min b ((k + 1) * x) - a - (min b (k * x) - a) := by omega
    unfold overlap
    rw [len, Nat.cast_sub hn]
  simp_rw [step]
  rw [Fin.sum_univ_eq_sum_range (fun k => F (k + 1) - F k), sum_range_sub]
  simp [F, min_eq_left hb]

/-- Unit input intervals have length N and parent intervals have length K
on the scaled grid. Division by N restores the original units. -/
def grid (K N : ℕ) : Table K N := fun i j =>
  overlap (i.val * N) ((i.val + 1) * N) (j.val * K) ((j.val + 1) * K) / N

theorem grid_transport (K : ℕ) (hN : 0 < N) : Transport (grid K N) where
  nonneg _ _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  row i := by
    unfold grid
    rw [← sum_div, overlap_sum, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    · exact div_self (by exact_mod_cast hN.ne')
    · exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · rw [Nat.mul_comm N K]
      exact Nat.mul_le_mul_right _ i.isLt
  col j := by
    have swap (a b c d : ℕ) : overlap a b c d = overlap c d a b := by
      simp [overlap, min_comm, max_comm]
    unfold grid
    rw [← sum_div]
    simp_rw [swap _ _ (j.val * K)]
    rw [overlap_sum, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    · exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · rw [Nat.mul_comm K N]
      exact Nat.mul_le_mul_right _ j.isLt

private theorem grid_cross {i : Fin K} {j : Fin N}
    (h : i ∈ positiveRows (grid K N) j) :
    j.val * K + Nat.gcd K N ≤ (i.val + 1) * N ∧ i.val * N < (j.val + 1) * K := by
  have hp := (mem_filter.mp h).2
  have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
  unfold grid at hp
  rw [lt_div_iff hN, zero_mul] at hp
  unfold overlap at hp
  have hit : 0 < min ((i.val + 1) * N) ((j.val + 1) * K) - max (i.val * N) (j.val * K) :=
    by exact_mod_cast hp
  have hlt : j.val * K < (i.val + 1) * N := by omega
  have hd := Nat.dvd_sub hlt.le
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right K N) (i.val + 1))
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left K N) j.val)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
  omega

/-- A column meets at most c input intervals in positive length. Two such
indices are less than c apart. The strict comparison excludes touching endpoints. -/
theorem grid_support {c : ℕ} (budget : K + N ≤ c * N + Nat.gcd K N) (j : Fin N) :
    (positiveRows (grid K N) j).card ≤ c := by
  let S := positiveRows (grid K N) j
  by_cases he : S.Nonempty
  · let i := S.min' he
    have hfirst := (grid_cross (S.min'_mem he)).1
    change j.val * K + Nat.gcd K N ≤ (i.val + 1) * N at hfirst
    rw [Nat.add_mul, one_mul] at hfirst
    have hle : S.card ≤ (Ico i.val (i.val + c)).card := by
      refine card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h => Fin.ext h)
      intro l hl
      have hlast := (grid_cross hl).2
      rw [Nat.add_mul, one_mul] at hlast
      refine mem_Ico.mpr ⟨S.min'_le l hl, Nat.lt_of_mul_lt_mul_right (a := N) ?_⟩
      rw [Nat.add_mul]
      omega
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hle
    exact hle
  · change S.card ≤ c
    rw [not_nonempty_iff_eq_empty.mp he, card_empty]
    exact Nat.zero_le _

end Grid

section Construction

private theorem count_by_sum {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
  simp [sum_boole]

/-- Add t copies of the identity matrix above the grid. -/
def padded (t K N : ℕ) (i : (Fin t × Fin N) ⊕ Fin K) (j : Fin N) : ℝ :=
  Sum.elim (fun x => if x.2 = j then 1 else 0) (fun l => grid K N l j) i

private theorem padded_sum {M : Type} [AddCommMonoid M]
    (e : Fin m ≃ (Fin t × Fin N) ⊕ Fin K) (j : Fin N) (f : ℝ → M)
    (hf : f 0 = 0) :
    (∑ i, f (padded t K N (e i) j)) = t • f 1 + ∑ i, f (grid K N i j) := by
  rw [e.sum_comp (fun x => f (padded t K N x j)), Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp [padded, apply_ite f, hf]

/-- The construction also works with no grid rows and with no dedicated rows. -/
theorem padded_feasible (hN : 0 < N) (t : ℕ) {c : ℕ}
    (budget : K + N ≤ c * N + Nat.gcd K N) :
    Feasible (t * N + K) N (t + c) t := by
  let e : Fin (t * N + K) ≃ (Fin t × Fin N) ⊕ Fin K :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let A : Table (t * N + K) N := fun i => padded t K N (e i)
  have hg := grid_transport K hN
  refine ⟨A, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    dsimp only [A]
    cases e i with
    | inl x => simp only [padded, Sum.elim_inl]; split <;> simp
    | inr l => exact hg.nonneg l j
  · intro i
    dsimp only [A]
    cases e i with
    | inl x => simp [padded]
    | inr l => exact hg.row l
  · intro j
    have hs := padded_sum e j id rfl
    simp only [id_eq, nsmul_eq_mul, mul_one, hg.col] at hs
    refine hs.trans ?_
    push_cast
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  · intro j
    have hs := padded_sum e j (fun x => if 0 < x then (1 : ℕ) else 0) (by simp)
    simp only [zero_lt_one, if_true, Nat.nsmul_eq_mul, mul_one] at hs
    have hl := grid_support budget j
    unfold positiveRows at hl ⊢
    rw [count_by_sum] at hl ⊢
    exact hs.le.trans (Nat.add_le_add_left hl _)
  · intro j
    have hs := padded_sum e j (fun x => if x = 1 then (1 : ℕ) else 0) (by simp)
    simp only [if_true, Nat.nsmul_eq_mul, mul_one] at hs
    unfold fullRows
    rw [count_by_sum]
    exact le_trans (Nat.le_add_right _ _) hs.ge

theorem empty_grid (hN : 0 < N) (t : ℕ) : Feasible (t * N) N t t := by
  simpa using padded_feasible (K := 0) (c := 0) hN t (by simp)

/-- Uniform rectangular transport with a per-column support cap and full-row quota. -/
theorem feasible_iff (hN : 0 < N) :
    Feasible m N b t ↔ t * N ≤ m ∧ m + N - Nat.gcd m N ≤ b * N := by
  constructor
  · rintro ⟨A, h, cap, quota⟩
    have hs : (∑ j, (positiveRows A j).card) ≤ b * N := calc
      _ ≤ ∑ _j : Fin N, b := sum_le_sum fun j _ => cap j
      _ = _ := by simp [Nat.mul_comm]
    refine ⟨?_, (h.support_lower hN).trans hs⟩
    let j : Fin N := ⟨0, hN⟩
    have hm : (t : ℝ) ≤ (m : ℝ) / N := calc
      _ ≤ ((fullRows A j).card : ℝ) := by exact_mod_cast quota j
      _ = ∑ i ∈ fullRows A j, A i j := by
        rw [sum_congr (s₁ := fullRows A j) rfl (f := fun i => A i j)
          (g := fun _ => (1 : ℝ)) (fun _ hi => (mem_filter.mp hi).2)]
        simp
      _ ≤ ∑ i, A i j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => h.nonneg i j)
      _ = _ := h.col j
    rw [le_div_iff (by exact_mod_cast hN : (0 : ℝ) < N)] at hm
    exact_mod_cast hm
  · rintro ⟨ht, hb⟩
    have hd : Nat.gcd m N ≤ N := Nat.le_of_dvd hN (Nat.gcd_dvd_right m N)
    have htb : t ≤ b := Nat.le_of_mul_le_mul_right (by omega : t * N ≤ b * N) hN
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le htb
    apply padded_feasible hN
    rw [Nat.add_comm (t * N) K, Nat.gcd_add_mul_right_left, Nat.add_mul] at hb
    omega

theorem two_full_iff (hN : 0 < N) :
    Feasible m N b 2 ↔ 2 * N ≤ m ∧ m + N - Nat.gcd m N ≤ b * N :=
  feasible_iff hN

theorem full_pair {A : Table m N} {j : Fin N} :
    2 ≤ (fullRows A j).card ↔ ∃ i l, i ≠ l ∧ A i j = 1 ∧ A l j = 1 := by
  change 1 < (fullRows A j).card ↔ _
  rw [one_lt_card]
  simp only [fullRows, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, l, hl, hne⟩
    exact ⟨i, l, hne, hi, hl⟩
  · rintro ⟨i, l, hne, hi, hl⟩
    exact ⟨i, hi, l, hl, hne⟩

theorem seven : Feasible 7 3 3 2 := (two_full_iff (by decide)).mpr (by decide)
theorem eight : ¬ Feasible 8 3 3 2 := by rw [two_full_iff (by decide)]; decide
theorem nine : Feasible 9 3 3 2 := (two_full_iff (by decide)).mpr (by decide)

end Construction

section TwoLevels

/-! A finite interface to (6) and (7). R is the actual common mass, of total r.
Beneath parent j, x i j k is the residual of input i at child k.
The parameters in Peak are prescribed by (6), including at zero common mass. -/

abbrev Residual (m N b : ℕ) := Fin m → Fin N → Fin b → ℝ

def parent (x : Residual m N b) : Table m N := fun i j => ∑ k, x i j k

def share (w : ℕ) (z r : ℝ) := (w : ℝ) * z / r

def Peak (f : Fin m → ℝ) (v : ℝ) : Prop :=
  (∀ i, f i ≤ v) ∧ ∃ i, f i = v

structure Masses (r : ℝ) (x : Residual m N b) (R : Table N b) : Prop where
  positive : 0 < r
  common : ∀ j k, 0 ≤ R j k
  total : ∑ j, ∑ k, R j k = r
  nonneg : ∀ i j k, 0 ≤ x i j k
  row : ∀ i, ∑ j, parent x i j = 1
  above : ∀ j, Peak (fun i => parent x i j) (share (min m N) (∑ k, R j k) r)
  below : ∀ j k, Peak (fun i => x i j k) (share (min m (b * N)) (R j k) r)

def Avoid (r : ℝ) (x : Residual m N b) (R : Table N b) : Prop :=
  ∀ j k, 0 < R j k → ∃ i,
    parent x i j = share (min m N) (∑ l, R j l) r ∧ x i j k = 0

structure Levels (r : ℝ) (x : Residual m N b) (R : Table N b) extends Masses r x R : Prop where
  avoid : Avoid r x R

def HasLevels (m N b : ℕ) (r : ℝ) : Prop :=
  ∃ (x : Residual m N b) (R : Table N b), Levels r x R

variable {r : ℝ} {x : Residual m N b} {R : Table N b}

private theorem sum_share {α : Type} [Fintype α] (w : ℕ) (f : α → ℝ) (r : ℝ) :
    ∑ j, share w (f j) r = share w (∑ j, f j) r := by
  unfold share
  rw [← sum_div, ← mul_sum]

theorem Masses.sum_above (h : Masses r x R) :
    ∑ j, share (min m N) (∑ k, R j k) r = (min m N : ℕ) := by
  rw [sum_share, h.total, share, mul_div_cancel_right₀ _ h.positive.ne']

theorem Masses.sum_below (h : Masses r x R) :
    ∑ j, ∑ k, share (min m (b * N)) (R j k) r = (min m (b * N) : ℕ) := by
  simp_rw [sum_share]
  rw [h.total, share, mul_div_cancel_right₀ _ h.positive.ne']

theorem Masses.parent_nonneg (h : Masses r x R) (i : Fin m) (j : Fin N) :
    0 ≤ parent x i j := sum_nonneg fun k _ => h.nonneg i j k

/-- A maximizer at a positive parent must use a child with positive common mass.
The avoiding maximizer supplied by (7) for that child must be different. -/
theorem Levels.two_maximizers (h : Levels r x R) (j : Fin N)
    (hp : 0 < share (min m N) (∑ k, R j k) r) :
    ∃ i l, i ≠ l ∧ parent x i j = share (min m N) (∑ k, R j k) r ∧
      parent x l j = share (min m N) (∑ k, R j k) r := by
  obtain ⟨i, hi⟩ := (h.above j).2
  have hpos : 0 < parent x i j := lt_of_lt_of_eq hp hi.symm
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hkpos : 0 < x i j k := lt_of_le_of_ne (h.nonneg i j k) (Ne.symm hk)
  have hR : 0 < R j k := by
    refine lt_of_le_of_ne (h.common j k) ?_
    intro he
    have hle := (h.below j k).1 i
    rw [← he, share, mul_zero, zero_div] at hle
    exact hkpos.not_le hle
  obtain ⟨l, hl, hz⟩ := h.avoid j k hR
  exact ⟨i, l, fun hil => hk (hil.symm ▸ hz), hi, hl⟩

/-- Double counting maximizing mass works even when m ≤ N and some parents vanish. -/
theorem Levels.two_per_parent (h : Levels r x R) (hm : 0 < m) : 2 * N ≤ m := by
  have hbound (j : Fin N) :
      2 * share (min m N) (∑ k, R j k) r ≤ ∑ i, parent x i j := by
    by_cases hp : 0 < share (min m N) (∑ k, R j k) r
    · obtain ⟨i, l, hne, hi, hl⟩ := h.two_maximizers j hp
      have hs := sum_le_sum_of_subset_of_nonneg (f := fun a => parent x a j)
        (subset_univ ({i, l} : Finset (Fin m))) (fun a _ _ => h.parent_nonneg a j)
      rwa [sum_pair hne, hi, hl, ← two_mul] at hs
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos two_pos.le (le_of_not_gt hp))
        (sum_nonneg fun i _ => h.parent_nonneg i j)
  have hs := sum_le_sum (s := univ) (fun j _ => hbound j)
  rw [← mul_sum, h.sum_above, sum_comm] at hs
  simp only [h.row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have : 2 * min m N ≤ m := by exact_mod_cast hs
  omega

theorem Levels.above_one (h : Levels r x R) (hm : 0 < m) (j : Fin N) :
    share (min m N) (∑ k, R j k) r = 1 := by
  have hle (a : Fin N) (_ : a ∈ univ) : share (min m N) (∑ k, R a k) r ≤ 1 := by
    obtain ⟨i, hi⟩ := (h.above a).2
    rw [← hi, ← h.row i]
    exact single_le_sum (f := parent x i) (fun l _ => h.parent_nonneg i l) (mem_univ _)
  have ht := h.two_per_parent hm
  refine (sum_eq_sum_iff_of_le hle).mp ?_ j (mem_univ j)
  rw [h.sum_above, min_eq_right (by omega : N ≤ m)]
  simp

theorem Levels.full_rows (h : Levels r x R) (hm : 0 < m) (j : Fin N) :
    2 ≤ (fullRows (parent x) j).card := by
  have h1 := h.above_one hm j
  apply full_pair.mpr
  obtain ⟨i, l, hne, hi, hl⟩ := h.two_maximizers j (by rw [h1]; exact zero_lt_one)
  exact ⟨i, l, hne, hi.trans h1, hl.trans h1⟩

/-- Saturation of the last level forces its total residual to equal its maximum
cell by cell, including children with zero common mass. -/
theorem Masses.child_total (h : Masses r x R) (hm : m ≤ b * N) (j : Fin N) (k : Fin b) :
    ∑ i, x i j k = share m (R j k) r := by
  have le (a : Fin N) (c : Fin b) : share m (R a c) r ≤ ∑ i, x i a c := by
    obtain ⟨i, hi⟩ := (h.below a c).2
    rw [min_eq_left hm] at hi
    rw [← hi]
    exact single_le_sum (f := fun l => x l a c) (fun l _ => h.nonneg l a c) (mem_univ i)
  have he : ∑ a, ∑ c, share m (R a c) r = ∑ a, ∑ c, ∑ i, x i a c := calc
    _ = (m : ℝ) := by simpa only [min_eq_left hm] using h.sum_below
    _ = ∑ i, ∑ a, parent x i a := by simp [h.row]
    _ = ∑ a, ∑ i, parent x i a := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm
  have hj := (sum_eq_sum_iff_of_le (fun a _ => sum_le_sum (fun c _ => le a c))).mp
    he j (mem_univ j)
  exact ((sum_eq_sum_iff_of_le (fun c _ => le j c)).mp hj k (mem_univ k)).symm

private theorem peak_alone {f : Fin m → ℝ} (hn : ∀ i, 0 ≤ f i)
    {v : ℝ} (hp : Peak f v) (hs : ∑ i, f i = v) :
    (univ.filter fun i => 0 < f i).card ≤ 1 := by
  obtain ⟨i, hi⟩ := hp.2
  refine le_trans (card_le_card (t := {i}) ?_) (card_singleton _).le
  intro l hl
  apply mem_singleton.mpr
  by_contra hne
  have hu := sum_le_sum_of_subset_of_nonneg (f := f)
    (subset_univ ({l, i} : Finset (Fin m))) (fun a _ _ => hn a)
  rw [sum_pair hne, hi, hs] at hu
  exact (not_le_of_gt (mem_filter.mp hl).2) (le_of_add_le_add_right (hu.trans_eq (zero_add _).symm))

theorem Masses.no_sharing (h : Masses r x R) (hm : m ≤ b * N) (j : Fin N) (k : Fin b) :
    (univ.filter fun i => 0 < x i j k).card ≤ 1 := by
  apply peak_alone (fun i => h.nonneg i j k) (h.below j k)
  rw [min_eq_left hm, h.child_total hm]

theorem Masses.support_cap (h : Masses r x R) (hm : m ≤ b * N) (j : Fin N) :
    (positiveRows (parent x) j).card ≤ b := by
  let S (k : Fin b) := univ.filter fun i => 0 < x i j k
  have hu : positiveRows (parent x) j ⊆ univ.biUnion S := by
    intro i hi
    have hp : 0 < parent x i j := (mem_filter.mp hi).2
    obtain ⟨k, hk, hkx⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_univ i,
      lt_of_le_of_ne (h.nonneg i j k) (Ne.symm hkx)⟩⟩
  calc
    _ ≤ (univ.biUnion S).card := card_le_card hu
    _ ≤ ∑ k, (S k).card := card_biUnion_le
    _ ≤ ∑ _k : Fin b, 1 := sum_le_sum (fun k _ => h.no_sharing hm j k)
    _ = b := by simp

theorem Levels.to_transport (h : Levels r x R) (hN : 0 < N) (hp : 0 < m)
    (hm : m ≤ b * N) : Transport (parent x) := by
  refine ⟨h.parent_nonneg, h.row, ?_⟩
  intro j
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have ha := h.above_one hp j
  have hcount := h.two_per_parent hp
  rw [min_eq_right (by omega : N ≤ m), share, div_eq_iff h.positive.ne', one_mul] at ha
  calc
    _ = ∑ k, ∑ i, x i j k := sum_comm
    _ = share m (∑ k, R j k) r := by simp_rw [h.child_total hm, sum_share]
    _ = (m : ℝ) / N := by
      rw [share, div_eq_div_iff h.positive.ne' hn, ← ha]
      ac_rfl

theorem Levels.to_feasible (h : Levels r x R) (hN : 0 < N) (hp : 0 < m)
    (hm : m ≤ b * N) : Feasible m N b 2 :=
  ⟨parent x, h.to_transport hN hp hm, h.support_cap hm, h.full_rows hp⟩

/-- Give every positive entry in a column its own child. An unused child has
no residual at all. The index in the last conjunct may then be arbitrary. -/
theorem route_entries {A : Table m N} (hm : 0 < m) (h : Transport A)
    (cap : ∀ j, (positiveRows A j).card ≤ b) :
    ∃ x : Residual m N b, parent x = A ∧ (∀ i j k, 0 ≤ x i j k) ∧
      ∀ j k, ∃ i, ∀ l, l ≠ i → x l j k = 0 := by
  have emb (j : Fin N) : Nonempty (↥(positiveRows A j) ↪ Fin b) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using cap j
  let e (j : Fin N) := Classical.choice (emb j)
  let x : Residual m N b := fun i j k =>
    if hi : i ∈ positiveRows A j then
      if e j ⟨i, hi⟩ = k then A i j else 0
    else 0
  refine ⟨x, ?_, ?_, ?_⟩
  · funext i j
    by_cases hi : i ∈ positiveRows A j
    · simp [parent, x, hi]
    · have hz : A i j = 0 := le_antisymm (le_of_not_gt fun hp =>
        hi (mem_filter.mpr ⟨mem_univ _, hp⟩)) (h.nonneg i j)
      simp [parent, x, hi, hz]
  · intro i j k
    dsimp only [x]
    split
    · split
      · exact h.nonneg i j
      · exact le_rfl
    · exact le_rfl
  · intro j k
    by_cases hk : ∃ a, e j a = k
    · obtain ⟨a, ha⟩ := hk
      refine ⟨a.val, ?_⟩
      intro l hne
      dsimp only [x]
      split
      next hl =>
        apply if_neg
        intro he
        exact hne (congrArg Subtype.val ((e j).injective (he.trans ha.symm)))
      · rfl
    · refine ⟨⟨0, hm⟩, ?_⟩
      intro l _
      dsimp only [x]
      split
      · exact if_neg (fun he => hk ⟨_, he⟩)
      · rfl

/-- Reverse the two-level reduction. Common mass is proportional to the
residual placed in each child. No choice of positive common mass is required
at an unused child. -/
theorem Feasible.to_levels (h : Feasible m N b 2) (hN : 0 < N) (hm : m ≤ b * N)
    (hr : 0 < r) : HasLevels m N b r := by
  have h2 := ((two_full_iff hN).mp h).1
  have hp : 0 < m := by omega
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmp : (0 : ℝ) < m := by exact_mod_cast hp
  obtain ⟨A, ha, cap, quota⟩ := h
  obtain ⟨x, par, hx, owner⟩ := route_entries hp ha cap
  let R : Table N b := fun j k => r * (∑ i, x i j k) / m
  have common_parent (j : Fin N) : ∑ k, R j k = r / N := calc
    _ = r * (∑ i, parent x i j) / m := by
      dsimp only [R, parent]
      rw [← sum_div, ← mul_sum, sum_comm]
    _ = _ := by rw [par, ha.col]; field_simp; ac_rfl
  have above (j : Fin N) : share (min m N) (∑ k, R j k) r = 1 := by
    rw [min_eq_right (by omega : N ≤ m), common_parent, share]
    field_simp
  have below (j : Fin N) (k : Fin b) :
      share (min m (b * N)) (R j k) r = ∑ i, x i j k := by
    rw [min_eq_left hm, share]
    dsimp only [R]
    field_simp
  refine ⟨x, R, ⟨hr, ?_, ?_, hx, ?_, ?_, ?_⟩, ?_⟩
  · intro j k
    exact div_nonneg (mul_nonneg hr.le (sum_nonneg (fun i _ => hx i j k))) hmp.le
  · simp_rw [common_parent]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [par]
    exact ha.row
  · intro j
    rw [above, par]
    obtain ⟨i, _, _, hi, _⟩ := full_pair.mp (quota j)
    refine ⟨fun l => ?_, i, hi⟩
    exact (single_le_sum (f := A l) (fun a _ => ha.nonneg l a) (mem_univ j)).trans_eq (ha.row l)
  · intro j k
    rw [below]
    obtain ⟨a, ho⟩ := owner j k
    refine ⟨fun l => single_le_sum (f := fun i => x i j k)
      (fun i _ => hx i j k) (mem_univ l), a, ?_⟩
    exact (sum_eq_single a (fun i _ hi => ho i hi) (by simp)).symm
  · intro j k _
    rw [above, par]
    obtain ⟨i, l, hne, hi, hl⟩ := full_pair.mp (quota j)
    obtain ⟨a, ho⟩ := owner j k
    by_cases he : i = a
    · exact ⟨l, hl, ho l (fun hh => hne (he.trans hh.symm))⟩
    · exact ⟨i, hi, ho i he⟩

theorem levels_iff_feasible (hN : 0 < N) (hp : 0 < m) (hm : m ≤ b * N) (hr : 0 < r) :
    HasLevels m N b r ↔ Feasible m N b 2 := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h.to_feasible hN hp hm
  · exact fun h => h.to_levels hN hm hr

/-- At and above the last width the children may receive duplicate inputs.
Their common masses remain uniform, irrespective of the multiplicities. -/
theorem wide_levels (hN : 0 < N) (hb : 2 ≤ b) (hm : b * N ≤ m) (hr : 0 < r) :
    HasLevels m N b r := by
  have hb' : 0 < b := by omega
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hnm : N ≤ m := (by simpa using Nat.mul_le_mul_right N hb' : N ≤ b * N).trans hm
  letI : Nonempty (Fin N × Fin b) := ⟨⟨⟨0, hN⟩, ⟨0, hb'⟩⟩⟩
  obtain ⟨g⟩ : Nonempty ((Fin N × Fin b) ↪ Fin m) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Nat.mul_comm] using hm
  let f := Function.invFun g
  have inv : ∀ a, f (g a) = a := Function.leftInverse_invFun g.injective
  let x : Residual m N b := fun i j k => if f i = (j, k) then 1 else 0
  let R : Table N b := fun _ _ => r / ((b : ℝ) * N)
  have par (i : Fin m) (j : Fin N) : parent x i j = if (f i).1 = j then 1 else 0 := by
    simp only [parent, x, Prod.ext_iff]
    by_cases he : (f i).1 = j <;> simp [he]
  have common_parent (j : Fin N) : ∑ k, R j k = r / N := by
    dsimp only [R]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ac_rfl
  have above (j : Fin N) : share (min m N) (∑ k, R j k) r = 1 := by
    rw [min_eq_right hnm, common_parent j, share]
    field_simp
  have below (j : Fin N) (k : Fin b) :
      share (min m (b * N)) (R j k) r = 1 := by
    rw [min_eq_right hm, share]
    dsimp only [R]
    push_cast
    field_simp
  refine ⟨x, R, ⟨hr, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro _j _k
    exact div_nonneg hr.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · rw [sum_congr (s₁ := univ) rfl (fun j _ => common_parent j)]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro i j k
    dsimp only [x]
    split <;> simp
  · intro i
    simp [par]
  · intro j
    rw [above j]
    refine ⟨fun i => ?_, g (j, ⟨0, hb'⟩), ?_⟩
    · simp only [par]; split <;> simp
    · simp [par, inv]
  · intro j k
    rw [below j k]
    refine ⟨fun i => ?_, g (j, k), ?_⟩
    · dsimp only [x]; split <;> simp
    · simp [x, inv]
  · intro j k _
    obtain ⟨l, hl⟩ : ∃ l : Fin b, l ≠ k := by
      by_cases he : k.val = 0
      · exact ⟨⟨1, hb⟩, fun eq => by have := congrArg Fin.val eq; simp [he] at this⟩
      · exact ⟨⟨0, hb'⟩, fun eq => he (congrArg Fin.val eq.symm)⟩
    exact ⟨g (j, l), by simp [par, inv, above j], by simp [x, inv, hl]⟩

/-- Formula (5) for the feasibility of the two finite levels only. -/
theorem levels_iff (hN : 0 < N) (hb : 2 ≤ b) (hp : 0 < m) (hr : 0 < r) :
    HasLevels m N b r ↔
      b * N ≤ m ∨ (2 * N ≤ m ∧ m < b * N ∧ m + N - Nat.gcd m N ≤ b * N) := by
  by_cases hm : b * N ≤ m
  · exact iff_of_true (wide_levels hN hb hm hr) (.inl hm)
  · rw [levels_iff_feasible hN hp (le_of_not_ge hm) hr, two_full_iff hN]
    simp [hm, lt_of_not_ge hm]

/-- The cap in the matrix theorem really prevents extending that reduction
beyond the last width. -/
theorem above_width (hN : 0 < N) (hb : 2 ≤ b) (hm : b * N < m) (hr : 0 < r) :
    HasLevels m N b r ∧ ¬ Feasible m N b 2 := by
  refine ⟨wide_levels hN hb hm.le hr, ?_⟩
  rw [two_full_iff hN]
  have := Nat.le_of_dvd hN (Nat.gcd_dvd_right m N)
  omega

/-- Exact equality in the perfect-record transition bound on one positive edge.
U and V are common masses. e and d are the parent and child residual vectors. -/
theorem edge_min_iff {U V q A : ℝ} {e d : Fin m → ℝ} (hU : 0 < U) (hV : 0 < V)
    (hq : 0 < q) (he : ∀ i, 0 ≤ e i) (hd : ∀ i, 0 ≤ d i) (ha : Peak e A) :
    IsLeast (Set.range fun i => (V + q * d i) / (U + q * e i)) (V / (U + q * A)) ↔
      ∃ i, e i = A ∧ d i = 0 := by
  have den (i : Fin m) : 0 < U + q * e i :=
    add_pos_of_pos_of_nonneg hU (mul_nonneg hq.le (he i))
  have first (i : Fin m) : V / (U + q * A) ≤ V / (U + q * e i) :=
    div_le_div_of_nonneg_left hV.le (den i)
      (add_le_add_left (mul_le_mul_of_nonneg_left (ha.1 i) hq.le) _)
  have second (i : Fin m) : V / (U + q * e i) ≤ (V + q * d i) / (U + q * e i) :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hq.le (hd i))) (den i).le
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.1
    refine ⟨i, le_antisymm (ha.1 i) ?_, le_antisymm ?_ (hd i)⟩
    · by_contra hne
      have hlt := div_lt_div_of_pos_left hV (den i)
        (add_lt_add_left (mul_lt_mul_of_pos_left (lt_of_not_ge hne) hq) U)
      exact hlt.not_le ((second i).trans hi.le)
    · by_contra hne
      have hlt := div_lt_div_of_pos_right
        (lt_add_of_pos_right V (mul_pos hq (lt_of_not_ge hne))) (den i)
      exact hlt.not_le (hi.le.trans (first i))
  · rintro ⟨i, hi, hz⟩
    refine ⟨⟨i, by simp [hi, hz]⟩, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact (first l).trans (second l)

def Tight (q r : ℝ) (x : Residual m N b) (R : Table N b) : Prop :=
  ∀ j k, 0 < R j k →
    IsLeast (Set.range fun i => (R j k + q * x i j k) /
      ((∑ l, R j l) + q * parent x i j))
      (R j k / ((∑ l, R j l) + q * share (min m N) (∑ l, R j l) r))

theorem Masses.tight_iff {q : ℝ} (h : Masses r x R) (hq : 0 < q) :
    Tight q r x R ↔ Avoid r x R := by
  unfold Tight Avoid
  refine forall_congr' fun j => forall_congr' fun k => forall_congr' fun hk => ?_
  have hj : 0 < ∑ l, R j l := lt_of_lt_of_le hk
    (single_le_sum (f := R j) (fun l _ => h.common j l) (mem_univ k))
  exact edge_min_iff hj hk hq (fun i => h.parent_nonneg i j)
    (fun i => h.nonneg i j k) (h.above j)

/-- Version of (5) with actual transition minima in place of the witnesses (7). -/
theorem tight_levels_iff {q : ℝ} (hN : 0 < N) (hb : 2 ≤ b) (hp : 0 < m)
    (hr : 0 < r) (hq : 0 < q) :
    (∃ (x : Residual m N b) (R : Table N b), Masses r x R ∧ Tight q r x R) ↔
      b * N ≤ m ∨ (2 * N ≤ m ∧ m < b * N ∧ m + N - Nat.gcd m N ≤ b * N) := by
  rw [← levels_iff hN hb hp hr]
  constructor
  · rintro ⟨x, R, h, ht⟩
    exact ⟨x, R, h, (h.tight_iff hq).mp ht⟩
  · rintro ⟨x, R, h⟩
    exact ⟨x, R, h.toMasses, (h.tight_iff hq).mpr h.avoid⟩

/-- Removing (7) changes the result. With one input per parent, each residual
may use exactly one child. This satisfies every maximum in (6). No assignment
with these widths can also satisfy (7). -/
theorem diagonal_obstruction (hN : 0 < N) (hb : 0 < b) (hr : 0 < r) :
    (∃ (x : Residual N N b) (R : Table N b), Masses r x R) ∧ ¬ HasLevels N N b r := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hnw : N ≤ b * N := by simpa using Nat.mul_le_mul_right N hb
  let c : Fin b := ⟨0, hb⟩
  let x : Residual N N b := fun i j k => if k = c then (if i = j then 1 else 0) else 0
  let R : Table N b := fun _ k => if k = c then r / N else 0
  have par (i j : Fin N) : parent x i j = if i = j then 1 else 0 := by
    simp [parent, x]
  have hunit : share N (r / N) r = 1 := by
    rw [share]
    field_simp
  have pk (j : Fin N) : Peak (fun i => if i = j then 1 else 0) 1 := by
    refine ⟨fun i => ?_, j, by simp⟩
    by_cases he : i = j <;> simp [he]
  constructor
  · refine ⟨x, R, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ k
      dsimp only [R]
      split
      · exact div_nonneg hr.le (Nat.cast_nonneg _)
      · exact le_rfl
    · simp [R, nsmul_eq_mul]
      field_simp
    · intro i j k
      dsimp only [x]
      split
      · split <;> simp
      · exact le_rfl
    · intro i
      simp [par]
    · intro j
      simpa [par, R, hunit] using pk j
    · intro j k
      by_cases he : k = c
      · simpa [x, R, he, min_eq_left hnw, hunit] using pk j
      · refine ⟨fun i => ?_, j, ?_⟩ <;> simp [x, R, he, share]
  · rintro ⟨_, _, h⟩
    have := h.two_per_parent hN
    omega

end TwoLevels

#print axioms support_of_expansion
#print axioms Transport.support_lower
#print axioms grid_transport
#print axioms grid_support
#print axioms padded_feasible
#print axioms empty_grid
#print axioms feasible_iff
#print axioms two_full_iff
#print axioms seven
#print axioms eight
#print axioms nine
#print axioms Levels.two_maximizers
#print axioms Levels.two_per_parent
#print axioms Levels.full_rows
#print axioms Masses.no_sharing
#print axioms Levels.to_feasible
#print axioms Feasible.to_levels
#print axioms levels_iff_feasible
#print axioms wide_levels
#print axioms levels_iff
#print axioms above_width
#print axioms edge_min_iff
#print axioms tight_levels_iff
#print axioms diagonal_obstruction

end
end Zen.Allocation
