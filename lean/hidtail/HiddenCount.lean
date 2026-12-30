import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
noncomputable section
namespace HiddenCount

/-! Finite uniform averages and the hidden count in a random permutation.
A permutation maps sites to ranks counted from the last position, starting at zero.
The same order is used at every cutoff. -/

section Uniform

variable {Ω ι : Type} [Fintype Ω]

def avg (X : Ω → ℝ) : ℝ := (∑ ω, X ω) / Fintype.card Ω

theorem avg_const [Nonempty Ω] (a : ℝ) : avg (fun _ : Ω => a) = a := by
  have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hp.ne'

theorem avg_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : avg X ≤ avg Y :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

theorem avg_add (X Y : Ω → ℝ) :
    avg (fun ω => X ω + Y ω) = avg X + avg Y := by
  rw [avg, sum_add_distrib, add_div]
  rfl

theorem avg_sub (X Y : Ω → ℝ) :
    avg (fun ω => X ω - Y ω) = avg X - avg Y := by
  rw [avg, sum_sub_distrib, sub_div]
  rfl

theorem avg_mul (a : ℝ) (X : Ω → ℝ) :
    avg (fun ω => a * X ω) = a * avg X := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_sum (s : Finset ι) (X : Ω → ι → ℝ) :
    avg (fun ω => ∑ i ∈ s, X ω i) = ∑ i ∈ s, avg (fun ω => X ω i) := by
  simp only [avg]
  rw [sum_comm, sum_div]

def variance (X : Ω → ℝ) : ℝ := avg fun ω => (X ω - avg X) ^ 2

theorem variance_eq [Nonempty Ω] (X : Ω → ℝ) :
    variance X = avg (fun ω => X ω * X ω) - avg X ^ 2 := by
  have he : (fun ω => (X ω - avg X) ^ 2) =
      fun ω => X ω * X ω - (2 * avg X) * X ω + avg X ^ 2 := by
    funext ω
    ring
  rw [variance, he, avg_add, avg_const, avg_sub, avg_mul]
  ring

end Uniform

abbrev OrderOf (m : ℕ) := Equiv.Perm (Fin m)

variable {m j : ℕ}

/-- Whether site i lies in the j unseen ranks. -/
def hit (j : ℕ) (p : OrderOf m) (i : Fin m) : ℝ := if (p i).val < j then 1 else 0

def count (s : Finset (Fin m)) (j : ℕ) (p : OrderOf m) : ℝ := ∑ i ∈ s, hit j p i

theorem count_eq_card (s : Finset (Fin m)) (j : ℕ) (p : OrderOf m) :
    count s j p = ((s.filter fun i => (p i).val < j).card : ℝ) := by
  exact sum_boole _ _

theorem count_univ (hj : j ≤ m) (p : OrderOf m) : count univ j p = j := by
  rw [count_eq_card]
  congr 1
  refine Eq.trans ?_ (card_range j)
  refine card_bij (fun i _ => (p i).val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun i _ k _ e => p.injective (Fin.ext e)) ?_
  intro b hb
  let y : Fin m := ⟨b, lt_of_lt_of_le (mem_range.mp hb) hj⟩
  refine ⟨p.symm y, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [p.apply_symm_apply]
    exact mem_range.mp hb
  · change (p (p.symm y)).val = b
    rw [p.apply_symm_apply]

theorem avg_relabel (e : OrderOf m) (X : OrderOf m → ℝ) :
    avg (fun p => X (p * e)) = avg X := by
  unfold avg
  exact congrArg (fun a : ℝ => a / Fintype.card (OrderOf m)) (Equiv.sum_comp (Equiv.mulRight e) X)

theorem hit_mean (hj : j ≤ m) (i : Fin m) :
    avg (fun p => hit j p i) = (j : ℝ) / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  apply (eq_div_iff hm.ne').mpr
  rw [mul_comm]
  calc
    _ = ∑ k : Fin m, avg (fun p => hit j p k) := by
      rw [sum_eq_card_nsmul (b := avg fun p => hit j p i) ?_, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      intro k _
      have he := avg_relabel (Equiv.swap i k) (fun p => hit j p i)
      simpa only [hit, Equiv.Perm.mul_apply, Equiv.swap_apply_left] using he
    _ = (j : ℝ) := by
      rw [← avg_sum univ (hit j)]
      change avg (count (univ : Finset (Fin m)) j) = _
      have e : count (univ : Finset (Fin m)) j = fun _ => (j : ℝ) := funext (count_univ hj)
      rw [e]
      exact avg_const _

theorem count_mean (s : Finset (Fin m)) (hj : j ≤ m) :
    avg (count s j) = (s.card : ℝ) * (j / (m : ℝ)) := by
  unfold count
  rw [avg_sum]
  simp only [hit_mean hj, sum_const, nsmul_eq_mul]


/-- A row sum of the second moment matrix, with its diagonal separated. -/
private theorem row_sum (s : Finset (Fin m)) (i : Fin m) (hi : i ∈ s) (hj : j ≤ m)
    (b : ℝ) (hb : ∀ k ∈ s, i ≠ k → avg (fun p => hit j p i * hit j p k) = b) :
    avg (fun p => hit j p i * count s j p) =
      ((s.card : ℝ) - 1) * b + j / (m : ℝ) := by
  have hs := card_pos.mpr (show s.Nonempty from ⟨i, hi⟩)
  have diag : (fun p => hit j p i * hit j p i) = fun p => hit j p i := by
    funext p
    unfold hit
    split <;> simp
  simp only [count, mul_sum]
  rw [avg_sum, ← sum_erase_add _ _ hi, diag, hit_mean hj,
    sum_eq_card_nsmul (b := b) (fun k hk =>
      hb k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm),
    card_erase_of_mem hi, nsmul_eq_mul, Nat.cast_sub hs, Nat.cast_one]

/-- Two distinct sites occupy two distinct ranks, sampled without replacement. -/
theorem pair_mean (hj : j ≤ m) {i k : Fin m} (hik : i ≠ k) :
    avg (fun p => hit j p i * hit j p k) =
      (j / (m : ℝ)) * (((j : ℝ) - 1) / (m - 1 : ℝ)) := by
  have hgt : 1 < m := by
    have hi := i.isLt
    have hk := k.isLt
    have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
    omega
  have hm : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hgt)
  have row := row_sum univ i (mem_univ _) hj (avg fun p => hit j p i * hit j p k)
    (by
      intro l _ hil
      have e := avg_relabel (Equiv.swap k l) (fun p => hit j p i * hit j p k)
      simpa only [hit, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hik hil,
        Equiv.swap_apply_left] using e)
  simp only [count_univ hj, card_univ, Fintype.card_fin, mul_comm (hit j _ i) (j : ℝ),
    avg_mul, hit_mean hj] at row
  rw [← mul_div_assoc]
  apply (eq_div_iff hm.ne').mpr
  linarith only [row]

theorem count_second (s : Finset (Fin m)) (hj : j ≤ m) :
    avg (fun p => count s j p * count s j p) =
      (s.card : ℝ) * (((s.card : ℝ) - 1) *
        ((j / (m : ℝ)) * (((j : ℝ) - 1) / (m - 1 : ℝ))) + j / (m : ℝ)) := by
  conv_lhs =>
    arg 1
    ext p
    lhs
    unfold count
  simp only [sum_mul]
  rw [avg_sum, sum_eq_card_nsmul (fun i hi =>
    row_sum s i hi hj _ (fun _ _ h => pair_mean hj h)), nsmul_eq_mul]

/-- Exact finite population correction. The singleton population has zero variance. -/
private theorem count_variance_large (s : Finset (Fin m)) (hm : 1 < m) (hj : j ≤ m) :
    variance (count s j) =
      avg (count s j) * (1 - j / (m : ℝ)) * (((m : ℝ) - s.card) / (m - 1 : ℝ)) := by
  have h1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  have h0 : (0 : ℝ) < m := by linarith
  rw [variance_eq, count_second s hj, count_mean s hj]
  field_simp [h1.ne', h0.ne']
  ring


theorem width_le (s : Finset (Fin m)) : s.card ≤ m := by
  simpa only [card_univ, Fintype.card_fin] using (card_le_univ s)

/-- Total division also gives the correct value zero when m is zero or one. -/
theorem count_variance (s : Finset (Fin m)) (hj : j ≤ m) :
    variance (count s j) =
      avg (count s j) * (1 - j / (m : ℝ)) * (((m : ℝ) - s.card) / (m - 1 : ℝ)) := by
  by_cases hm : 1 < m
  · exact count_variance_large s hm hj
  rw [variance_eq, count_second s hj, count_mean s hj]
  have hd := width_le s
  rcases (show j = 0 ∨ j = 1 by omega) with h|h
  · simp [h]
  · have he : m = 1 := by omega
    rcases (show s.card = 0 ∨ s.card = 1 by omega) with e|e <;> simp [h, he, e]

theorem variance_le_mean (s : Finset (Fin m)) (hj : j ≤ m) :
    variance (count s j) ≤ avg (count s j) := by
  rw [count_variance s hj, count_mean s hj]
  by_cases hd : s.card = 0
  · simp [hd]
  by_cases hm : 1 < m
  · have hm' : (1 : ℝ) < m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hd' : (1 : ℝ) ≤ s.card := by exact_mod_cast (show 1 ≤ s.card by omega)
    have hq : (j : ℝ) / m ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast hj)
    have hp : (0 : ℝ) ≤ (j : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm0.le
    have hμ := mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hp
    refine le_trans (mul_le_of_le_one_right (mul_nonneg hμ (sub_nonneg.mpr hq)) ?_)
      (mul_le_of_le_one_right hμ (by linarith))
    exact (div_le_one (sub_pos.mpr hm')).mpr (by linarith)
  · have hs := width_le s
    have he : m = 1 := by omega
    simp [he]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

section Tail

variable {Ω : Type} [Fintype Ω]

/-- Indicator of strict failure. Equality with the threshold is eligible. -/
def miss (X : Ω → ℝ) (h : ℝ) (ω : Ω) : ℝ := if h < X ω then 1 else 0

theorem chebyshev (X : Ω → ℝ) {h t : ℝ} (ht : 0 < t) (gap : avg X + t ≤ h) :
    avg (miss X h) ≤ variance X / t ^ 2 := by
  apply (le_div_iff (pow_pos ht 2)).mpr
  rw [mul_comm, ← avg_mul]
  apply avg_mono
  intro ω
  unfold miss
  split
  · rw [mul_one]
    have he : t ≤ X ω - avg X := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ X ω - avg X + t by linarith)]
  · rw [mul_zero]
    exact sq_nonneg _

/-- Convert an eligible cutoff into a lower bound, even when the cutoff
was selected from a grid on which all counts use the same random order. -/
theorem reward_lower [Nonempty Ω] (X Y : Ω → ℝ) (h : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hn : ∀ ω, 0 ≤ Y ω) (hw : ∀ ω, X ω ≤ h → a ≤ Y ω)
    (ht : avg (miss X h) ≤ b) : a - a * b ≤ avg Y := by
  calc
    _ ≤ a - a * avg (miss X h) := sub_le_sub_left (mul_le_mul_of_nonneg_left ht ha) _
    _ = avg (fun ω => a - a * miss X h ω) := by rw [avg_sub, avg_const, avg_mul]
    _ ≤ avg Y := by
      apply avg_mono
      intro ω
      unfold miss
      split
      · simpa using hn ω
      · simpa using hw ω (le_of_not_gt (by assumption))

end Tail

/-- The first eligible cutoff in decreasing order, with zero for an empty set.
The maximum counts scheduled suffix sites before charging verification reads. -/
def first (s : Finset (Fin m)) (grid : Finset ℕ) (h : ℕ) (p : OrderOf m) : ℕ :=
  (grid.filter fun k => count s k p ≤ h).sup id

def saved (s : Finset (Fin m)) (grid : Finset ℕ) (h : ℕ) (p : OrderOf m) : ℝ :=
  first s grid h p

theorem saved_ge {grid : Finset ℕ} {s : Finset (Fin m)} {h : ℕ} {p : OrderOf m}
    (hg : j ∈ grid) (he : count s j p ≤ h) : (j : ℝ) ≤ saved s grid h p := by
  have hn : j ≤ first s grid h p := le_sup (f := id) (mem_filter.mpr ⟨hg, he⟩)
  exact Nat.cast_le.mpr hn

theorem count_tail (s : Finset (Fin m)) (hj : j ≤ m) {h : ℕ} {t : ℝ}
    (ht : 0 < t) (gap : avg (count s j) + t ≤ h) :
    avg (miss (count s j) h) ≤ (s.card : ℝ) * (j / (m : ℝ)) / t ^ 2 := by
  refine (chebyshev _ ht gap).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  rw [← count_mean s hj]
  exact variance_le_mean s hj

theorem expected_saved (s : Finset (Fin m)) {grid : Finset ℕ}
    (hg : j ∈ grid) {h : ℕ} {b : ℝ} (ht : avg (miss (count s j) h) ≤ b) :
    (j : ℝ) - j * b ≤ avg (saved s grid h) :=
  reward_lower _ _ _ (Nat.cast_nonneg _) (fun p => Nat.cast_nonneg (first s grid h p))
    (fun _ he => saved_ge hg he) ht


section Grid

variable {A δ H L u : ℝ} {h : ℕ}

/-- The actual grid contains only positive cutoffs. The image removes duplicates. -/
def cutoffs (A δ H : ℝ) : Finset ℕ :=
  ((range (⌊A / δ⌋₊ + 1)).image fun k : ℕ => ⌊(k : ℝ) * (δ * H)⌋₊).erase 0

theorem grid_size : (cutoffs A δ H).card ≤ ⌊A / δ⌋₊ := by
  let g := (range (⌊A / δ⌋₊ + 1)).image fun k : ℕ => ⌊(k : ℝ) * (δ * H)⌋₊
  have hz : 0 ∈ g := mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos _), by simp⟩
  have hb : g.card ≤ ⌊A / δ⌋₊ + 1 := card_image_le.trans (le_of_eq (card_range _))
  change (g.erase 0).card ≤ _
  rw [card_erase_of_mem hz]
  omega

theorem grid_upper (hδ : 0 < δ) (hH : 0 ≤ H) (hj : j ∈ cutoffs A δ H) :
    (j : ℝ) ≤ A * H := by
  obtain ⟨k, hk, rfl⟩ := mem_image.mp (mem_erase.mp hj).2
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  have hk0 : k ≠ 0 := by
    intro he
    apply (mem_erase.mp hj).1
    simp [he]
  have hA : 0 ≤ A / δ := by
    by_contra! hn
    rw [Nat.floor_of_nonpos hn.le] at hk'
    exact hk0 (Nat.eq_zero_of_le_zero hk')
  have hkA := (le_div_iff hδ).mp ((Nat.cast_le.mpr hk').trans (Nat.floor_le hA))
  refine (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hδ.le hH))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hkA hH

/-- Round down to a grid point in two stages. Zero represents no usable point. -/
theorem grid_round (hδ : 0 < δ) (hH : 0 < H) (hu : 0 ≤ u) (hb : u ≤ A * H) :
    ∃ j : ℕ, (j = 0 ∨ j ∈ cutoffs A δ H) ∧ (j : ℝ) ≤ u ∧ u - (δ * H + 1) ≤ j := by
  let k := ⌊u / (δ * H)⌋₊
  have hD := mul_pos hδ hH
  have hk : k ≤ ⌊A / δ⌋₊ := by
    apply Nat.floor_mono
    rw [div_le_div_iff hD hδ]
    calc
      _ ≤ A * H * δ := mul_le_mul_of_nonneg_right hb hδ.le
      _ = _ := by ring
  have hku : (k : ℝ) * (δ * H) ≤ u :=
    (le_div_iff hD).mp (Nat.floor_le (div_nonneg hu hD.le))
  have huk : u < ((k : ℝ) + 1) * (δ * H) :=
    (div_lt_iff hD).mp (Nat.lt_floor_add_one _)
  let j := ⌊(k : ℝ) * (δ * H)⌋₊
  refine ⟨j, ?_, (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hD.le)).trans hku, ?_⟩
  · by_cases hz : j = 0
    · exact Or.inl hz
    · exact Or.inr (mem_erase.mpr ⟨hz, mem_image.mpr
        ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩⟩)
  · have hkj : (k : ℝ) * (δ * H) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith

/-- Conditions on the book's scales shared by the two choices of target.
Only scalar inequalities occur here, with no probabilistic hypotheses. -/
structure Scales (m : ℕ) (A δ H L : ℝ) (h : ℕ) : Prop where
  population : 0 < (m : ℝ)
  cap : 0 ≤ A
  step : 0 < δ
  small : 3 * δ ≤ 1
  scale : 0 < H
  logsize : 0 < L
  identity : H ^ 2 = m * L / 2
  fits : A * H ≤ m
  threshold : (1 - 2 * δ) * (L / 2) + δ * L / 2 ≤ h

/-- Uniform failure allowance for a single deterministic cutoff. -/
def tailCost (δ L : ℝ) : ℝ := 2 / (δ ^ 2 * L)

theorem grid_tail (r : Scales m A δ H L h) (s : Finset (Fin m)) (hj : j ≤ m)
    (budget : (s.card : ℝ) * j ≤ (1 - 2 * δ) * H ^ 2) :
    avg (miss (count s j) h) ≤ tailCost δ L := by
  have ht := half_pos (mul_pos r.step r.logsize)
  have he : (s.card : ℝ) * (j / (m : ℝ)) ≤ (1 - 2 * δ) * (L / 2) := by
    rw [← mul_div_assoc, div_le_iff r.population]
    rw [r.identity] at budget
    linarith only [budget]
  have hg : avg (count s j) + δ * L / 2 ≤ h := by
    rw [count_mean s hj]
    exact (add_le_add he (le_refl _)).trans r.threshold
  refine (count_tail s hj ht hg).trans ?_
  have hb : (s.card : ℝ) * (j / (m : ℝ)) ≤ L / 2 := by
    nlinarith only [he, mul_pos r.step r.logsize]
  refine (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans (le_of_eq ?_)
  unfold tailCost
  field_simp [r.step.ne', r.logsize.ne']
  ring

/-- The grid is fixed before the permutation. The witness j may depend on s.
This bound pays for a single failure event independent of the list length. -/
theorem grid_lower (r : Scales m A δ H L h) (s : Finset (Fin m))
    (hu : 0 ≤ u) (hub : u ≤ A * H) (budget : (s.card : ℝ) * u ≤ (1 - 2 * δ) * H ^ 2) :
    u - (δ * H + 1) - A * H * tailCost δ L ≤ avg (saved s (cutoffs A δ H) h) := by
  obtain ⟨j, hmem, hju, hjl⟩ := grid_round r.step r.scale hu hub
  have hjA := hju.trans hub
  have hjm : j ≤ m := Nat.cast_le.mp (hjA.trans r.fits)
  have ht := grid_tail r s hjm ((mul_le_mul_of_nonneg_left hju (Nat.cast_nonneg _)).trans budget)
  have hp : 0 ≤ tailCost δ L := div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) r.logsize.le)
  refine (sub_le_sub hjl (mul_le_mul_of_nonneg_right hjA hp)).trans ?_
  rcases hmem with rfl|hg
  · simp only [Nat.cast_zero, zero_mul, sub_zero]
    rw [← avg_const (Ω := OrderOf m) (0 : ℝ)]
    exact avg_mono fun p => Nat.cast_nonneg (first s _ h p)
  · exact expected_saved s hg ht


/-- The truncation at d = 0 implements the convention H²/0 = +∞ inside min. -/
def target (A H : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then A * H else min (A * H) (H ^ 2 / d)

theorem target_bounds (hA : 0 ≤ A) (hH : 0 ≤ H) (d : ℕ) :
    0 ≤ target A H d ∧ target A H d ≤ A * H ∧ (d : ℝ) * target A H d ≤ H ^ 2 := by
  have ha := mul_nonneg hA hH
  unfold target
  split
  next hz => simp [hz, ha, sq_nonneg]
  next hz =>
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hz
    refine ⟨le_min ha (div_nonneg (sq_nonneg _) hd.le), min_le_left _ _, ?_⟩
    rw [mul_comm]
    exact (le_div_iff hd).mp (min_le_right _ _)

/-- The positive part of the tangent lies below the cap-2 target. -/
theorem tangent_le (hH : 0 ≤ H) (d : ℕ) : max (2 * H - d) 0 ≤ target 2 H d := by
  apply max_le _ (target_bounds (by norm_num) hH d).1
  unfold target
  split
  next hz => simp [hz]
  next hz =>
    have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hz
    exact le_min (by linarith) ((le_div_iff hd).mpr (by nlinarith [sq_nonneg (H - d)]))

/-- Section 4, with explicit rounding and failure losses. -/
theorem linear_lower (r : Scales m 2 δ H L h) (s : Finset (Fin m)) :
    max (2 * H - s.card) 0 - (4 * δ * H + 1 + 2 * H * tailCost δ L)
      ≤ avg (saved s (cutoffs 2 δ H) h) := by
  let d : ℝ := s.card
  let u := max (2 * H - d - 3 * δ * H) 0
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hδH := mul_pos r.step r.scale
  have h0 : 0 ≤ u := le_max_right _ _
  have hA : u ≤ 2 * H := max_le (by linarith) (by linarith [r.scale])
  have hb : d * u ≤ (1 - 2 * δ) * H ^ 2 := by
    dsimp only [u]
    rcases le_total (2 * H - d - 3 * δ * H) 0 with hn|hp
    · rw [max_eq_right hn, mul_zero]
      exact mul_nonneg (by linarith [r.small]) (sq_nonneg _)
    · rw [max_eq_left hp]
      have he : 0 ≤ δ * (4 - 9 * δ) * H ^ 2 :=
        mul_nonneg (mul_nonneg r.step.le (by linarith [r.small])) (sq_nonneg _)
      linarith only [sq_nonneg (2 * d - (2 - 3 * δ) * H), he]
  refine le_trans ?_ (grid_lower r s h0 hA hb)
  have hma : max (2 * H - d) 0 ≤ u + 3 * δ * H :=
    max_le (by linarith [show 2 * H - d - 3 * δ * H ≤ u from le_max_left _ _])
      (by linarith)
  change max (2 * H - d) 0 - _ ≤ _
  linarith only [hma]

/-- Section 5, with a single error term for all widths, including zero. -/
theorem capped_lower (r : Scales m A δ H L h) (s : Finset (Fin m)) :
    target A H s.card - ((3 * A + 1) * δ * H + 1 + A * H * tailCost δ L)
      ≤ avg (saved s (cutoffs A δ H) h) := by
  obtain ⟨ht, hb, hd⟩ := target_bounds r.cap r.scale.le s.card
  have hp := sub_nonneg.mpr r.small
  let u := (1 - 3 * δ) * target A H s.card
  have hu : 0 ≤ u := mul_nonneg hp ht
  have huA : u ≤ A * H :=
    (mul_le_of_le_one_left ht (by linarith [r.step] : 1 - 3 * δ ≤ 1)).trans hb
  have hc : (s.card : ℝ) * u ≤ (1 - 2 * δ) * H ^ 2 := by
    dsimp only [u]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hd hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [r.step]) (sq_nonneg _))
  refine le_trans ?_ (grid_lower r s hu huA hc)
  dsimp only [u]
  linarith only [mul_le_mul_of_nonneg_left hb r.step.le]

end Grid


open Filter
open scoped Topology Real


section Schedule

def logSize (n : ℕ) : ℝ := Real.logb 2 n
def height (n : ℕ) : ℝ := √((n : ℝ) * logSize n / 2)
def stepSize (n : ℕ) : ℝ := (√(√(logSize n)))⁻¹
def threshold (n : ℕ) : ℕ := ⌊logSize n / 2 - 5 * Real.logb 2 (logSize n)⌋₊
def schedule (A : ℝ) (n : ℕ) : Finset ℕ := cutoffs A (stepSize n) (height n)

/-- A deliberately loose elementary logarithm estimate. -/
theorem log_le_root {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 4 * √x := by
  have he := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at he
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by norm_num at he; linarith
  have hr := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at hr
  apply (div_le_iff (show 0 < Real.log 2 by linarith)).mpr
  linarith only [hr, mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg x)]

private theorem sqrt_top : Tendsto Real.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b ^ 2)] with x hx
  exact (le_abs_self b).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hx)

theorem log_top : Tendsto logSize atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

theorem step_zero : Tendsto stepSize atTop (𝓝 0) :=
  (sqrt_top.comp (sqrt_top.comp log_top)).inv_tendsto_atTop

theorem root_le_height (hL : 2 ≤ logSize m) : √(m : ℝ) ≤ height m := by
  apply Real.sqrt_le_sqrt
  linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) m)]

theorem height_top : Tendsto height atTop atTop := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    sqrt_top.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hr.eventually (eventually_ge_atTop b), log_top.eventually
    (eventually_ge_atTop 2)] with n hb hn
  exact hb.trans (root_le_height hn)

theorem step_identity (hl : 0 < logSize m) : stepSize m ^ 2 * logSize m = √(logSize m) := by
  have hr := Real.sqrt_pos.mpr hl
  unfold stepSize
  rw [inv_pow, Real.sq_sqrt hr.le, inv_mul_eq_div, div_eq_iff hr.ne', ← sq, Real.sq_sqrt hl.le]

theorem threshold_gap (hl : 0 < logSize m) (hr : 42 ≤ √(√(logSize m))) :
    (1 - 2 * stepSize m) * (logSize m / 2) + stepSize m * logSize m / 2 ≤ threshold m := by
  let L := logSize m
  have hroot : 1 ≤ √L := by
    have he : √(√L) ^ 2 = √L := Real.sq_sqrt (Real.sqrt_nonneg _)
    nlinarith only [hr, he]
  have hid : stepSize m * L = √(√L) * √L := by
    have hp : 0 < √(√L) := by linarith only [hr]
    change (√(√L))⁻¹ * L = _
    rw [inv_mul_eq_div, div_eq_iff hp.ne', mul_right_comm, ← sq,
      Real.sq_sqrt (Real.sqrt_nonneg _), ← sq, Real.sq_sqrt hl.le]
  have hf : L / 2 - 5 * Real.logb 2 L < (threshold m : ℝ) + 1 := Nat.lt_floor_add_one _
  change (1 - 2 * stepSize m) * (L / 2) + stepSize m * L / 2 ≤ _
  have hb : Real.logb 2 L ≤ 4 * √L := log_le_root hl
  have hu : 42 * √L ≤ √(√L) * √L := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)
  linarith only [hf, hid, hu, hb, hroot]

theorem cap_fits {A : ℝ} (hm : 0 < (m : ℝ)) (hl : 0 < logSize m)
    (hr : 2 * A ^ 2 ≤ √(m : ℝ)) : A * height m ≤ m := by
  have hlb : logSize m ≤ 4 * √(m : ℝ) := log_le_root hm
  have he : height m ^ 2 = m * logSize m / 2 :=
    Real.sq_sqrt (half_pos (mul_pos hm hl)).le
  have hu : A ^ 2 * logSize m / 2 ≤ (m : ℝ) := by
    have hv := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (m : ℝ))
    linarith only [mul_le_mul_of_nonneg_left hlb (sq_nonneg A), hv, Real.sq_sqrt hm.le]
  have hb : (A * height m) ^ 2 ≤ (m : ℝ) ^ 2 := by
    rw [mul_pow, he]
    linarith only [mul_le_mul_of_nonneg_left hu hm.le]
  nlinarith only [hb, hm]

/-- No scale, rounding, or threshold assumption is needed eventually. -/
theorem scales_eventually {A : ℝ} (ha : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, Scales n A (stepSize n) (height n) (logSize n) (threshold n) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    sqrt_top.comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually (eventually_ge_atTop (2 * A ^ 2)),
    (sqrt_top.comp (sqrt_top.comp log_top)).eventually (eventually_ge_atTop 42),
    log_top.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hn hx hl hpos
  change 42 ≤ √(√(logSize n)) at hx
  have hm : 0 < (n : ℝ) := by exact_mod_cast hpos
  have hs : 0 < √(√(logSize n)) := by linarith
  have hp := half_pos (mul_pos hm hl)
  refine ⟨hm, ha, inv_pos.mpr hs, ?_, Real.sqrt_pos.mpr hp, hl, Real.sq_sqrt hp.le,
    cap_fits hm hl hn, threshold_gap hl hx⟩
  rw [stepSize, ← div_eq_mul_inv, div_le_iff hs]
  linarith


/-- The error in units of H, independent of the certificate and list. -/
def relativeLoss (a b : ℝ) (n : ℕ) : ℝ :=
  a * stepSize n + 1 / height n + b * (2 / √(logSize n))

theorem loss_zero (a b : ℝ) : Tendsto (relativeLoss a b) atTop (𝓝 0) := by
  have he := ((tendsto_const_nhds (x := a) |>.mul step_zero).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop height_top)).add
    ((tendsto_const_nhds (x := b)).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (sqrt_top.comp log_top)))
  simpa only [Function.comp_def, mul_zero, zero_add] using he

theorem small_loss (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      a * stepSize n * height n + 1 + b * height n * tailCost (stepSize n) (logSize n)
        ≤ η * height n := by
  filter_upwards [(loss_zero a b).eventually (gt_mem_nhds hη),
    log_top.eventually (eventually_gt_atTop 0),
    height_top.eventually (eventually_gt_atTop 0)] with n he hl hh
  change relativeLoss a b n < η at he
  rw [tailCost, step_identity hl]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he.le hh.le)
  rw [relativeLoss, add_mul, add_mul, div_mul_cancel₀ _ hh.ne']
  ring

/-- Uniform little-o statement for Section 4. The quantifier over all site
sets is inside the eventual assertion, after fixing the error tolerance. -/
theorem uniform_linear {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Finset (Fin n),
      max (2 * height n - s.card) 0 - η * height n ≤
        avg (saved s (schedule 2 n) (threshold n)) := by
  filter_upwards [scales_eventually (by norm_num : (0 : ℝ) ≤ 2),
    small_loss 4 2 hη] with n r he
  intro s
  exact (sub_le_sub_left he _).trans (linear_lower r s)

/-- Uniform little-o statement for Section 5. The cap is fixed as n grows. -/
theorem uniform_capped {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Finset (Fin n),
      target A (height n) s.card - η * height n ≤
        avg (saved s (schedule A n) (threshold n)) := by
  filter_upwards [scales_eventually hA, small_loss (3 * A + 1) A hη] with n r he
  intro s
  exact (sub_le_sub_left he _).trans (capped_lower r s)

end Schedule


section Accounting

/-! Numerical accounting for the right side of equation (4).
No distribution of trial histories or algorithmic exactness is built into these definitions. -/

variable {A : ℝ}

def trials (n : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ threshold n / (stepSize n ^ 2) ^ 2⌉₊

def extra (A : ℝ) (n : ℕ) : ℝ :=
  ((schedule A n).card : ℝ) *
    ((threshold n : ℝ) * trials n + stepSize n ^ 2 * (schedule A n).sup id)

theorem threshold_bounds
    (r : Scales m A (stepSize m) (height m) (logSize m) (threshold m))
    (hl : 2 ≤ logSize m) :
    (threshold m : ℝ) ≤ logSize m ∧
      (2 : ℝ) ^ threshold m ≤ √(m : ℝ) / logSize m ^ 5 := by
  have ht : 0 < (threshold m : ℝ) := by
    have hp : 0 < 1 - 2 * stepSize m := by linarith [r.small]
    exact lt_of_lt_of_le (add_pos (mul_pos hp (half_pos r.logsize))
      (half_pos (mul_pos r.step r.logsize))) r.threshold
  have hf : (threshold m : ℝ) ≤ logSize m / 2 - 5 * Real.logb 2 (logSize m) := by
    apply Nat.floor_le
    by_contra! hn
    rw [threshold, Nat.floor_of_nonpos hn.le, Nat.cast_zero] at ht
    exact lt_irrefl _ ht
  constructor
  · have hp : 0 ≤ Real.logb 2 (logSize m) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  · have h2 : (0 : ℝ) < 2 := by norm_num
    have hne : (2 : ℝ) ≠ 1 := by norm_num
    have he : (2 : ℝ) ^ (logSize m / 2) = √(m : ℝ) := by
      rw [show logSize m / 2 = logSize m * (1 / 2) by ring, Real.rpow_mul h2.le,
        logSize, Real.rpow_logb h2 hne r.population, Real.sqrt_eq_rpow]
    have hb : (2 : ℝ) ^ (5 * Real.logb 2 (logSize m)) = logSize m ^ 5 := by
      rw [show 5 * Real.logb 2 (logSize m) =
        Real.logb 2 (logSize m) * (↑(5 : ℕ) : ℝ) by norm_num; ring,
        Real.rpow_mul_natCast h2.le, Real.rpow_logb h2 hne r.logsize]
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hf).trans
      (le_of_eq (by rw [Real.rpow_sub h2, he, hb]))

theorem trials_le
    (r : Scales m A (stepSize m) (height m) (logSize m) (threshold m))
    (hl : 2 ≤ logSize m) : (trials m : ℝ) ≤ 2 * height m / logSize m ^ 2 := by
  have h1 : 1 ≤ logSize m := by linarith
  have he : (stepSize m ^ 2) ^ 2 = (logSize m)⁻¹ := by
    rw [stepSize, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt r.logsize.le]
  have hp := one_le_pow_of_one_le (by norm_num : (1 : ℝ) ≤ 2) (threshold m)
  have hu : 1 ≤ (2 : ℝ) ^ threshold m * logSize m := one_le_mul_of_one_le_of_one_le hp h1
  rw [trials, he, div_inv_eq_mul]
  calc
    _ ≤ 2 * ((2 : ℝ) ^ threshold m * logSize m) := by
      linarith only [hu, Nat.ceil_lt_add_one ((by norm_num : (0 : ℝ) ≤ 1).trans hu)]
    _ ≤ 2 * (√(m : ℝ) / logSize m ^ 5 * logSize m) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (threshold_bounds r hl).2 r.logsize.le) (by norm_num)
    _ = 2 * √(m : ℝ) / logSize m ^ 4 := by
      field_simp [r.logsize.ne']
      ring
    _ ≤ 2 * height m / logSize m ^ 2 := by
      have hb : logSize m ^ 2 ≤ logSize m ^ 4 := by
        rw [show 4 = 2 + 2 by rfl, pow_add]
        exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow_of_one_le h1 _)
      exact div_le_div (mul_nonneg (by norm_num) r.scale.le)
        (by linarith only [root_le_height hl]) (pow_pos r.logsize 2) hb

theorem max_cutoff_le
    (r : Scales m A (stepSize m) (height m) (logSize m) (threshold m)) :
    (((schedule A m).sup id : ℕ) : ℝ) ≤ A * height m := by
  have hn : (schedule A m).sup id ≤ ⌊A * height m⌋₊ := by
    apply Finset.sup_le
    intro j hj
    exact Nat.le_floor (grid_upper r.step r.scale.le hj)
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (mul_nonneg r.cap r.scale.le))


/-- Equation (4)'s verification allowance, including the ceiling and grid size. -/
theorem extra_le
    (r : Scales m A (stepSize m) (height m) (logSize m) (threshold m))
    (hl : 2 ≤ logSize m) :
    extra A m ≤ (2 * A + A ^ 2) * stepSize m * height m := by
  have hk : ((schedule A m).card : ℝ) ≤ A / stepSize m :=
    (Nat.cast_le.mpr grid_size).trans (Nat.floor_le (div_nonneg r.cap r.step.le))
  have hr : 1 ≤ √(logSize m) := by
    have hq := Real.sqrt_le_sqrt (show 1 ≤ logSize m by linarith)
    simpa using hq
  have he : 1 / logSize m ≤ stepSize m ^ 2 := by
    rw [div_le_iff r.logsize, step_identity r.logsize]
    exact hr
  have hw : (threshold m : ℝ) * trials m ≤ 2 * height m * stepSize m ^ 2 := by
    calc
      _ ≤ logSize m * (2 * height m / logSize m ^ 2) :=
        mul_le_mul (threshold_bounds r hl).1 (trials_le r hl) (Nat.cast_nonneg _) r.logsize.le
      _ = 2 * height m * (1 / logSize m) := by
        field_simp [r.logsize.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by linarith [r.scale])
  have hv := add_le_add hw (mul_le_mul_of_nonneg_left (max_cutoff_le r) (sq_nonneg (stepSize m)))
  unfold extra
  refine (mul_le_mul hk hv
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) (div_nonneg r.cap r.step.le)).trans ?_
  apply le_of_eq
  field_simp [r.step.ne']
  ring

/- A finite index type permits repeated certificates with different labels. -/
variable {ι : Type} [Fintype ι]

def credit (A : ℝ) (s : ι → Finset (Fin m)) (w : ι → ℝ) (p : OrderOf m) : ℝ :=
  ∑ i, w i * saved (s i) (schedule A m) (threshold m) p

theorem credit_mean (A : ℝ) (s : ι → Finset (Fin m)) (w : ι → ℝ) :
    avg (credit A s w) = ∑ i, w i * avg (saved (s i) (schedule A m) (threshold m)) := by
  unfold credit
  rw [avg_sum]
  simp only [avg_mul]

theorem credit_upper (s : ι → Finset (Fin m)) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (r : Scales m A (stepSize m) (height m) (logSize m) (threshold m)) :
    avg (credit A s w) ≤ A * height m := by
  rw [credit_mean]
  calc
    _ ≤ ∑ i, w i * (A * height m) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      refine le_trans ?_ (max_cutoff_le r)
      rw [← avg_const (Ω := OrderOf m) (↑((schedule A m).sup id : ℕ) : ℝ)]
      apply avg_mono
      intro p
      apply Nat.cast_le.mpr
      exact Finset.sup_le fun j hj => le_sup (f := id) (mem_filter.mp hj).1
    _ = _ := by rw [← sum_mul, hs, one_mul]

theorem credit_lower (A : ℝ) (s : ι → Finset (Fin m)) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (f : ℕ → ℝ) (e : ℝ)
    (hb : ∀ t : Finset (Fin m),
      f t.card - e ≤ avg (saved t (schedule A m) (threshold m))) :
    (∑ i, w i * f (s i).card) - e ≤ avg (credit A s w) := by
  rw [credit_mean]
  calc
    _ = ∑ i, w i * (f (s i).card - e) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
    _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb (s i)) (hw i))

/-- The numerical right hand side of (4) on a fixed order. -/
def bill (A : ℝ) (s : ι → Finset (Fin m)) (w : ι → ℝ) (p : OrderOf m) : ℝ :=
  (m : ℝ) - (1 - 2 * stepSize m ^ 2) * credit A s w p + extra A m

theorem bill_le (s : ι → Finset (Fin m)) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (r : Scales m A (stepSize m) (height m) (logSize m) (threshold m))
    (hl : 2 ≤ logSize m) :
    avg (bill A s w) ≤ (m : ℝ) - avg (credit A s w) +
      (4 * A + A ^ 2) * stepSize m * height m := by
  unfold bill
  rw [avg_add, avg_const, avg_sub, avg_const, avg_mul]
  have hδ : stepSize m ^ 2 ≤ stepSize m := by
    rw [sq]
    exact mul_le_of_le_one_left r.step.le (by linarith [r.small])
  have hcharge := mul_le_mul_of_nonneg_left (credit_upper s w hw hs r) (sq_nonneg (stepSize m))
  linarith only [hcharge, mul_le_mul_of_nonneg_right hδ (mul_nonneg r.cap r.scale.le),
    extra_le r hl]

end Accounting


/-- Uniform bound on the averaged numerical RHS of (4). Both the finite index
type and all matching weights can vary with the population size. -/
theorem uniform_bill_capped {A η : ℝ} (ha : 0 ≤ A) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (ι : Type) [Fintype ι] (s : ι → Finset (Fin n)) (w : ι → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
        avg (bill A s w) ≤ (n : ℝ) - (∑ i, w i * target A (height n) (s i).card) +
          η * height n := by
  have hz : Tendsto (fun n => (4 * A + A ^ 2) * stepSize n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 4 * A + A ^ 2)).mul step_zero
  filter_upwards [scales_eventually ha, log_top.eventually (eventually_ge_atTop 2),
    uniform_capped ha (half_pos hη), hz.eventually (gt_mem_nhds (half_pos hη))]
    with n r hl hc he
  intro ι inst s w hw hs
  have hp := credit_lower A s w hw hs (target A (height n)) (η / 2 * height n) hc
  change (4 * A + A ^ 2) * stepSize n < η / 2 at he
  linarith only [bill_le s w hw hs r hl, hp, mul_le_mul_of_nonneg_right he.le r.scale.le]

/-- Section 4's linear savings after all the numerical charges of (4). -/
theorem uniform_bill_linear {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (ι : Type) [Fintype ι] (s : ι → Finset (Fin n)) (w : ι → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
        avg (bill 2 s w) ≤ (n : ℝ) - (∑ i, w i * max (2 * height n - (s i).card) 0) +
          η * height n := by
  filter_upwards [uniform_bill_capped (by norm_num : (0 : ℝ) ≤ 2) hη] with n hb
  intro ι inst s w hw hs
  refine (hb ι s w hw hs).trans (add_le_add (sub_le_sub_left ?_ _) (le_refl _))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (tangent_le (Real.sqrt_nonneg _) (s i).card) (hw i)

section Quantifiers

/-- After seeing the order, choose the last h+1 sites. Their first eligible
cutoff can never exceed h, on any grid. -/
theorem late_sites (p : OrderOf m) (grid : Finset ℕ) {h : ℕ} (hh : h + 1 ≤ m) :
    ∃ s : Finset (Fin m), s.card = h + 1 ∧ saved s grid h p ≤ h := by
  let s := (univ : Finset (Fin m)).filter fun i => (p i).val < h + 1
  have hs : s.card = h + 1 := by
    have he := count_univ hh p
    rw [count_eq_card] at he
    exact Nat.cast_injective (R := ℝ) he
  refine ⟨s, hs, Nat.cast_le.mpr ?_⟩
  apply Finset.sup_le
  intro k hk
  change k ≤ h
  by_contra! hn
  have he : s.filter (fun i => (p i).val < k) = s := by
    apply filter_true_of_mem
    intro i hi
    exact lt_of_lt_of_le (mem_filter.mp hi).2 hn
  have hf : count s k p ≤ h := (mem_filter.mp hk).2
  rw [count_eq_card, he, hs] at hf
  exact (Nat.not_succ_le_self h) (Nat.cast_le.mp hf)

/-- The uniform expectation guarantee cannot be made simultaneous for one
realized order. Every order underserves some set by more than H compared
with the mean for that same set under fresh uniform orders. -/
theorem adaptive_gap :
    ∀ᶠ n : ℕ in atTop, ∀ p : OrderOf n, ∃ s : Finset (Fin n),
      s.card = threshold n + 1 ∧
      saved s (schedule 2 n) (threshold n) p + height n <
        avg (saved s (schedule 2 n) (threshold n)) := by
  filter_upwards [scales_eventually (by norm_num : (0 : ℝ) ≤ 2),
    log_top.eventually (eventually_ge_atTop 800),
    uniform_linear (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 1] with n r hl hu hn
  have hroot : 1 ≤ √(n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hh : 20 * √(n : ℝ) ≤ height n := by
    have hb : (20 * √(n : ℝ)) ^ 2 ≤ (height n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt r.population.le, r.identity]
      linarith only [mul_le_mul_of_nonneg_left hl r.population.le]
    nlinarith only [hb, r.scale]
  have he : ((threshold n + 1 : ℕ) : ℝ) ≤ height n / 4 := by
    rw [Nat.cast_add, Nat.cast_one]
    have hb : logSize n ≤ 4 * √(n : ℝ) := log_le_root r.population
    linarith only [(threshold_bounds r (by linarith only [hl])).1, hb, hroot, hh]
  have hm : threshold n + 1 ≤ n := Nat.cast_le.mp (he.trans
    (show height n / 4 ≤ (n : ℝ) by linarith only [r.fits, r.scale]))
  intro p
  obtain ⟨s, hs, hv⟩ := late_sites p (schedule 2 n) hm
  refine ⟨s, hs, ?_⟩
  have hb := (sub_le_sub_right (le_max_left (2 * height n - s.card) (0 : ℝ))
    (1 / 2 * height n)).trans (hu s)
  rw [hs] at hb
  rw [Nat.cast_add, Nat.cast_one] at hb he
  linarith only [hb, he, hv]

end Quantifiers

#print axioms adaptive_gap
#print axioms count_mean
#print axioms pair_mean
#print axioms count_variance
#print axioms variance_le_mean
#print axioms chebyshev
#print axioms count_tail
#print axioms expected_saved
#print axioms grid_lower
#print axioms linear_lower
#print axioms capped_lower
#print axioms scales_eventually
#print axioms uniform_linear
#print axioms uniform_capped
#print axioms extra_le
#print axioms uniform_bill_capped
#print axioms uniform_bill_linear

end HiddenCount
