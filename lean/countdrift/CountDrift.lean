import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

/-!
# Exact charges for a read rule on a uniform count layer

Histories store the newest bit first. A node records the private probability mass
that stops there with each answer and the mass that requests another fresh bit.
The same rule is used on every layer. All expectations below are finite sums.
-/

noncomputable section

namespace CountDrift

abbrev Word := List Bool

def ones : Word → ℕ
  | [] => 0
  | false :: w => ones w
  | true :: w => ones w + 1

theorem ones_le (w : Word) : ones w ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [ones, List.length_cons] <;> omega

def words : ℕ → Finset Word
  | 0 => {[]}
  | n + 1 => (words n).image (List.cons false) ∪ (words n).image (List.cons true)

@[simp] theorem mem_words {w : Word} {n : ℕ} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem sum_children (n : ℕ) (f : Word → ℝ) :
    ∑ w ∈ words (n+1), f w =
    ∑ w ∈ words n, (f (false :: w) + f (true :: w)) := by
  have hd : Disjoint ((words n).image (List.cons false))
      ((words n).image (List.cons true)) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨u, _, rfl⟩ := mem_image.mp hw
    simp at hw'
  rw [words, sum_union hd, sum_image, sum_image, sum_add_distrib] <;>
    intro x _ y _ h <;> exact (List.cons.inj h).2

variable {M k l j i m : ℕ}

/-- A specified prefix has one completion for each choice of the remaining ones. -/
def cyl (M k : ℕ) (w : Word) : ℝ :=
  if ones w ≤ k ∧ w.length ≤ M then
    ((M - w.length).choose (k - ones w) : ℝ) / (M.choose k : ℝ)
  else 0

theorem cyl_nonneg (M k : ℕ) (w : Word) : 0 ≤ cyl M k w := by
  unfold cyl
  split <;> positivity

theorem cyl_root (hk : k ≤ M) : cyl M k [] = 1 := by
  have hc : (0 : ℝ) < M.choose k := by exact_mod_cast Nat.choose_pos hk
  simp [cyl, ones, hc.ne']

theorem cyl_pos_iff (hk : k ≤ M) (w : Word) :
    0 < cyl M k w ↔ ones w ≤ k ∧ w.length ≤ M ∧ k - ones w ≤ M - w.length := by
  have hc : (0 : ℝ) < M.choose k := by exact_mod_cast Nat.choose_pos hk
  unfold cyl
  split
  · rename_i h
    rw [lt_div_iff hc, zero_mul]
    simp only [h.1, h.2, true_and]
    rw [Nat.cast_pos, Nat.pos_iff_ne_zero, ne_eq, Nat.choose_eq_zero_iff, not_lt]
  · rename_i h
    simp only [lt_self_iff_false, false_iff]
    omega

theorem cyl_terminal (w : Word) (hw : w.length = M) :
    cyl M k w = if ones w = k then 1 / (M.choose k : ℝ) else 0 := by
  by_cases h : ones w = k
  · simp [cyl, hw, h]
  by_cases hi : ones w ≤ k
  · have hzero : Nat.choose 0 (k - ones w) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [cyl, hw, hi, h, hzero]
  · simp [cyl, hw, hi, h]

theorem cyl_split (k : ℕ) (w : Word) (hw : w.length < M) :
    cyl M k (false :: w) + cyl M k (true :: w) = cyl M k w := by
  have hn : M - w.length = M - (w.length + 1) + 1 := by omega
  rcases lt_trichotomy (ones w) k with h | h | h
  · have hi : k - ones w = k - (ones w + 1) + 1 := by omega
    simp only [cyl, ones, List.length_cons, h.le, h, hw, hw.le, Nat.succ_le_iff,
      and_self, if_true]
    rw [hn, hi, Nat.choose_succ_succ', Nat.cast_add, add_div, add_comm]
  · simp [cyl, ones, h, hw.le, Nat.succ_le_of_lt hw]
  · simp [cyl, ones, h.not_le, show ¬ ones w + 1 ≤ k by omega]

def nextOne (M k j i : ℕ) : ℝ := ((k : ℝ) - i) / (M - (j : ℝ))

theorem cyl_one (k : ℕ) (w : Word) (hw : w.length < M) :
    cyl M k (true :: w) = cyl M k w * nextOne M k w.length (ones w) := by
  rcases lt_trichotomy (ones w) k with h | h | h
  · have hn : M - w.length = M - (w.length + 1) + 1 := by omega
    have hi : k - ones w = k - (ones w + 1) + 1 := by omega
    have hc : (M - w.length) * (M - (w.length + 1)).choose (k - (ones w + 1)) =
        (M - w.length).choose (k - ones w) * (k - ones w) := by
      rw [hn, hi]
      exact Nat.succ_mul_choose_eq _ _
    have hu := congrArg (fun a : ℕ => (a : ℝ)) hc
    simp only [Nat.cast_mul, Nat.cast_sub hw.le, Nat.cast_sub h.le] at hu
    have hn' : (0 : ℝ) < (M : ℝ) - w.length := sub_pos.mpr (by exact_mod_cast hw)
    simp only [cyl, ones, List.length_cons, h.le, h, hw, hw.le, Nat.succ_le_iff,
      and_self, if_true, nextOne]
    rw [← mul_div_assoc, eq_div_iff hn'.ne', div_mul_eq_mul_div,
      div_mul_eq_mul_div, mul_comm _ ((M : ℝ) - w.length), hu]
  · simp [cyl, ones, nextOne, h]
  · simp [cyl, ones, h.not_le, show ¬ ones w + 1 ≤ k by omega]

theorem cyl_zero (k : ℕ) (w : Word) (hw : w.length < M) :
    cyl M k (false :: w) = cyl M k w * (1 - nextOne M k w.length (ones w)) := by
  rw [mul_sub, mul_one, ← cyl_one k w hw, eq_sub_iff_add_eq]
  exact cyl_split k w hw

theorem layer_total (hk : k ≤ M) (hj : j ≤ M) :
    ∑ w ∈ words j, cyl M k w = 1 := by
  induction j with
  | zero => simpa [words] using cyl_root hk
  | succ j ih =>
    rw [sum_children, ← ih (by omega)]
    refine sum_congr rfl fun w hw => cyl_split k w ?_
    rw [mem_words.mp hw]
    exact hj

/-! ## The local calculation

Only the region i ≤ l+1 is used for R and D. In particular no division at
an exhausted one-supply is used to justify a conditional expectation.
-/

def R (M k l j i : ℕ) : ℝ :=
  ((l : ℝ) + 1 - i) * (M + 1 - (j : ℝ)) / (k + 1 - (i : ℝ))

def D (M k l j i : ℕ) : ℝ := R M k l 0 0 - R M k l j i

def rate (k l : ℕ) : ℝ := ((l : ℝ) + 1) / (k + 1 : ℝ)

@[simp] theorem R_hit (M k l j : ℕ) : R M k l j (l+1) = 0 := by
  simp [R]

@[simp] theorem D_root (M k l : ℕ) : D M k l 0 0 = 0 := sub_self _

theorem R_root (M k l : ℕ) : R M k l 0 0 = rate k l * (M + 1 : ℝ) := by
  simp only [R, rate, Nat.cast_zero, sub_zero]
  ring

private theorem gap_step (r n s : ℝ) (hn : 0 < n) (hs : 0 < s) :
    r * (n+1) / (s+1) =
      1 + ((1-s/n) * (r*n/(s+1)) + s/n * ((r-1)*n/s)) := by
  field_simp
  ring

theorem R_step (hl : l < k) (hj : j < M) (hi : i ≤ l) :
    R M k l j i = 1 +
      ((1 - nextOne M k j i) * R M k l (j+1) i +
        nextOne M k j i * R M k l (j+1) (i+1)) := by
  have hn : (0 : ℝ) < (M : ℝ) - j := sub_pos.mpr (by exact_mod_cast hj)
  have hs : (0 : ℝ) < (k : ℝ) - i := sub_pos.mpr (by exact_mod_cast (hi.trans_lt hl))
  unfold R nextOne
  push_cast
  rw [show (M : ℝ) + 1 - j = M - (j : ℝ) + 1 by ring,
      show (k : ℝ) + 1 - i = k - (i : ℝ) + 1 by ring,
      show (l : ℝ) + 1 - (i + 1 : ℝ) = l + 1 - (i : ℝ) - 1 by ring,
      add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  exact gap_step _ _ _ hn hs

theorem D_step (hl : l < k) (hj : j < M) (hi : i ≤ l) :
    (1 - nextOne M k j i) * D M k l (j+1) i +
      nextOne M k j i * D M k l (j+1) (i+1) = D M k l j i + 1 := by
  unfold D
  rw [R_step hl hj hi]
  ring

private theorem den_pos (hl : l < k) (hi : i ≤ l + 1) :
    0 < (k : ℝ) + 1 - i := by
  have : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by omega)
  linarith

theorem D_expand (M j : ℕ) (hl : l < k) (hi : i ≤ l + 1) :
    D M k l j i =
      i * ((k : ℝ) - l) * (M + 1 : ℝ) / (((k : ℝ)+1) * (k + 1 - (i : ℝ))) +
      ((l : ℝ) + 1 - i) * j / (k + 1 - (i : ℝ)) := by
  have hd := den_pos hl hi
  simp only [D, R, Nat.cast_zero, sub_zero]
  field_simp
  ring

/-- Rearrangement keeps the full depth term even when i is close to the threshold. -/
theorem D_remainder (M j : ℕ) (hl : l < k) (hi : i ≤ l + 1) :
    D M k l j i = rate k l * j +
      i * ((k : ℝ) - l) * (M + 1 - (j : ℝ)) / (((k : ℝ)+1) * (k + 1 - (i : ℝ))) := by
  have hd := den_pos hl hi
  simp only [D, R, rate, Nat.cast_zero, sub_zero]
  field_simp
  ring

theorem rate_nonneg (k l : ℕ) : 0 ≤ rate k l := by unfold rate; positivity

theorem D_lower (hl : l < k) (hj : j ≤ M) (hi : i ≤ l + 1) :
    rate k l * j ≤ D M k l j i := by
  rw [D_remainder M j hl hi, le_add_iff_nonneg_right]
  have hd := den_pos hl hi
  have hkl : 0 < (k : ℝ) - l := sub_pos.mpr (by exact_mod_cast hl)
  have hj' : (j : ℝ) ≤ M := by exact_mod_cast hj
  have hm : 0 < (M : ℝ) + 1 - j := by linarith
  positivity

theorem D_nonneg (hl : l < k) (hj : j ≤ M) (hi : i ≤ l + 1) :
    0 ≤ D M k l j i :=
  (mul_nonneg (rate_nonneg k l) (Nat.cast_nonneg j)).trans (D_lower hl hj hi)

theorem D_mono (hl : l < k) (hj : j < M) (hi : i ≤ l) :
    D M k l j i ≤ D M k l (j+1) i ∧ D M k l j i ≤ D M k l (j+1) (i+1) := by
  have hd := den_pos hl (show i ≤ l + 1 by omega)
  have hs : 0 < (k : ℝ) - i := sub_pos.mpr (by exact_mod_cast (hi.trans_lt hl))
  have ht : 0 < (M : ℝ) - j := sub_pos.mpr (by exact_mod_cast hj)
  have hli : (i : ℝ) ≤ l := by exact_mod_cast hi
  have hkl : 0 < (k : ℝ) - l := sub_pos.mpr (by exact_mod_cast hl)
  simp only [D, sub_le_sub_iff_left, R, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
  constructor
  · refine div_le_div_of_nonneg_right ?_ hd.le
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · rw [div_le_div_iff hs hd]
    nlinarith only [mul_pos ht hkl, mul_pos hs (show 0 < (l : ℝ) + 1 - i by linarith)]

/-! ## Stopping at the first (l+1)st one -/

/-- Keep the chronological prefix ending at the first hit, or all of w if no hit. -/
def cut (l : ℕ) : Word → Word
  | [] => []
  | b :: w => if ones w ≤ l then b :: w else cut l w

theorem cut_before (w : Word) (hi : ones w ≤ l) : cut l w = w := by
  cases w with
  | nil => rfl
  | cons b w =>
    have hu : ones w ≤ l := by cases b <;> simp only [ones] at hi <;> omega
    simp [cut, hu]

theorem ones_cut (l : ℕ) (w : Word) : ones (cut l w) = min (ones w) (l+1) := by
  induction w with
  | nil => simp [cut, ones]
  | cons b w ih =>
    rw [cut]
    split <;> cases b <;> simp only [ones, ih] <;> omega

theorem cut_le (l : ℕ) (w : Word) : (cut l w).length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [cut]; split <;> simp only [List.length_cons] <;> omega

def elapsed (l : ℕ) (w : Word) : ℝ := (cut l w).length

def charge (M k l : ℕ) (w : Word) : ℝ :=
  D M k l (cut l w).length (ones (cut l w))

def tick (l : ℕ) (w : Word) : ℝ := if ones w ≤ l then 1 else 0

theorem charge_hit (M k : ℕ) (w : Word) (hi : l < ones w) :
    charge M k l w = R M k l 0 0 := by
  simp [charge, D, ones_cut, min_eq_right (show l + 1 ≤ ones w from hi)]

/-- The factor applies even to the original stopping time T after a hit. -/
theorem charge_lower (hl : l < k) (w : Word) (hw : w.length ≤ M) :
    rate k l * w.length ≤ charge M k l w := by
  by_cases hi : ones w ≤ l
  · unfold charge
    rw [cut_before w hi]
    exact D_lower hl hw (by omega)
  · rw [charge_hit M k w (lt_of_not_ge hi), R_root]
    have hw' : (w.length : ℝ) ≤ M := by exact_mod_cast hw
    exact mul_le_mul_of_nonneg_left (by linarith) (rate_nonneg _ _)

def duration (m : ℕ) (w : Word) : ℝ := ((min w.length m : ℕ) : ℝ)

theorem short_charge (hl : l < k) (m : ℕ) (w : Word) (hw : w.length ≤ M) :
    rate k l * duration m w ≤ charge M k l w := by
  have h : duration m w ≤ (w.length : ℝ) := by
    unfold duration
    exact_mod_cast min_le_left w.length m
  exact (mul_le_mul_of_nonneg_left h (rate_nonneg _ _)).trans (charge_lower hl w hw)

/-- Unnormalized local drift. The weights include the probability of the parent,
so the equation is also meaningful on impossible histories. -/
def Drift (M k : ℕ) (f g : Word → ℝ) : Prop :=
  ∀ w : Word, w.length < M →
    cyl M k (false :: w) * f (false :: w) + cyl M k (true :: w) * f (true :: w) =
      cyl M k w * (f w + g w)

theorem charge_drift (M : ℕ) (hl : l < k) : Drift M k (charge M k l) (tick l) := by
  intro w hw
  by_cases hi : ones w ≤ l
  · rw [cyl_zero k w hw, cyl_one k w hw]
    simp only [charge, cut, hi, if_true, cut_before w hi, List.length_cons, ones, tick]
    rw [mul_assoc, mul_assoc, ← mul_add, D_step hl hw hi]
  · simp only [charge, cut, hi, if_false, tick, add_zero]
    rw [← add_mul, cyl_split k w hw]

theorem elapsed_drift (M k l : ℕ) : Drift M k (elapsed l) (tick l) := by
  intro w hw
  by_cases hi : ones w ≤ l
  · simp only [elapsed, cut, hi, if_true, cut_before w hi, List.length_cons, Nat.cast_add,
      Nat.cast_one, tick]
    rw [← add_mul, cyl_split k w hw]
  · simp only [elapsed, cut, hi, if_false, tick, add_zero]
    rw [← add_mul, cyl_split k w hw]

theorem time_drift (M k : ℕ) : Drift M k (fun w => w.length) (fun _ => 1) := by
  intro w hw
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
  rw [← add_mul, cyl_split k w hw]

/-! ## Conditional expected remaining time, derived from the prefix law -/

theorem extend_mean {f : Word → ℝ} (hf : Drift M k f (fun _ => 0))
    (w : Word) (n : ℕ) (hn : n + w.length ≤ M) :
    ∑ v ∈ words n, cyl M k (v ++ w) * f (v ++ w) = cyl M k w * f w := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [sum_children, ← ih (by omega)]
    refine sum_congr rfl fun v hv => ?_
    have h : (v ++ w).length < M := by
      rw [List.length_append, mem_words.mp hv]
      omega
    simpa only [List.cons_append, add_zero] using hf (v ++ w) h

theorem terminal_count (hk : k ≤ M) (w : Word) (hw : w.length = M)
    (hp : cyl M k w ≠ 0) : ones w = k := by
  obtain ⟨hi, _, hr⟩ := (cyl_pos_iff hk w).mp (lt_of_le_of_ne (cyl_nonneg _ _ _) (Ne.symm hp))
  omega

/-- Multiply the conditional expectation by the prefix mass first. This version
also holds when conditioning would entail division by zero. -/
theorem remaining_mass (hk : k ≤ M) (hl : l < k) (w : Word) (hw : w.length ≤ M) :
    ∑ v ∈ words (M - w.length), cyl M k (v ++ w) * (elapsed l (v ++ w) - elapsed l w) =
    cyl M k w * R M k l (cut l w).length (ones (cut l w)) := by
  let f : Word → ℝ := fun u => elapsed l u - charge M k l u + (R M k l 0 0 - elapsed l w)
  have hf : Drift M k f (fun _ => 0) := by
    intro u hu
    have h₁ := elapsed_drift M k l u hu
    have h₂ := charge_drift M hl u hu
    have h₃ := congrArg (fun x => x * (R M k l 0 0 - elapsed l w)) (cyl_split k u hu)
    dsimp only [f] at *
    linarith only [h₁, h₂, h₃]
  have he := extend_mean hf w (M - w.length) (by omega)
  have hf₀ : f w = R M k l (cut l w).length (ones (cut l w)) := by
    dsimp only [f, charge, D]
    ring
  rw [hf₀] at he
  rw [← he]
  refine sum_congr rfl fun v hv => ?_
  by_cases hp : cyl M k (v ++ w) = 0
  · rw [hp, zero_mul, zero_mul]
  have hlen : (v ++ w).length = M := by
    rw [List.length_append, mem_words.mp hv]
    omega
  have hi := terminal_count hk _ hlen hp
  dsimp only [f]
  rw [charge_hit M k (v ++ w) (by omega)]
  ring

/-- Conditional on a positive prefix that has not run past the hit, R is the
mean number of further draws to the first hit in the padded word. -/
theorem R_expected (hk : k ≤ M) (hl : l < k) (w : Word)
    (hp : 0 < cyl M k w) (hcut : cut l w = w) :
    ∑ v ∈ words (M - w.length), (cyl M k (v ++ w) / cyl M k w) *
      (elapsed l (v ++ w) - w.length) = R M k l w.length (ones w) := by
  have hw := ((cyl_pos_iff hk w).mp hp).2.1
  have he := remaining_mass hk hl w hw
  have htime : elapsed l w = w.length := by simp [elapsed, hcut]
  rw [htime, hcut] at he
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [he, mul_div_cancel_left₀ _ hp.ne']

/-! ## A common randomized rule on the finite tree

The masses are unconditional over the private tape for a *given* reply word.
They already incorporate survival of all earlier decisions. The same requesting
mass reaches either possible child before weighting by the reply probability.
-/

def incoming (read : Word → ℝ) : Word → ℝ
  | [] => 1
  | _ :: w => read w

structure Rule (M : ℕ) where
  yes : Word → ℝ
  no : Word → ℝ
  read : Word → ℝ
  yes_nonneg : ∀ w, 0 ≤ yes w
  no_nonneg : ∀ w, 0 ≤ no w
  read_nonneg : ∀ w, 0 ≤ read w
  split : ∀ w, yes w + no w + read w = incoming read w
  deadline : ∀ w : Word, w.length = M → read w = 0

/-- Integrate a payoff against a specified action (yes, no, or read). -/
def tally (M k : ℕ) (a f : Word → ℝ) : ℝ :=
  ∑ j ∈ range (M+1), ∑ w ∈ words j, a w * cyl M k w * f w

theorem tally_mono {a f g : Word → ℝ} (ha : ∀ w, 0 ≤ a w)
    (h : ∀ w : Word, w.length ≤ M → f w ≤ g w) :
    tally M k a f ≤ tally M k a g := by
  refine sum_le_sum fun j hj => sum_le_sum fun w hw => ?_
  have hw' : w.length ≤ M := by rw [mem_words.mp hw]; exact Nat.le_of_lt_succ (mem_range.mp hj)
  exact mul_le_mul_of_nonneg_left (h w hw') (mul_nonneg (ha w) (cyl_nonneg _ _ _))

theorem tally_scale (M k : ℕ) (a f : Word → ℝ) (c : ℝ) :
    tally M k a (fun w => c * f w) = c * tally M k a f := by
  simp only [tally, mul_sum, mul_left_comm c]

namespace Rule

variable (P : Rule M)

def expect (k : ℕ) (f : Word → ℝ) : ℝ :=
  tally M k P.yes f + tally M k P.no f

def success (k : ℕ) : ℝ := tally M k P.yes (fun _ => 1)

def cost (k : ℕ) : ℝ := P.expect k (fun w => w.length)

/-- Sum over incoming edges by parent instead of child. The boundary term at
depth M vanishes by the deadline, and the root contributes its unit mass. -/
theorem shift (f : Word → ℝ) :
    (∑ j ∈ range (M+1), ∑ w ∈ words j, incoming P.read w * f w) =
    f [] + ∑ j ∈ range (M+1), ∑ w ∈ words j,
      P.read w * (f (false :: w) + f (true :: w)) := by
  have hd : ∑ w ∈ words M, P.read w * (f (false :: w) + f (true :: w)) = 0 := by
    refine sum_eq_zero fun w hw => ?_
    rw [P.deadline w (mem_words.mp hw), zero_mul]
  rw [sum_range_succ', sum_range_succ, hd, add_zero, add_comm (f [])]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_children]
    simp only [incoming, mul_add]
  · simp [words, incoming]

/-- Finite optional stopping, with a separate weight for every binary history. -/
theorem telescope (hk : k ≤ M) {f g : Word → ℝ} (h : Drift M k f g) :
    P.expect k f = f [] + tally M k P.read g := by
  have hin :
      (∑ j ∈ range (M+1), ∑ w ∈ words j, incoming P.read w * (cyl M k w * f w)) =
      P.expect k f + tally M k P.read f := by
    simp only [expect, tally, ← P.split, add_mul, ← mul_assoc, sum_add_distrib]
  have hout :
      (∑ j ∈ range (M+1), ∑ w ∈ words j, P.read w *
        (cyl M k (false :: w) * f (false :: w) + cyl M k (true :: w) * f (true :: w))) =
      tally M k P.read f + tally M k P.read g := by
    simp only [tally, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => sum_congr rfl fun w hw => ?_
    have hw' : w.length ≤ M := by rw [mem_words.mp hw]; exact Nat.le_of_lt_succ (mem_range.mp hj)
    rcases hw'.eq_or_lt with he | hlt
    · simp [P.deadline w he]
    · rw [h w hlt, ← mul_assoc, mul_add]
  have he := P.shift (fun w => cyl M k w * f w)
  rw [hin, hout, cyl_root hk, one_mul] at he
  linarith only [he]

theorem total (hk : k ≤ M) : P.expect k (fun _ => 1) = 1 := by
  have h : Drift M k (fun _ => 1) (fun _ => 0) := by
    intro w hw
    simpa using cyl_split k w hw
  rw [P.telescope hk h]
  simp [tally]

theorem cost_eq_reads (hk : k ≤ M) : P.cost k = tally M k P.read (fun _ => 1) := by
  unfold cost
  rw [P.telescope hk (time_drift M k)]
  simp

theorem charge_eq_elapsed (hk : k ≤ M) (hl : l < k) :
    P.expect k (charge M k l) = P.expect k (elapsed l) := by
  rw [P.telescope hk (charge_drift M hl), P.telescope hk (elapsed_drift M k l)]
  simp [charge, elapsed, cut, ones]

theorem paid (hk : k ≤ M) (hl : l < k) :
    P.expect k (charge M k l) ≤ P.cost k := by
  rw [P.charge_eq_elapsed hk hl]
  have h : ∀ w : Word, w.length ≤ M → elapsed l w ≤ (w.length : ℝ) := by
    intro w _
    unfold elapsed
    exact_mod_cast cut_le l w
  exact add_le_add (tally_mono P.yes_nonneg h) (tally_mono P.no_nonneg h)

/-! ## What the zero layer forces -/

/-- Zero total success excludes every positive success mass on that layer,
including at the root and at the deadline. -/
theorem zero_at (hz : P.success l = 0) (w : Word) (hw : w.length ≤ M) :
    P.yes w * cyl M l w = 0 := by
  simp only [success, tally, mul_one] at hz
  have hnon : ∀ j ∈ range (M+1), 0 ≤ ∑ u ∈ words j, P.yes u * cyl M l u :=
    fun _ _ => sum_nonneg fun u _ => mul_nonneg (P.yes_nonneg u) (cyl_nonneg _ _ _)
  have h := (sum_eq_zero_iff_of_nonneg hnon).mp hz w.length (mem_range.mpr (by omega))
  exact (sum_eq_zero_iff_of_nonneg (fun u _ =>
    mul_nonneg (P.yes_nonneg u) (cyl_nonneg M l u))).mp h w (mem_words.mpr rfl)

theorem incompatible (hz : P.success l = 0) (w : Word) (hp : 0 < P.yes w) :
    cyl M l w = 0 := by
  by_cases hw : w.length ≤ M
  · exact (mul_eq_zero.mp (P.zero_at hz w hw)).resolve_left hp.ne'
  · simp [cyl, hw]

/-- Only leaves of positive joint mass on k have to pass the threshold. -/
theorem must_hit (hk : k ≤ M) (hl : l < k) (hz : P.success l = 0)
    (w : Word) (hp : 0 < P.yes w * cyl M k w) : l < ones w := by
  have hy := pos_of_mul_pos_left hp (cyl_nonneg _ _ _)
  have hc := pos_of_mul_pos_right hp (P.yes_nonneg w)
  obtain ⟨_, hw, hr⟩ := (cyl_pos_iff hk w).mp hc
  by_contra! hi
  have hx := (cyl_pos_iff (hl.le.trans hk) w).mpr ⟨hi, hw, by omega⟩
  exact hx.ne' (P.incompatible hz w hy)

theorem success_charge (hk : k ≤ M) (hl : l < k) (hz : P.success l = 0) :
    tally M k P.yes (charge M k l) = P.success k * R M k l 0 0 := by
  simp only [success, tally, mul_one, sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun w _ => ?_
  rcases (mul_nonneg (P.yes_nonneg w) (cyl_nonneg M k w)).eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul]
  · rw [charge_hit M k w (P.must_hit hk hl hz w hp)]

theorem failure_charge (m : ℕ) (hl : l < k) :
    rate k l * tally M k P.no (duration m) ≤ tally M k P.no (charge M k l) := by
  rw [← tally_scale]
  exact tally_mono P.no_nonneg (short_charge hl m)

theorem success_short (k m : ℕ) :
    tally M k P.yes (duration m) ≤ P.success k * m := by
  simp only [success, tally, mul_one, sum_mul]
  refine sum_le_sum fun j _ => sum_le_sum fun w _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (P.yes_nonneg w) (cyl_nonneg M k w))
  unfold duration
  exact_mod_cast min_le_right w.length m

/-- Exact contribution from successes, plus a lower bound charged only to failures. -/
theorem pay_failures (m : ℕ) (hk : k ≤ M) (hl : l < k) (hz : P.success l = 0) :
    P.success k * R M k l 0 0 + rate k l * tally M k P.no (duration m) ≤
      P.expect k (charge M k l) := by
  unfold expect
  rw [P.success_charge hk hl hz]
  exact add_le_add_left (P.failure_charge m hl) _

theorem pay_short (m : ℕ) (hk : k ≤ M) (hl : l < k) (hz : P.success l = 0) :
    P.success k * R M k l 0 0 +
      rate k l * (P.expect k (duration m) - P.success k * m) ≤ P.cost k := by
  have hf : P.expect k (duration m) - P.success k * m ≤ tally M k P.no (duration m) := by
    unfold expect
    linarith only [P.success_short k m]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hf (rate_nonneg k l)) _).trans
    ((P.pay_failures m hk hl hz).trans (P.paid hk hl))

/-- In the units of the manuscript, G k = b times the probability of success.
The lower bound uses no assumptions about the shape of G on other layers. -/
theorem pay_scaled (m : ℕ) (hk : k ≤ M) (hl : l < k) {b : ℝ} (hb : 0 < b)
    {G : ℕ → ℝ} (hz : G l = 0)
    (el : P.success l = G l / b) (ek : P.success k = G k / b) :
    G k * R M k l 0 0 + rate k l * (b * P.expect k (duration m) - m * G k) ≤
      b * P.cost k := by
  have h := mul_le_mul_of_nonneg_left (P.pay_short m hk hl (by rw [el, hz, zero_div])) hb.le
  have he : b * P.success k = G k := by rw [ek, mul_div_cancel₀ _ hb.ne']
  rw [← he]
  convert h using 1
  ring

/-- The exact slack in the stopped-charge argument consists of reads made
after the threshold was already reached. -/
theorem cost_split (hk : k ≤ M) (hl : l < k) (hz : P.success l = 0) :
    P.cost k = P.success k * R M k l 0 0 + tally M k P.no (charge M k l) +
      tally M k P.read (fun w => if l < ones w then 1 else 0) := by
  rw [← P.success_charge hk hl hz]
  change P.cost k = P.expect k (charge M k l) + _
  rw [P.cost_eq_reads hk, P.telescope hk (charge_drift M hl)]
  simp only [charge, cut, ones, List.length_nil, D_root, zero_add, tally, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun w _ => ?_
  by_cases h : ones w ≤ l
  · simp [tick, h, not_lt.mpr h]
  · simp [tick, h, lt_of_not_ge h]

theorem duration_eq_reads (hk : k ≤ M) (m : ℕ) :
    P.expect k (duration m) = tally M k P.read (fun w => if w.length < m then 1 else 0) := by
  have h : Drift M k (duration m) (fun w => if w.length < m then 1 else 0) := by
    intro w hw
    unfold duration
    rw [List.length_cons, List.length_cons, ← add_mul, cyl_split k w hw]
    by_cases h : w.length < m
    · simp only [if_pos h, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h),
        Nat.cast_succ]
    · have h' : m ≤ w.length + 1 := by omega
      simp only [if_neg h, min_eq_right (le_of_not_gt h), min_eq_right h', add_zero]
  rw [P.telescope hk h]
  simp [duration]

end Rule

/-! ## A sharp finite coefficient -/

theorem rate_defect (k l : ℕ) :
    rate k l = 1 - ((k : ℝ) - l) / (k + 1 : ℝ) := by
  unfold rate
  field_simp
  ring

theorem ones_zeros (n : ℕ) : ones (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, ones, ih]

/-- An all-zero prefix realizes the coefficient while there are enough zeros.
This prevents a uniform improvement even on possible short histories. -/
theorem sharp_prefix (hk : k ≤ M) (hl : l < k) (hj : j ≤ M - k) :
    ∃ w : Word, w.length = j ∧ 0 < cyl M k w ∧ charge M k l w = rate k l * j := by
  let w := List.replicate j false
  have hw : w.length = j := List.length_replicate ..
  have hz : ones w = 0 := ones_zeros j
  refine ⟨w, hw, (cyl_pos_iff hk w).mpr (by omega), ?_⟩
  unfold charge
  rw [cut_before w (by omega), hw, hz, D_remainder M j hl (by omega)]
  simp

/-- Finite form of the near-center estimate. Only the lower interior bound on
a and the one-unit localization of the zero layer are needed. -/
theorem rate_near (hk : k ≤ M) (hl : l < k) {a δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a)
    (hloc : |(l : ℝ) - a * M| ≤ 1) :
    1 - (|(k : ℝ) / M - a| + 1 / M) / δ ≤ rate k l := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hkl : (l : ℝ) < k := by exact_mod_cast hl
  have hd : δ * M ≤ (k : ℝ) + 1 := by
    linarith only [(abs_le.mp hloc).1, hkl, mul_le_mul_of_nonneg_right ha hm.le]
  have hu := mul_le_mul_of_nonneg_right (le_abs_self ((k : ℝ) / M - a)) hm.le
  rw [sub_mul, div_mul_cancel₀ _ hm.ne'] at hu
  have hg : (k : ℝ) - l ≤ (|(k : ℝ) / M - a| + 1 / M) * M := by
    rw [add_mul, div_mul_cancel₀ _ hm.ne']
    linarith only [hu, (abs_le.mp hloc).1]
  rw [rate_defect, sub_le_sub_iff_left, div_le_div_iff (by positivity) hδ]
  refine (mul_le_mul_of_nonneg_right hg hδ.le).trans ?_
  rw [mul_assoc, mul_comm (M : ℝ) δ]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem short_charge_near (hk : k ≤ M) (hl : l < k) {a δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a)
    (hloc : |(l : ℝ) - a * M| ≤ 1) (m : ℕ) (w : Word) (hw : w.length ≤ M) :
    (1 - (|(k : ℝ) / M - a| + 1 / M) / δ) * duration m w ≤ charge M k l w :=
  (mul_le_mul_of_nonneg_right (rate_near hk hl hδ ha hloc)
    (show 0 ≤ duration m w by unfold duration; positivity)).trans (short_charge hl m w hw)

namespace Rule

variable (P : Rule M)

/-- The positive part prevents a sign error when the crude success allowance
exceeds the whole short bill. The coefficient may itself be negative. -/
theorem pay_scaled_near (m : ℕ) (hk : k ≤ M) (hl : l < k) {a δ : ℝ} (hδ : 0 < δ)
    (ha : δ ≤ a) (hloc : |(l : ℝ) - a * M| ≤ 1) {b : ℝ} (hb : 0 < b)
    {G : ℕ → ℝ} (hz : G l = 0)
    (el : P.success l = G l / b) (ek : P.success k = G k / b) :
    G k * R M k l 0 0 + (1 - (|(k : ℝ) / M - a| + 1 / M) / δ) *
      max 0 (b * P.expect k (duration m) - m * G k) ≤ b * P.cost k := by
  rcases le_total 0 (b * P.expect k (duration m) - m * G k) with hp | hn
  · rw [max_eq_right hp]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right (rate_near hk hl hδ ha hloc) hp) _).trans
      (P.pay_scaled m hk hl hb hz el ek)
  · rw [max_eq_left hn, mul_zero, add_zero]
    simpa [expect, tally, duration] using P.pay_scaled 0 hk hl hb hz el ek

end Rule

/-! ## Agreement with a uniform average over padded inputs

For any fixed full word, pathSum integrates over the private tape by summing
the disjoint stopping masses at successive prefixes. The following identities
also give a check on the direction of histories in the level sums.
-/

def pathSum (f : Word → ℝ) : Word → ℝ
  | [] => f []
  | b :: w => pathSum f w + f (b :: w)

theorem path_balance (P : Rule M) (w : Word) :
    pathSum (fun u => P.yes u + P.no u) w + P.read w = 1 := by
  induction w with
  | nil => exact P.split []
  | cons b w ih =>
    rw [pathSum, add_assoc, P.split, incoming]
    exact ih

theorem path_total (P : Rule M) (w : Word) (hw : w.length = M) :
    pathSum (fun u => P.yes u + P.no u) w = 1 := by
  simpa only [P.deadline w hw, add_zero] using path_balance P w

theorem path_average (k : ℕ) (f : Word → ℝ) (hj : j ≤ M) :
    ∑ w ∈ words j, cyl M k w * pathSum f w =
    ∑ n ∈ range (j+1), ∑ u ∈ words n, cyl M k u * f u := by
  induction j with
  | zero => simp [words, pathSum]
  | succ j ih =>
    rw [sum_range_succ, ← ih (by omega), sum_children, sum_children, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    have h : w.length < M := by rw [mem_words.mp hw]; exact hj
    simp only [pathSum, mul_add]
    rw [add_add_add_comm, ← add_mul, cyl_split k w h]

/-- Thus each action tally is the average of its private-tape payoff over
complete words of count k. Off-layer words have weight zero. -/
theorem tally_padded (M k : ℕ) (a f : Word → ℝ) :
    tally M k a f = ∑ w ∈ words M, (if ones w = k then 1 / (M.choose k : ℝ) else 0) *
      pathSum (fun u => a u * f u) w := by
  calc
    _ = ∑ w ∈ words M, cyl M k w * pathSum (fun u => a u * f u) w := by
      rw [path_average k _ le_rfl]
      refine sum_congr rfl fun n _ => sum_congr rfl fun u _ => ?_
      ring
    _ = _ := by
      refine sum_congr rfl fun w hw => ?_
      rw [cyl_terminal _ (mem_words.mp hw)]

/-! ## A support check

Reading the entire word and testing its count gives a family of counterexamples
to dropping reachability on the target layer from the success implication.
-/

def countTest (M : ℕ) (accept : ℕ → Bool) : Rule M where
  yes w := if w.length = M ∧ accept (ones w) = true then 1 else 0
  no w := if w.length = M ∧ accept (ones w) = false then 1 else 0
  read w := if w.length < M then 1 else 0
  yes_nonneg _ := by dsimp only; split <;> norm_num
  no_nonneg _ := by dsimp only; split <;> norm_num
  read_nonneg _ := by dsimp only; split <;> norm_num
  split w := by
    have h : incoming (fun u => if u.length < M then 1 else 0) w =
        if w.length ≤ M then 1 else 0 := by
      cases w <;> simp [incoming, Nat.succ_le_iff]
    rw [h]
    rcases lt_trichotomy w.length M with hlt | he | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · cases e : accept (ones w) <;> simp [he, e]
    · simp [hgt.not_le, hgt.ne', not_lt.mpr hgt.le]
  deadline w hw := by simp [hw]

theorem countTest_law (hk : k ≤ M) (accept : ℕ → Bool) :
    (countTest M accept).success k = if accept k then 1 else 0 := by
  let P := countTest M accept
  have early : ∑ j ∈ range M, ∑ w ∈ words j, P.yes w * cyl M k w * 1 = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun w hw => ?_
    simp [P, countTest, mem_words.mp hw, (mem_range.mp hj).ne]
  change P.success k = _
  rw [Rule.success, tally, sum_range_succ, early, zero_add]
  calc
    _ = ∑ w ∈ words M, cyl M k w * (if accept k then 1 else 0) := by
      refine sum_congr rfl fun w hw => ?_
      by_cases hp : cyl M k w = 0
      · simp [hp]
      have hi := terminal_count hk w (mem_words.mp hw) hp
      simp [P, countTest, mem_words.mp hw, hi, mul_comm]
    _ = _ := by rw [← sum_mul, layer_total hk le_rfl, one_mul]

theorem support_counterexample (hk : k ≤ M) (hl : l < k) (hl0 : 0 < l) :
    ∃ P : Rule M, P.success l = 0 ∧ P.success k = 1 ∧
      ∃ w : Word, w.length = M ∧ P.yes w = 1 ∧ ones w = 0 ∧ cyl M k w = 0 := by
  let accept : ℕ → Bool := fun n => n != l
  refine ⟨countTest M accept, ?_, ?_, List.replicate M false, List.length_replicate ..,
    ?_, ones_zeros M, ?_⟩
  · simp [countTest_law (hl.le.trans hk), accept]
  · simp [countTest_law hk, accept, hl.ne']
  · simp [countTest, accept, ones_zeros, hl0.ne]
  · rw [cyl_terminal _ (List.length_replicate ..)]
    simp [ones_zeros, (hl0.trans hl).ne]

end CountDrift

end

#print axioms CountDrift.layer_total
#print axioms CountDrift.cyl_one
#print axioms CountDrift.cyl_zero
#print axioms CountDrift.R_step
#print axioms CountDrift.R_expected
#print axioms CountDrift.D_step
#print axioms CountDrift.D_expand
#print axioms CountDrift.D_nonneg
#print axioms CountDrift.D_mono
#print axioms CountDrift.short_charge
#print axioms CountDrift.Rule.telescope
#print axioms CountDrift.Rule.total
#print axioms CountDrift.Rule.charge_eq_elapsed
#print axioms CountDrift.Rule.paid
#print axioms CountDrift.Rule.incompatible
#print axioms CountDrift.Rule.must_hit
#print axioms CountDrift.Rule.success_charge
#print axioms CountDrift.Rule.failure_charge
#print axioms CountDrift.Rule.pay_failures
#print axioms CountDrift.Rule.cost_split
#print axioms CountDrift.Rule.duration_eq_reads
#print axioms CountDrift.Rule.pay_scaled
#print axioms CountDrift.sharp_prefix
#print axioms CountDrift.short_charge_near
#print axioms CountDrift.Rule.pay_scaled_near
#print axioms CountDrift.path_total
#print axioms CountDrift.tally_padded
#print axioms CountDrift.support_counterexample
