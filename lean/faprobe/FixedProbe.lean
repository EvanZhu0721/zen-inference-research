import Deficiency

/-! A binary task for the fixed-state conversion in Chapter 5.

The default row has two roles. Its state distribution is normalized in exactly
the same way as every other row. Its answer is certain, so the cap supplies
its term in the lower envelope.
-/

open Finset
open scoped BigOperators
noncomputable section

namespace Deficiency

variable {S A : Type} [Fintype S]

namespace FixedProbe

section Binary
open scoped Classical

variable (w : A → S → ℝ) (a : A)
  (hnn : ∀ s, 0 ≤ w a s)
  (hz : ∀ i, (∑ s, w i s) ∈ Set.Ioc (0 : ℝ) 1)
  (hcap : ∀ i s, w a s * (∑ t, w i t) ≤ w i s)

/-- Normalize the rows of a table with positive masses at most one.
The default row before normalization must fit under every normalized row.
Its mass is used only for normalization, since the default always answers yes. -/
def binaryTask : Task S A Bool where
  m := {
    row := fun i s => w i s / ∑ t, w i t
    prob := fun i => by
      refine ⟨fun s => ?_, ?_⟩
      · have hw := (mul_nonneg (hnn s) (hz i).1.le).trans (hcap i s)
        exact div_nonneg hw (hz i).1.le
      · rw [← sum_div]
        exact div_self (hz i).1.ne' }
  q :=
    let yes (i : A) : ℝ := if i = a then 1 else ∑ s, w i s
    { row := fun i y => if y then yes i else 1 - yes i
      prob := fun i => by
        have h : yes i ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp only [yes]
          split
          · simp
          · exact ⟨(hz i).1.le, (hz i).2⟩
        constructor
        · intro y
          cases y
          · exact sub_nonneg.mpr h.2
          · exact h.1
        · simp [Fintype.sum_bool] }
  c := w a
  nn := hnn
  cap := fun i s => (le_div_iff (hz i).1).mpr (hcap i s)

/-- The task realizes the whole envelope on the nonnegative orthant,
including zero columns. No normalization of the report column is needed. -/
theorem binaryTask_envelope [Fintype A] [Nonempty A] (u : S → ℝ) (hu : ∀ s, 0 ≤ u s) :
    (binaryTask w a hnn hz hcap).F u = envelope w u := by
  let T := binaryTask w a hnn hz hcap
  change T.F u = _
  have hno : T.answer u false = 0 := by
    apply le_antisymm
    · refine (low_le (fun i => T.q i false * dot (T.m i) u) a).trans_eq ?_
      simp [T, binaryTask]
    · exact le_low fun i => mul_nonneg (T.q.nn i false) (dot_nn (T.m.nn i) hu)
  have hyes (i : A) (hi : i ≠ a) : T.q i true * dot (T.m i) u = dot (w i) u := by
    simp only [T, binaryTask, if_pos, if_neg hi, dot, mul_sum]
    exact sum_congr rfl fun s _ => by rw [← mul_assoc, mul_div_cancel₀ _ (hz i).1.ne']
  rw [Task.F, Fintype.sum_bool, hno, add_zero]
  change min (dot (w a) u) (T.answer u true) = _
  apply le_antisymm
  · apply le_low
    intro i
    by_cases hi : i = a
    · rw [hi]
      exact min_le_left _ _
    · exact (min_le_right _ _).trans
        ((low_le (fun j => T.q j true * dot (T.m j) u) i).trans_eq (hyes i hi))
  · refine le_min (low_le (fun i => dot (w i) u) a) (le_low fun i => ?_)
    by_cases hi : i = a
    · rw [hi, show T.q a true = 1 by simp [T, binaryTask], one_mul]
      exact (low_le (fun j => dot (w j) u) a).trans (dot_mono (T.cap a) hu)
    · rw [hyes i hi]
      exact low_le (fun j => dot (w j) u) i

end Binary

variable [Fintype A] [Nonempty A]

/-- The conversion works at any scale `1 / (4 * r)` with `r ≥ 1/2` for
which the coordinate demands fit. No statewise zero of the losses is needed
once the half-mass vector has been supplied. -/
theorem ofFit (r : ℝ) (hr : 1 / 2 ≤ r)
    (p : S → ℝ) (hp : p ∈ stdSimplex ℝ S)
    (g : A → S → ℝ) (hg : ∀ i s, g i s ∈ Set.Icc (0 : ℝ) (p s))
    (a : A) (ha : ∀ i, (∑ s, g a s) ≤ ∑ s, g i s)
    (c : S → ℝ) (hc : ∀ s, 0 ≤ c s) (hc1 : (∑ s, c s) = 1/2)
    (hfit : ∀ s, g a s ≤ (2 * r - 1 + (∑ t, g a t) + p s) * c s) :
    ∃ T : Task S A Bool, T.c = c ∧ (∀ s, T.m a s = 2 * c s) ∧ T.q a true = 1 ∧
      (∀ u : S → ℝ, (∀ s, 0 ≤ u s) →
        T.F u = dot c u + (1 / (4 * r)) * (envelope g u - dot (g a) u)) ∧
      ∀ {X : Type} [Fintype X] (E : Channel S X),
        T.price E = ((∑ s, g a s) - risk E g) / (4 * r) := by
  let k := 1 / (4 * r)
  have hd : 2 ≤ 4 * r := by linarith only [hr]
  have hk : 0 < k := one_div_pos.mpr (lt_of_lt_of_le (by norm_num) hd)
  have hk' : k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd
  have half : (1 : ℝ) / 2 = 1 - k * (2 * r) := by
    have h : k * (4 * r) = 1 := one_div_mul_cancel (by linarith only [hd])
    rw [show 2 * r = 4 * r * (1 / 2) by ring, ← mul_assoc, h]
    norm_num

  -- The auxiliary mass of the default is 1/2. Its normalized state row is 2c.
  let t (i : A) := ∑ s, g i s
  let w (i : A) (s : S) := (c s - k * g a s) + k * g i s
  have hwa : w a = c := funext fun s => sub_add_cancel _ _
  have hnn (s : S) : 0 ≤ w a s := by rw [hwa]; exact hc s
  have hsum (i : A) : (∑ s, w i s) = 1/2 + k * (t i - t a) := by
    simp only [w, t, sum_add_distrib, sum_sub_distrib, ← mul_sum, hc1]
    ring
  have hz (i : A) : (∑ s, w i s) ∈ Set.Ioc (0 : ℝ) 1 := by
    have hi : t i ≤ 1 :=
      (sum_le_sum (s := univ) fun s _ => (hg i s).2).trans_eq hp.2
    have hdef : 0 ≤ t a := sum_nonneg fun s _ => (hg a s).1
    have hlo : 0 ≤ k * (t i - t a) := mul_nonneg hk.le (sub_nonneg.mpr (ha i))
    have hhi : k * (t i - t a) ≤ k :=
      mul_le_of_le_one_right hk.le ((sub_le_self _ hdef).trans hi)
    rw [hsum]
    exact ⟨by linarith only [hlo], by linarith only [hhi, hk']⟩

  -- A single coordinate of the unused loss budget cannot exceed its total.
  have hcap (i : A) (s : S) : w a s * (∑ u, w i u) ≤ w i s := by
    have hslack : p s - g i s ≤ 1 - t i := by
      have h := single_le_sum (f := fun u => p u - g i u)
        (fun u _ => sub_nonneg.mpr (hg i u).2) (mem_univ s)
      rw [sum_sub_distrib, hp.2] at h
      exact h
    have hcs : c s ≤ 1 :=
      (single_le_sum (f := c) (fun u _ => hc u) (mem_univ s)).trans
        (hc1.le.trans (by norm_num))
    have hmargin : g a s ≤ (2 * r + t a - t i) * c s + g i s := by
      calc
        g a s ≤ (2 * r - 1 + t a + p s) * c s := hfit s
        _ ≤ (2 * r + t a - t i + g i s) * c s :=
          mul_le_mul_of_nonneg_right (by linarith only [hslack]) (hc s)
        _ = (2 * r + t a - t i) * c s + g i s * c s := add_mul _ _ _
        _ ≤ _ := add_le_add_left (mul_le_of_le_one_right (hg i s).1 hcs) _
    rw [hwa, hsum, half]
    calc
      _ = c s - k * ((2 * r + t a - t i) * c s) := by ring
      _ ≤ c s - k * (g a s - g i s) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hmargin) hk.le) _
      _ = w i s := by dsimp only [w]; ring

  let T := binaryTask w a hnn hz hcap
  have hm (s : S) : T.m a s = 2 * c s := by
    change w a s / (∑ t, w a t) = _
    rw [hwa, hc1]
    ring
  have hq : T.q a true = 1 := by simp [T, binaryTask]
  have hcol (u : S → ℝ) (hu : ∀ s, 0 ≤ u s) :
      T.F u = dot c u + k * (envelope g u - dot (g a) u) := by
    have hw : envelope w u = dot (fun s => c s - k * g a s) u + k * envelope g u :=
      envelope_affine (fun s => c s - k * g a s) u g hk.le
    rw [binaryTask_envelope w a hnn hz hcap u hu, hw]
    simp only [dot, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
    ring

  -- Choose the task before the report type and monitor are quantified.
  refine ⟨T, hwa, hm, hq, hcol, ?_⟩
  intro X _ E
  have hF : (∑ x, T.F (col E x)) = (∑ s, c s) + k * (risk E g - ∑ s, g a s) := by
    calc
      _ = ∑ x, (dot c (col E x) + k * (envelope g (col E x) - dot (g a) (col E x))) :=
        sum_congr rfl fun x _ => hcol _ (fun s => E.nn s x)
      _ = _ := by rw [sum_add_distrib, sum_dot, ← mul_sum, sum_sub_distrib, sum_dot, risk]
  rw [Task.price, Task.C, hF, show T.c = c from hwa]
  dsimp only [k]
  ring

end FixedProbe

/-- Fixed-state conversion conditional on a feasible half-mass vector.
The same binary task works for every finite monitor. -/
theorem fixedProbe {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (hn : 2 ≤ Fintype.card S)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (g : A → S → ℝ) (hg : ∀ i s, g i s ∈ Set.Icc (0 : ℝ) (p s))
    (a : A) (ha : ∀ i, (∑ s, g a s) ≤ ∑ s, g i s)
    (c : S → ℝ) (hc : ∀ s, 0 ≤ c s) (hc1 : (∑ s, c s) = 1/2)
    (hfit : ∀ s, g a s ≤
      (2 * (1 - 1/(Fintype.card S : ℝ)) - 1 + (∑ t, g a t) + p s) * c s) :
    ∃ T : Task S A Bool, ∀ {X : Type} [Fintype X] (E : Channel S X),
      T.price E = ((∑ s, g a s) - risk E g) / (4 * (1 - 1/(Fintype.card S : ℝ))) := by
  have hn' : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hn
  have hr : (1 : ℝ) / 2 ≤ 1 - 1 / (Fintype.card S : ℝ) := by
    linarith only [one_div_le_one_div_of_le (by norm_num) hn']
  obtain ⟨T, _, _, _, _, hT⟩ := FixedProbe.ofFit _ hr p ⟨hp, hp1⟩ g hg a ha c hc hc1 hfit
  exact ⟨T, hT⟩

#print axioms fixedProbe

end Deficiency
