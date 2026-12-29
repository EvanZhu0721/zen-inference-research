import PathWord
import Mathlib.Algebra.BigOperators.Fin

/-!
# Single-switch laws of a word of sensors

The accumulator in `read` stores left-associated records. Reassociate them
in chronological order so that removing the first sensor removes the first
coordinate of a product. A cut counts the reports using row `a`.
-/

noncomputable section
open Finset
namespace Switch.Cut

/-- One output in each sensor's own alphabet, in chronological order. -/
def Reports : List Sensor → Type
  | [] => Unit
  | s :: w => s.Z × Reports w

instance reportsFintype : (w : List Sensor) → Fintype (Reports w)
  | [] => inferInstanceAs (Fintype Unit)
  | s :: w =>
    letI := reportsFintype w
    inferInstanceAs (Fintype (s.Z × Reports w))

/-- Keep the old record and separate the reports added by the fold. -/
def unpack (p : Record) : (w : List Sensor) → (read p w).I ≃ p.I × Reports w
  | [] => (Equiv.prodUnique p.I Unit).symm
  | s :: w => (unpack (grow p s) w).trans (Equiv.prodAssoc p.I s.Z (Reports w))

/-- Discard the unique empty prefix. -/
def reports (w : List Sensor) : (read nilLaw w).I ≃ Reports w :=
  (unpack nilLaw w).trans (Equiv.uniqueProd (Reports w) Unit)

/-- The first `k` reports use row `a`; all later ones use row `b`. -/
def likelihood : (w : List Sensor) → ℕ → Reports w → ℝ
  | [], _, _ => 1
  | s :: w, 0, z => s.dev.b z.1 * likelihood w 0 z.2
  | s :: w, k + 1, z => s.dev.a z.1 * likelihood w k z.2

theorem likelihood_nonneg (w : List Sensor) (k : ℕ) (z : Reports w) :
    0 ≤ likelihood w k z := by
  induction w generalizing k with
  | nil => exact zero_le_one
  | cons s w ih =>
    cases k with
    | zero => exact mul_nonneg (s.dev.hb.nn z.1) (ih 0 z.2)
    | succ k => exact mul_nonneg (s.dev.ha.nn z.1) (ih k z.2)

/-- The coordinate at position `j` has exactly the alphabet of sensor `w.get j`. -/
def outputAt : (w : List Sensor) → Reports w → (j : Fin w.length) → (w.get j).Z
  | [], _, j => Fin.elim0 j
  | s :: w, z, j =>
    Fin.cases (motive := fun i => ((s :: w).get i).Z) z.1 (outputAt w z.2) j

/-- The recursive likelihood is the indexed product of the actual device rows. -/
theorem likelihood_eq_prod (w : List Sensor) (k : ℕ) (z : Reports w) :
    likelihood w k z = ∏ j : Fin w.length,
      if j.val < k then (w.get j).dev.a (outputAt w z j)
      else (w.get j).dev.b (outputAt w z j) := by
  induction w generalizing k with
  | nil => simp [likelihood]
  | cons s w ih =>
    refine Eq.trans ?_ (Fin.prod_univ_succ (n := w.length) _).symm
    cases k with
    | zero =>
      simpa only [Nat.not_lt_zero, ↓reduceIte] using
        congrArg (s.dev.b z.1 * ·) (ih 0 z.2)
    | succ k =>
      simp only [Fin.val_zero, Nat.zero_lt_succ, Fin.val_succ, Nat.succ_lt_succ_iff, ↓reduceIte]
      exact congrArg (s.dev.a z.1 * ·) (ih k z.2)

/-- Every fixed cut gives a probability distribution, including both endpoints. -/
theorem likelihood_prob (w : List Sensor) (k : ℕ) : Repeat.Prob (likelihood w k) := by
  refine ⟨likelihood_nonneg w k, ?_⟩
  induction w generalizing k with
  | nil => exact Fintype.sum_unique (fun _ : Unit => (1 : ℝ))
  | cons s w ih =>
    change (∑ z : s.Z × Reports w, likelihood (s :: w) k z) = 1
    rw [Fintype.sum_prod_type]
    cases k with
    | zero =>
      simp_rw [likelihood, ← mul_sum, ih 0, mul_one]
      exact s.dev.hb.total
    | succ k =>
      simp_rw [likelihood, ← mul_sum, ih k, mul_one]
      exact s.dev.ha.total

/-- Both constant-row laws are included. -/
def wordPeak (w : List Sensor) (z : Reports w) : ℝ :=
  peak fun k : Fin (w.length + 1) => likelihood w k.val z

theorem allB_le_wordPeak (w : List Sensor) (z : Reports w) :
    likelihood w 0 z ≤ wordPeak w z :=
  below (fun k : Fin (w.length + 1) => likelihood w k.val z) 0

theorem wordPeak_nil (z : Reports []) : wordPeak [] z = 1 := by
  apply le_antisymm
  · exact peak_le fun _ => le_rfl
  · exact allB_le_wordPeak [] z

/-- Cut zero gives the all-`b` term. Every other cut advances past row `a`. -/
theorem wordPeak_cons (s : Sensor) (w : List Sensor) (z : Reports (s :: w)) :
    wordPeak (s :: w) z =
      max (s.dev.b z.1 * likelihood w 0 z.2) (s.dev.a z.1 * wordPeak w z.2) := by
  let f := fun k : Fin (w.length + 1) => likelihood w k.val z.2
  let g := fun k : Fin (w.length + 2) => likelihood (s :: w) k.val z
  change peak g = max (g 0) (s.dev.a z.1 * peak f)
  apply le_antisymm
  · refine peak_le fun k => ?_
    cases k using Fin.cases with
    | zero => exact le_max_left _ _
    | succ k =>
      exact le_max_of_le_right (mul_le_mul_of_nonneg_left (below f k) (s.dev.ha.nn z.1))
  · refine max_le (below g 0) ?_
    obtain ⟨k, hk⟩ := atPeak f
    rw [hk]
    exact below g k.succ

/-- The all-`a` law extends multiplicatively across the split. -/
theorem read_A (p : Record) (w : List Sensor) (i : p.I) (z : Reports w) :
    (read p w).law.A ((unpack p w).symm (i, z)) =
      p.law.A i * likelihood w w.length z := by
  induction w generalizing p with
  | nil =>
    rw [likelihood, mul_one]
    rfl
  | cons s w ih =>
    change (read (grow p s) w).law.A ((unpack (grow p s) w).symm ((i, z.1), z.2)) = _
    rw [ih]
    exact mul_assoc (p.law.A i) (s.dev.a z.1) (likelihood w w.length z.2)

theorem A_eq_likelihood (w : List Sensor) (x : (read nilLaw w).I) :
    (read nilLaw w).law.A x = likelihood w w.length (reports w x) := by
  obtain ⟨z, rfl⟩ := (reports w).symm.surjective x
  rw [Equiv.apply_symm_apply]
  change (read nilLaw w).law.A ((unpack nilLaw w).symm ((), z)) = _
  rw [read_A]
  exact one_mul _

/-- Extension formula for any accumulator. For a prefix produced by `read`,
the first term covers cuts in the prefix and the second covers cuts in
the added word. Both terms allow the cut at their common boundary. -/
theorem read_M (p : Record) (w : List Sensor) (i : p.I) (z : Reports w) :
    (read p w).law.M ((unpack p w).symm (i, z)) =
      max (p.law.M i * likelihood w 0 z) (p.law.A i * wordPeak w z) := by
  induction w generalizing p with
  | nil =>
    rw [wordPeak_nil, likelihood, mul_one, mul_one, max_eq_left (p.law.dom i)]
    rfl
  | cons s w ih =>
    change (read (grow p s) w).law.M ((unpack (grow p s) w).symm ((i, z.1), z.2)) = _
    rw [ih, wordPeak_cons, likelihood]
    change max (max (p.law.M i * s.dev.b z.1) (p.law.A i * s.dev.a z.1) *
        likelihood w 0 z.2) (p.law.A i * s.dev.a z.1 * wordPeak w z.2) = _
    have hb := likelihood_nonneg w 0 z.2
    have ha := p.law.prob.nn i
    -- Absorb the boundary term on each side using the corresponding envelope.
    have h₁ := mul_le_mul_of_nonneg_left (allB_le_wordPeak w z.2)
      (mul_nonneg ha (s.dev.ha.nn z.1))
    have h₂ := mul_le_mul_of_nonneg_right (p.law.dom i) (mul_nonneg (s.dev.hb.nn z.1) hb)
    rw [max_mul_of_nonneg _ _ hb, max_assoc, max_eq_right h₁,
      mul_max_of_nonneg _ _ ha, ← max_assoc, max_eq_left h₂, mul_assoc, mul_assoc]

/-- Every accumulator record gets exactly its largest single-switch likelihood. -/
theorem M_eq_wordPeak (w : List Sensor) (x : (read nilLaw w).I) :
    (read nilLaw w).law.M x = wordPeak w (reports w x) := by
  obtain ⟨z, rfl⟩ := (reports w).symm.surjective x
  rw [Equiv.apply_symm_apply]
  change (read nilLaw w).law.M ((unpack nilLaw w).symm ((), z)) = _
  rw [read_M]
  change max (1 * likelihood w 0 z) (1 * wordPeak w z) = _
  rw [one_mul, one_mul, max_eq_right (allB_le_wordPeak w z)]

/-- The per-record formula in the original alphabets, with all cuts explicit. -/
theorem M_eq_peak_prod (w : List Sensor) (x : (read nilLaw w).I) :
    (read nilLaw w).law.M x = peak fun k : Fin (w.length + 1) =>
      ∏ j : Fin w.length,
        if j.val < k.val then (w.get j).dev.a (outputAt w (reports w x) j)
        else (w.get j).dev.b (outputAt w (reports w x) j) := by
  simp only [M_eq_wordPeak, wordPeak, likelihood_eq_prod]

theorem J_eq_sum_wordPeak (w : List Sensor) :
    J w = (∑ z : Reports w, wordPeak w z) - 1 := by
  unfold J excess
  exact congrArg (· - 1) (Fintype.sum_equiv (reports w) _ _ (M_eq_wordPeak w))

variable {Z : Type} [Fintype Z]

/-- A function on finite indices gives the same reports, in the same order. -/
def vectorReports (e : Device Z) :
    (n : ℕ) → (Fin n → Z) ≃ Reports (List.replicate n (sensor e))
  | 0 => Equiv.equivOfUnique (Fin 0 → Z) Unit
  | n + 1 => (Equiv.piFinSucc n Z).trans
      (Equiv.prodCongr (Equiv.refl Z) (vectorReports e n))

theorem likelihood_replicate (e : Device Z) (n k : ℕ) (z : Fin n → Z) :
    likelihood (List.replicate n (sensor e)) k (vectorReports e n z) =
      Repeat.law e.a e.b n k z := by
  unfold Repeat.law
  induction n generalizing k with
  | zero => simp [likelihood]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    cases k with
    | zero =>
      simpa only [Nat.not_lt_zero, ↓reduceIte] using
        congrArg (e.b (z 0) * ·) (ih 0 (fun j => z j.succ))
    | succ k =>
      simp only [Fin.val_zero, Nat.zero_lt_succ, Fin.val_succ, Nat.succ_lt_succ_iff, ↓reduceIte]
      exact congrArg (e.a (z 0) * ·) (ih k (fun j => z j.succ))

theorem wordPeak_replicate (e : Device Z) (n : ℕ) (z : Fin n → Z) :
    wordPeak (List.replicate n (sensor e)) (vectorReports e n z) =
      peak fun k : Fin (n + 1) => Repeat.law e.a e.b n k.val z := by
  simp only [wordPeak, likelihood_replicate]
  exact congrArg (fun m : ℕ => peak fun k : Fin (m + 1) => Repeat.law e.a e.b n k.val z)
    (List.length_replicate n (sensor e))

/-- Excess of the homogeneous word, with exactly the normalization of `Repeat.R`. -/
theorem homogeneous (e : Device Z) (n : ℕ) :
    J (List.replicate n (sensor e)) = Switch.Repeat.R e.a e.b n - 1 := by
  rw [J_eq_sum_wordPeak]
  unfold Repeat.R
  congr 1
  symm
  exact Fintype.sum_equiv (vectorReports e n) _ _ fun z => (wordPeak_replicate e n z).symm

/-- Two perfect reports distinguish the legal order `a,b` from `b,a`. -/
theorem order_witness :
    let s := sensor (flip 1 zero_le_one le_rfl)
    wordPeak [s, s] (true, false, ()) = 1 ∧
    wordPeak [s, s] (false, true, ()) = 0 := by
  simp only [wordPeak_cons, wordPeak_nil]
  dsimp [likelihood, sensor, flip, Repeat.bern]
  norm_num

#print axioms homogeneous
#print axioms M_eq_peak_prod
#print axioms M_eq_wordPeak
#print axioms J_eq_sum_wordPeak
#print axioms A_eq_likelihood
#print axioms likelihood_eq_prod
#print axioms likelihood_prob
#print axioms order_witness

end Switch.Cut
