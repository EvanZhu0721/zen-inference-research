import VariationSum
import KernelChord
import Homogeneous

/-! Comparison by one-site substitution, with an arbitrary overlap bound.
The signed correction telescopes to zero at the mean variation. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I O Z : Type} [Fintype I] [Fintype O] [Fintype Z]

theorem local_signed (p : EndLaw I) (q : EndLaw O) (e : Device Z) {d L : ℝ}
    (hd : 0 < d) (hd1 : d < 1)
    (hp : overlap p q (1+d) (1-d) ≤ (1+d)*(1-d)*L)
    (hn : overlap p q (1-d) (1+d) ≤ (1+d)*(1-d)*L) :
    |mid p q e - mid p q (flip d hd.le hd1.le) - L*(variation e - d)| ≤
      L * deviation e d := by
  have hv := sub_pos.mpr hd1
  have hvu : 1-d < 1+d := by linarith
  have hm : Chord.Mixing (overlap p q) := Chord.mixing_overlap p q
  obtain ⟨c, k, hP, hN⟩ := Chord.line (overlap p q) hv hvu
  have hc := Chord.coeff_le hm hv hvu hP hN hp
  have hk : k ≤ (1-d)*L := Chord.coeff_le hm.swap hv hvu
    (hN.trans (add_comm _ _)) (hP.trans (add_comm _ _)) hn
  have eq : variation e - d = ∑ z, mu e z * (width e z - d) := by
    unfold variation
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mu_total, one_mul]
  rw [Chord.difference p q e hd.le hd1.le hP hN, eq, mul_sum, ← sum_sub_distrib]
  unfold deviation
  rw [mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro z _
  have hz := Chord.row (C := 2*L) hm e z hd hd1 hP hN
    (by rw [show 2*L/2 = L by ring]; assumption) (by rw [show 2*L/2 = L by ring]; assumption)
  rcases le_total d (width e z) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)] at hz
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)] at hz
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩

/-- A common bound for the two orientations of the comparison device. -/
def Cap (d L : ℝ) : Prop :=
  ∀ p q : Record, controlled p.law → controlled q.law →
    overlap p.law q.law (1+d) (1-d) ≤ (1+d)*(1-d)*L ∧
    overlap p.law q.law (1-d) (1+d) ≤ (1+d)*(1-d)*L

theorem signed_telescope (u w : List Sensor) {d L : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (h : Cap d L) :
    |J (u ++ w) - J (u ++ List.replicate w.length (sensor (flip d hd.le hd1.le))) -
       L * (tally tv w - w.length * d)| ≤ L * A w d := by
  let s := sensor (flip d hd.le hd1.le)
  induction w generalizing u with
  | nil => simp [A]
  | cons e t ih =>
    specialize ih (u ++ [s])
    rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at ih
    have hc := h (read nilLaw u) (back t)
      (controlled_read u nilLaw empty_controlled) (controlled_back t)
    have he : |J (u ++ e :: t) - J (u ++ s :: t) - L * (tv e - d)| ≤
        L * deviation e.dev d := by
      rw [pivot, pivot]
      exact local_signed _ _ _ hd hd1 hc.1 hc.2
    rw [List.length_cons, List.replicate_succ, tally_cons, Nat.cast_add, Nat.cast_one]
    unfold A at *
    rw [tally_cons, mul_add L (deviation e.dev d)]
    refine le_trans ?_ (add_le_add he ih)
    refine le_trans ?_ (abs_add _ _)
    apply le_of_eq
    congr 1
    dsimp [s]
    ring

theorem global_compare {w : List Sensor} {d L : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hm : Mean w d) (h : Cap d L) :
    |J w - (Repeat.fr d w.length - 1)| ≤ L * A w d := by
  have he := signed_telescope [] w hd hd1 h
  unfold Mean at hm
  rw [List.nil_append, List.nil_append, homogeneous, hm, sub_self, mul_zero, sub_zero] at he
  exact he

theorem sqrt_cap {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    Cap d (2 / Real.sqrt (1-d^2)) := by
  intro p q hp hq
  have hv := sub_nonneg.mpr hd1.le
  have hu := add_nonneg zero_le_one hd.le
  have ht : 0 < 1 - d^2 := by nlinarith
  have h : 2 * Real.sqrt (1-d^2) = (1+d)*(1-d)*(2 / Real.sqrt (1-d^2)) := by
    field_simp [(Real.sqrt_pos.mpr ht).ne']
    nlinarith only [Real.sq_sqrt ht.le]
  rw [← h]
  constructor
  · simpa only [show (1+d)*(1-d) = 1-d^2 by ring] using overlap_upper hp hq hu hv
  · simpa only [show (1-d)*(1+d) = 1-d^2 by ring] using overlap_upper hp hq hv hu

end Switch.Cut
