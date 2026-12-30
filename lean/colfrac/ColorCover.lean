import GateHeight
import UnreadFraction

/-!
# From randomized colored partitions to fractional partitions

Keep the seed in the report but count each realized mask just once per seed.
The range test is essential: an unused mask may contain the current input.
Only the main cells of a regular code enter the report.
-/

noncomputable section
namespace Unread
open Finset
namespace Color

variable {Q R : Type} {f : Bits Q → Bool} {P : R → Code Q}

open scoped Classical in
/-- The mask map on the report space is simply `Prod.snd`. -/
def coverWeight (P : R → Code Q) (p : R → ℝ) (i : R × Mask Q) : ℝ :=
  if i.2 ∈ Set.range (P i.1).cell then p i.1 else 0

/-- Take true whenever allowed. A realized mask always admits this completion. -/
def coverLabel (f : Bits Q → Bool) (M : Mask Q) : Bool :=
  f (fun q => M q true)

theorem coverWeight_nonneg {p : R → ℝ} (hp : ∀ r, 0 ≤ p r) (i : R × Mask Q) :
    0 ≤ coverWeight P p i := by
  unfold coverWeight
  split
  · exact hp i.1
  · exact le_rfl

theorem coverWeight_pos_iff (p : R → ℝ) (i : R × Mask Q) :
    0 < coverWeight P p i ↔ i.2 ∈ Set.range (P i.1).cell ∧ 0 < p i.1 := by
  by_cases hm : i.2 ∈ Set.range (P i.1).cell <;> simp [coverWeight, hm]

/-- For a fixed seed, the realized masks containing x form a singleton. -/
theorem Regular.cell_iff_inside {C : Code Q} (h : Regular f C) (M : Mask Q) (x : Bits Q) :
    inside M x = true ∧ M ∈ Set.range C.cell ↔ C.cell x = M := by
  have bridge : inside M x = true ↔ Holds M x := by simp only [inside, decide_eq_true_eq, Holds]
  rw [bridge]
  constructor
  · rintro ⟨hx, y, rfl⟩
    exact (h.same y x hx).2.2
  · rintro rfl
    exact ⟨h.hit x, x, rfl⟩

theorem Regular.label_cell {C : Code Q} (h : Regular f C) (x : Bits Q) :
    coverLabel f (C.cell x) = f x := by
  refine (h.same x (fun q => C.cell x q true) ?_).1
  intro q
  change C.cell x q (C.cell x q true) = true
  cases ht : C.cell x q true with
  | true => exact ht
  | false =>
    have hq := h.hit x q
    cases hx : x q <;> simp [hx, ht] at hq
    exact hq

/-- A single label per mask works even across different seeds. -/
theorem cover_correct (hr : ∀ r, Regular f (P r)) {p : R → ℝ} (i : R × Mask Q)
    (hi : 0 < coverWeight P p i) (x : Bits Q) (hx : inside i.2 x = true) :
    coverLabel f i.2 = f x := by
  have hm := ((coverWeight_pos_iff p i).mp hi).1
  rw [← ((hr i.1).cell_iff_inside i.2 x).mp ⟨hx, hm⟩]
  exact (hr i.1).label_cell x

variable [Fintype Q] [DecidableEq Q] [Fintype R]

/-- The fractional report law is the image of the seed law, point by point. -/
theorem cover_entry (hr : ∀ r, Regular f (P r)) (p : R → ℝ)
    (x : Bits Q) (r : R) (M : Mask Q) :
    (if inside M x then coverWeight P p (r, M) else 0) =
      if (P r).cell x = M then p r else 0 := by
  simp only [coverWeight, ← ite_and, (hr r).cell_iff_inside]

/-- Transport any real-valued statistic of the report, including its width. -/
theorem cover_sum (hr : ∀ r, Regular f (P r)) (p : R → ℝ) (x : Bits Q)
    (g : R × Mask Q → ℝ) :
    Fraction.polynomial Prod.snd (fun i => coverWeight P p i * g i) x =
      ∑ r, p r * g (r, (P r).cell x) := by
  unfold Fraction.polynomial
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  calc
    _ = ∑ M : Mask Q, if (P r).cell x = M then p r * g (r, M) else 0 := by
      refine sum_congr rfl fun M _ => ?_
      simpa only [ite_mul, zero_mul] using
        congrArg (fun a => a * g (r, M)) (cover_entry hr p x r M)
    _ = _ := by simp

theorem cover_polynomial (hr : ∀ r, Regular f (P r)) {p : R → ℝ} (hp : ∑ r, p r = 1)
    (x : Bits Q) : Fraction.polynomial Prod.snd (coverWeight P p) x = 1 := by
  simpa only [mul_one, hp] using cover_sum hr p x (fun _ => 1)

theorem cover_width (hr : ∀ r, Regular f (P r)) (p : R → ℝ) (x : Bits Q) :
    Fraction.polynomial Prod.snd (fun i => coverWeight P p i * width i.2) x =
      ∑ r, p r * width ((P r).cell x) :=
  cover_sum hr p x (fun i => width i.2)

/-- Integrate the pointwise identity against either row of a law. -/
theorem cover_report_sum (hr : ∀ r, Regular f (P r)) (p : R → ℝ) (μ : Law Q)
    (b : Bool) (g : R × Mask Q → ℝ) :
    ∑ i, Fraction.report μ Prod.snd (coverWeight P p) b i * g i =
      ∑ x, μ b x * ∑ r, p r * g (r, (P r).cell x) := by
  simp_rw [← cover_sum hr p _ g]
  rw [← Fraction.integrate]
  exact sum_congr rfl fun i _ => mul_right_comm _ _ _

/-- The prior on input labels and the law on seeds are separate parameters. -/
theorem cover_cost (hr : ∀ r, Regular f (P r)) (p : R → ℝ) (μ : Law Q) (π : ℝ) :
    Fraction.cost μ Prod.snd (coverWeight P p) π =
      ∑ x, ((1 - π) * μ false x + π * μ true x) * ∑ r, p r * width ((P r).cell x) := by
  calc
    _ = (1 - π) * (∑ i, Fraction.report μ Prod.snd (coverWeight P p) false i * width i.2) +
        π * (∑ i, Fraction.report μ Prod.snd (coverWeight P p) true i * width i.2) := by
      unfold Fraction.cost
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_comm (width i.2), add_mul, mul_assoc, mul_assoc]
    _ = _ := by
      rw [cover_report_sum hr, cover_report_sum hr, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [add_mul, mul_assoc, mul_assoc]

variable {Y : Type}

/-- A readout may use both the seed and the selected mask. -/
theorem cover_readout (hr : ∀ r, Regular f (P r)) (p : R → ℝ) (μ : Law Q)
    (b : Bool) (L : R × Mask Q → Y → ℝ) :
    M3Coins.output (Fraction.report μ Prod.snd (coverWeight P p) b) L =
      M3Coins.output (μ b) (fun x y => ∑ r, p r * L (r, (P r).cell x) y) := by
  funext y
  exact cover_report_sum hr p μ b (fun i => L i y)

/-- Apply the frozen fractional lower bound directly to a randomized partition. -/
theorem cover_readout_bound [Fintype Y] {μ : Law Q} {K : Mask Q → V} {F : Price}
    {t π : ℝ} (hc : Certificate μ K F t) (ha : Additive K) (hv : Visible F t π)
    (hr : ∀ r, Regular f (P r)) {p : R → ℝ} (hn : ∀ r, 0 ≤ p r) (hp : ∑ r, p r = 1)
    (L : R × Mask Q → Y → ℝ) (hL : ∀ i y, 0 ≤ L i y) (ht : ∀ i, ∑ y, L i y = 1) :
    t * Fraction.tv
      (M3Coins.output (μ false) (fun x y => ∑ r, p r * L (r, (P r).cell x) y))
      (M3Coins.output (μ true) (fun x y => ∑ r, p r * L (r, (P r).cell x) y)) ≤
      ∑ x, ((1 - π) * μ false x + π * μ true x) * ∑ r, p r * width ((P r).cell x) := by
  have h := fraction_readout_bound hc ha hv (coverWeight_nonneg (P := P) hn)
    (cover_polynomial hr hp) L hL ht
  rw [cover_readout hr, cover_readout hr, cover_cost hr] at h
  exact h

end Color
end Unread

#print axioms Unread.Color.coverWeight_nonneg
#print axioms Unread.Color.coverWeight_pos_iff
#print axioms Unread.Color.Regular.cell_iff_inside
#print axioms Unread.Color.Regular.label_cell
#print axioms Unread.Color.cover_correct
#print axioms Unread.Color.cover_entry
#print axioms Unread.Color.cover_sum
#print axioms Unread.Color.cover_polynomial
#print axioms Unread.Color.cover_width
#print axioms Unread.Color.cover_report_sum
#print axioms Unread.Color.cover_cost
#print axioms Unread.Color.cover_readout
#print axioms Unread.Color.cover_readout_bound
