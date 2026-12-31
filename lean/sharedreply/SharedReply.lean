import LetterBound
import ReverseGrid

/-!
# A finite list for an entire reply

This file closes the one-step premise of the reverse-grid reduction.
The product bound uses the same input at every depth, with unrestricted
dependence on the emitted prefix and a fixed schedule of diameters and
alphabet sizes. It has no assumption on an optimizing prior or center.
-/

open Finset Real ReverseGrid LetterBound LogMeans
noncomputable section
namespace SharedReply

private theorem twice_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ 2 * sinh (t / 2) := by
  rw [Real.sinh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply sub_nonneg.mpr
  exact exp_le_exp.mpr (by linarith)

private theorem first (t : ℝ) :
    exp t - 1 = exp (t/2) * (2 * sinh (t / 2)) := by
  rw [Real.sinh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_sub,
    ← exp_add, ← exp_add, show t/2 + -(t/2) = 0 by ring, exp_zero,
    show t/2 + t/2 = t by ring]

private theorem second (t : ℝ) :
    1 - exp (-t) = exp (-(t/2)) * (2 * sinh (t / 2)) := by
  rw [Real.sinh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), mul_sub,
    ← exp_add, ← exp_add, show -(t/2) + t/2 = 0 by ring, exp_zero,
    show -(t/2) + -(t/2) = -t by ring]

/-- Centering cancels the two exponential factors. -/
theorem centered {g x : ℝ} (hg : 0 < g) (hx : 0 < x) :
    f g x ^ (1 + g) = (2 * sinh (x/2)) ^ g * (2 * sinh (g*x/2)) := by
  rw [power hg hx, neg_mul, first x, second (g*x),
    Real.mul_rpow (exp_pos _).le (twice_nonneg hx), ← Real.exp_mul,
    mul_mul_mul_comm, ← Real.exp_add, show x/2*g + -(g*x/2) = 0 by ring,
    exp_zero, one_mul]

private theorem quotient {x : ℝ} (hx : 0 < x) (r : ℕ) :
    2 * sinh (x/2) / (r * (2 * sinh (x/r/2))) = A r x := by
  rw [A, if_neg hx.ne', show x / (r : ℝ) / 2 = x / (2 * r) by ring,
    mul_left_comm (r : ℝ) 2, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- The first expression on the right of (13) equals the grid moment. -/
theorem grid {g D : ℝ} {r : ℕ} (hg : 0 < g) (hD : 0 < D) (hr : 0 < r) :
    LetterBound.limit g D r = A r D ^ g * A r (g*D) := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have ha := div_pos hD hr'
  have h1 : (1:ℝ) + g ≠ 0 := by linarith
  rw [LetterBound.limit, Real.div_rpow (f_pos hg hD).le (mul_pos hr' (f_pos hg ha)).le,
    Real.mul_rpow hr'.le (f_pos hg ha).le, centered hg hD, centered hg ha,
    Real.rpow_one_add' hr'.le h1, ← quotient hD r, ← quotient (mul_pos hg hD) r,
    Real.div_rpow (twice_nonneg hD) (mul_nonneg hr'.le (twice_nonneg ha)),
    Real.mul_rpow hr'.le (twice_nonneg ha), ← mul_div_assoc]
  ring

variable {I J : Type} [Fintype I] [Fintype J] {D g : ℝ}

theorem odds {P : Channel I J} (hd : Bounded (exp D) P) (i l : I) (j k : J) :
    (log ((P i).mass k) - log ((P i).mass j)) -
      (log ((P l).mass k) - log ((P l).mass j)) ≤ D := by
  have h := Real.log_le_log (ratio_pos P i l k j) (hd i l k j)
  rw [Real.log_exp, ratio, Real.log_div (mul_pos ((P i).pos k) ((P l).pos j)).ne'
    (mul_pos ((P i).pos j) ((P l).pos k)).ne',
    Real.log_mul ((P i).pos k).ne' ((P l).pos j).ne',
    Real.log_mul ((P i).pos j).ne' ((P l).pos k).ne'] at h
  linarith only [h]

/-- A one-letter comparison using alphabet size. -/
theorem center [Nonempty I] {P : Channel I J} (hd : Bounded (exp D) P)
    (hD : 0 < D) (hg : 0 < g) :
    ∃ q : Law J, ∀ i, moment g q.mass (P i) ≤
      A (Fintype.card J) D ^ g * A (Fintype.card J) (g*D) := by
  letI : Nonempty J := (P (Classical.arbitrary I)).nonempty
  obtain ⟨h, _, R⟩ := alphabet (fun i => (P i).mass) D hD
    (fun i => (P i).pos) (fun i => (P i).total) (odds hd)
  obtain ⟨hp, hn, hu⟩ := R g hg
  rw [← grid hg hD Fintype.card_pos]
  exact ⟨⟨reference g h, hp, hn⟩, hu⟩

theorem no_violation {m r : ℕ} (hg : 0 < g) : ¬ Violation m r D g := by
  intro bad
  have hD := (bad.interior hg).2
  obtain ⟨X, Y, _, _, p, Q, _, rfl, hd, _, fail⟩ := bad
  letI := p.nonempty
  obtain ⟨q, hq⟩ := center hd hD hg
  obtain ⟨i, hi⟩ := fail q.mass (fun j => (q.pos j).le) q.total
  exact (hq i).not_lt hi

theorem no_level (n : ℕ) (s : ℕ × ℝ) (hg : 0 < g) : ¬ violationAt n g s := by
  unfold violationAt
  split
  · exact no_violation hg
  · exact no_violation (inv_pos.mpr hg)

/-- A fixed prior bound using the smaller side of the rectangular channel. -/
theorem weight_bound (p : Law I) {P : Channel I J}
    (hg : 0 < g) (hd : Bounded (exp D) P) :
    L (min (Fintype.card I) (Fintype.card J)) D g ≤ Z g p P := by
  exact le_of_not_gt fun h => no_level _ _ hg (oriented_violation p P hg hd h)

/-- Equation (5), with varying alphabet sizes and diameters allowed. -/
theorem path_bound [Nonempty I] {W : Type} [Fintype W] {P : Channel I W}
    {levels : List (ℕ × ℝ)} (hg : 0 < g) (tree : Reply P levels) :
    (Fintype.card I : ℝ) ^ (-g⁻¹) * (levels.map (proposed (Fintype.card I) g)).prod
      ≤ commonMass P := by
  by_contra! bad
  obtain ⟨s, _, hv⟩ := equation_six_failure hg tree bad
  exact no_level _ s hg hv

/-- A common alphabet size and a common diameter at all nodes, as in (5). -/
theorem fixed_horizon [Nonempty I] {W : Type} [Fintype W] {P : Channel I W}
    {V T : ℕ} (hg : 0 < g) (tree : Reply P (List.replicate T (V, D))) :
    (Fintype.card I : ℝ) ^ (-g⁻¹) * (L (min (Fintype.card I) V) D g) ^ T
      ≤ commonMass P := by
  simpa only [List.map_replicate, List.prod_replicate, proposed] using path_bound hg tree

end SharedReply
end

#print axioms SharedReply.centered
#print axioms SharedReply.grid
#print axioms SharedReply.center
#print axioms SharedReply.no_violation
#print axioms SharedReply.weight_bound
#print axioms SharedReply.path_bound
#print axioms SharedReply.fixed_horizon
