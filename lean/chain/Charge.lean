import CutKernel

/-! Cutting at a report and reflecting the right segment. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I J Z : Type} [Fintype I] [Fintype J] [Fintype Z]

def join (p : EndLaw I) (q : EndLaw J) (a b : ℝ) : ℝ :=
  ∑ i, ∑ j, max (b * p.M i * q.A j) (a * p.A i * q.M j)

def swap (e : Device Z) : Device Z := ⟨e.b, e.a, e.hb, e.ha⟩

@[simp] theorem swap_twice (e : Device Z) : swap (swap e) = e := rfl

theorem join_symm (p : EndLaw I) (q : EndLaw J) (a b : ℝ) :
    join p q a b = join q p b a := by
  unfold join
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    (max_comm _ _).trans (congrArg₂ max (by ring) (by ring))

theorem join_overlap (p : EndLaw I) (q : EndLaw J) (a b : ℝ) :
    join p q a b + overlap p q a b = b * (excess p + 1) + a * (excess q + 1) := by
  unfold join overlap excess
  simp only [← sum_add_distrib, max_add_min, sub_add_cancel]
  simp only [sum_add_distrib, ← mul_sum, p.prob.total, q.prob.total, mul_one]
  simp_rw [← sum_mul, ← mul_sum, p.prob.total, mul_one]

theorem join_step (p : EndLaw I) (q : EndLaw J) (e : Device Z) :
    join (step p e) q 1 1 = ∑ z, join p q (e.a z) (e.b z) := by
  unfold join
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [step, one_mul]
  rw [max_mul_of_nonneg _ _ (q.prob.nn _), max_assoc,
    max_eq_right (mul_le_mul_of_nonneg_left (q.dom _) (mul_nonneg (p.prob.nn _) (e.ha.nn _)))]
  congr 1 <;> ring

theorem join_shift (p : EndLaw I) (q : EndLaw J) (e : Device Z) :
    join (step p e) q 1 1 = join p (step q (swap e)) 1 1 := by
  rw [join_step, join_symm p, join_step]
  exact sum_congr rfl fun z _ => join_symm p q (e.a z) (e.b z)

theorem join_empty (p : EndLaw I) : join p empty 1 1 = excess p + 1 := by
  simp [join, empty, excess, max_eq_left (p.dom _)]

theorem join_mid (p : EndLaw I) (q : EndLaw J) (e : Device Z) :
    join (step p e) q 1 1 = mid p q e + 1 := by
  rw [join_step]
  have he := sum_congr (show (univ : Finset Z) = univ from rfl) (fun z _ =>
    join_overlap p q (e.a z) (e.b z))
  simp only [sum_add_distrib, ← sum_mul, e.ha.total, e.hb.total, one_mul] at he
  unfold mid
  linarith

theorem reflect (p : EndLaw I) : join p p 1 1 = 2 * energy p + 1 := by
  have h := join_overlap p p 1 1
  unfold energy K
  linarith

theorem difference (p : EndLaw I) (e : Device Z) :
    2 * (energy (step p e) - energy p) =
    ∑ z, (e.a z * K p p + e.b z * K (step p e) (step p e) -
          2 * overlap p (step p e) (e.a z) (e.b z)) := by
  have h := join_mid p (step p e) e
  rw [reflect] at h
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, e.ha.total, e.hb.total, ← mul_sum]
  unfold mid energy at *
  linarith

@[simp] theorem energy_empty : energy empty = 0 := by
  simp [energy, excess, K, overlap, empty]

end Switch.Cut
