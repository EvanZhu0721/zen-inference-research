import Unread

/-!
# From a mask certificate to the cost of a physical tree

Carry the original two laws restricted to the current mask, without
renormalizing either one. Each probe costs the incoming mass on its side
and removes at most one free coordinate. Repeated probes can leave the
width unchanged. All sums include leaves with inconsistent answers.
-/

noncomputable section
namespace Unread
open Finset

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  {w : Law I} {μ : Law Q} {K : Mask Q → V} {D : (I → V) → V}
  {F G : Price} {t s : ℝ}

namespace PhysicalTree

private def restricted (μ : Law Q) (M : Mask Q) : Law Q :=
  fun b x => if inside M x then μ b x else 0

private def overlap (ν : Law Q) (T : M3Paid.Tree Q) : ℝ :=
  ∑ a : T.Leaf, min (M3Paid.terminal (ν false) id T a)
    (M3Paid.terminal (ν true) id T a)

private theorem inside_pin (M : Mask Q) (i : Q) (a : Bool) (x : Bits Q) :
    inside (pin M i a) x = (inside M x && (x i == a)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [inside, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    have hi := h i
    simp [pin] at hi
    refine ⟨fun j => ?_, hi.2⟩
    by_cases hj : j = i
    · subst j
      exact hi.1
    · simpa [pin, hj] using h j
  · rintro ⟨h, ha⟩ j
    by_cases hj : j = i
    · subst j
      subst a
      simp [pin, h i]
    · simpa [pin, hj] using h j

private theorem restricted_pin (M : Mask Q) (i : Q) (a b : Bool) (x : Bits Q) :
    restricted μ (pin M i a) b x =
      if x i == a then restricted μ M b x else 0 := by
  unfold restricted
  rw [inside_pin]
  cases x i <;> cases a <;> simp

private theorem mass_nn (h : Probability μ) (M : Mask Q) : NN (mass μ M) := by
  intro b
  apply sum_nonneg
  intro x _
  exact ite_nonneg (h.nn b x) le_rfl

private theorem mass_pin (M : Mask Q) (i : Q) (b : Bool) :
    mass μ (pin M i false) b + mass μ (pin M i true) b = mass μ M b := by
  change (∑ x, restricted μ (pin M i false) b x) +
    (∑ x, restricted μ (pin M i true) b x) = ∑ x, restricted μ M b x
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [restricted_pin, restricted_pin]
  cases x i <;> simp

/-- Even a contradictory answer can remove at most one free coordinate. -/
private theorem free_pin (M : Mask Q) (i : Q) (a : Bool) :
    free M ≤ free (pin M i a) + 1 := by
  let f (N : Mask Q) (j : Q) : ℝ := if N j false && N j true then 1 else 0
  calc
    free M ≤ ∑ j, (f (pin M i a) j + if j = i then 1 else 0) := by
      apply sum_le_sum
      intro j _
      by_cases hj : j = i
      · subst j
        cases a <;> simp [f, pin] <;> split <;> simp
      · simp [f, pin, hj]
    _ = free (pin M i a) + 1 := by
      rw [sum_add_distrib]
      simp [f, free]

/-- The incoming mass pays for the possible loss of one free bit. -/
private theorem credit_ask (h : Certificate μ K F t) (M : Mask Q) (i : Q) (b : Bool) :
    credit μ K M b ≤ mass μ M b +
      credit μ K (pin M i false) b + credit μ K (pin M i true) b := by
  have loss (a : Bool) := mul_le_mul_of_nonneg_right (free_pin M i a)
    (mass_nn h.prob (pin M i a) b)
  unfold credit
  rw [← mass_pin (μ := μ) M i b]
  linarith only [loss false, loss true, h.split M i b]

/-- Physical cost charges one probe even if the mask already fixes its answer. -/
private theorem cost_ask (M : Mask Q) (i : Q) (l r : M3Paid.Tree Q) (b : Bool) :
    M3Paid.cost (restricted μ M b) id (.ask i l r) = mass μ M b +
      M3Paid.cost (restricted μ (pin M i false) b) id l +
      M3Paid.cost (restricted μ (pin M i true) b) id r := by
  change _ = (∑ x, restricted μ M b x) + _ + _
  unfold M3Paid.cost
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [restricted_pin, restricted_pin]
  simp only [id_eq, M3Paid.Tree.probes, M3Paid.Tree.work]
  cases x i <;> simp [mul_add]

private theorem overlap_ask (M : Mask Q) (i : Q) (l r : M3Paid.Tree Q) :
    overlap (restricted μ M) (.ask i l r) =
      overlap (restricted μ (pin M i false)) l +
      overlap (restricted μ (pin M i true)) r := by
  unfold overlap
  rw [M3Paid.Tree.sum_ask]
  congr 1
  all_goals
    apply sum_congr rfl
    intro a _
    congr 1
    all_goals
      unfold M3Paid.terminal M3Paid.mass
      apply sum_congr rfl
      intro x _
      rw [restricted_pin]
      simp only [id_eq, M3Paid.Tree.accepts]
      rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;> simp [hx]

private theorem overlap_stop (M : Mask Q) :
    overlap (restricted μ M) .stop = min (mass μ M false) (mass μ M true) := by
  change (∑ a : Unit, min (M3Paid.terminal (restricted μ M false) id .stop a)
    (M3Paid.terminal (restricted μ M true) id .stop a)) = _
  simp [M3Paid.terminal, M3Paid.mass, M3Paid.Tree.accepts, mass, restricted]

private theorem cost_stop (ν : Law Q) (b : Bool) : M3Paid.cost (ν b) id .stop = 0 := by
  simp [M3Paid.cost, M3Paid.Tree.probes, M3Paid.Tree.work]

private theorem inner_vec (u v : ℝ) (a : V) :
    inner (vec u v) a = u * a false + v * a true := rfl

/-- Restricted weights keep their original scale. At a stop the certificate
applies even when neither law gives the mask any mass. -/
private theorem subtree (h : Certificate μ K F t) {p : ℝ} (hp : Visible F t p)
    (M : Mask Q) (T : M3Paid.Tree Q) :
    inner (vec (1-p) p) (credit μ K M) ≤ t * overlap (restricted μ M) T +
      ((1-p) * M3Paid.cost (restricted μ M false) id T +
        p * M3Paid.cost (restricted μ M true) id T) := by
  obtain ⟨_, hp0, hp1, hvis⟩ := hp
  have hcomp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  induction T generalizing M with
  | stop =>
    rw [overlap_stop, cost_stop, cost_stop, mul_zero, mul_zero, add_zero, add_zero]
    have hn : NN (vec (1-p) p) := by
      intro b
      cases b
      · exact hcomp
      · exact hp0
    exact (h.fits M _ hn).trans (hvis _ (mass_nn h.prob M))
  | ask i l r il ir =>
    specialize il (pin M i false)
    specialize ir (pin M i true)
    rw [overlap_ask, cost_ask, cost_ask]
    simp only [inner_vec] at il ir ⊢
    have side0 := mul_le_mul_of_nonneg_left (credit_ask h M i false) hcomp
    have side1 := mul_le_mul_of_nonneg_left (credit_ask h M i true) hp0
    apply (add_le_add side0 side1).trans
    have both := add_le_add (le_refl ((1-p) * mass μ M false + p * mass μ M true))
      (add_le_add il ir)
    simp only [mul_add, add_assoc, add_left_comm, add_comm] at both ⊢
    exact both

private theorem restricted_full : restricted μ (full Q) = μ := by
  funext b x
  simp [restricted, inside, full]

private theorem credit_full (h : Certificate μ K F t) (b : Bool) :
    credit μ K (full Q) b = t := by
  have hm : mass μ (full Q) b = 1 := by
    change (∑ x, restricted μ (full Q) b x) = 1
    rw [restricted_full, h.prob.total]
  simp [credit, hm, h.initial, free, full]

/-- Check the tempting equality between physical cost and width. For any
queried bit the tree pays twice, every consistent record has width one,
and the two contradictory records have zero mass on each side. -/
private theorem repeat_probe (h : Probability μ) (i : Q) (a b : Bool) :
    M3Paid.cost (μ b) id (.ask i (.ask i .stop .stop) (.ask i .stop .stop)) = 2 ∧
    width (pin (pin (full Q) i a) i a) = 1 ∧
    mass μ (pin (pin (full Q) i a) i (!a)) b = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ∑ x, μ b x * 2 := by
        apply sum_congr rfl
        intro x _
        norm_num [M3Paid.Tree.probes, M3Paid.Tree.work]
      _ = 2 := by rw [← sum_mul, h.total, one_mul]
  · have hf : free (pin (pin (full Q) i a) i a) =
        ∑ j : Q, ((1 : ℝ) - if j = i then 1 else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        cases a <;> simp [pin, full]
      · simp [pin, full, hj]
    simp [width, hf, sum_sub_distrib]
  · change (∑ x, restricted μ (pin (pin (full Q) i a) i (!a)) b x) = 0
    apply sum_eq_zero
    intro x _
    rw [restricted_pin, restricted_pin]
    cases a <;> cases x i <;> simp

end PhysicalTree

open PhysicalTree in
/-- The prior-weighted number of physical probes bounds the separation
of the two terminal laws at scale `t`. -/
theorem tree_bound (h : Certificate μ K F t) {p : ℝ} (hp : Visible F t p)
    (T : M3Paid.Tree Q) :
    t * (1 - ∑ a : T.Leaf, min (M3Paid.terminal (μ false) id T a)
      (M3Paid.terminal (μ true) id T a)) ≤
    (1-p) * M3Paid.cost (μ false) id T + p * M3Paid.cost (μ true) id T := by
  have root := subtree h hp (full Q) T
  rw [restricted_full, inner_vec, credit_full h, credit_full h] at root
  unfold overlap at root
  linarith only [root]

#print axioms PhysicalTree.repeat_probe
#print axioms tree_bound

end Unread
