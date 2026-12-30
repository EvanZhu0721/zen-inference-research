import Unread
import JointOutput

/-!
# From terminal overlap to the output of a finite protocol

A tape chooses a tree independently of the input. Each leaf then uses the
same stochastic readout under both laws. The common part of the two leaf
laws survives both operations, even if the output hides the tape.
-/

noncomputable section
namespace Unread

open Finset
open M3Coins (Protocol output)

variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable {μ : Law Q} {t p : ℝ}

/-- A deterministic payment for every query tree, with prior `p` on side one. -/
def AvgTV (μ : Law Q) (t p : ℝ) : Prop :=
  ∀ T : M3Paid.Tree Q,
    t * (1 - ∑ a : T.Leaf, min (M3Paid.terminal (μ false) id T a)
                                (M3Paid.terminal (μ true) id T a)) ≤
      (1-p) * M3Paid.cost (μ false) id T + p * M3Paid.cost (μ true) id T

variable {R Y : Type} [Fintype R] [Fintype Y]

/-- Send the common leaf mass through the actual emission kernel, then
forget the tape. The resulting vector lies below each output law. -/
private theorem output_overlap (μ : Law Q) (A : Protocol R Q Y) :
    (∑ r, A.weight r * ∑ a : (A.tree r).Leaf,
      min (M3Paid.terminal (μ false) id (A.tree r) a)
          (M3Paid.terminal (μ true) id (A.tree r) a)) ≤
    ∑ y, min (output (μ false) (A.channel id) y)
             (output (μ true) (A.channel id) y) := by
  let common (r : R) (a : (A.tree r).Leaf) :=
    min (M3Paid.terminal (μ false) id (A.tree r) a)
        (M3Paid.terminal (μ true) id (A.tree r) a)
  have below (b : Bool) (y : Y) :
      (∑ r, A.weight r * output (common r) (A.emit r) y) ≤
        output (μ b) (A.channel id) y := by
    rw [A.output_eq]
    refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (A.nonneg r)
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (A.emit_nonneg r a y)
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  calc
    _ = ∑ y, ∑ r, A.weight r * output (common r) (A.emit r) y := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← mul_sum]
      unfold output
      rw [sum_comm (s := univ (α := Y))]
      simp only [← mul_sum, A.emit_total, mul_one, common]
    _ ≤ _ := sum_le_sum fun y _ => le_min (below false y) (below true y)

private theorem output_mass (hμ : Probability μ) (A : Protocol R Q Y) (b : Bool) :
    ∑ y, output (μ b) (A.channel id) y = 1 :=
  M3Coins.output_total _ _ (hμ.total b) (A.channel_total id)

/-- A leaf bound with a given prior pays for the TV of the final outputs.
The prior interval gives the cost its probabilistic interpretation. -/
theorem protocol_bound (hμ : Probability μ) (ht : 0 ≤ t)
    (_hp : 0 ≤ p) (_hp' : p ≤ 1) (h : AvgTV μ t p) (A : Protocol R Q Y) :
    t * JointCost.tv (output (μ false) (A.channel id)) (output (μ true) (A.channel id)) ≤
      (1-p) * A.average (μ false) id + p * A.average (μ true) id := by
  rw [JointCost.tv_overlap _ _ (output_mass hμ A false) (output_mass hμ A true)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (output_overlap μ A) 1) ht) ?_
  have paid := sum_le_sum (s := univ) fun r _ =>
    mul_le_mul_of_nonneg_left (h (A.tree r)) (A.nonneg r)
  simp only [mul_add, mul_left_comm (A.weight _) t, mul_left_comm (A.weight _) (1-p),
    mul_left_comm (A.weight _) p, sum_add_distrib, ← mul_sum] at paid
  simpa only [mul_sub (A.weight _) 1, mul_one, sum_sub_distrib, A.total, A.average_eq]
    using paid

/-- Convert any lower bound on the prior cost to a witness in the actual
mixture support. This excludes the ignored side at a degenerate prior. -/
theorem support_bound (hμ : Probability μ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (A : Protocol R Q Y) {c : ℝ}
    (hc : c ≤ (1-p) * A.average (μ false) id + p * A.average (μ true) id) :
    ∃ x, 0 < (1-p) * μ false x + p * μ true x ∧ c ≤ A.expected x := by
  let mix (x : Bits Q) := (1-p) * μ false x + p * μ true x
  have hn (x) : 0 ≤ mix x :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (hμ.nn false x))
      (mul_nonneg hp (hμ.nn true x))
  have total : ∑ x, mix x = 1 := by
    simp only [mix, sum_add_distrib, ← mul_sum, hμ.total, mul_one, sub_add_cancel]
  obtain ⟨x, hx, hcost⟩ := M3Coins.support_witness mix A.expected hn total
  refine ⟨x, lt_of_le_of_ne (hn x) (Ne.symm hx), hc.trans ?_⟩
  simpa only [mix, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
    Protocol.average, id_eq] using hcost

/-- The two conditional errors receive equal weight, even when the cost
prior is asymmetric. A constant classifier can have small tilted error. -/
theorem boolean_bound (hμ : Probability μ) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : AvgTV μ t p) (A : Protocol R Q Bool) (ε : ℝ)
    (ok : (output (μ false) (A.channel id) true +
           output (μ true) (A.channel id) false) / 2 ≤ ε) :
    (1 - 2 * ε) * t ≤ (1-p) * A.average (μ false) id + p * A.average (μ true) id := by
  refine le_trans ?_ (protocol_bound hμ ht hp hp' h A)
  rw [mul_comm, JointCost.tv_overlap _ _ (output_mass hμ A false) (output_mass hμ A true),
    Fintype.sum_bool]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) ht
  exact (add_le_add (min_le_left _ _) (min_le_right _ _)).trans (by linarith only [ok])

/-- An error guarantee is needed only on inputs of positive conditional mass.
It yields one expensive input, without selecting its hidden side in advance. -/
theorem pointwise_bound (hμ : Probability μ) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : AvgTV μ t p) (A : Protocol R Q Bool) (ε : ℝ)
    (ok : ∀ b x, μ b x ≠ 0 → A.channel id x (!b) ≤ ε) :
    ∃ x, 0 < (1-p) * μ false x + p * μ true x ∧ (1 - 2 * ε) * t ≤ A.expected x := by
  have side (b : Bool) : output (μ b) (A.channel id) (!b) ≤ ε := by
    calc
      _ ≤ ∑ x, μ b x * ε := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : μ b x = 0
        · rw [hx, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (ok b x hx) (hμ.nn b x)
      _ = ε := by rw [← sum_mul, hμ.total, one_mul]
  refine support_bound hμ hp hp' A (boolean_bound hμ ht hp hp' h A ε ?_)
  have hf := side false
  have ht' := side true
  simp only [Bool.not_false, Bool.not_true] at hf ht'
  linarith only [hf, ht']

/-- A deterministic labelling of one tree realizes exactly its overlap as
the sum of the two error probabilities. Break ties in favour of true. -/
private theorem leaf_test (μ : Law Q) (T : M3Paid.Tree Q) :
    ∃ A : Protocol Unit Q Bool,
      (∀ b, A.average (μ b) id = M3Paid.cost (μ b) id T) ∧
      output (μ false) (A.channel id) true + output (μ true) (A.channel id) false =
        ∑ a : T.Leaf, min (M3Paid.terminal (μ false) id T a)
                          (M3Paid.terminal (μ true) id T a) := by
  let label (a : T.Leaf) :=
    if M3Paid.terminal (μ false) id T a ≤ M3Paid.terminal (μ true) id T a then true else false
  let A : Protocol Unit Q Bool := Protocol.labelled (fun _ => 1) (fun _ => zero_le_one)
    (by simp) (fun _ => T) (fun _ => label)
  refine ⟨A, fun b => ?_, ?_⟩
  · rw [A.average_eq]
    simp [A, Protocol.labelled]
  · rw [A.output_eq, A.output_eq]
    simp [output, A, Protocol.labelled]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases le_or_gt (M3Paid.terminal (μ false) id T a)
        (M3Paid.terminal (μ true) id T a) with h | h
    · simp [label, h, min_eq_left h]
    · simp [label, not_le.mpr h, min_eq_right h.le]

/-- With positive scale, the coefficient 2 forces fair error weights.
The two constant protocols force the weights, and a leaf test recovers
the full deterministic hypothesis from Boolean decisions alone. -/
theorem boolean_iff (hμ : Probability μ) (ht : 0 < t)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (z : ℝ) :
    (∀ (S : Type) [Fintype S] (A : Protocol S Q Bool),
      (1 - 2 * ((1-z) * output (μ false) (A.channel id) true +
                 z * output (μ true) (A.channel id) false)) * t ≤
        (1-p) * A.average (μ false) id + p * A.average (μ true) id) ↔
      z = 1/2 ∧ AvgTV μ t p := by
  constructor
  · intro all
    have constant (b : Bool) :
        1 - 2 * ((1-z) * (if b = true then 1 else 0) +
                 z * (if b = false then 1 else 0)) ≤ 0 := by
      let A : Protocol Unit Q Bool := Protocol.labelled (fun _ => 1) (fun _ => zero_le_one)
        (by simp) (fun _ => .stop) (fun _ _ => b)
      have out (s y : Bool) : output (μ s) (A.channel id) y = if b = y then 1 else 0 := by
        simp [output, A, Protocol.channel, Protocol.labelled, ← sum_mul, hμ.total]
      have cost (s : Bool) : A.average (μ s) id = 0 := by
        simp [A, Protocol.average, Protocol.expected, Protocol.labelled,
          M3Paid.Tree.probes, M3Paid.Tree.work]
      apply (mul_le_mul_right ht).mp
      simpa only [out, cost, mul_zero, zero_mul, add_zero] using all Unit A
    have hz : z = 1/2 := by
      have hf := constant false
      have ht' := constant true
      norm_num at hf ht'
      linarith only [hf, ht']
    refine ⟨hz, ?_⟩
    subst z
    intro T
    obtain ⟨A, cost, err⟩ := leaf_test μ T
    have test := all Unit A
    rw [cost, cost] at test
    rw [← err]
    linarith only [test]
  · rintro ⟨rfl, h⟩ S inst A
    linarith only [boolean_bound hμ ht.le hp hp' h A _ le_rfl]

#print axioms protocol_bound
#print axioms support_bound
#print axioms boolean_bound
#print axioms pointwise_bound
#print axioms boolean_iff

end Unread
