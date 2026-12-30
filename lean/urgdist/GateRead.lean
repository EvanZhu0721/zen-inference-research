import GateHeight
import PriceLift
import UnreadFraction

/-!
# Sampling a channel indexed by a Boolean value

The cost prior is determined by visibility. The two conditional TV errors
enter the separation bound with equal coefficients, even for a tilted cost.
-/

noncomputable section
namespace Unread

open Finset
open M3Coins (Protocol output)
open JointCost (tv)

variable {Q R I Y : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [Fintype I] [Fintype Y]
  {μ : Law Q} {f : Bits Q → Bool} {C : Mask Q → V} {F : Price} {t p ε : ℝ}

/-- Averaging the requested channel over a side recovers its target row. -/
theorem output_of_value (hμ : Probability μ) (hf : ∀ b x, μ b x ≠ 0 → f x = b)
    (K : Bool → Y → ℝ) (b : Bool) :
    output (μ b) (fun x => K (f x)) = K b := by
  funext y
  calc
    _ = ∑ x, μ b x * K b y := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : μ b x = 0
      · rw [hx, zero_mul, zero_mul]
      · simp only [hf b x hx]
    _ = _ := by rw [← sum_mul, hμ.total, one_mul]

/-- TV after averaging is bounded by the mean of the input-wise TVs. -/
theorem tv_output_le_mean {X : Type} [Fintype X] {ν : X → ℝ}
    (hn : ∀ x, 0 ≤ ν x) (P D : X → Y → ℝ) :
    tv (output ν P) (output ν D) ≤ ∑ x, ν x * tv (P x) (D x) := by
  unfold tv output
  simp only [mul_div_assoc', ← sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp_rw [mul_sum]
  rw [sum_comm (s := univ (α := X))]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun x _ => le_of_eq (by rw [abs_mul, abs_of_nonneg (hn x)])

/-- Mean input-wise TV under the mixture with true-side probability `q`. -/
def meanTV (μ : Law Q) (P D : Bits Q → Y → ℝ) (q : ℝ) : ℝ :=
  (1-q) * (∑ x, μ false x * tv (P x) (D x)) +
    q * (∑ x, μ true x * tv (P x) (D x))

/-- Convert an error budget under any interior prior to the balanced
budget used below. The cost prior need not be the error prior. -/
theorem meanTV_balanced_le (hμ : Probability μ) {P D : Bits Q → Y → ℝ}
    {q : ℝ} (hq : 0 < q) (hu : q < 1) (he : meanTV μ P D q ≤ ε) :
    meanTV μ P D (1/2) ≤ ε / (2 * min (1-q) q) := by
  have nn (b : Bool) : 0 ≤ ∑ x, μ b x * tv (P x) (D x) := by
    refine sum_nonneg fun x _ => mul_nonneg (hμ.nn b x) ?_
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  apply (le_div_iff (mul_pos (by norm_num) (lt_min (sub_pos.mpr hu) hq))).mpr
  refine le_trans ?_ he
  unfold meanTV
  linarith only [mul_le_mul_of_nonneg_right (min_le_left (1-q) q) (nn false),
    mul_le_mul_of_nonneg_right (min_le_right (1-q) q) (nn true)]

private theorem tv_chain (a b c d : Y → ℝ) :
    tv a d ≤ tv b a + tv b c + tv c d := by
  unfold tv
  rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun y _ => ?_
  rw [abs_sub_comm (b y) (a y)]
  exact (abs_sub_le _ (c y) _).trans (add_le_add_right (abs_sub_le _ (b y) _) _)

/-- The loss is the sum of the two conditional errors. The comparison
works for arbitrary finite arrays. TV has its probability meaning for laws. -/
theorem sampling_separation (hμ : Probability μ) (hf : ∀ b x, μ b x ≠ 0 → f x = b)
    (P : Bits Q → Y → ℝ) (K : Bool → Y → ℝ)
    (he : meanTV μ P (fun x => K (f x)) (1/2) ≤ ε) :
    tv (K false) (K true) - 2 * ε ≤ tv (output (μ false) P) (output (μ true) P) := by
  let D := fun x => K (f x)
  have chain := tv_chain (output (μ false) D) (output (μ false) P)
    (output (μ true) P) (output (μ true) D)
  have left := tv_output_le_mean (hμ.nn false) P D
  have right := tv_output_le_mean (hμ.nn true) P D
  rw [output_of_value hμ hf K, output_of_value hμ hf K] at chain
  rw [output_of_value hμ hf K] at left right
  unfold meanTV at he
  dsimp only [D] at left right
  linarith only [chain, left, right, he]

namespace Fraction

/-- The input first selects a containing cell using its weight. The readout
depends only on the cell index and is shared by both labels. -/
def channel (M : I → Mask Q) (a : I → ℝ) (L : I → Y → ℝ) (x : Bits Q) : Y → ℝ :=
  output (fun i => if inside (M i) x then a i else 0) L

theorem channel_stochastic {M : I → Mask Q} {a : I → ℝ} (hn : ∀ i, 0 ≤ a i)
    (h : ∀ x, polynomial M a x = 1) (L : I → Y → ℝ)
    (hL : ∀ i y, 0 ≤ L i y) (ht : ∀ i, ∑ y, L i y = 1) (x : Bits Q) :
    (∀ y, 0 ≤ channel M a L x y) ∧ ∑ y, channel M a L x y = 1 := by
  refine ⟨fun y => sum_nonneg fun i _ => mul_nonneg ?_ (hL i y),
    M3Coins.output_total _ _ (h x) ht⟩
  dsimp only
  split
  · exact hn i
  · exact le_rfl

/-- The two orders of averaging agree, including on overlapping cells. -/
theorem output_channel (μ : Law Q) (M : I → Mask Q) (a : I → ℝ) (L : I → Y → ℝ)
    (b : Bool) : output (μ b) (channel M a L) = output (report μ M a b) L := by
  rw [report_eq_output]
  funext y
  unfold channel output
  simp_rw [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- The report charge is the mixture mean of each input's expected width. -/
theorem cost_eq_mean (μ : Law Q) (M : I → Mask Q) (a : I → ℝ) (p : ℝ) :
    cost μ M a p = ∑ x, ((1-p) * μ false x + p * μ true x) *
      ∑ i, (if inside (M i) x then a i else 0) * width (M i) := by
  unfold cost
  simp only [report_eq_output, output, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  ring

end Fraction

variable {M : I → Mask Q} {a : I → ℝ}

/-- Exact sampling by a finite randomized protocol, with the physical
bits themselves available as probes. -/
theorem Certificate.protocol_sampling (hc : Certificate μ C F t) (hv : Visible F t p)
    (hf : ∀ b x, μ b x ≠ 0 → f x = b) (A : Protocol R Q Y) (K : Bool → Y → ℝ)
    (ok : ∀ x, A.channel id x = K (f x)) :
    t * tv (K false) (K true) ≤
      (1-p) * A.average (μ false) id + p * A.average (μ true) id := by
  have h := hc.protocol hv A
  rw [funext ok, output_of_value hc.prob hf K, output_of_value hc.prob hf K] at h
  exact h

/-- Finite protocols with an average TV guarantee over the two sides. -/
theorem Certificate.protocol_sampling_approx (hc : Certificate μ C F t) (hv : Visible F t p)
    (hf : ∀ b x, μ b x ≠ 0 → f x = b) (A : Protocol R Q Y) (K : Bool → Y → ℝ)
    (he : meanTV μ (A.channel id) (fun x => K (f x)) (1/2) ≤ ε) :
    t * (tv (K false) (K true) - 2 * ε) ≤
      (1-p) * A.average (μ false) id + p * A.average (μ true) id :=
  (mul_le_mul_of_nonneg_left (sampling_separation hc.prob hf _ K he) hv.1).trans
    (hc.protocol hv A)

/-- Charge the actual input-wise channel of a full fractional partition. -/
theorem Certificate.fraction_channel (hc : Certificate μ C F t) (ha : Additive C)
    (hv : Visible F t p) (hn : ∀ i, 0 ≤ a i) (h : ∀ x, Fraction.polynomial M a x = 1)
    (L : I → Y → ℝ) (hL : ∀ i y, 0 ≤ L i y) (ht : ∀ i, ∑ y, L i y = 1) :
    t * tv (output (μ false) (Fraction.channel M a L))
      (output (μ true) (Fraction.channel M a L)) ≤ Fraction.cost μ M a p := by
  rw [Fraction.output_channel, Fraction.output_channel]
  exact fraction_readout_bound hc ha hv hn h L hL ht

/-- Exact sampling by a fractional partition normalized at every input. -/
theorem Certificate.fraction_sampling (hc : Certificate μ C F t) (ha : Additive C)
    (hv : Visible F t p) (hf : ∀ b x, μ b x ≠ 0 → f x = b)
    (hn : ∀ i, 0 ≤ a i) (h : ∀ x, Fraction.polynomial M a x = 1)
    (L : I → Y → ℝ) (hL : ∀ i y, 0 ≤ L i y) (ht : ∀ i, ∑ y, L i y = 1)
    (K : Bool → Y → ℝ) (ok : ∀ x, Fraction.channel M a L x = K (f x)) :
    t * tv (K false) (K true) ≤ Fraction.cost μ M a p := by
  have paid := hc.fraction_channel ha hv hn h L hL ht
  rw [funext ok, output_of_value hc.prob hf K, output_of_value hc.prob hf K] at paid
  exact paid

/-- Fractional sampling with an average TV guarantee. Only correctness
is relaxed. The partition identity is still imposed on the full cube. -/
theorem Certificate.fraction_sampling_approx (hc : Certificate μ C F t) (ha : Additive C)
    (hv : Visible F t p) (hf : ∀ b x, μ b x ≠ 0 → f x = b)
    (hn : ∀ i, 0 ≤ a i) (h : ∀ x, Fraction.polynomial M a x = 1)
    (L : I → Y → ℝ) (hL : ∀ i y, 0 ≤ L i y) (ht : ∀ i, ∑ y, L i y = 1)
    (K : Bool → Y → ℝ) (he : meanTV μ (Fraction.channel M a L) (fun x => K (f x)) (1/2) ≤ ε) :
    t * (tv (K false) (K true) - 2 * ε) ≤ Fraction.cost μ M a p :=
  (mul_le_mul_of_nonneg_left (sampling_separation hc.prob hf _ K he) hv.1).trans
    (hc.fraction_channel ha hv hn h L hL ht)

namespace SamplingBoundary

theorem bit_supported (b : Bool) (x : Bits Unit) (hx : bitLaw b x ≠ 0) : x () = b := by
  by_contra h
  simp [bitLaw, h] at hx

/-- The single physical bit admits unit scale at every cost prior. -/
theorem bit_admissible (hp : 0 ≤ p) (hu : p ≤ 1) :
    Additive (zeroK Unit) ∧ ∃ F, Certificate bitLaw (zeroK Unit) F 1 ∧ Visible F 1 p := by
  refine ⟨?_, fun c m => (c false + c true) * min (m false) (m true),
    bit_certificate ?_ ?_, by norm_num, hp, hu, ?_⟩
  · intro _ _ _
    simp [zeroK]
  · intro m c hm hc
    exact mul_nonneg (add_nonneg (hc _) (hc _)) (le_min (hm _) (hm _))
  · intro c _
    simp
  · intro m _
    simp [vec]

/-- The same zero-cost guess works in both models. For a target that
reveals the bit, the error equals the smaller prior weight. -/
theorem free_guess (p : ℝ) :
    let M := fun _ : Unit => full Unit
    let a := fun _ : Unit => (1 : ℝ)
    let K := fun b y : Bool => if b = y then (1 : ℝ) else 0
    (∀ b y, 0 ≤ K b y) ∧ (∀ b, ∑ y, K b y = 1) ∧ tv (K false) (K true) = 1 ∧
    (∀ i, 0 ≤ a i) ∧ (∀ x, Fraction.polynomial M a x = 1) ∧
    Fraction.cost bitLaw M a p = 0 ∧
    ∃ (A : Protocol Unit Unit Bool) (b : Bool),
      (∀ x, A.channel id x = Fraction.channel M a (fun _ => K b) x) ∧
      (1-p) * A.average (bitLaw false) id + p * A.average (bitLaw true) id = 0 ∧
      let e := meanTV bitLaw (A.channel id) (fun x => K (x ())) p
      e = min (1-p) p ∧ (p ≠ 1/2 → 2 * e < tv (K false) (K true)) := by
  intro M a K
  let b := if p ≤ 1-p then false else true
  let A : Protocol Unit Unit Bool := Protocol.labelled (fun _ => 1)
    (fun _ => zero_le_one) (by simp) (fun _ => .stop) (fun _ _ => b)
  have out (x : Bits Unit) : A.channel id x = K b := by
    funext y
    simp [A, Protocol.labelled, Protocol.channel, K]
  have gap : tv (K false) (K true) = 1 := by norm_num [tv, Fintype.sum_bool, K]
  refine ⟨?_, ?_, gap, fun _ => zero_le_one, ?_, ?_, A, b, ?_, ?_, ?_⟩
  · intro i y
    dsimp only [K]
    split <;> norm_num
  · intro i
    simp [K]
  · intro x
    simp [Fraction.polynomial, M, a, inside, full]
  · simp [Fraction.cost, M, width, free, full]
  · intro x
    rw [out]
    funext y
    simp [Fraction.channel, output, M, a, inside, full]
  · simp [A, Protocol.labelled, Protocol.average, Protocol.expected,
      M3Paid.Tree.probes, M3Paid.Tree.work]
  · intro e
    have side (s : Bool) :
        (∑ x, bitLaw s x * tv (A.channel id x) (K (x ()))) = tv (K b) (K s) := by
      simp_rw [out]
      exact congrFun (output_of_value (f := fun x => x ()) bit_prob bit_supported
        (fun i (_ : Unit) => tv (K b) (K i)) s) ()
    have err : e = min (1-p) p := by
      dsimp only [e, meanTV]
      rw [side, side]
      rcases le_or_gt p (1-p) with h | h
      · norm_num [b, h, min_eq_right h, tv, Fintype.sum_bool, K]
      · norm_num [b, not_le.mpr h, min_eq_left h.le, tv, Fintype.sum_bool, K]
    refine ⟨err, fun hp => ?_⟩
    rw [err, gap]
    rcases lt_or_gt_of_ne hp with h | h
    · linarith only [h, min_le_right (1-p) p]
    · linarith only [h, min_le_left (1-p) p]

end SamplingBoundary

end Unread

#print axioms Unread.output_of_value
#print axioms Unread.tv_output_le_mean
#print axioms Unread.meanTV_balanced_le
#print axioms Unread.sampling_separation
#print axioms Unread.Fraction.channel_stochastic
#print axioms Unread.Fraction.output_channel
#print axioms Unread.Fraction.cost_eq_mean
#print axioms Unread.Certificate.protocol_sampling
#print axioms Unread.Certificate.protocol_sampling_approx
#print axioms Unread.Certificate.fraction_channel
#print axioms Unread.Certificate.fraction_sampling
#print axioms Unread.Certificate.fraction_sampling_approx
#print axioms Unread.SamplingBoundary.bit_supported
#print axioms Unread.SamplingBoundary.bit_admissible
#print axioms Unread.SamplingBoundary.free_guess
