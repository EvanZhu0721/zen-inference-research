import Paid
import Mathlib.Tactic.Linarith

/-!
# Private tapes and finite output laws for recursive majority of three

The input, tape and reported symbol are separate finite spaces. The distribution
of the tape is common to both input laws. After fixing it we still allow
a stochastic readout of the terminal transcript. Only probes are charged.
-/

noncomputable section

namespace M3Coins

open Finset M3Paid M3Paid.Ternary

variable {I X Q R Y : Type}

/-! ## Positive parts and finite channels -/

/-- Weighted subadditivity. For unit weights this merges rows. For weights
summing to one it is finite Jensen. Neither case needs a division by mass. -/
theorem positivePart_sum [Fintype I] (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    max (∑ i, w i * f i) 0 ≤ ∑ i, w i * max (f i) 0 := by
  apply max_le
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
  · exact sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_right _ _)

/-- Jensen for the two hinges in (2), with no restriction on the total weight. -/
theorem H_sum [Fintype I] (w p q : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    H (∑ i, w i * p i) (∑ i, w i * q i) ≤ ∑ i, w i * H (p i) (q i) := by
  have first := positivePart_sum w (fun i => q i - p i) hw
  have second := positivePart_sum w (fun i => p i - 4 / 3 * q i) hw
  simp only [mul_sub, sum_sub_distrib] at first second
  rw [show (∑ i, w i * (4 / 3 * q i)) = 4 / 3 * ∑ i, w i * q i from by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _] at second
  unfold H
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left first (by norm_num : (0 : ℝ) ≤ 3 / 5))
    (mul_le_mul_of_nonneg_left second (by norm_num : (0 : ℝ) ≤ 2 / 5))) ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [mul_add, mul_left_comm (w i), mul_left_comm (w i)]

def divergence [Fintype Y] (p q : Y → ℝ) : ℝ := ∑ y, H (p y) (q y)

/-- Push an input law through a finite channel. -/
def output [Fintype X] (μ : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x, μ x * K x y

theorem output_total [Fintype X] [Fintype Y] (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∑ x, μ x = 1) (hK : ∀ x, ∑ y, K x y = 1) :
    ∑ y, output μ K y = 1 := by
  unfold output
  rw [sum_comm]
  simp only [← mul_sum, hK, mul_one, hμ]

/-- A shared stochastic readout can only decrease the score. -/
theorem data_processing [Fintype X] [Fintype Y] (p q : X → ℝ) (K : X → Y → ℝ)
    (hn : ∀ x y, 0 ≤ K x y) (ht : ∀ x, ∑ y, K x y = 1) :
    divergence (output p K) (output q K) ≤ divergence p q := by
  calc
    _ ≤ ∑ y, ∑ x, K x y * H (p x) (q x) := by
      refine sum_le_sum fun y _ => ?_
      simp only [output, mul_comm (p _) (K _ _), mul_comm (q _) (K _ _)]
      exact H_sum (fun x => K x y) p q (fun x => hn x y)
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, ht, one_mul, divergence]

/-- Discarding the private tape after mixing both output laws. -/
theorem mix_le [Fintype R] [Fintype Y] (w : R → ℝ) (p q : R → Y → ℝ)
    (hw : ∀ r, 0 ≤ w r) :
    divergence (output w p) (output w q) ≤ ∑ r, w r * divergence (p r) (q r) := by
  unfold divergence output
  simp_rw [mul_sum]
  rw [sum_comm (s := univ (α := R))]
  exact sum_le_sum fun y _ => H_sum w (fun r => p r y) (fun r => q r y) hw

/-! ## Physical execution -/

structure Protocol (R Q Y : Type) [Fintype R] [Fintype Y] where
  weight : R → ℝ
  nonneg : ∀ r, 0 ≤ weight r
  total : ∑ r, weight r = 1
  tree : R → M3Paid.Tree Q
  emit : ∀ r, (tree r).Leaf → Y → ℝ
  emit_nonneg : ∀ r t y, 0 ≤ emit r t y
  emit_total : ∀ r t, ∑ y, emit r t y = 1

namespace Protocol

variable [Fintype R] [Fintype Y]

/-- Ordinary output maps, including Boolean labels, require no extra coins. -/
def labelled [DecidableEq Y] (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (ht : ∑ r, w r = 1)
    (T : R → M3Paid.Tree Q) (label : ∀ r, (T r).Leaf → Y) : Protocol R Q Y where
  weight := w
  nonneg := hw
  total := ht
  tree := T
  emit r t y := if label r t = y then 1 else 0
  emit_nonneg _ _ _ := by dsimp only; split <;> norm_num
  emit_total _ _ := by simp

variable (A : Protocol R Q Y)

/-- The actual conditional output law on a given physical input. -/
def channel (bit : X → Q → Bool) (x : X) (y : Y) : ℝ :=
  ∑ r, A.weight r * A.emit r ((A.tree r).run (bit x)) y

theorem channel_nonneg (bit : X → Q → Bool) (x : X) (y : Y) :
    0 ≤ A.channel bit x y :=
  sum_nonneg fun r _ => mul_nonneg (A.nonneg r) (A.emit_nonneg r _ y)

theorem channel_total (bit : X → Q → Bool) (x : X) :
    ∑ y, A.channel bit x y = 1 := by
  unfold channel
  rw [sum_comm]
  simp only [← mul_sum, A.emit_total, mul_one, A.total]

def expected (bits : Q → Bool) : ℝ :=
  ∑ r, A.weight r * (A.tree r).probes bits

variable [Fintype X]

def average (μ : X → ℝ) (bit : X → Q → Bool) : ℝ :=
  ∑ x, μ x * A.expected (bit x)

theorem average_eq (μ : X → ℝ) (bit : X → Q → Bool) :
    A.average μ bit = ∑ r, A.weight r * cost μ bit (A.tree r) := by
  unfold average expected cost
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Resolve the leaf from the executed path, including zero-probability paths. -/
theorem terminal_output (μ : X → ℝ) (bit : X → Q → Bool) (T : M3Paid.Tree Q)
    (k : T.Leaf → Y → ℝ) (y : Y) :
    output (terminal μ bit T) k y = ∑ x, μ x * k (T.run (bit x)) y := by
  classical
  unfold output
  simp_rw [terminal_eq, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem output_eq (μ : X → ℝ) (bit : X → Q → Bool) :
    output μ (A.channel bit) =
      output A.weight (fun r => output (terminal μ bit (A.tree r)) (A.emit r)) := by
  funext y
  change (∑ x, μ x * A.channel bit x y) =
    ∑ r, A.weight r * output (terminal μ bit (A.tree r)) (A.emit r) y
  simp only [terminal_output, channel, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun x _ => mul_left_comm _ _ _


/-- Convert any deterministic payment in the sense of `Paid` to a payment
for the final output distribution of a randomized protocol. -/
theorem paid {scale : ℝ} (hs : 0 ≤ scale) (μ ν : X → ℝ) (bit : X → Q → Bool)
    (hp : Paid scale H μ ν bit) :
    scale * divergence (output μ (A.channel bit)) (output ν (A.channel bit)) ≤
      A.average μ bit := by
  rw [A.output_eq, A.output_eq, A.average_eq]
  refine le_trans (mul_le_mul_of_nonneg_left (mix_le A.weight _ _ A.nonneg) hs) ?_
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (A.nonneg r)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hs) (hp (A.tree r))
  exact data_processing _ _ (A.emit r) (A.emit_nonneg r) (A.emit_total r)

end Protocol

/-! ## Conditional output laws and query costs at height h -/

variable {h : ℕ} [Fintype R] [Fintype Y]

def sideLaw (A : Protocol R (Address h) Y) (a : Bool) : Y → ℝ :=
  output (law h a) (A.channel (probe h))

def sideCost (A : Protocol R (Address h) Y) (a : Bool) : ℝ :=
  A.average (law h a) (probe h)

theorem sideLaw_total (A : Protocol R (Address h) Y) (a : Bool) :
    ∑ y, sideLaw A a y = 1 :=
  output_total _ _ (law_total h a) (A.channel_total (probe h))

/-- Only the two output marginals need to agree with the specification. -/
theorem side_channel (ih : Invariant h) (A : Protocol R (Address h) Y)
    (D : Bool → Y → ℝ) (realizes : ∀ a, sideLaw A a = D a) (a : Bool) :
    (131 / 50 : ℝ) ^ h * divergence (D a) (D (!a)) ≤ sideCost A a := by
  rw [← realizes, ← realizes]
  exact A.paid (pow_nonneg (by norm_num) h) _ _ _ (ih a)

/-- An arbitrary channel K prescribed separately on every physical input. -/
theorem prescribed_channel (ih : Invariant h) (A : Protocol R (Address h) Y)
    (K : Input h → Y → ℝ) (realizes : ∀ x, A.channel (probe h) x = K x) (a : Bool) :
    (131 / 50 : ℝ) ^ h * divergence (output (law h a) K) (output (law h (!a)) K) ≤
      sideCost A a := by
  exact side_channel ih A (fun b => output (law h b) K)
    (fun b => congrArg (output (law h b)) (funext realizes)) a

/-- If the law is specified by the majority bit, use the proved support
property of the recursive input generator to recover those marginals. -/
theorem value_channel (ih : Invariant h) (A : Protocol R (Address h) Y)
    (D : Bool → Y → ℝ) (realizes : ∀ x, A.channel (probe h) x = D (value h x)) (a : Bool) :
    (131 / 50 : ℝ) ^ h * divergence (D a) (D (!a)) ≤ sideCost A a := by
  refine side_channel ih A D ?_ a
  intro b
  funext y
  calc
    _ = ∑ x, law h b x * D b y := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : law h b x = 0
      · rw [hx, zero_mul, zero_mul]
      · rw [realizes, law_support h b x hx]
    _ = _ := by rw [← sum_mul, law_total, one_mul]

/-! ## Boolean decisions -/

def error (A : Protocol R (Address h) Bool) (a : Bool) : ℝ :=
  sideLaw A a (!a)

/-- Mistake mass for one fixed tree on the indicated side. -/
def miss (T : M3Paid.Tree (Address h)) (label : T.Leaf → Bool) (a : Bool) : ℝ :=
  ∑ x, if label (T.run (probe h x)) = !a then law h a x else 0

/-- For an ordinary leaf labelling this really counts incorrect outcomes. -/
theorem labelled_error (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (ht : ∑ r, w r = 1)
    (T : R → M3Paid.Tree (Address h)) (label : ∀ r, (T r).Leaf → Bool) (a : Bool) :
    error (Protocol.labelled w hw ht T label) a =
      ∑ r, w r * miss (T r) (label r) a := by
  simp only [error, sideLaw, output, Protocol.channel, Protocol.labelled, miss, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun x _ => ?_
  rw [mul_left_comm]
  simp [mul_ite]

/-- Retain the two useful hinges. Dropping the other two only weakens the bound. -/
theorem binary_divergence (p q : Bool → ℝ) (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1)
    (a : Bool) :
    3 / 5 * max (1 - p (!a) - q a) 0 + 2 / 5 * max (1 - p (!a) - 4 / 3 * q a) 0 ≤
      divergence p q := by
  have splitBool (f : Bool → ℝ) : ∑ y, f y = f (!a) + f a := by
    cases a <;> simp [Fintype.sum_bool, add_comm]
  rw [splitBool] at hp hq
  unfold divergence
  rw [splitBool]
  have ha : 1 - p (!a) - q a = q (!a) - p (!a) := by linarith
  have hb : 1 - p (!a) = p a := by linarith
  rw [ha, hb]
  unfold H
  exact add_le_add
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_max_right _ _)))
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) (le_max_right _ _)))

/-- The asymmetric form charges the cost on side a only. -/
theorem error_bound (ih : Invariant h) (A : Protocol R (Address h) Bool) (a : Bool) :
    (131 / 50 : ℝ) ^ h *
      (3 / 5 * max (1 - error A a - error A (!a)) 0 +
       2 / 5 * max (1 - error A a - 4 / 3 * error A (!a)) 0) ≤ sideCost A a := by
  refine le_trans ?_ (side_channel ih A (sideLaw A) (fun _ => rfl) a)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) h)
  unfold error
  rw [Bool.not_not]
  exact binary_divergence _ _ (sideLaw_total A a) (sideLaw_total A (!a)) a


/-- The right-hand side of (1). It remains a lower bound for large ε,
although the intended nontrivial range is 0 ≤ ε < 1/2. -/
def bound (h : ℕ) (ε : ℝ) : ℝ :=
  (3 / 5 * (1 - 2 * ε) + 2 / 5 * max (1 - 7 * ε / 3) 0) * (131 / 50 : ℝ) ^ h

/-- Controlling each side's average error gives (1) on each side separately. -/
theorem side_bound (ih : Invariant h) (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : ∀ b, error A b ≤ ε) (a : Bool) :
    bound h ε ≤ sideCost A a := by
  refine le_trans ?_ (error_bound ih A a)
  unfold bound
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (pow_nonneg (by norm_num) h)
  · refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_left _ _)) (by norm_num)
    linarith only [ok a, ok (!a)]
  · refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (by norm_num)
    linarith only [ok a, ok (!a)]

/-- If only the balanced error is bounded, average the two charges before
using the error budget. The second hinge is convex across the two sides. -/
theorem average_bound (ih : Invariant h) (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : (error A false + error A true) / 2 ≤ ε) :
    bound h ε ≤ (sideCost A false + sideCost A true) / 2 := by
  have add := add_le_add (error_bound ih A false) (error_bound ih A true)
  simp only [Bool.not_false, Bool.not_true] at add
  refine le_trans ?_ (div_le_div_of_nonneg_right add (by norm_num))
  unfold bound
  rw [mul_comm, ← mul_add, mul_div_assoc ((131 / 50 : ℝ) ^ h)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) h)
  let e := error A false
  let f := error A true
  have first : 1 - 2 * ε ≤ (max (1 - e - f) 0 + max (1 - f - e) 0) / 2 := by
    linarith only [ok, le_max_left (1 - e - f) 0, le_max_left (1 - f - e) 0]
  have second : max (1 - 7 * ε / 3) 0 ≤
      (max (1 - e - 4 / 3 * f) 0 + max (1 - f - 4 / 3 * e) 0) / 2 := by
    apply max_le
    · linarith only [ok, le_max_left (1 - e - 4 / 3 * f) 0, le_max_left (1 - f - 4 / 3 * e) 0]
    · exact div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by norm_num)
  linarith only [first, second]

/-- Tape-first statement of (1), with no protocol or channel notation. -/
theorem finite_tape_average (ih : Invariant h) (w : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (ht : ∑ r, w r = 1) (T : R → M3Paid.Tree (Address h))
    (label : ∀ r, (T r).Leaf → Bool) (ε : ℝ)
    (ok : (∑ r, w r * ((miss (T r) (label r) false + miss (T r) (label r) true) / 2)) ≤ ε) :
    (3 / 5 * (1 - 2 * ε) + 2 / 5 * max (1 - 7 * ε / 3) 0) * (131 / 50 : ℝ) ^ h ≤
      ∑ r, w r * ((cost (law h false) (probe h) (T r) +
                    cost (law h true) (probe h) (T r)) / 2) := by
  have pair (f g : R → ℝ) :
      (∑ r, w r * ((f r + g r) / 2)) = ((∑ r, w r * f r) + ∑ r, w r * g r) / 2 := by
    simp only [div_eq_mul_inv, ← mul_assoc, mul_add, ← sum_mul, sum_add_distrib]
  rw [pair] at ok ⊢
  have hb := average_bound ih (Protocol.labelled w hw ht T label) ε
  rw [labelled_error, labelled_error] at hb
  simpa only [sideCost, Protocol.average_eq, Protocol.labelled, bound] using hb ok

/-! ## From inputwise accuracy to worst-case expected cost -/

theorem error_of_pointwise (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : ∀ x, A.channel (probe h) x (!(value h x)) ≤ ε) (a : Bool) :
    error A a ≤ ε := by
  calc
    _ ≤ ∑ x, law h a x * ε := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : law h a x = 0
      · rw [hx, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (law_nonneg h a x)
        simpa only [law_support h a x hx] using ok x
    _ = _ := by rw [← sum_mul, law_total, one_mul]

/-- A witness attaining at least the average can be taken in the support. -/
theorem support_witness [Fintype X] (μ f : X → ℝ) (hn : ∀ x, 0 ≤ μ x)
    (ht : ∑ x, μ x = 1) :
    ∃ x, μ x ≠ 0 ∧ (∑ z, μ z * f z) ≤ f x := by
  classical
  obtain ⟨z, hz, hz'⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  let s := univ.filter (fun x => μ x ≠ 0)
  have hne : s.Nonempty := ⟨z, mem_filter.mpr ⟨hz, hz'⟩⟩
  obtain ⟨x, hx, hmax⟩ := exists_max_image s f hne
  refine ⟨x, (mem_filter.mp hx).2, ?_⟩
  calc
    _ ≤ ∑ y, μ y * f x := by
      refine sum_le_sum fun y hy => ?_
      by_cases hzero : μ y = 0
      · rw [hzero, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hmax y (mem_filter.mpr ⟨hy, hzero⟩)) (hn y)
    _ = _ := by rw [← sum_mul, ht, one_mul]

/-- Equation (1) for finite private tapes. Each side contains a hard input. -/
theorem pointwise_bound (ih : Invariant h) (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : ∀ x, A.channel (probe h) x (!(value h x)) ≤ ε) (a : Bool) :
    ∃ x, value h x = a ∧ bound h ε ≤ A.expected (probe h x) := by
  obtain ⟨x, hx, hc⟩ := support_witness (law h a) (fun x => A.expected (probe h x))
    (law_nonneg h a) (law_total h a)
  exact ⟨x, law_support h a x hx, (side_bound ih A ε (error_of_pointwise A ε ok) a).trans hc⟩


/-! ## Failure of replacing independence by equal tape marginals

Suppose a free hint reveals the start of an agreeing cyclic pair. Under
either height-one input law the hint is uniform, but the prescribed probe
always returns the majority. No protocol above receives this hint.
-/

namespace Advice

def hint (x : J → Bool) : J :=
  if x 0 = x 1 then 0 else if x 1 = x 2 then 1 else 2

def previous (t : J) : J := if t = 0 then 2 else if t = 1 then 0 else 1

/-- The hint has exactly the same uniform law conditional on either side. -/
theorem uniform (a : Bool) (t : J) :
    (∑ x, law 1 a x * (if hint x = t then (1 : ℝ) else 0)) = 1 / 3 := by
  classical
  have placement : ∀ (b : Bool) (r j : J), hint (side b r) = j ↔ r = previous j := by
    decide
  have atom (r : J) (x : J → Bool) :
      product (given point a r) x = if x = side a r then 1 else 0 := by
    split
    · subst x
      simp [product, given, point]
    · rename_i hx
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      exact prod_eq_zero (mem_univ j) (by simp [given, point, hj])
  change (∑ x : J → Bool, parent point a x * (if hint x = t then (1 : ℝ) else 0)) = 1 / 3
  unfold parent mean
  simp only [mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  simp only [atom, ite_mul, one_mul, zero_mul]
  simp [placement]

def readAt (t : J) : M3Paid.Tree (Address 1) := .ask (t, ()) .stop .stop

def report (t : J) : (readAt t).Leaf → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

/-- Correct even for unanimous inputs, which have zero mass under both laws. -/
theorem correct (x : Input 1) :
    report (hint x) ((readAt (hint x)).run (probe 1 x)) = value 1 x := by
  have agree (v : J → Bool) : v (hint v) = majority v := by
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;>
      simp [hint, majority, h0, h1, h2]
  have reads (t : J) : report t ((readAt t).run (probe 1 x)) = x t := by
    change (Sum.elim (fun _ : Unit => false) (fun _ : Unit => true)
      (if (show Bool from x t) then Sum.inr () else Sum.inl ())) = x t
    cases x t <;> rfl
  exact (reads (hint x)).trans (agree x)

/-- The cost with such advice violates (1) at zero error on both sides. -/
theorem cheaper (a : Bool) :
    (∑ x, law 1 a x * (readAt (hint x)).probes (probe 1 x)) < bound 1 0 := by
  have one (x : Input 1) : (readAt (hint x)).probes (probe 1 x) = 1 := by
    simp [readAt, M3Paid.Tree.probes, M3Paid.Tree.work]
  simp only [one, mul_one, law_total]
  norm_num [bound]

end Advice

end M3Coins

#print axioms M3Coins.positivePart_sum
#print axioms M3Coins.H_sum
#print axioms M3Coins.data_processing
#print axioms M3Coins.mix_le
#print axioms M3Coins.Protocol.paid
#print axioms M3Coins.side_channel
#print axioms M3Coins.prescribed_channel
#print axioms M3Coins.value_channel
#print axioms M3Coins.error_bound
#print axioms M3Coins.side_bound
#print axioms M3Coins.average_bound
#print axioms M3Coins.finite_tape_average
#print axioms M3Coins.pointwise_bound
#print axioms M3Coins.Advice.uniform
#print axioms M3Coins.Advice.correct
#print axioms M3Coins.Advice.cheaper
