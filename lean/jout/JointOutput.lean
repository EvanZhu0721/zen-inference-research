import JointDefs
import Paid
import Coins

/-!
# From a joint stopped-tree witness to the law of a finite sample

The costs are physical probes. Both conditional experiments use the same
protocol, including its input-independent tape and its stochastic readout.
All sums include null records. The only recursive input to the proof is
`Witness u r h` at the requested height.
-/

noncomputable section
namespace JointCost

open Finset M3Paid M3Paid.Ternary M3Coins

variable {u r c d : ℝ} {h : ℕ} {I X R Y : Type}

namespace Output

/-! ## Pricing a single record -/

/-- For the larger mass, excess discount must be repaid twice on the
other side. A smaller mass already has its own discount capped at overlap. -/
private theorem balanced_left {x s : Pair} (hx : NN x) (hs : Fits u x s) :
    2 * s.1 + s.2 ≤ 3 * m x := by
  rcases le_total x.2 x.1 with h | h
  · have hz : e x.swap = 0 := by
      change min (max (x.2 - x.1) 0) x.1 = 0
      rw [max_eq_right (sub_nonpos.mpr h), min_eq_left hx.1]
    simpa only [hz, mul_zero, add_zero] using hs.2.1
  · have hz : e x = 0 := by
      unfold e
      rw [max_eq_right (sub_nonpos.mpr h), min_eq_left hx.2]
    have a := hs.1
    have b := hs.2.2.2
    rw [hz, mul_zero, add_zero] at a b
    linarith only [a, b]

/-- Equation (4), for arbitrary unnormalised coefficients and signed
discounts. In the middle cone only the two joint charges are needed. -/
theorem fits_le_F {x s : Pair} (hx : NN x) (hs : Fits u x s)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    c * s.1 + d * s.2 ≤ F u c d x := by
  have left := balanced_left hx hs
  have right : 2 * s.2 + s.1 ≤ 3 * m x := by
    have rev : Fits u x.swap s.swap := by
      simpa only [Fits, m, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap, min_comm]
        using And.intro hs.2.2.1 (And.intro hs.2.2.2 (And.intro hs.1 hs.2.1))
    simpa only [m, Prod.fst_swap, Prod.snd_swap, min_comm]
      using balanced_left (show NN x.swap from ⟨hx.2, hx.1⟩) rev
  unfold F
  rcases le_total (2*d) c with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (by linarith : d-2*c ≤ 0)]
    linarith only [mul_le_mul_of_nonneg_left left hd,
      mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr h)]
  rw [max_eq_right (sub_nonpos.mpr h)]
  rcases le_total (2*c) d with k | k
  · rw [max_eq_left (sub_nonneg.mpr k)]
    linarith only [mul_le_mul_of_nonneg_left right hc,
      mul_le_mul_of_nonneg_left hs.2.2.1 (sub_nonneg.mpr k)]
  rw [max_eq_right (sub_nonpos.mpr k)]
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr k),
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr h)]

/-! ## Why readout and hiding the tape can only increase the discount -/

/-- The extra discount is exactly the overlap gained by doubling the
second mass. This identity uses nonnegativity of that mass. -/
theorem overlap_add (a b : ℝ) (hb : 0 ≤ b) :
    min a b + e (a,b) = min a (2*b) := by
  change min a b + min (max (a-b) 0) b = min a (2*b)
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), min_eq_left hb,
        min_eq_left (by linarith : a ≤ 2*b), add_zero]
  rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  rcases le_total a (2*b) with k | k
  · rw [min_eq_left (by linarith : a-b ≤ b), min_eq_left k]
    linarith
  · rw [min_eq_right (by linarith : b ≤ a-b), min_eq_right k, two_mul]

theorem F_parts (u c d a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F u c d (a,b) =
      (c+d-u*max (c-2*d) 0-u*max (d-2*c) 0) * min a b +
      u*max (c-2*d) 0 * min a (2*b) + u*max (d-2*c) 0 * min b (2*a) := by
  rw [← overlap_add a b hb, ← overlap_add b a ha, min_comm b a]
  unfold F m
  change (c+d) * min a b + u * (max (c-2*d) 0 * e (a,b) +
    max (d-2*c) 0 * e (b,a)) = _
  ring

private theorem sum_min [Fintype I] (w a b : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * min (a i) (b i) ≤ min (∑ i, w i * a i) (∑ i, w i * b i) :=
  le_min (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i))
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hw i))

/-- Weighted superadditivity of (4). Neither the weights nor the two
families of masses have to sum to one. -/
theorem F_sum [Fintype I] (hu : 0 ≤ u) (hu' : u ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (w a b : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, w i * F u c d (a i, b i) ≤ F u c d (∑ i, w i * a i, ∑ i, w i * b i) := by
  let L := u * max (c-2*d) 0
  let R := u * max (d-2*c) 0
  have hL : 0 ≤ L := mul_nonneg hu (le_max_right _ _)
  have hR : 0 ≤ R := mul_nonneg hu (le_max_right _ _)
  have hM : 0 ≤ c+d-L-R := by
    have l : L ≤ c := (mul_le_of_le_one_left (le_max_right _ _) hu').trans
      (max_le (by linarith) hc)
    have r : R ≤ d := (mul_le_of_le_one_left (le_max_right _ _) hu').trans
      (max_le (by linarith) hd)
    linarith only [l, r]
  have twice (f : I → ℝ) : ∑ i, w i * (2 * f i) = 2 * ∑ i, w i * f i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have ab := sum_min w a (fun i => 2*b i) hw
  have ba := sum_min w b (fun i => 2*a i) hw
  rw [twice] at ab ba
  rw [F_parts u c d _ _ (sum_nonneg fun i _ => mul_nonneg (hw i) (ha i))
    (sum_nonneg fun i _ => mul_nonneg (hw i) (hb i))]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sum_min w a b hw) hM)
    (mul_le_mul_of_nonneg_left ab hL)) (mul_le_mul_of_nonneg_left ba hR))
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [F_parts u c d _ _ (ha i) (hb i)]
  dsimp only [L, R]
  ring

def discount [Fintype Y] (u c d : ℝ) (a b : Y → ℝ) : ℝ :=
  ∑ y, F u c d (a y, b y)

theorem discount_readout [Fintype X] [Fintype Y] (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (a b : X → ℝ) (K : X → Y → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hn : ∀ x y, 0 ≤ K x y) (ht : ∀ x, ∑ y, K x y = 1) :
    discount u c d a b ≤ discount u c d (output a K) (output b K) := by
  calc
    _ = ∑ y, ∑ x, K x y * F u c d (a x, b x) := by
      rw [sum_comm]
      simp only [← sum_mul, ht, one_mul, discount]
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      simp only [output, mul_comm (a _) (K _ _), mul_comm (b _) (K _ _)]
      exact F_sum hu hu' hc hd (fun x => K x y) a b (fun x => hn x y) ha hb

theorem discount_mix [Fintype R] [Fintype Y] (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (w : R → ℝ) (a b : R → Y → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i y, 0 ≤ a i y) (hb : ∀ i y, 0 ≤ b i y) :
    ∑ i, w i * discount u c d (a i) (b i) ≤
      discount u c d (output w a) (output w b) := by
  unfold discount output
  simp_rw [mul_sum]
  rw [sum_comm (s := univ (α := R))]
  exact sum_le_sum fun y _ => F_sum hu hu' hc hd w
    (fun i => a i y) (fun i => b i y) hw (fun i => ha i y) (fun i => hb i y)

/-! ## From physical terminal records to a randomised protocol -/

private theorem terminal_nonneg (T : M3Paid.Tree (Address h)) (s : Bool) (t : T.Leaf) :
    0 ≤ terminal (law h s) (probe h) T t := by
  unfold terminal mass
  refine sum_nonneg fun x _ => ?_
  split
  · exact law_nonneg h s x
  · exact le_rfl

/-- Use the very same allocation for both costs, before summing over records. -/
theorem tree_price (hr : Rates u r) (hw : Witness u r h)
    (T : M3Paid.Tree (Address h)) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    r^h * (c+d - discount u c d (terminal (law h false) (probe h) T)
      (terminal (law h true) (probe h) T)) ≤
      c * cost (law h false) (probe h) T + d * cost (law h true) (probe h) T := by
  obtain ⟨g, allowed, accounted⟩ := hw
  let S := fun t => g (cut T t)
  have joint : c * (∑ t, (S t).1) + d * (∑ t, (S t).2) ≤
      discount u c d (terminal (law h false) (probe h) T)
        (terminal (law h true) (probe h) T) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun t _ =>
      fits_le_F ⟨terminal_nonneg T false t, terminal_nonneg T true t⟩
        (allowed (cut T t)) hc hd
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left joint _)
    (pow_nonneg hr.2.2.1.le h)) ?_
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left (accounted T false) hc)
    (mul_le_mul_of_nonneg_left (accounted T true) hd))
  simp only [pick, Bool.false_eq_true, ↓reduceIte, S]
  ring

end Output

open Output

variable [Fintype R] [Fintype Y]

/-- Full homogeneous version of (4) for the two reported output laws. -/
theorem channel_charge (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Y) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    r^h * (c+d - discount u c d (sideLaw A false) (sideLaw A true)) ≤
      c * sideCost A false + d * sideCost A true := by
  let T := fun s i => terminal (law h s) (probe h) (A.tree i)
  let O := fun s i => output (T s i) (A.emit i)
  have hn (s : Bool) (i : R) (y : Y) : 0 ≤ O s i y :=
    sum_nonneg fun t _ => mul_nonneg (Output.terminal_nonneg _ s t) (A.emit_nonneg i t y)
  have hide := discount_mix hr.1 hr.2.1 hc hd A.weight (O false) (O true) A.nonneg
    (hn false) (hn true)
  have readout : ∑ i, A.weight i * discount u c d (T false i) (T true i) ≤
      discount u c d (sideLaw A false) (sideLaw A true) := by
    unfold sideLaw
    rw [A.output_eq, A.output_eq]
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (A.nonneg i)) hide
    exact discount_readout hr.1 hr.2.1 hc hd _ _ _
      (Output.terminal_nonneg _ false) (Output.terminal_nonneg _ true)
      (A.emit_nonneg i) (A.emit_total i)
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left readout _)
    (pow_nonneg hr.2.2.1.le h)) ?_
  calc
    _ = ∑ i, A.weight i * (r^h * (c+d - discount u c d (T false i) (T true i))) := by
      simp only [mul_left_comm (A.weight _) (r^h), ← mul_sum]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, A.total, one_mul]
    _ ≤ _ := by
      unfold sideCost
      rw [A.average_eq, A.average_eq, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm c, mul_left_comm d, ← mul_add]
      exact mul_le_mul_of_nonneg_left (tree_price hr hw (A.tree i) hc hd) (A.nonneg i)

/-- A prior p on the true side, including both endpoints. -/
theorem prior_price (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Y) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    r^h * (1 - discount u (1-p) p (sideLaw A false) (sideLaw A true)) ≤
      (1-p) * sideCost A false + p * sideCost A true := by
  simpa only [sub_add_cancel] using channel_charge hr hw A (sub_nonneg.mpr hi) lo

/-! ## Total variation in the central interval -/

/-- Total variation distance of finite probability vectors. -/
def tv (a b : Y → ℝ) : ℝ := (∑ y, |a y - b y|) / 2

theorem tv_overlap (a b : Y → ℝ) (ha : ∑ y, a y = 1) (hb : ∑ y, b y = 1) :
    tv a b = 1 - ∑ y, min (a y) (b y) := by
  have key (x y : ℝ) : |x-y| = x+y-2*min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [tv, key, sum_sub_distrib, sum_add_distrib, ← mul_sum, ha, hb]
  ring

/-- Price of the actually emitted sample, including both boundary priors. -/
theorem channel_price (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Y) (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    r^h * tv (sideLaw A false) (sideLaw A true) ≤
      (1-p) * sideCost A false + p * sideCost A true := by
  have one (x : Pair) : F u (1-p) p x = m x := by
    unfold F
    rw [max_eq_right (by linarith : 1-p-2*p ≤ 0),
        max_eq_right (by linarith : p-2*(1-p) ≤ 0)]
    ring
  rw [tv_overlap _ _ (sideLaw_total A false) (sideLaw_total A true)]
  simpa only [discount, one, m] using
    prior_price hr hw A p (by linarith) (by linarith)

/-- Fair cost for an arbitrary reported sample. -/
theorem average_price (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Y) :
    r^h * tv (sideLaw A false) (sideLaw A true) ≤
      (sideCost A false + sideCost A true) / 2 := by
  refine le_trans (channel_price hr hw A (1/2) (by norm_num) (by norm_num)) ?_
  exact le_of_eq (by ring)

/-- A specification of the two conditional laws suffices. -/
theorem channel_of_sides (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Y) (D : Bool → Y → ℝ)
    (realizes : ∀ s, sideLaw A s = D s) (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    r^h * tv (D false) (D true) ≤ (1-p) * sideCost A false + p * sideCost A true := by
  rw [← realizes, ← realizes]
  exact channel_price hr hw A p lo hi

/-- A prescribed channel on physical inputs, averaged separately under each law. -/
theorem channel_of_inputs (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Y) (K : Input h → Y → ℝ)
    (realizes : ∀ x, A.channel (probe h) x = K x)
    (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    r^h * tv (output (law h false) K) (output (law h true) K) ≤
      (1-p) * sideCost A false + p * sideCost A true :=
  channel_of_sides hr hw A (fun s => output (law h s) K)
    (fun s => congrArg (output (law h s)) (funext realizes)) p lo hi

/-- A sample specified by the actual recursive majority on every input. -/
theorem channel_of_value (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Y) (D : Bool → Y → ℝ)
    (realizes : ∀ x, A.channel (probe h) x = D (value h x))
    (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    r^h * tv (D false) (D true) ≤ (1-p) * sideCost A false + p * sideCost A true := by
  refine channel_of_sides hr hw A D ?_ p lo hi
  intro s
  funext y
  calc
    _ = ∑ x, law h s x * D s y := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : law h s x = 0
      · rw [hx, zero_mul, zero_mul]
      · rw [realizes, law_support h s x hx]
    _ = _ := by rw [← sum_mul, law_total, one_mul]

/-! ## Endpoint costs -/

/-- The one-sided price from the overlap formula, in a form exposing
the loss relative to TV when the likelihood ratio is small. -/
theorem endpoint_identity (u : ℝ) (a b : Y → ℝ) (ha : ∑ y, a y = 1)
    (hb : ∑ y, b y = 1) (hn : ∀ y, 0 ≤ b y) :
    1 - discount u 1 0 a b =
      (1-u) * tv a b + u * ∑ y, max (a y - 2*b y) 0 := by
  have key (y : Y) : F u 1 0 (a y,b y) =
      (1-u) * min (a y) (b y) + u * (a y - max (a y - 2*b y) 0) := by
    have k : a y - max (a y - 2*b y) 0 = min (a y) (2*b y) := by
      rcases le_total (a y) (2*b y) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
      · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, sub_sub_cancel]
    rw [k, ← overlap_add _ _ (hn y)]
    norm_num [F, m]
    ring
  rw [tv_overlap _ _ ha hb]
  simp only [discount, key, sum_add_distrib, ← mul_sum, sum_sub_distrib, ha]
  ring

theorem endpoint_price (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Y) (s : Bool) :
    r^h * ((1-u) * tv (sideLaw A s) (sideLaw A (!s)) +
      u * ∑ y, max (sideLaw A s y - 2 * sideLaw A (!s) y) 0) ≤ sideCost A s := by
  have hn (y : Y) : 0 ≤ sideLaw A (!s) y :=
    sum_nonneg fun x _ => mul_nonneg (law_nonneg h (!s) x) (A.channel_nonneg _ _ _)
  rw [← endpoint_identity u _ _ (sideLaw_total A s) (sideLaw_total A (!s)) hn]
  cases s
  · simpa using channel_charge hr hw A (c := 1) (d := 0) zero_le_one le_rfl
  · have flip (a b : ℝ) : F u 1 0 (b,a) = F u 0 1 (a,b) := by
      simp [F, m, min_comm, add_comm]
    simpa only [Bool.not_true, discount, flip, zero_add, zero_mul, one_mul]
      using channel_charge hr hw A (c := 0) (d := 1) le_rfl zero_le_one

/-! ## Boolean readout -/

/-- An inverted predictor still separates the laws. -/
theorem binary_tv (A : Protocol R (Address h) Bool) :
    tv (sideLaw A false) (sideLaw A true) = |1 - error A false - error A true| := by
  have hf := sideLaw_total A false
  have ht := sideLaw_total A true
  rw [Fintype.sum_bool] at hf ht
  have f : sideLaw A false false - sideLaw A true false =
      1 - error A false - error A true := by
    simp only [error, Bool.not_false, Bool.not_true]
    linarith only [hf]
  have t : sideLaw A false true - sideLaw A true true =
      -(1 - error A false - error A true) := by
    simp only [error, Bool.not_false, Bool.not_true]
    linarith only [ht]
  rw [tv, Fintype.sum_bool, f, t, abs_neg]
  ring

/-- The error budget is the fair average even when the cost prior varies. -/
theorem prior_error_bound (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : (error A false + error A true) / 2 ≤ ε)
    (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    (1 - 2*ε) * r^h ≤ (1-p) * sideCost A false + p * sideCost A true := by
  refine le_trans ?_ (channel_price hr hw A p lo hi)
  rw [binary_tv, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_abs_self _)) (pow_nonneg hr.2.2.1.le h)
  linarith only [ok]

/-- Equation (1) under the fair hard mixture. No separate error cap is
required on either side. -/
theorem average_bound (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : (error A false + error A true) / 2 ≤ ε) :
    (1 - 2*ε) * r^h ≤ (sideCost A false + sideCost A true) / 2 := by
  refine le_trans (prior_error_bound hr hw A ε ok (1/2) (by norm_num) (by norm_num)) ?_
  exact le_of_eq (by ring)

/-- The same bound on an actual input in the support of one side.
Balanced error alone does not specify which side is expensive. -/
theorem hard_input (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : (error A false + error A true) / 2 ≤ ε) :
    ∃ x, law h (value h x) x ≠ 0 ∧ (1 - 2*ε) * r^h ≤ A.expected (probe h x) := by
  have hb := JointCost.average_bound hr hw A ε ok
  obtain ⟨s, hs⟩ : ∃ s, (1 - 2*ε) * r^h ≤ sideCost A s := by
    rcases le_total (sideCost A false) (sideCost A true) with k | k
    · exact ⟨true, by linarith only [hb, k]⟩
    · exact ⟨false, by linarith only [hb, k]⟩
  obtain ⟨x, hx, hc⟩ := support_witness (law h s) (fun x => A.expected (probe h x))
    (law_nonneg h s) (law_total h s)
  exact ⟨x, by rwa [law_support h s x hx], hs.trans hc⟩

theorem pointwise_bound (hr : Rates u r) (hw : Witness u r h)
    (A : Protocol R (Address h) Bool) (ε : ℝ)
    (ok : ∀ x, A.channel (probe h) x (!(value h x)) ≤ ε) :
    ∃ x, law h (value h x) x ≠ 0 ∧ (1 - 2*ε) * r^h ≤ A.expected (probe h x) := by
  apply hard_input hr hw A ε
  linarith only [error_of_pointwise A ε ok false, error_of_pointwise A ε ok true]

/-! ## Two invalid extrapolations, tested on an actual protocol -/

namespace Boundary

open M3Paid.Tree

/-- Stop immediately if the first bit equals s. Otherwise compute
majority, reading the last bit only if the first two disagree. -/
def test : Bool → M3Paid.Tree (Address 1)
  | true  => ask (0, ()) (ask (1, ()) stop (ask (2, ()) stop stop)) stop
  | false => ask (0, ()) stop (ask (1, ()) (ask (2, ()) stop stop) stop)

def label : (s : Bool) → (test s).Leaf → Bool
  | true  => Sum.elim (Sum.elim (fun _ => false) (Sum.elim (fun _ => false)
      (fun _ => true))) (fun _ => true)
  | false => Sum.elim (fun _ => false) (Sum.elim (Sum.elim (fun _ => false)
      (fun _ => true)) (fun _ => true))

def exampleProtocol (s : Bool) : Protocol Unit (Address 1) Bool :=
  Protocol.labelled (fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => test s) (fun _ => label s)

/-- Reduce the physical height-one expectation to its three minority
placements directly from the recursive law. -/
private theorem rows (s : Bool) (f : Input 1 → ℝ) :
    (∑ x, law 1 s x * f x) =
      (f (side s 0) + f (side s 1) + f (side s 2)) / 3 := by
  classical
  have atom (i : J) (x : J → Bool) :
      product (given point s i) x = if x = side s i then 1 else 0 := by
    split
    · subst x
      simp [product, given, point]
    · rename_i hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      exact prod_eq_zero (mem_univ j) (by simp [given, point, hj])
  change (∑ x : J → Bool, M3Paid.Ternary.parent point s x * f x) = _
  unfold M3Paid.Ternary.parent mean
  simp only [mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  simp only [atom, ite_mul, one_mul, zero_mul]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [show (univ : Finset J) = {0, 1, 2} by decide]
  rw [sum_insert (by decide : (0 : J) ∉ ({1,2} : Finset J)),
      sum_insert (by decide : (1 : J) ∉ ({2} : Finset J)), sum_singleton]
  ring

private theorem zero_two : (0 : J) ≠ 2 := by decide
private theorem one_two : (1 : J) ≠ 2 := by decide

theorem costs (s : Bool) :
    sideCost (exampleProtocol s) s = 5/3 ∧ sideCost (exampleProtocol s) (!s) = 2 := by
  unfold sideCost Protocol.average
  rw [rows, rows]
  simp only [exampleProtocol, Protocol.expected, Protocol.labelled, Fintype.sum_unique, one_mul]
  cases s <;> norm_num [test, probes, work, probe, answers, side, zero_two, one_two]

theorem errors (s : Bool) :
    error (exampleProtocol s) s = 0 ∧ error (exampleProtocol s) (!s) = 1/3 := by
  unfold error sideLaw output
  rw [rows, rows]
  simp only [exampleProtocol, Protocol.channel, Protocol.labelled, Fintype.sum_unique, one_mul]
  cases s <;> norm_num [test, run, probe, answers, side, label, Sum.elim,
    zero_two, one_two, Ne.symm zero_two, Ne.symm one_two]

theorem separation (s : Bool) :
    tv (sideLaw (exampleProtocol s) false) (sideLaw (exampleProtocol s) true) = 2/3 := by
  rw [binary_tv]
  have := errors s
  cases s <;> simp only [Bool.not_true, Bool.not_false] at this <;>
    norm_num [this.1, this.2]

/-- The prior here assigns p to the favoured side s. Exact threshold
for this protocol only. -/
theorem tv_failure_iff (s : Bool) (p r : ℝ) :
    (1-p) * sideCost (exampleProtocol s) (!s) + p * sideCost (exampleProtocol s) s <
      r^1 * tv (sideLaw (exampleProtocol s) false) (sideLaw (exampleProtocol s) true)
    ↔ 6 - 2*r < p := by
  rw [(costs s).1, (costs s).2, separation, pow_one]
  constructor <;> intro hp <;> linarith only [hp]

/-- In particular full TV cannot be charged to either endpoint uniformly. -/
theorem endpoint_failure (hr : Rates u r) (s : Bool) :
    sideCost (exampleProtocol s) s <
      r^1 * tv (sideLaw (exampleProtocol s) false) (sideLaw (exampleProtocol s) true) := by
  have low : 29 ≤ 12*r := by linarith only [hr.2.1, hr.2.2.2.1]
  have high : 6 - 2*r < 1 := by
    linarith only [mul_le_mul_of_nonneg_right low hr.1, hr.2.2.2.2, hr.2.2.2.1]
  simpa using (tv_failure_iff s 1 r).mpr high

/-- Even at an allowed cost prior, using that prior also for the error
in place of the fair error would invalidate the binary bound. -/
theorem tilted_error_failure (hr : Rates u r) (s : Bool) :
    1/3 * sideCost (exampleProtocol s) (!s) + 2/3 * sideCost (exampleProtocol s) s <
      (1 - 2 * (1/3 * error (exampleProtocol s) (!s) +
        2/3 * error (exampleProtocol s) s)) * r^1 := by
  rw [(costs s).1, (costs s).2, (errors s).1, (errors s).2, pow_one]
  linarith only [hr.2.1, hr.2.2.2.1]

end Boundary

#print axioms Output.fits_le_F
#print axioms Output.F_sum
#print axioms Output.tree_price
#print axioms channel_charge
#print axioms prior_price
#print axioms channel_price
#print axioms average_price
#print axioms channel_of_sides
#print axioms channel_of_inputs
#print axioms channel_of_value
#print axioms endpoint_price
#print axioms binary_tv
#print axioms prior_error_bound
#print axioms average_bound
#print axioms hard_input
#print axioms pointwise_bound
#print axioms Boundary.tv_failure_iff
#print axioms Boundary.endpoint_failure
#print axioms Boundary.tilted_error_failure

end JointCost
