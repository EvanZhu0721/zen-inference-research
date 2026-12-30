import Paid
import Seven
import Mathlib.Topology.Instances.Real

/-!
# From paid deterministic transcripts to randomized outputs

A private draw selects a finite decision tree. Each leaf has a distribution
on the public alphabet. Only the selected path incurs query cost. The input
law never enters the algorithm. No conditioning on a positive leaf is needed.
-/

noncomputable section
namespace SevenCoins
open Finset M3Paid
open SevenTerms (H H_scale term)

private theorem positivePart_add (a b : ℝ) :
    max (a + b) 0 ≤ max a 0 + max b 0 :=
  max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

private theorem term_add (x w a b c d : ℝ) (hw : 0 ≤ w) :
    term x w (a + c) (b + d) ≤ term x w a b + term x w c d := by
  unfold term
  rw [← mul_add, mul_add ((25 + x) / (25 - x)), add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left (positivePart_add _ _) hw

theorem H_add (a b c d : ℝ) : H (a + c) (b + d) ≤ H a b + H c d := by
  unfold H
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have first : 567310 * max (b + d - (a + c)) 0 ≤
      567310 * max (b - a) 0 + 567310 * max (d - c) 0 := by
    rw [← mul_add, add_sub_add_comm]
    exact mul_le_mul_of_nonneg_left (positivePart_add _ _) (by norm_num)
  linarith only [first, term_add 1 184014 a b c d (by norm_num),
    term_add 2 19989 a b c d (by norm_num), term_add 3 135037 a b c d (by norm_num),
    term_add 4 52339 a b c d (by norm_num), term_add 9 8253 a b c d (by norm_num),
    term_add 10 33058 a b c d (by norm_num)]

/-- Sublinearity over arbitrary nonnegative weights, including zero total. -/
theorem H_mix {I : Type} [Fintype I] (p a b : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    H (∑ i, p i * a i) (∑ i, p i * b i) ≤ ∑ i, p i * H (a i) (b i) := by
  classical
  induction (univ : Finset I) using Finset.induction_on with
  | empty => norm_num [H, term]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (H_add _ _ _ _).trans (add_le_add (H_scale _ _ _ (hp i)).le ih)

variable {R X Q Y : Type} [Fintype R] [Fintype X] [Fintype Y]

/-- Forget a private state through any common stochastic channel. -/
theorem H_channel (a b : X → ℝ) (K : X → Y → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y = 1) :
    ∑ y, H (∑ x, K x y * a x) (∑ x, K x y * b x) ≤ ∑ x, H (a x) (b x) := by
  refine (sum_le_sum fun y _ => H_mix (fun x => K x y) a b (fun x => hK x y)).trans ?_
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun x _ => by rw [← sum_mul, hrow, one_mul])

structure Protocol (R Q Y : Type) [Fintype R] [Fintype Y] where
  tape : R → ℝ
  tape_nonneg : ∀ r, 0 ≤ tape r
  tape_total : ∑ r, tape r = 1
  tree : R → M3Paid.Tree Q
  emit : (r : R) → (tree r).Leaf → Y → ℝ
  emit_nonneg : ∀ r t y, 0 ≤ emit r t y
  emit_total : ∀ r t, ∑ y, emit r t y = 1

namespace Protocol

/-- Ordinary algorithms with a single public label on each private leaf. -/
def labeled [DecidableEq Y] (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (ht : ∑ r, p r = 1)
    (T : R → M3Paid.Tree Q) (f : (r : R) → (T r).Leaf → Y) : Protocol R Q Y where
  tape := p
  tape_nonneg := hp
  tape_total := ht
  tree := T
  emit r t y := if f r t = y then 1 else 0
  emit_nonneg := by
    intro r t y
    by_cases h : f r t = y <;> simp [h]
  emit_total := by intros; simp

variable (A : Protocol R Q Y)

/-- The public output probability on a fixed physical input. -/
def respond (a : Q → Bool) (y : Y) : ℝ :=
  ∑ r, A.tape r * A.emit r ((A.tree r).run a) y

def queries (a : Q → Bool) : ℝ :=
  ∑ r, A.tape r * (A.tree r).probes a

def output (w : X → ℝ) (bit : X → Q → Bool) (y : Y) : ℝ :=
  ∑ x, w x * A.respond (bit x) y

def expected (w : X → ℝ) (bit : X → Q → Bool) : ℝ :=
  ∑ x, w x * A.queries (bit x)

theorem respond_nonneg (a : Q → Bool) (y : Y) : 0 ≤ A.respond a y :=
  sum_nonneg fun r _ => mul_nonneg (A.tape_nonneg r) (A.emit_nonneg r _ y)

theorem respond_total (a : Q → Bool) : ∑ y, A.respond a y = 1 := by
  unfold respond
  rw [sum_comm]
  simp only [← mul_sum, A.emit_total, mul_one, A.tape_total]

theorem output_nonneg {w : X → ℝ} (bit : X → Q → Bool) (hp : ∀ x, 0 ≤ w x) (y : Y) :
    0 ≤ A.output w bit y :=
  sum_nonneg fun x _ => mul_nonneg (hp x) (A.respond_nonneg _ _)

theorem output_total (w : X → ℝ) (bit : X → Q → Bool) (hw : ∑ x, w x = 1) :
    ∑ y, A.output w bit y = 1 := by
  unfold output
  rw [sum_comm]
  simp only [← mul_sum, A.respond_total, mul_one, hw]

theorem expected_eq (w : X → ℝ) (bit : X → Q → Bool) :
    A.expected w bit = ∑ r, A.tape r * cost w bit (A.tree r) := by
  simp only [expected, queries, cost, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Switch from running the algorithm on each input to summing over
transcripts, keeping the tape private. This includes unreachable leaves. -/
theorem output_eq (w : X → ℝ) (bit : X → Q → Bool) (y : Y) :
    A.output w bit y =
      ∑ r, A.tape r * ∑ t, A.emit r t y * terminal w bit (A.tree r) t := by
  classical
  unfold output respond
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [terminal_eq, mul_sum]
  rw [sum_comm (s := (univ : Finset (A.tree r).Leaf))]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single ((A.tree r).run (bit x))]
  · simp only [if_true]
    ring
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

/-- The public finite output channel costs at least its seven-term score,
paid on the first side alone. The scale need only be nonnegative. -/
theorem channel_paid (w u : X → ℝ) (bit : X → Q → Bool) {c : ℝ} (hc : 0 ≤ c)
    (paid : Paid c H w u bit) :
    c * ∑ y, H (A.output w bit y) (A.output u bit y) ≤ A.expected w bit := by
  rw [A.expected_eq]
  simp only [A.output_eq]
  have bound :
      ∑ y, H (∑ r, A.tape r * ∑ t, A.emit r t y * terminal w bit (A.tree r) t)
             (∑ r, A.tape r * ∑ t, A.emit r t y * terminal u bit (A.tree r) t) ≤
          ∑ r, A.tape r * score H w u bit (A.tree r) := by
    refine (sum_le_sum fun y _ => H_mix A.tape
      (fun r => ∑ t, A.emit r t y * terminal w bit (A.tree r) t)
      (fun r => ∑ t, A.emit r t y * terminal u bit (A.tree r) t) A.tape_nonneg).trans ?_
    rw [sum_comm]
    apply sum_le_sum
    intro r _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (H_channel _ _ (A.emit r)
      (A.emit_nonneg r) (A.emit_total r)) (A.tape_nonneg r)
  refine (mul_le_mul_of_nonneg_left bound hc).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (paid _) (A.tape_nonneg r)

end Protocol

/-- The six terms beyond the linear baseline, in the units of SevenTerms.H. -/
def tail (e : ℝ) : ℝ :=
  (term 1 184014 (1-e) e + term 2 19989 (1-e) e + term 3 135037 (1-e) e +
   term 4 52339 (1-e) e + term 9 8253 (1-e) e + term 10 33058 (1-e) e) / 1000000

def prefactor (e : ℝ) : ℝ := 567310 / 1000000 * (1 - 2*e) + tail e

/-- Expand each of the six summands into the form in the manuscript. -/
theorem term_at_error (x w e : ℝ) :
    term x w (1-e) e = w * max (1 - (1 + (25+x)/(25-x))*e) 0 := by
  unfold term
  rw [add_mul, one_mul, ← sub_sub]

private theorem term_mono (x w e f : ℝ) (hw : 0 ≤ w)
    (hk : 0 ≤ 1 + (25+x)/(25-x)) (hef : e ≤ f) :
    term x w (1-f) f ≤ term x w (1-e) e := by
  rw [term_at_error, term_at_error]
  exact mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left hef hk) _) le_rfl) hw

theorem prefactor_antitone : Antitone prefactor := by
  intro e f hef
  unfold prefactor tail
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hef (by norm_num)) _) (by norm_num)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  repeat' apply add_le_add
  all_goals exact term_mono _ _ _ _ (by norm_num) (by norm_num) hef

private theorem tail_nonneg (e : ℝ) : 0 ≤ tail e := by
  unfold tail term
  apply div_nonneg _ (by norm_num)
  repeat' apply add_nonneg
  all_goals exact mul_nonneg (by norm_num) (le_max_right _ _)

theorem baseline (e : ℝ) : 567310 / 1000000 * (1 - 2*e) ≤ prefactor e :=
  le_add_of_nonneg_right (tail_nonneg e)

theorem prefactor_zero : prefactor 0 = 1 := by
  norm_num [prefactor, tail, term, max_def]

theorem prefactor_half : prefactor (1/2) = 0 := by
  norm_num [prefactor, tail, term, max_def]

theorem prefactor_pos_iff (e : ℝ) : 0 < prefactor e ↔ e < 1/2 := by
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge ((prefactor_antitone (le_of_not_gt hn)).trans_eq prefactor_half)) h
  · intro h
    exact lt_of_lt_of_le (by linarith only [h]) (baseline e)

theorem prefactor_continuous : Continuous prefactor := by
  unfold prefactor tail term
  repeat' first | exact continuous_const | exact continuous_id |
    apply Continuous.add | apply Continuous.sub | apply Continuous.div_const |
    apply Continuous.mul | apply Continuous.max | apply Continuous.neg

/-- Evaluate H without reordering the two inputs. -/
private theorem H_split (e : ℝ) :
    H (1-e) e = 567310 / 1000000 * max (e - (1-e)) 0 + tail e := by
  unfold H tail
  ring

/-- Lower bound valid even for a vacuous error budget above one half. -/
theorem prefactor_le_pair (e : ℝ) : prefactor e ≤ H (1-e) e + H e (1-e) := by
  have other := H_split (1-e)
  rw [sub_sub_cancel] at other
  rw [H_split, other]
  unfold prefactor
  have h : 1 - 2*e ≤ max (1-e-e) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  linarith only [h, tail_nonneg (1-e), le_max_right (e-(1-e)) 0]

/-- At symmetric error up to one half no term is lost in that comparison. -/
theorem prefactor_exact {e : ℝ} (hh : e ≤ 1/2) :
    prefactor e = H (1-e) e + H e (1-e) := by
  have hz (x w : ℝ) (hk : 1 ≤ (25+x)/(25-x)) : term x w e (1-e) = 0 := by
    have hmul := mul_le_mul_of_nonneg_right hk (show 0 ≤ 1-e by linarith only [hh])
    unfold term
    rw [max_eq_right (by linarith only [hh, hmul] : e - (25+x)/(25-x)*(1-e) ≤ 0),
      mul_zero]
  rw [H_split, max_eq_right (by linarith : e - (1-e) ≤ 0)]
  unfold H prefactor
  rw [max_eq_left (by linarith : 0 ≤ 1-e-e), hz 1 _ (by norm_num), hz 2 _ (by norm_num),
    hz 3 _ (by norm_num), hz 4 _ (by norm_num), hz 9 _ (by norm_num), hz 10 _ (by norm_num)]
  ring

theorem H_midpoint (a b c d : ℝ) :
    H ((a+c)/2) ((b+d)/2) ≤ (H a b + H c d)/2 := by
  rw [div_eq_inv_mul, div_eq_inv_mul, H_scale _ _ _ (by norm_num), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (H_add _ _ _ _) (by norm_num)

/-- Opposite sides have different error rates. Align *correct* labels,
then align *incorrect* labels, before taking either midpoint. -/
theorem paired_score (p q : ℝ) :
    prefactor ((p+q)/2) ≤
      ((H (1-p) q + H p (1-q)) + (H q (1-p) + H (1-q) p))/2 := by
  have good := H_midpoint (1-p) q (1-q) p
  have bad := H_midpoint p (1-q) q (1-p)
  rw [show (1-p+(1-q))/2 = 1 - (p+q)/2 by ring, add_comm q p] at good
  rw [show (1-q+(1-p))/2 = 1 - (p+q)/2 by ring] at bad
  exact (prefactor_le_pair _).trans (by linarith only [good, bad])

/-- Equal prior on two input laws, retaining the within-side weights. -/
def blend (μ : Bool → X → ℝ) (x : X) : ℝ := (μ false x + μ true x)/2

theorem blend_nonneg {μ : Bool → X → ℝ} (hp : ∀ b x, 0 ≤ μ b x) (x : X) :
    0 ≤ blend μ x :=
  div_nonneg (add_nonneg (hp false x) (hp true x)) (by norm_num)

theorem blend_total {μ : Bool → X → ℝ} (ht : ∀ b, ∑ x, μ b x = 1) :
    ∑ x, blend μ x = 1 := by
  simp only [blend, ← sum_div, sum_add_distrib, ht]
  norm_num

theorem blend_mean (μ : Bool → X → ℝ) (f : X → ℝ) :
    ∑ x, blend μ x * f x = ((∑ x, μ false x * f x) + ∑ x, μ true x * f x)/2 := by
  simp only [blend, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]

namespace Protocol
variable (A : Protocol R Q Bool) (bit : X → Q → Bool) (target : X → Bool)

/-- Probability of success at a fixed input, averaging all private choices. -/
def win (x : X) : ℝ := A.respond (bit x) (target x)

theorem win_labeled (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (ht : ∑ r, p r = 1)
    (T : R → M3Paid.Tree Q) (f : (r : R) → (T r).Leaf → Bool) (x : X) :
    (labeled p hp ht T f).win bit target x =
      ∑ r, if f r ((T r).run (bit x)) = target x then p r else 0 := by
  simp [win, respond, labeled, mul_ite]

theorem wrong (x : X) : 1 - A.win bit target x = A.respond (bit x) (!(target x)) := by
  have ht := A.respond_total (bit x)
  rw [Fintype.sum_bool] at ht
  unfold win
  cases target x <;> simp only [Bool.not_false, Bool.not_true] <;> linarith only [ht]

theorem win_bounds (x : X) : 0 ≤ A.win bit target x ∧ A.win bit target x ≤ 1 := by
  refine ⟨A.respond_nonneg _ _, sub_nonneg.mp ?_⟩
  rw [A.wrong]
  exact A.respond_nonneg _ _

/-- Probability of error on the actual target, not on a hidden side label. -/
def error (w : X → ℝ) : ℝ := ∑ x, w x * (1 - A.win bit target x)

end Protocol

theorem mean_le {w : X → ℝ} (hp : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    (f : X → ℝ) {e : ℝ} (h : ∀ x, 0 < w x → f x ≤ e) : ∑ x, w x * f x ≤ e := by
  calc
    _ ≤ ∑ x, w x * e := by
      apply sum_le_sum
      intro x _
      rcases (hp x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h x hx) (hp x)
    _ = e := by rw [← sum_mul, ht, one_mul]

theorem mean_witness {w : X → ℝ} (hp : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    (f : X → ℝ) : ∃ x, 0 < w x ∧ ∑ z, w z * f z ≤ f x := by
  obtain ⟨x, hx, hn⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  let s := univ.filter (fun z => 0 < w z)
  have hs : s.Nonempty := ⟨x, mem_filter.mpr ⟨hx, (hp x).lt_of_ne (Ne.symm hn)⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image s f hs
  exact ⟨a, (mem_filter.mp ha).2, mean_le hp ht f
    (fun z hz => hmax z (mem_filter.mpr ⟨mem_univ z, hz⟩))⟩

namespace Protocol
variable (A : Protocol R Q Bool) (bit : X → Q → Bool) (target : X → Bool)

theorem error_le {w : X → ℝ} (hp : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) {e : ℝ}
    (h : ∀ x, 0 < w x → 1 - A.win bit target x ≤ e) : A.error bit target w ≤ e :=
  mean_le hp ht _ h

theorem error_bounds {w : X → ℝ} (hp : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) :
    0 ≤ A.error bit target w ∧ A.error bit target w ≤ 1 :=
  ⟨sum_nonneg fun x _ => mul_nonneg (hp x) (sub_nonneg.mpr (A.win_bounds bit target x).2),
    A.error_le bit target hp ht (fun x _ => sub_le_self _ (A.win_bounds bit target x).1)⟩

theorem win_pos_iff (x : X) :
    0 < A.win bit target x ↔
      ∃ r, 0 < A.tape r ∧ 0 < A.emit r ((A.tree r).run (bit x)) (target x) := by
  unfold win respond
  constructor
  · intro h
    obtain ⟨r, _, hr⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    obtain ⟨ht, he⟩ := mul_ne_zero_iff.mp hr
    exact ⟨r, (A.tape_nonneg r).lt_of_ne ht.symm, (A.emit_nonneg r _ _).lt_of_ne he.symm⟩
  · rintro ⟨r, ht, he⟩
    exact sum_pos' (fun i _ => mul_nonneg (A.tape_nonneg i) (A.emit_nonneg i _ _))
      ⟨r, mem_univ r, mul_pos ht he⟩

theorem zero_error_iff {w : X → ℝ} (hp : ∀ x, 0 ≤ w x) :
    A.error bit target w = 0 ↔ ∀ x, 0 < w x → A.win bit target x = 1 := by
  unfold error
  rw [sum_eq_zero_iff_of_nonneg (fun x _ =>
    mul_nonneg (hp x) (sub_nonneg.mpr (A.win_bounds bit target x).2))]
  constructor
  · intro h x hx
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (h x (mem_univ x))).resolve_left hx.ne')).symm
  · intro h x _
    rcases (hp x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul]
    · rw [h x hx, sub_self, mul_zero]

/-- The support premise is used only here. -/
theorem side_error (w : X → ℝ) (b : Bool) (hs : ∀ x, w x ≠ 0 → target x = b) :
    A.error bit target w = A.output w bit (!b) := by
  unfold error output
  apply sum_congr rfl
  intro x _
  rw [A.wrong]
  by_cases hx : w x = 0
  · rw [hx, zero_mul, zero_mul]
  · rw [hs x hx]

theorem error_eq (μ : Bool → X → ℝ) (hs : ∀ b x, μ b x ≠ 0 → target x = b) :
    A.error bit target (blend μ) =
      (A.output (μ false) bit true + A.output (μ true) bit false)/2 := by
  rw [error, blend_mean]
  exact congrArg (fun z : ℝ => z / 2) (congrArg₂ (· + ·)
    (A.side_error bit target _ false (hs false)) (A.side_error bit target _ true (hs true)))

/-- Binary lower bound for any pair of normalized laws supported on their
respective target classes. Only the equally weighted average error is used. -/
theorem binary_paid (μ : Bool → X → ℝ) (ht : ∀ b, ∑ x, μ b x = 1)
    (hs : ∀ b x, μ b x ≠ 0 → target x = b) {c e : ℝ} (hc : 0 ≤ c)
    (paid : ∀ b, Paid c H (μ b) (μ (!b)) bit)
    (he : A.error bit target (blend μ) ≤ e) :
    c * prefactor e ≤ A.expected (blend μ) bit := by
  rw [A.error_eq bit target μ hs] at he
  let p := A.output (μ false) bit true
  let q := A.output (μ true) bit false
  have hf : A.output (μ false) bit false = 1 - p := by
    have h := A.output_total (μ false) bit (ht false)
    rw [Fintype.sum_bool] at h
    exact eq_sub_of_add_eq (by rw [add_comm]; exact h)
  have hg : A.output (μ true) bit true = 1 - q := by
    have h := A.output_total (μ true) bit (ht true)
    rw [Fintype.sum_bool] at h
    exact eq_sub_of_add_eq h
  have left := A.channel_paid _ _ bit hc (paid false)
  have right := A.channel_paid _ _ bit hc (paid true)
  rw [Fintype.sum_bool, Bool.not_false, hf, hg, add_comm] at left
  rw [Fintype.sum_bool, Bool.not_true, hf, hg, add_comm] at right
  rw [expected, blend_mean]
  refine (mul_le_mul_of_nonneg_left
    ((prefactor_antitone he).trans (paired_score p q)) hc).trans ?_
  rw [← mul_div_assoc, mul_add]
  exact div_le_div_of_nonneg_right (add_le_add left right) (by norm_num)

end Protocol

open M3Paid.Ternary (Address Input probe pack law law_support law_nonneg law_total value)

variable {h : ℕ}

theorem rate_nonneg (h : ℕ) : 0 ≤ (2629/1000 : ℝ)^h :=
  pow_nonneg (by norm_num) _

/-- One deterministic side suffices for a finite public alphabet. -/
theorem ternary_channel (A : Protocol R (Address h) Y) (b : Bool)
    (paid : Paid ((2629/1000)^h) H (law h b) (law h (!b)) (probe h)) :
    (2629/1000)^h * ∑ y, H (A.output (law h b) (probe h) y)
      (A.output (law h (!b)) (probe h) y) ≤ A.expected (law h b) (probe h) :=
  A.channel_paid _ _ _ (rate_nonneg h) paid

/-- Pointwise expectations are maximized over the entire input cube. -/
def worst (A : Protocol R (Address h) Y) : ℝ :=
  univ.sup' ⟨pack h (fun _ => false), mem_univ _⟩ (fun x => A.queries (probe h x))

theorem le_worst (A : Protocol R (Address h) Y) (x : Input h) :
    A.queries (probe h x) ≤ worst A :=
  le_sup' (fun z => A.queries (probe h z)) (mem_univ x)

theorem worst_eq_zero (A : Protocol R (Address h) Y)
    (free : ∀ x, A.queries (probe h x) = 0) : worst A = 0 := by
  apply le_antisymm
  · apply sup'_le
    exact fun x _ => (free x).le
  · exact (free _).symm.le.trans (le_worst A (pack h (fun _ => false)))

theorem average_le_worst (A : Protocol R (Address h) Y) :
    A.expected (blend (law h)) (probe h) ≤ worst A :=
  mean_le (blend_nonneg (law_nonneg h)) (blend_total (law_total h)) _
    (fun x _ => le_worst A x)

section Majority

variable (paid : ∀ b, Paid ((2629/1000)^h) H (law h b) (law h (!b)) (probe h))
  (A : Protocol R (Address h) Bool) {ε : ℝ}

/-- The two-sided average uses the true answer on each input. Neither
pointwise control nor two separate side error budgets are prerequisites. -/
theorem average_bound (he : A.error (probe h) (value h) (blend (law h)) ≤ ε) :
    (2629/1000)^h * prefactor ε ≤ A.expected (blend (law h)) (probe h) :=
  A.binary_paid _ _ _ (law_total h) (law_support h) (rate_nonneg h) paid he

theorem supported_input (he : A.error (probe h) (value h) (blend (law h)) ≤ ε) :
    ∃ x, 0 < blend (law h) x ∧ (2629/1000)^h * prefactor ε ≤ A.queries (probe h x) := by
  obtain ⟨x, hx, hm⟩ := mean_witness (blend_nonneg (law_nonneg h)) (blend_total (law_total h))
    (fun x => A.queries (probe h x))
  exact ⟨x, hx, (average_bound paid A he).trans hm⟩

theorem worst_bound (he : A.error (probe h) (value h) (blend (law h)) ≤ ε) :
    (2629/1000)^h * prefactor ε ≤ worst A :=
  (average_bound paid A he).trans (average_le_worst A)

theorem pointwise_bound (he : ∀ x, 1 - A.win (probe h) (value h) x ≤ ε) :
    (2629/1000)^h * prefactor ε ≤ worst A :=
  worst_bound paid A (A.error_le _ _ (blend_nonneg (law_nonneg h))
    (blend_total (law_total h)) (fun x _ => he x))

/-- A formulation entirely in terms of tape weights, finite deterministic
trees and their Boolean leaf labels. Errors are weighted disagreement events. -/
theorem labeled_bound (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (ht : ∑ r, p r = 1)
    (T : R → M3Paid.Tree (Address h)) (f : (r : R) → (T r).Leaf → Bool)
    (he : ∑ x, blend (law h) x *
      (∑ r, if f r ((T r).run (probe h x)) = value h x then 0 else p r) ≤ ε) :
    (2629/1000)^h * prefactor ε ≤
      ∑ x, blend (law h) x * ∑ r, p r * (T r).probes (probe h x) ∧
    (2629/1000)^h * prefactor ε ≤ worst (h := h) (Protocol.labeled p hp ht T f) := by
  let alg := Protocol.labeled p hp ht T f
  have err : alg.error (probe h) (value h) (blend (law h)) ≤ ε := by
    refine le_trans (le_of_eq ?_) he
    unfold Protocol.error
    apply sum_congr rfl
    intro x _
    congr 1
    dsimp only [alg]
    rw [Protocol.win_labeled, ← ht, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    split <;> simp
  exact ⟨average_bound paid alg err, worst_bound paid alg err⟩

end Majority

section Limits
open Filter Topology

/-- At fixed height the inequality passes to limits of finite protocols,
even when their tape alphabets vary. A converging upper bound on expected
cost suffices, so a worst-case bound may also be used. -/
theorem limit_bound {I : Type} {l : Filter I} [l.NeBot] {S : I → Type}
    [∀ i, Fintype (S i)] (P : ∀ i, Protocol (S i) (Address h) Bool)
    (paid : ∀ b, Paid ((2629/1000)^h) H (law h b) (law h (!b)) (probe h))
    {ε C : ℝ} {c : I → ℝ}
    (he : Tendsto (fun i => (P i).error (probe h) (value h) (blend (law h))) l (𝓝 ε))
    (hc : Tendsto c l (𝓝 C))
    (hb : ∀ᶠ i in l, (P i).expected (blend (law h)) (probe h) ≤ c i) :
    (2629/1000)^h * prefactor ε ≤ C := by
  have hp := (prefactor_continuous.tendsto ε).comp he
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hp) hc ?_
  exact hb.mono fun i hi => (average_bound paid (P i) le_rfl).trans hi

end Limits

/-- A fair, input-independent guess attains the half-error boundary on
every input. The tape has two atoms and both trees stop at the root. -/
def guess (Q : Type) : Protocol Bool Q Bool :=
  Protocol.labeled (fun _ => 1/2) (by intro; norm_num)
    (by rw [Fintype.sum_bool]; norm_num) (fun _ => .stop) (fun r _ => r)

theorem guess_queries (a : Q → Bool) : (guess Q).queries a = 0 := by
  simp [guess, Protocol.queries, Protocol.labeled, M3Paid.Tree.probes, M3Paid.Tree.work]

theorem guess_win (bit : X → Q → Bool) (target : X → Bool) (x : X) :
    (guess Q).win bit target x = 1/2 := by
  unfold guess
  rw [Protocol.win_labeled, Fintype.sum_bool]
  cases target x <;> norm_num

theorem half_boundary (h : ℕ) :
    (guess (Address h)).error (probe h) (value h) (blend (law h)) = 1/2 ∧
    (guess (Address h)).expected (blend (law h)) (probe h) = 0 ∧
    worst (h := h) (guess (Address h)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Protocol.error, guess_win, ← sum_mul, blend_total (law_total h)]
    norm_num
  · simp [Protocol.expected, guess_queries]
  · exact worst_eq_zero _ (fun x => guess_queries _)

/-- A different prior on the same two side laws. -/
def biased (h : ℕ) (e : ℝ) (x : Input h) : ℝ :=
  (1-e) * law h false x + e * law h true x

def alwaysFalse (Q : Type) : Protocol Unit Q Bool :=
  Protocol.labeled (fun _ => 1) (by intro; norm_num) (by simp)
    (fun _ => .stop) (fun _ _ => false)

/-- Replacing equal side weights by an arbitrary prior fails at every
height. Giving the true side mass e makes the constant answer false err
with probability e, while even its maximum expected query cost is zero. -/
theorem biased_counterexample (h : ℕ) {e : ℝ} (he : 0 ≤ e) (hh : e < 1/2) :
    (∀ x, 0 ≤ biased h e x) ∧ (∑ x, biased h e x) = 1 ∧
    (alwaysFalse (Address h)).error (probe h) (value h) (biased h e) = e ∧
    (alwaysFalse (Address h)).expected (biased h e) (probe h) = 0 ∧
    worst (h := h) (alwaysFalse (Address h)) = 0 ∧
    0 < (2629/1000)^h * prefactor e := by
  let P := alwaysFalse (Address h)
  have free (x : Input h) : P.queries (probe h x) = 0 := by
    simp [P, alwaysFalse, Protocol.queries, Protocol.labeled, M3Paid.Tree.probes, M3Paid.Tree.work]
  refine ⟨fun x => add_nonneg (mul_nonneg (by linarith) (law_nonneg h false x))
    (mul_nonneg he (law_nonneg h true x)), ?_, ?_, ?_, ?_,
    mul_pos (pow_pos (by norm_num) _) ((prefactor_pos_iff e).mpr hh)⟩
  · simp only [biased, sum_add_distrib, ← mul_sum, law_total]
    ring
  · have errF : P.error (probe h) (value h) (law h false) = 0 := by
      rw [P.side_error _ _ _ false (law_support h false)]
      simp [Protocol.output, P, alwaysFalse, Protocol.respond, Protocol.labeled]
    have errT : P.error (probe h) (value h) (law h true) = 1 := by
      rw [P.side_error _ _ _ true (law_support h true)]
      simp [Protocol.output, P, alwaysFalse, Protocol.respond, Protocol.labeled, law_total]
    change P.error _ _ _ = _
    unfold Protocol.error at errF errT ⊢
    simp only [biased, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, errF, errT,
      mul_zero, mul_one, zero_add]
  · change P.expected _ _ = _
    simp [Protocol.expected, free]
  · exact worst_eq_zero P free

end SevenCoins

#print axioms SevenCoins.H_channel
#print axioms SevenCoins.Protocol.channel_paid
#print axioms SevenCoins.Protocol.binary_paid
#print axioms SevenCoins.Protocol.win_pos_iff
#print axioms SevenCoins.Protocol.error_bounds
#print axioms SevenCoins.Protocol.zero_error_iff
#print axioms SevenCoins.prefactor_exact
#print axioms SevenCoins.prefactor_zero
#print axioms SevenCoins.prefactor_half
#print axioms SevenCoins.prefactor_pos_iff
#print axioms SevenCoins.ternary_channel
#print axioms SevenCoins.average_bound
#print axioms SevenCoins.supported_input
#print axioms SevenCoins.worst_bound
#print axioms SevenCoins.pointwise_bound
#print axioms SevenCoins.labeled_bound
#print axioms SevenCoins.limit_bound
#print axioms SevenCoins.half_boundary
#print axioms SevenCoins.biased_counterexample
