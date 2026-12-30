import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregation for unequal depths

Finite transcript laws are mass functions. No division by an atom occurs in the
aggregation argument. The tree interface below makes the leaf, reversal and
simulation inputs explicit. All other inequalities in the accounting step,
including passage to the two output distances, are derived here.
-/

noncomputable section
open Finset
open scoped Classical

namespace KGLine

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

/-! ## The two variational tests -/

def payoff (d z a : ℝ) : ℝ := a * d - z * a ^ 2

theorem attained (d z : ℝ) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (payoff d z) (Set.Icc 0 1) a := by
  have hc : Continuous (payoff d z) :=
    (continuous_id.mul continuous_const).sub (continuous_const.mul (continuous_id.pow 2))
  exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hc.continuousOn

def opt (d z : ℝ) := (attained d z).choose
def L (d z : ℝ) := payoff d z (opt d z)

theorem opt_mem (d z : ℝ) : opt d z ∈ Set.Icc (0 : ℝ) 1 :=
  (attained d z).choose_spec.1

theorem payoff_le (d z : ℝ) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    payoff d z a ≤ L d z :=
  (attained d z).choose_spec.2 ha

theorem L_nonneg (d z : ℝ) : 0 ≤ L d z := by
  simpa [payoff] using payoff_le d z (a := 0) ⟨le_rfl, zero_le_one⟩

inductive Dir where
  | forward
  | backward

open Dir

def gap : Dir → ℝ → ℝ → ℝ
  | forward, p, q => p - q
  | backward, p, q => q - p

/-- In both directions the penalty multiplies the first law. -/
def test (s : Dir) (e : ℝ) (P Q : X → ℝ) :=
  ∑ x, L (gap s (P x) (Q x)) (e * P x)

def mix (w u : I → ℝ) : ℝ := ∑ i, w i * u i

def mixture (w : I → ℝ) (Q : I → X → ℝ) (x : X) := mix w (fun i => Q i x)

theorem atom_convex (s : Dir) (p : ℝ) (q e w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hone : ∑ i, w i = 1) :
    L (gap s p (mix w q)) (mix w e * p) ≤
      ∑ i, w i * L (gap s p (q i)) (e i * p) := by
  let a := opt (gap s p (mix w q)) (mix w e * p)
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := opt_mem _ _
  change payoff _ _ a ≤ _
  calc
    _ = ∑ i, w i * payoff (gap s p (q i)) (e i * p) a := by
      have const : ∑ i, w i * p = p := by rw [← sum_mul, hone, one_mul]
      have hgap : gap s p (mix w q) = ∑ i, w i * gap s p (q i) := by
        cases s <;> simp only [gap, mix, mul_sub, sum_sub_distrib, const]
      rw [payoff, hgap]
      unfold mix
      rw [mul_sum, sum_mul, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by unfold payoff; ring)
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (payoff_le _ _ ha) (hw i)

/-- Finite Jensen inequality, with joint variation of the second law and penalty. -/
theorem test_convex (s : Dir) (P : X → ℝ) (Q : I → X → ℝ) (e w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hone : ∑ i, w i = 1) :
    test s (mix w e) P (mixture w Q) ≤ ∑ i, w i * test s (e i) P (Q i) := by
  unfold test
  simp only [mul_sum]
  rw [sum_comm (f := fun i x => w i * L (gap s (P x) (Q i x)) (e i * P x))]
  exact sum_le_sum fun x _ => atom_convex s (P x) (fun i => Q i x) e w hw hone

/-- Push a mass function through a deterministic transcript map. -/
def push (g : X → Y) (P : X → ℝ) (y : Y) : ℝ :=
  ∑ x, if g x = y then P x else 0

theorem test_push (s : Dir) (e : ℝ) (P Q : X → ℝ) (g : X → Y) :
    test s e (push g P) (push g Q) ≤ test s e P Q := by
  let a := fun y => opt (gap s (push g P y) (push g Q y)) (e * push g P y)
  let u := fun x y => payoff (gap s (P x) (Q x)) (e * P x) (a y)
  calc
    _ = ∑ y, ∑ x, if g x = y then u x y else 0 := by
      apply sum_congr rfl
      intro y _
      change payoff _ _ (a y) = _
      cases s <;> simp only [payoff, gap, push, ← sum_sub_distrib, mul_sum, sum_mul] <;>
        apply sum_congr rfl <;> intro x _ <;> by_cases h : g x = y <;>
        simp [h, u, payoff, gap]
    _ = ∑ x, u x (g x) := by rw [sum_comm]; simp
    _ ≤ _ := sum_le_sum fun x _ => payoff_le _ _ (opt_mem _ _)


/-! ## Coefficients and linear potential -/

def cap : ℝ := 1 / 48

structure Coeff where
  A : ℝ
  f : ℝ
  b : ℝ

namespace Coeff

structure Valid (c : Coeff) : Prop where
  pos : 0 < c.A
  fpos : 0 < c.f
  bpos : 0 < c.b
  fle : c.f ≤ cap
  ble : c.b ≤ cap

def J (c : Coeff) : ℝ := c.A * (1 - 12 * (c.f + c.b))

def start (w : ℝ) : Coeff := ⟨w / 294000, cap, cap⟩

def rev (c : Coeff) : Coeff := ⟨c.A * (1 - 3 * c.f) / 2, c.b, 3 * c.f / 4⟩

def total (c : I → Coeff) : ℝ := ∑ i, (c i).A

def share (c : I → Coeff) (i : I) : ℝ := (c i).A / total c

def combine (c : I → Coeff) : Coeff :=
  ⟨total c, mix (share c) (fun i => (c i).f), mix (share c) (fun i => (c i).b)⟩

theorem start_valid {w : ℝ} (h : 0 < w) : (start w).Valid :=
  ⟨div_pos h (by norm_num), by norm_num [start, cap], by norm_num [start, cap],
    le_rfl, le_rfl⟩

theorem start_J (w : ℝ) : (start w).J = w / 588000 := by
  unfold J start cap
  dsimp
  ring

variable {c : Coeff}

theorem Valid.rev (h : c.Valid) : c.rev.Valid := by
  have hcap := h.fle
  unfold cap at hcap
  refine ⟨div_pos (mul_pos h.pos ?_) (by norm_num), h.bpos, ?_, h.ble, ?_⟩
  · linarith
  · change 0 < 3 * c.f / 4
    linarith [h.fpos]
  · change 3 * c.f / 4 ≤ 1 / 48
    linarith

theorem rev_identity (c : Coeff) :
    2 * c.rev.J = c.J + c.A * (3 * c.f * (12 * c.b + 9 * c.f)) := by
  simp only [J, rev]
  ring

theorem Valid.half (h : c.Valid) : c.J / 2 ≤ c.rev.J := by
  have hA := h.pos
  have hf := h.fpos
  have hb := h.bpos
  have hx : 0 ≤ c.A * (3 * c.f * (12 * c.b + 9 * c.f)) := by positivity
  linarith only [hx, rev_identity c]

theorem Valid.J_le_A (h : c.Valid) : c.J ≤ c.A :=
  mul_le_of_le_one_right h.pos.le (by linarith [h.fpos, h.bpos])

variable {d : I → Coeff}

theorem total_pos [Nonempty I] (h : ∀ i, (d i).Valid) : 0 < total d :=
  sum_pos (fun i _ => (h i).pos) univ_nonempty

theorem share_pos [Nonempty I] (h : ∀ i, (d i).Valid) (i : I) : 0 < share d i :=
  div_pos (h i).pos (total_pos h)

theorem shares_sum [Nonempty I] (h : ∀ i, (d i).Valid) : ∑ i, share d i = 1 := by
  unfold share
  rw [← sum_div]
  exact div_self (total_pos h).ne'

theorem mean_range [Nonempty I] (h : ∀ i, (d i).Valid) (u : I → ℝ)
    (hp : ∀ i, 0 < u i) (hu : ∀ i, u i ≤ cap) :
    0 < mix (share d) u ∧ mix (share d) u ≤ cap := by
  refine ⟨sum_pos (fun i _ => mul_pos (share_pos h i) (hp i)) univ_nonempty, ?_⟩
  calc
    _ ≤ ∑ i, share d i * cap := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hu i) (share_pos h i).le
    _ = cap := by rw [← sum_mul, shares_sum h, one_mul]

theorem combine_valid [Nonempty I] (h : ∀ i, (d i).Valid) : (combine d).Valid := by
  have hf := mean_range h (fun i => (d i).f) (fun i => (h i).fpos) (fun i => (h i).fle)
  have hb := mean_range h (fun i => (d i).b) (fun i => (h i).bpos) (fun i => (h i).ble)
  exact ⟨total_pos h, hf.1, hb.1, hf.2, hb.2⟩

theorem scale_mix (ht : total d ≠ 0) (u : I → ℝ) :
    total d * mix (share d) u = ∑ i, (d i).A * u i := by
  unfold mix share
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc, mul_div_cancel₀ _ ht]

theorem combine_J (ht : total d ≠ 0) : (combine d).J = ∑ i, (d i).J := by
  calc
    _ = total d - 12 * (total d * mix (share d) (fun i => (d i).f) +
          total d * mix (share d) (fun i => (d i).b)) := by simp only [J, combine]; ring
    _ = _ := by
      rw [scale_mix ht, scale_mix ht, ← sum_add_distrib, mul_sum, total, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold J; ring

end Coeff

open Coeff

/-! ## Simultaneous propagation of the two tests -/

/-- A transcript experiment for one algorithm and an ordered pair of input laws.
The algebra also holds for arbitrary real masses. -/
structure Run where
  Alphabet : Type
  [finiteAlphabet : Fintype Alphabet]
  P : Alphabet → ℝ
  Q : Alphabet → ℝ
  cost : ℝ

attribute [instance] Run.finiteAlphabet

def score (c : Coeff) (P Q : X → ℝ) :=
  max (test forward c.f P Q) (test backward c.b P Q)

def Bound (c : Coeff) (r : Run) := c.A * score c r.P r.Q ≤ r.cost

theorem score_push (c : Coeff) (P Q : X → ℝ) (g : X → Y) :
    score c (push g P) (push g Q) ≤ score c P Q :=
  max_le_max (test_push forward c.f P Q g) (test_push backward c.b P Q g)

theorem weighted_test [Nonempty I] (s : Dir) (P : X → ℝ) (Q : I → X → ℝ)
    (d : I → Coeff) (hd : ∀ i, (d i).Valid) (e : I → ℝ) :
    (combine d).A * test s (mix (share d) e) P (mixture (share d) Q) ≤
      ∑ i, (d i).A * test s (e i) P (Q i) := by
  have ht := total_pos hd
  exact (mul_le_mul_of_nonneg_left
    (test_convex s P Q e (share d) (fun i => (share_pos hd i).le) (shares_sum hd))
    ht.le).trans_eq (scale_mix ht.ne' _)

/-- Direct interface for the two local simulation inequalities of lines 103–108.
Both inequalities may use the entire budget C. -/
theorem parent_of_totals [Nonempty I] (P : X → ℝ) (Q : I → X → ℝ)
    (d : I → Coeff) (hd : ∀ i, (d i).Valid) (C : ℝ)
    (hf : ∑ i, (d i).A * test forward (d i).f P (Q i) ≤ C)
    (hb : ∑ i, (d i).A * test backward (d i).b P (Q i) ≤ C) :
    (combine d).A * score (combine d) P (mixture (share d) Q) ≤ C := by
  unfold score
  rw [mul_max_of_nonneg _ _ (combine_valid hd).pos.le]
  exact max_le ((weighted_test forward P Q d hd (fun i => (d i).f)).trans hf)
    ((weighted_test backward P Q d hd (fun i => (d i).b)).trans hb)

/-- The two tests share the same local cost. No separate sum of directions. -/
theorem parent_bound [Nonempty I] (P : X → ℝ) (Q : I → X → ℝ) (d : I → Coeff)
    (hd : ∀ i, (d i).Valid) :
    (combine d).A * score (combine d) P (mixture (share d) Q) ≤
      ∑ i, (d i).A * score (d i) P (Q i) := by
  apply parent_of_totals P Q d hd
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hd i).pos.le
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd i).pos.le

/-- Local coins include the other blocks. The maps may have distinct domains. -/
structure Simulation (d : I → Coeff) (r : Run) (s : I → Run) where
  project : ∀ i, (s i).Alphabet → r.Alphabet
  common : ∀ i, push (project i) (s i).P = r.P
  alternative : r.Q = mixture (share d) (fun i => push (project i) (s i).Q)
  costs : ∑ i, (s i).cost ≤ r.cost

theorem gate_bound [Nonempty I] {d : I → Coeff} {r : Run} {s : I → Run}
    (hd : ∀ i, (d i).Valid) (hs : ∀ i, Bound (d i) (s i))
    (sim : Simulation d r s) : Bound (combine d) r := by
  unfold Bound
  rw [sim.alternative]
  refine (parent_bound _ _ _ hd).trans (le_trans ?_ sim.costs)
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (hs i)
  rw [← sim.common i]
  exact mul_le_mul_of_nonneg_left (score_push _ _ _ _) (hd i).pos.le


/-! ## Arbitrary finite fan-in and pathwise discounts -/

/-- The chosen word and its output suffice for accounting. No gate truth table
is used here. Each leaf occurrence carries its own strictly positive weight. -/
inductive Tree where
  | leaf (w : ℝ) (positive : 0 < w)
  | gate {n : ℕ} (out : Bool) (word : Fin (n + 1) → Bool)
      (child : Fin (n + 1) → Tree)

namespace Tree

/-- A path selects a child at every gate, ending at one leaf occurrence. -/
def Path : Tree → Type
  | leaf .. => Unit
  | gate _ _ ch => Σ i, (ch i).Path

instance pathFinite : (t : Tree) → Fintype t.Path
  | leaf .. => inferInstanceAs (Fintype Unit)
  | gate _ _ ch => by
    letI := fun i => pathFinite (ch i)
    exact inferInstanceAs (Fintype (Σ i, (ch i).Path))

def weight : (t : Tree) → t.Path → ℝ
  | leaf w _, _ => w
  | gate _ _ ch, p => (ch p.1).weight p.2

def depth : (t : Tree) → t.Path → ℕ
  | leaf .., _ => 0
  | gate _ _ ch, p => (ch p.1).depth p.2 + 1

/-- An incoming edge carries a comparison only if the child is internal. -/
def edge : Tree → Bool → List (Bool × Bool)
  | leaf .., _ => []
  | gate b _ _, a => [(a, b)]

def comparisons : (t : Tree) → t.Path → List (Bool × Bool)
  | leaf .., _ => []
  | gate _ z ch, p =>
    (ch p.1).edge (z p.1) ++ (ch p.1).comparisons p.2

def changes (t : Tree) (p : t.Path) : ℕ :=
  ((t.comparisons p).filter (fun ab => ab.1 != ab.2)).length

theorem comparisons_length (t : Tree) (p : t.Path) :
    (t.comparisons p).length = t.depth p - 1 := by
  induction t with
  | leaf => rfl
  | gate b z ch ih =>
    obtain ⟨i,q⟩ := p
    have step (u : Tree) (a : Bool) (r : u.Path) :
        (u.edge a).length + (u.depth r - 1) = u.depth r := by
      cases u with
      | leaf => rfl
      | gate => simp [edge, depth, Nat.add_comm]
    simp only [comparisons, depth, List.length_append, ih, Nat.add_sub_cancel]
    exact step _ _ _

theorem changes_le (t : Tree) (p : t.Path) : t.changes p ≤ t.depth p - 1 :=
  (List.length_filter_le _ _).trans_eq (comparisons_length t p)

/-- The leaf convention here is immaterial to any parent. Both orderings
are available at a leaf. For a single-leaf tree we charge label false. -/
def center : Tree → Bool
  | leaf .. => false
  | gate b _ _ => b

def needsRev : Tree → Bool → Bool
  | leaf .., _ => false
  | gate b _ _, a => a != b

def orient (t : Tree) (a : Bool) (c : Coeff) : Coeff :=
  if t.needsRev a then c.rev else c

def coeff : Tree → Coeff
  | leaf w _ => start w
  | gate _ z ch => combine (fun i => (ch i).orient (z i) (ch i).coeff)

def charged (t : Tree) (a : Bool) := t.orient a t.coeff

theorem orient_valid {c : Coeff} (t : Tree) (a : Bool) (hc : c.Valid) :
    (t.orient a c).Valid := by
  unfold orient
  split
  · exact hc.rev
  · exact hc

theorem coeff_valid (t : Tree) : t.coeff.Valid := by
  induction t with
  | leaf w hw => exact start_valid hw
  | gate _ z ch ih =>
    exact combine_valid fun i => orient_valid (ch i) (z i) (ih i)

theorem charged_valid (t : Tree) (a : Bool) : (t.charged a).Valid :=
  orient_valid t a t.coeff_valid

theorem weight_pos (t : Tree) (p : t.Path) : 0 < t.weight p := by
  induction t with
  | leaf w hw => exact hw
  | gate b z ch ih => exact ih p.1 p.2

variable {n : ℕ} (b : Bool) (z : Fin (n + 1) → Bool) (ch : Fin (n + 1) → Tree)

/-- An independent list count agrees with the local coefficient update. -/
theorem changes_gate (i : Fin (n + 1)) (q : (ch i).Path) :
    (gate b z ch).changes ⟨i,q⟩ = (ch i).changes q +
      (if (ch i).needsRev (z i) then 1 else 0) := by
  have step (t : Tree) (a : Bool) (p : t.Path) :
      (((t.edge a) ++ t.comparisons p).filter (fun ab => ab.1 != ab.2)).length =
        t.changes p + (if t.needsRev a then 1 else 0) := by
    cases t with
    | leaf => rfl
    | gate out word child =>
      by_cases e : a = out <;> simp [edge, changes, needsRev, e]
  exact step _ _ _

theorem sum_gate (u : (gate b z ch).Path → ℝ) :
    ∑ p, u p = ∑ i, ∑ q : (ch i).Path, u ⟨i,q⟩ := by
  letI := fun i => pathFinite (ch i)
  have h := sum_sigma (univ : Finset (Fin (n + 1))) (fun i => (univ : Finset (ch i).Path)) u
  rw [univ_sigma_univ] at h
  exact h

def discount (t : Tree) (a : Bool) : ℝ := if t.needsRev a then 1 / 2 else 1

/-- The sum uses separate exponents and weights on the dependent type of paths. -/
def weighted (t : Tree) : ℝ := ∑ p : t.Path, (1 / 2 : ℝ) ^ t.changes p * t.weight p

theorem weighted_gate :
    (gate b z ch).weighted = ∑ i, (ch i).discount (z i) * (ch i).weighted := by
  unfold weighted
  rw [sum_gate]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  rw [changes_gate, pow_add]
  change _ * (ch i).weight q = _
  cases h : (ch i).needsRev (z i) <;> simp [discount, h]
  ring

theorem discount_le (t : Tree) (a : Bool) :
    t.discount a * t.coeff.J ≤ (t.charged a).J := by
  unfold charged orient discount
  split
  · linarith only [t.coeff_valid.half]
  · exact le_of_eq (one_mul _)

/-- No reversal at the root. The one-leaf case has exponent zero. -/
theorem weighted_le_J (t : Tree) : t.weighted / 588000 ≤ t.coeff.J := by
  induction t with
  | leaf w hw =>
    change (∑ _ : Unit, (1 / 2 : ℝ) ^ 0 * w) / 588000 ≤ (start w).J
    simp [start_J]
  | gate b z ch ih =>
    change (gate b z ch).weighted / 588000 ≤ (combine (fun i => (ch i).charged (z i))).J
    have ht := total_pos (fun i => (ch i).charged_valid (z i))
    rw [weighted_gate, sum_div, combine_J ht.ne']
    apply sum_le_sum
    intro i _
    rw [mul_div_assoc]
    have hn : 0 ≤ (ch i).discount (z i) := by unfold discount; split <;> norm_num
    exact (mul_le_mul_of_nonneg_left (ih i) hn).trans (discount_le _ _)

theorem weighted_le_A (t : Tree) : t.weighted / 588000 ≤ t.coeff.A :=
  t.weighted_le_J.trans t.coeff_valid.J_le_A

theorem depth_discount_le (t : Tree) :
    ∑ p : t.Path, (1 / 2 : ℝ) ^ t.depth p * t.weight p ≤ t.weighted := by
  apply sum_le_sum
  intro p _
  have h := (t.changes_le p).trans (Nat.sub_le _ _)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (t.weight_pos p).le

end Tree


/-! ## Exact interface with the other steps of the lower bound -/

/-- The two label-indexed laws and costs refer to the same algorithm. -/
structure Experiment where
  Alphabet : Type
  [finiteAlphabet : Fintype Alphabet]
  law : Bool → Alphabet → ℝ
  cost : Bool → ℝ

attribute [instance] Experiment.finiteAlphabet

def Experiment.run (E : Experiment) (a : Bool) : Run :=
  { Alphabet := E.Alphabet, P := E.law a, Q := E.law (!a), cost := E.cost a }

/-- In the intended application the family contains every algorithm on the
fixed pair at each subtree, including stopped experiments. -/
abbrev Family := Tree → Experiment → Prop

def Certified (R : Family) (t : Tree) (a : Bool) (c : Coeff) :=
  ∀ E, R t E → Bound c (E.run a)

/-- Upstream inputs only. Reversal is applied to a universal certificate,
not to an isolated experiment. The simulation input has no parent test bound. -/
structure Inputs (R : Family) : Prop where
  base : ∀ (w : ℝ) (hw : 0 < w) (a : Bool),
    Certified R (.leaf w hw) a (start w)
  reverse : ∀ (t : Tree) (a : Bool) (c : Coeff), t.needsRev a = true →
    c.Valid → Certified R t t.center c → Certified R t a c.rev
  simulate : ∀ {n : ℕ} (b : Bool) (z : Fin (n + 1) → Bool)
      (ch : Fin (n + 1) → Tree) (E : Experiment), R (.gate b z ch) E →
    ∃ S : Fin (n + 1) → Experiment, (∀ i, R (ch i) (S i)) ∧
      Nonempty (Simulation (fun i => (ch i).charged (z i)) (E.run b)
        (fun i => (S i).run (z i)))

variable {R : Family}

theorem charge_child (h : Inputs R) (t : Tree) (a : Bool)
    (hc : Certified R t t.center t.coeff) : Certified R t a (t.charged a) := by
  unfold Tree.charged Tree.orient
  split
  · exact h.reverse t a t.coeff ‹_› t.coeff_valid hc
  · rename_i hn
    cases t with
    | leaf w hw => exact h.base w hw a
    | gate b z ch =>
      have he : a = b := by simpa [Tree.needsRev] using hn
      subst a
      exact hc

theorem root_certificate (h : Inputs R) (t : Tree) :
    Certified R t t.center t.coeff := by
  induction t with
  | leaf w hw => exact h.base w hw false
  | gate b z ch ih =>
    intro E hE
    obtain ⟨S, hS, ⟨sim⟩⟩ := h.simulate b z ch E hE
    exact gate_bound (fun i => (ch i).charged_valid (z i))
      (fun i => charge_child h (ch i) (z i) (ih i) (S i) (hS i)) sim


/-! ## Extracting the two output distances -/

structure Law (P : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ P x
  mass : ∑ x, P x = 1

def tv (P Q : X → ℝ) := (∑ x, |P x - Q x|) / 2

def hellSq (P Q : X → ℝ) := 1 - ∑ x, Real.sqrt (P x * Q x)

def separation (P Q : X → ℝ) := max (tv P Q ^ 2) (hellSq P Q)

theorem separation_comm (P Q : X → ℝ) : separation P Q = separation Q P := by
  have htv : tv P Q = tv Q P := by
    unfold tv
    exact congrArg (fun u : ℝ => u / 2) (sum_congr rfl fun _ _ => abs_sub_comm _ _)
  have hh : hellSq P Q = hellSq Q P := by
    unfold hellSq
    congr 1
    exact sum_congr rfl fun x _ => by rw [mul_comm]
  rw [separation, separation, htv, hh]

theorem separation_nonneg (P Q : X → ℝ) : 0 ≤ separation P Q :=
  le_max_of_le_left (sq_nonneg _)

variable {P Q : X → ℝ} {c : Coeff}

theorem tv_eq_excess (hp : Law P) (hq : Law Q) :
    tv P Q = ∑ x, max (P x - Q x) 0 := by
  have h (x : X) : max (P x - Q x) 0 = (|P x - Q x| + (P x - Q x)) / 2 := by
    rcases le_total (P x) (Q x) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [tv, h, ← sum_div, sum_add_distrib, sum_sub_distrib, hp.mass, hq.mass,
    sub_self, add_zero]

theorem tv_mem (hp : Law P) (hq : Law Q) : tv P Q ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tv_eq_excess hp hq]
  refine ⟨sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  exact (sum_le_sum (fun x _ =>
    max_le (sub_le_self (P x) (hq.nonneg x)) (hp.nonneg x))).trans_eq hp.mass

theorem payoff_cap {e p a : ℝ} (d : ℝ) (he : e ≤ cap) (hp : 0 ≤ p)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    a * d - cap * p * a ^ 2 ≤ L d (e * p) := by
  refine le_trans ?_ (payoff_le _ _ ha)
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hp) (sq_nonneg a)) _

theorem forward_tv {e : ℝ} (he : e ≤ cap) (hp : Law P) (hq : Law Q) :
    (1 - cap) * tv P Q ^ 2 ≤ test forward e P Q := by
  let a := tv P Q
  have ha := tv_mem hp hq
  calc
    _ = a * (∑ x, max (P x - Q x) 0) - cap * (∑ x, P x) * a ^ 2 := by
      rw [← tv_eq_excess hp hq, hp.mass]
      dsimp only [a]
      ring
    _ ≤ _ := by
      rw [mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
      apply sum_le_sum
      intro x _
      rcases le_total 0 (P x - Q x) with h | h
      · rw [max_eq_left h]
        exact payoff_cap _ he (hp.nonneg x) ha
      · rw [max_eq_right h, mul_zero]
        refine le_trans (sub_nonpos.mpr ?_) (L_nonneg _ _)
        exact mul_nonneg (mul_nonneg (by norm_num [cap]) (hp.nonneg x)) (sq_nonneg _)

/-- The Hellinger witness is available even at two zero masses. -/
theorem sqrt_witness {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1,
      a * |p - q| = (Real.sqrt p - Real.sqrt q) ^ 2 ∧
      p * a ^ 2 ≤ (Real.sqrt p - Real.sqrt q) ^ 2 := by
  let x := Real.sqrt p
  let y := Real.sqrt q
  have hx : 0 ≤ x := Real.sqrt_nonneg p
  have hy : 0 ≤ y := Real.sqrt_nonneg q
  have hxp : x ^ 2 = p := Real.sq_sqrt hp
  have hyq : y ^ 2 = q := Real.sq_sqrt hq
  have hdiff : |x - y| ≤ x + y := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hden := add_nonneg hx hy
  obtain ⟨a,ha,hprod⟩ : ∃ a ∈ Set.Icc (0 : ℝ) 1, a * (x + y) = |x - y| := by
    rcases hden.eq_or_lt with h0 | hpos
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith [abs_nonneg (x - y)]⟩
    · exact ⟨|x-y| / (x+y), ⟨div_nonneg (abs_nonneg _) hden, (div_le_one hpos).mpr hdiff⟩,
        div_mul_cancel₀ _ hpos.ne'⟩
  refine ⟨a, ha, ?_, ?_⟩
  · have diff : p - q = (x + y) * (x - y) := by rw [← hxp, ← hyq]; ring
    rw [diff, abs_mul, abs_of_nonneg hden, ← mul_assoc, hprod, ← sq, sq_abs]
  · have hsq : p ≤ (x + y) ^ 2 := by nlinarith [mul_nonneg hx hy, sq_nonneg y]
    calc
      _ ≤ (x + y) ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg a)
      _ = (x - y) ^ 2 := by rw [mul_comm, ← mul_pow, hprod, sq_abs]

theorem atom_hell (hc : c.Valid) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1 - cap) * (Real.sqrt p - Real.sqrt q) ^ 2 ≤
      L (p - q) (c.f * p) + L (q - p) (c.b * p) := by
  obtain ⟨a, ha, ha1, ha2⟩ := sqrt_witness hp hq
  have h : (1 - cap) * (Real.sqrt p - Real.sqrt q) ^ 2 ≤
      a * |p - q| - cap * p * a ^ 2 := by
    linarith only [ha1, mul_le_mul_of_nonneg_left ha2 (show 0 ≤ cap by norm_num [cap])]
  rcases le_total q p with hqp | hpq
  · rw [abs_of_nonneg (sub_nonneg.mpr hqp)] at h
    exact (h.trans (payoff_cap _ hc.fle hp ha)).trans (le_add_of_nonneg_right (L_nonneg _ _))
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpq)] at h
    exact (h.trans (payoff_cap _ hc.ble hp ha)).trans (le_add_of_nonneg_left (L_nonneg _ _))

theorem hell_identity (hp : Law P) (hq : Law Q) :
    ∑ x, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 = 2 * hellSq P Q := by
  have h (x : X) : (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 =
      (P x + Q x) - 2 * Real.sqrt (P x * Q x) := by
    rw [Real.sqrt_mul (hp.nonneg x)]
    nlinarith only [Real.sq_sqrt (hp.nonneg x), Real.sq_sqrt (hq.nonneg x)]
  simp only [h, sum_sub_distrib, sum_add_distrib, hp.mass, hq.mass, ← mul_sum, hellSq]
  ring

theorem score_hell (hc : c.Valid) (hp : Law P) (hq : Law Q) :
    (1 - cap) * hellSq P Q ≤ score c P Q := by
  have h := sum_le_sum (s := univ) fun x _ => atom_hell hc (hp.nonneg x) (hq.nonneg x)
  rw [← mul_sum, hell_identity hp hq, sum_add_distrib] at h
  change _ ≤ test forward c.f P Q + test backward c.b P Q at h
  unfold score
  linarith only [h, le_max_left (test forward c.f P Q) (test backward c.b P Q),
    le_max_right (test forward c.f P Q) (test backward c.b P Q)]

theorem score_output (hc : c.Valid) (hp : Law P) (hq : Law Q) :
    (1 - cap) * separation P Q ≤ score c P Q := by
  unfold separation
  rw [mul_max_of_nonneg _ _ (show 0 ≤ 1 - cap by norm_num [cap])]
  exact max_le (le_max_of_le_left (forward_tv hc.fle hp hq)) (score_hell hc hp hq)


/-! ## The root and the worst input -/

variable {t : Tree} {E : Experiment} {π : Bool → Y → ℝ}

/-- Output processing needs only a common map and normalized output laws. -/
theorem output_bound {a : Bool} (hc : c.Valid) (hb : Bound c (E.run a))
    (hπ : ∀ b, Law (π b)) (g : E.Alphabet → Y)
    (hout : ∀ b, push g (E.law b) = π b) :
    c.A * ((1 - cap) * separation (π false) (π true)) ≤ E.cost a := by
  have hsep : separation (π false) (π true) = separation (π a) (π (!a)) := by
    cases a
    · rfl
    · exact separation_comm _ _
  have h := score_push c (E.law a) (E.law (!a)) g
  rw [hout, hout] at h
  rw [hsep]
  exact (mul_le_mul_of_nonneg_left
    ((score_output hc (hπ a) (hπ (!a))).trans h) hc.pos.le).trans hb

/-- The exact constant already holds for the center law. -/
theorem center_cost (h : Inputs R) (hE : R t E)
    (hπ : ∀ b, Law (π b)) (g : E.Alphabet → Y)
    (hout : ∀ b, push g (E.law b) = π b) :
    47 / 28224000 * separation (π false) (π true) * t.weighted ≤ E.cost t.center := by
  calc
    _ = t.weighted / 588000 * ((1 - cap) * separation (π false) (π true)) := by
      unfold cap
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right t.weighted_le_A
      (mul_nonneg (by norm_num [cap]) (separation_nonneg _ _))).trans
      (output_bound t.coeff_valid (root_certificate h t E hE) hπ g hout)

theorem mean_le_worst [Nonempty X] (hp : Law P) (cost : X → ℝ) :
    ∑ x, P x * cost x ≤ univ.sup' univ_nonempty cost := by
  calc
    _ ≤ ∑ x, P x * univ.sup' univ_nonempty cost :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Finset.le_sup' cost (mem_univ x)) (hp.nonneg x)
    _ = _ := by rw [← sum_mul, hp.mass, one_mul]

/-- Equation (1) conditional on the upstream inputs and the stated semantics
of the root experiment. The right side maximizes the per-input expected cost. -/
theorem weighted_depth [Nonempty X] (h : Inputs R) (hE : R t E)
    (hπ : ∀ b, Law (π b)) (g : E.Alphabet → Y)
    (hout : ∀ b, push g (E.law b) = π b)
    (μ cost : X → ℝ) (hμ : Law μ) (hcost : E.cost t.center = ∑ x, μ x * cost x) :
    47 / 28224000 * max (tv (π false) (π true) ^ 2) (hellSq (π false) (π true)) *
      (∑ p : t.Path, (1 / 2 : ℝ) ^ t.changes p * t.weight p) ≤
        univ.sup' univ_nonempty cost := by
  have lower := center_cost h hE hπ g hout
  rw [hcost] at lower
  exact lower.trans (mean_le_worst hμ cost)


/-! ## Why the first law matters

Replacing the backward penalty by eQ makes that test exactly the forward
test on (Q,P). The following normalized binary example violates midpoint
convexity even with both parameters in the allowed interval.
-/

theorem L_zero {d z : ℝ} (hd : d ≤ 0) (hz : 0 ≤ z) : L d z = 0 := by
  refine le_antisymm ?_ (L_nonneg _ _)
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (opt_mem d z).1 hd).trans
    (mul_nonneg hz (sq_nonneg _)))

theorem L_endpoint {d z : ℝ} (hz : 0 ≤ z) (hd : 2 * z ≤ d) : L d z = d - z := by
  apply le_antisymm
  · let a := opt d z
    have ha : a ≤ 1 := (opt_mem d z).2
    have hh : 0 ≤ d - z * (1 + a) := by
      linarith only [hd, mul_le_mul_of_nonneg_left ha hz]
    change a * d - z * a ^ 2 ≤ d - z
    linarith only [mul_nonneg (sub_nonneg.mpr ha) hh]
  · simpa [payoff] using payoff_le d z (a := 1) ⟨zero_le_one, le_rfl⟩

namespace Binary

def coin (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

theorem coin_law {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : Law (coin p) := by
  constructor
  · intro x
    cases x
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  · simp [Fintype.sum_bool, coin]

theorem wrong_penalty_value {q e : ℝ} (hq : q ∈ Set.Icc (3 / 4 : ℝ) 1)
    (he : e ∈ Set.Icc (0 : ℝ) cap) :
    test forward e (coin q) (coin (1 / 2)) = q - 1 / 2 - e * q := by
  have hq0 : 0 ≤ q := le_trans (by norm_num) hq.1
  have heq := mul_le_mul_of_nonneg_left hq.2 he.1
  have hcap : e ≤ 1 / 48 := he.2
  have hpos : 2 * (e * q) ≤ q - 1 / 2 := by linarith [hq.1]
  have hneg : 1 - q - (1 - 1 / 2) ≤ 0 := by linarith [hq.1]
  simp only [test, Fintype.sum_bool, gap, coin, if_true, Bool.false_eq_true, if_false]
  rw [L_endpoint (mul_nonneg he.1 hq0) hpos,
    L_zero hneg (mul_nonneg he.1 (sub_nonneg.mpr hq.2))]
  ring

/-- On this region, midpoint value minus mean value equals the covariance. -/
theorem wrong_penalty_gap {u v e f : ℝ}
    (hu : u ∈ Set.Icc (3 / 4 : ℝ) 1) (hv : v ∈ Set.Icc (3 / 4 : ℝ) 1)
    (he : e ∈ Set.Icc (0 : ℝ) cap) (hf : f ∈ Set.Icc (0 : ℝ) cap) :
    test forward ((e + f) / 2) (fun x => (coin u x + coin v x) / 2) (coin (1 / 2)) -
      (test forward e (coin u) (coin (1 / 2)) + test forward f (coin v) (coin (1 / 2))) / 2 =
        (e - f) * (u - v) / 4 := by
  have hcoin : (fun x => (coin u x + coin v x) / 2) = coin ((u + v) / 2) := by
    funext x
    cases x <;> simp [coin]
    ring
  have hm : (u + v) / 2 ∈ Set.Icc (3 / 4 : ℝ) 1 :=
    ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
  have hn : (e + f) / 2 ∈ Set.Icc (0 : ℝ) cap :=
    ⟨by linarith [he.1, hf.1], by linarith [he.2, hf.2]⟩
  rw [hcoin, wrong_penalty_value hm hn, wrong_penalty_value hu he, wrong_penalty_value hv hf]
  ring

theorem wrong_penalty_fails :
    ∃ (P Q₁ Q₂ : Bool → ℝ) (e f : ℝ), Law P ∧ Law Q₁ ∧ Law Q₂ ∧
      e ∈ Set.Ioc (0 : ℝ) cap ∧ f ∈ Set.Ioc (0 : ℝ) cap ∧
      (test forward e Q₁ P + test forward f Q₂ P) / 2 <
        test forward ((e + f) / 2) (fun x => (Q₁ x + Q₂ x) / 2) P := by
  refine ⟨coin (1 / 2), coin (3 / 4), coin 1, 1 / 96, 1 / 48,
    coin_law (by norm_num), coin_law (by norm_num), coin_law (by norm_num),
    by norm_num [cap], by norm_num [cap], ?_⟩
  have hg := wrong_penalty_gap (u := 3 / 4) (v := 1) (e := 1 / 96) (f := 1 / 48)
    (by norm_num) (by norm_num) (by norm_num [cap]) (by norm_num [cap])
  linarith only [hg]

end Binary


end KGLine

#print axioms KGLine.test_convex
#print axioms KGLine.test_push
#print axioms KGLine.parent_of_totals
#print axioms KGLine.gate_bound
#print axioms KGLine.Coeff.Valid.rev
#print axioms KGLine.Coeff.Valid.half
#print axioms KGLine.Coeff.combine_J
#print axioms KGLine.Tree.changes_le
#print axioms KGLine.Tree.weighted_le_J
#print axioms KGLine.Tree.depth_discount_le
#print axioms KGLine.root_certificate
#print axioms KGLine.score_output
#print axioms KGLine.weighted_depth
#print axioms KGLine.Binary.wrong_penalty_gap
#print axioms KGLine.Binary.wrong_penalty_fails
