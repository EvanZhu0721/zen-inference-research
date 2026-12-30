import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
An upper bound for the two conditional read inequalities at a single 4-MAJ gate.
All masses are per input. The three tests need no correctness guarantee.
-/

namespace GateCeiling

noncomputable section

abbrev Input := Bool × Bool × Bool × Bool
abbrev Mass := Input → ℝ

def gate (x : Input) : Bool :=
  decide (3 ≤ 2 * x.1.toNat + x.2.1.toNat + x.2.2.1.toNat + x.2.2.2.toNat)

def level (x : Input) : Fin 4 :=
  let (a, b, c, d) := x
  ⟨(a == b).toNat + (a == c).toNat + (a == d).toNat, by
    have := Bool.toNat_le (a == b)
    have := Bool.toNat_le (a == c)
    have := Bool.toNat_le (a == d)
    omega⟩

inductive Bit where
  | a | b | c | d

def read : Bit → Input → Bool
  | .a, x => x.1
  | .b, x => x.2.1
  | .c, x => x.2.2.1
  | .d, x => x.2.2.2

inductive Tree where
  | stop (accept : Bool)
  | ask (i : Bit) (zero one : Tree)

-- Track indices already queried on the current path. Both children inherit the update.
def Allowed (seen : List Bit) : Tree → Prop
  | .stop _ => True
  | .ask i l r => i ∉ seen ∧ Allowed (i :: seen) l ∧ Allowed (i :: seen) r

-- The answer sequence identifies the leaf. Its mark selects an event.
abbrev Leaf := List Bool × Bool

def run : Tree → Input → Leaf
  | .stop e, _ => ([], e)
  | .ask i l r, x =>
    let b := read i x
    let y := if b then run r x else run l x
    (b :: y.1, y.2)

def cost (p : Mass) (t : Tree) : ℝ :=
  ∑ x, p x * (run t x).1.length

def mark (y : Leaf) : ℝ := if y.2 then 1 else 0

def gap (p q : Mass) (t : Tree) : ℝ :=
  ∑ x, (p x - q x) * mark (run t x)

def leaves (t : Tree) := Finset.univ.image (run t)

def push (t : Tree) (p : Mass) (y : Leaf) : ℝ :=
  ∑ x, if run t x = y then p x else 0

def tv (p q : Mass) (t : Tree) : ℝ :=
  (∑ y ∈ leaves t, |push t p y - push t q y|) / 2

def Feasible (s : ℝ) (p q : Mass) : Prop :=
  ∀ t, Allowed [] t → s * tv p q t ≤ cost p t ∧ s * tv p q t ≤ cost q t

def Necessary (s : ℝ) (p q : Mass) : Prop :=
  ∀ t, Allowed [] t → s * gap p q t ≤ cost p t

lemma push_sum (t : Tree) (p : Mass) (f : Leaf → ℝ) :
    ∑ y ∈ leaves t, push t p y * f y = ∑ x, p x * f (run t x) := by
  simp only [push, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : run t x ∈ leaves t := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, if_pos hx]

lemma gap_le_tv (p q : Mass) (h : ∑ x, p x = ∑ x, q x) (t : Tree) :
    gap p q t ≤ tv p q t := by
  let f : Leaf → ℝ := fun y => 2 * mark y - 1
  have bound : (∑ y ∈ leaves t, (push t p y - push t q y) * f y) ≤
      ∑ y ∈ leaves t, |push t p y - push t q y| := by
    refine Finset.sum_le_sum fun y _ => ?_
    cases hy : y.2
    · simpa [f, mark, hy] using neg_le_abs (push t p y - push t q y)
    · simpa [f, mark, hy, show (2:ℝ) - 1 = 1 by norm_num] using le_abs_self (push t p y - push t q y)
  rw [tv, le_div_iff (by norm_num : (0:ℝ) < 2)]
  refine le_trans (le_of_eq ?_) bound
  simp only [sub_mul, Finset.sum_sub_distrib, push_sum, gap]
  have dist (a b : ℝ) : a * (2 * b - 1) = 2 * (a * b) - a := by ring
  simp only [f, dist, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  ring

lemma necessary_both {s : ℝ} {p q : Mass} (hs : 0 ≤ s)
    (heq : ∑ x, p x = ∑ x, q x) (h : Feasible s p q) :
    Necessary s p q ∧ Necessary s q p := by
  constructor
  · exact fun t ht => (mul_le_mul_of_nonneg_left (gap_le_tv p q heq t) hs).trans (h t ht).1
  · intro t ha
    have ht : tv q p t = tv p q t := by simp only [tv, abs_sub_comm (push t q _)]
    exact (mul_le_mul_of_nonneg_left (gap_le_tv q p heq.symm t) hs).trans
      (by rw [ht]; exact (h t ha).2)

/- The tests in majority.py, with the zero branch written first. -/

open Tree

def isZero (i : Bit) : Tree := ask i (stop true) (stop false)

def test0 : Tree := ask .b (stop true) (ask .c (isZero .a) (isZero .d))

def test1 : Tree :=
  ask .b (ask .c (ask .d (stop true) (isZero .a)) (isZero .a))
         (ask .c (isZero .a) (isZero .d))

def test2 : Tree :=
  ask .a (stop true) (ask .b (ask .c (isZero .d) (stop false)) (stop false))

lemma allowed0 : Allowed [] test0 := by simp [Allowed, test0, isZero]
lemma allowed1 : Allowed [] test1 := by simp [Allowed, test1, isZero]
lemma allowed2 : Allowed [] test2 := by simp [Allowed, test2, isZero]

abbrev Weights := Fin 4 → ℝ

def law (w : Weights) (b : Bool) : Mass :=
  fun x => if gate x = b then w (level x) else 0

lemma row0 (w : Weights) :
    cost (law w false) test0 = w 0 + 7*w 1 + 5*w 2 + w 3 ∧
    gap (law w false) (law w true) test0 = w 0 + w 1 + w 2 + w 3 := by
  simp [cost, gap, Fintype.sum_prod_type, Fintype.sum_bool, law, gate, level,
    test0, mark, run, read, isZero, Bool.toNat]
  constructor <;> ring!

lemma row1 (w : Weights) :
    cost (law w false) test1 = 3*w 0 + 9*w 1 + 10*w 2 + 3*w 3 ∧
    gap (law w false) (law w true) test1 = w 0 + 3*w 1 + 2*w 2 + w 3 := by
  simp [cost, gap, Fintype.sum_prod_type, Fintype.sum_bool, law, gate, level,
    test1, mark, run, read, isZero, Bool.toNat]
  constructor <;> ring!

lemma row2 (w : Weights) :
    cost (law w false) test2 = 4*w 0 + 3*w 1 + 3*w 2 + w 3 ∧
    gap (law w false) (law w true) test2 = 3*w 1 + 3*w 2 + w 3 := by
  simp [cost, gap, Fintype.sum_prod_type, Fintype.sum_bool, law, gate, level,
    test2, mark, run, read, isZero, Bool.toNat]
  constructor <;> ring!

lemma law_mass (w : Weights) (b : Bool) :
    ∑ x, law w b x = w 0 + 3*w 1 + 3*w 2 + w 3 := by
  cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_bool, law, gate, level, Bool.toNat] <;>
    ring!

/- Exact isolation of the root. -/

def poly (z : ℝ) := 3*z^3 + 7*z^2 - 27*z - 79
def lo : ℝ := 315773252 / 100000000
def hi : ℝ := 315773253 / 100000000

def IsRoot (z : ℝ) : Prop := lo < z ∧ z < hi ∧ poly z = 0

lemma poly_strict {x y : ℝ} (hx : 3 < x) (hxy : x < y) : poly x < poly y := by
  have h : 0 < 3*(y^2 + y*x + x^2) + 7*(y+x) - 27 := by
    nlinarith [sq_nonneg x, sq_nonneg y, mul_pos (show 0 < y by linarith)
      (show 0 < x by linarith)]
  unfold poly
  linarith only [mul_pos (sub_pos.mpr hxy) h]

lemma IsRoot.gt_three {z : ℝ} (hz : IsRoot z) : 3 < z :=
  lt_trans (by norm_num [lo] : (3:ℝ) < lo) hz.1

lemma root_eq {x y : ℝ} (hx : 3 < x) (hy : 3 < y) (he : poly x = poly y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((poly_strict hx h).ne he)
  · exact h
  · exact False.elim ((poly_strict hy h).ne he.symm)

theorem unique_root : ∃! z, IsRoot z := by
  have h₀ : poly lo < 0 := by norm_num [poly, lo]
  have h₁ : 0 < poly hi := by norm_num [poly, hi]
  have hc : Continuous poly := by
    unfold poly
    exact (((continuous_const.mul (continuous_id.pow 3)).add
      (continuous_const.mul (continuous_id.pow 2))).sub
      (continuous_const.mul continuous_id)).sub continuous_const
  obtain ⟨z, ⟨hl, hu⟩, hp⟩ := intermediate_value_Icc
    (by norm_num [lo, hi] : lo ≤ hi) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (poly lo) (poly hi) from ⟨h₀.le, h₁.le⟩)
  have hz : IsRoot z :=
    ⟨hl.lt_of_ne (by intro e; rw [e, hp] at h₀; exact lt_irrefl _ h₀),
     hu.lt_of_ne (by intro e; rw [← e, hp] at h₁; exact lt_irrefl _ h₁), hp⟩
  exact ⟨z, hz, fun _ hy => root_eq hy.gt_three hz.gt_three (hy.2.2.trans hp.symm)⟩

theorem positive_root_iff {z : ℝ} : IsRoot z ↔ 0 < z ∧ poly z = 0 := by
  constructor
  · exact fun h => ⟨lt_trans (by norm_num) h.gt_three, h.2.2⟩
  rintro ⟨hz, hp⟩
  have hz3 : 3 < z := by
    by_contra! hu
    have hs : z^2 ≤ 9 := by nlinarith
    unfold poly at hp
    linarith only [hp, hs, mul_le_mul_of_nonneg_left hs hz.le]
  obtain ⟨y, hy, _⟩ := unique_root
  exact (root_eq hz3 hy.gt_three (hp.trans hy.2.2.symm)).symm ▸ hy

theorem paper_root_iff {z : ℝ} :
    IsRoot z ↔ 315/100 < z ∧ z < 316/100 ∧ poly z = 0 := by
  constructor
  · intro h
    exact ⟨lt_trans (by norm_num [lo]) h.1, lt_trans h.2.1 (by norm_num [hi]), h.2.2⟩
  · exact fun h => positive_root_iff.mpr ⟨lt_trans (by norm_num) h.1, h.2.2⟩

/- The dual identity holds for every real z before imposing the cubic. -/

def m0 (z : ℝ) := 3*z^2 - 27
def m1 (z : ℝ) := 25 + 2*z - 3*z^2
def m2 (z : ℝ) := 2*z^2 - 2*z - 12

theorem multipliers_pos {z : ℝ} (hz : IsRoot z) :
    0 < m0 z ∧ 0 < m1 z ∧ 0 < m2 z := by
  have hl := hz.gt_three
  have hu : z < 16/5 := lt_trans hz.2.1 (by norm_num [hi])
  unfold m0 m1 m2
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 16/5 + z by linarith)]
  · nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < z+2 by linarith)]

def slack (w : Weights) (s : ℝ) (t : Tree) :=
  cost (law w false) t - s * gap (law w false) (law w true) t

theorem dual_identity (w : Weights) (z : ℝ) :
    m0 z * slack w z test0 + m1 z * slack w z test1 + m2 z * slack w z test2 =
      -poly z * w 2 - (z+3) * m2 z * w 3 := by
  unfold slack
  rw [(row0 w).1, (row0 w).2, (row1 w).1, (row1 w).2, (row2 w).1, (row2 w).2]
  unfold m0 m1 m2 poly
  ring

lemma sum_pos {w : Weights} (hw : ∀ i, 0 ≤ w i) (hne : w ≠ 0) :
    0 < w 0 + w 1 + w 2 + w 3 := by
  by_contra! hn
  apply hne
  funext i
  change w i = 0
  have h : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases h i with rfl | rfl | rfl | rfl <;> linarith [hw 0, hw 1, hw 2, hw 3]

-- At the root, all three inequalities bind and the last level has zero mass.
theorem binding {z : ℝ} (hz : IsRoot z) {w : Weights} (h3 : 0 ≤ w 3)
    (h0 : 0 ≤ slack w z test0) (h1 : 0 ≤ slack w z test1) (h2 : 0 ≤ slack w z test2) :
    w 3 = 0 ∧ slack w z test0 = 0 ∧ slack w z test1 = 0 ∧ slack w z test2 = 0 := by
  obtain ⟨a, b, c⟩ := multipliers_pos hz
  have d := mul_pos (show 0 < z+3 by linarith [hz.gt_three]) c
  have he := dual_identity w z
  rw [hz.2.2] at he
  have ha := mul_nonneg a.le h0
  have hb := mul_nonneg b.le h1
  have hc := mul_nonneg c.le h2
  have hd := mul_nonneg d.le h3
  refine ⟨(mul_eq_zero.mp ?_).resolve_left d.ne', (mul_eq_zero.mp ?_).resolve_left a.ne',
    (mul_eq_zero.mp ?_).resolve_left b.ne', (mul_eq_zero.mp ?_).resolve_left c.ne'⟩ <;>
    linarith only [ha, hb, hc, hd, he]

theorem three_test_ceiling {z s : ℝ} (hz : IsRoot z) {w : Weights}
    (hw : ∀ i, 0 ≤ w i) (hne : w ≠ 0)
    (h0 : 0 ≤ slack w s test0) (h1 : 0 ≤ slack w s test1) (h2 : 0 ≤ slack w s test2) :
    s ≤ z := by
  by_contra! hs
  have g0 : 0 < gap (law w false) (law w true) test0 := (row0 w).2.symm ▸ sum_pos hw hne
  have g1 : 0 ≤ gap (law w false) (law w true) test1 := by
    rw [(row1 w).2]
    linarith [hw 0, hw 1, hw 2, hw 3]
  have g2 : 0 ≤ gap (law w false) (law w true) test2 := by
    rw [(row2 w).2]
    linarith [hw 1, hw 2, hw 3]
  have h0' : 0 < slack w z test0 := by
    unfold slack at *
    linarith only [h0, mul_lt_mul_of_pos_right hs g0]
  have h1' : 0 ≤ slack w z test1 := by
    unfold slack at *
    linarith only [h1, mul_le_mul_of_nonneg_right hs.le g1]
  have h2' : 0 ≤ slack w z test2 := by
    unfold slack at *
    linarith only [h2, mul_le_mul_of_nonneg_right hs.le g2]
  exact h0'.ne' (binding hz (hw 3) h0'.le h1' h2').2.1

-- The shape of W follows from the tests alone. No feasibility of W is assumed.
theorem forced_weights {z : ℝ} (hz : IsRoot z) {w : Weights}
    (hw : ∀ i, 0 ≤ w i) (hne : w ≠ 0)
    (h0 : 0 ≤ slack w z test0) (h1 : 0 ≤ slack w z test1) (h2 : 0 ≤ slack w z test2) :
    ∃ k : ℝ, 0 < k ∧ w 0 = k*(-6 + 6*z) ∧ w 1 = k*(-17 - 2*z + 3*z^2) ∧
      w 2 = k*(25 + 2*z - 3*z^2) ∧ w 3 = 0 := by
  obtain ⟨e3, e0, _, e2⟩ := binding hz (hw 3) h0 h1 h2
  unfold slack at e0 e2
  rw [(row0 w).1, (row0 w).2, e3] at e0
  rw [(row2 w).1, (row2 w).2, e3] at e2
  have hu : 0 < w 1 + w 2 := by
    by_contra! hn
    have he : w 1 + w 2 = 0 := le_antisymm hn (add_nonneg (hw 1) (hw 2))
    have hmul := congrArg (fun u : ℝ => z*u) he
    dsimp only at hmul
    linarith only [sum_pos hw hne, he, hmul, e2, e3]
  have hz2 := congrArg (fun u : ℝ => z*u) e2
  dsimp only at hz2
  refine ⟨(w 1 + w 2)/8, div_pos hu (by norm_num), ?_, ?_, ?_, e3⟩ <;>
    linarith only [e0, e2, hz2]

theorem symmetric_ceiling {z s : ℝ} (hz : IsRoot z) {w : Weights}
    (hw : ∀ i, 0 ≤ w i) (hne : w ≠ 0)
    (h : Feasible s (law w false) (law w true)) : s ≤ z := by
  by_cases hs : 0 ≤ s
  · have hnec := (necessary_both hs ((law_mass w false).trans (law_mass w true).symm) h).1
    exact three_test_ceiling hz hw hne (sub_nonneg.mpr (hnec test0 allowed0))
      (sub_nonneg.mpr (hnec test1 allowed1)) (sub_nonneg.mpr (hnec test2 allowed2))
  · linarith [hz.gt_three]

/- Transport the linear event inequalities, allowing unrestricted conditional laws.
A cyclic tail rotation already acts transitively within each tail Hamming layer. -/

def turn : Input ≃ Input where
  toFun x := (x.1, x.2.2.2, x.2.1, x.2.2.1)
  invFun x := (x.1, x.2.2.1, x.2.2.2, x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def invert : Input ≃ Input where
  toFun x := (!x.1, !x.2.1, !x.2.2.1, !x.2.2.2)
  invFun x := (!x.1, !x.2.1, !x.2.2.1, !x.2.2.2)
  left_inv x := by simp
  right_inv x := by simp

def nextBit : Bit → Bit
  | .a => .a
  | .b => .c
  | .c => .d
  | .d => .b

def rotate : Tree → Tree
  | .stop e => .stop e
  | .ask i l r => .ask (nextBit i) (rotate l) (rotate r)

def swap : Tree → Tree
  | .stop e => .stop e
  | .ask i l r => .ask i (swap r) (swap l)

lemma allowed_rotate {seen : List Bit} {t : Tree} (h : Allowed seen t) :
    Allowed (seen.map nextBit) (rotate t) := by
  induction t generalizing seen with
  | stop => trivial
  | ask i l r hl hr =>
    have hi : Function.Injective nextBit := by
      intro i j he
      cases i <;> cases j <;> first | rfl | contradiction
    obtain ⟨hn, h₀, h₁⟩ := h
    refine ⟨?_, hl h₀, hr h₁⟩
    intro he
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp he
    exact hn (hi heq ▸ hj)

lemma allowed_swap {seen : List Bit} {t : Tree} (h : Allowed seen t) :
    Allowed seen (swap t) := by
  induction t generalizing seen with
  | stop => trivial
  | ask i l r hl hr =>
    obtain ⟨hn, h₀, h₁⟩ := h
    exact ⟨hn, hr h₁, hl h₀⟩

lemma run_rotate (t : Tree) (x : Input) : run (rotate t) (turn x) = run t x := by
  induction t with
  | stop => rfl
  | ask i l r hl hr =>
    have h : read (nextBit i) (turn x) = read i x := by cases i <;> rfl
    simp only [rotate, run, h, hl, hr]

lemma run_swap (t : Tree) (x : Input) :
    run (swap t) (invert x) = ((run t x).1.map Bool.not, (run t x).2) := by
  induction t with
  | stop => rfl
  | ask i l r hl hr =>
    have h : read i (invert x) = !(read i x) := by cases i <;> rfl
    cases hb : read i x <;> simp [swap, run, h, hl, hr, hb]

variable {s : ℝ} {p q p' q' : Mass}

lemma Necessary.transport (h : Necessary s p q) (e : Input ≃ Input) (g : Tree → Tree)
    (hg : ∀ t, Allowed [] t → Allowed [] (g t))
    (hc : ∀ t x, (run (g t) (e x)).1.length = (run t x).1.length)
    (hm : ∀ t x, mark (run (g t) (e x)) = mark (run t x)) :
    Necessary s (p ∘ e) (q ∘ e) := by
  intro t ha
  have ht := h (g t) (hg t ha)
  unfold gap cost at *
  rw [← e.sum_comp (fun x => (p x - q x) * mark (run (g t) x)),
      ← e.sum_comp (fun x => p x * ((run (g t) x).1.length : ℝ))] at ht
  simpa only [hc, hm, Function.comp_apply] using ht

lemma Necessary.turn (h : Necessary s p q) :
    Necessary s (p ∘ GateCeiling.turn) (q ∘ GateCeiling.turn) :=
  h.transport GateCeiling.turn rotate (fun _ ha => allowed_rotate ha)
    (by intros; rw [run_rotate]) (by intros; rw [run_rotate])

lemma Necessary.invert (h : Necessary s p q) :
    Necessary s (p ∘ GateCeiling.invert) (q ∘ GateCeiling.invert) :=
  h.transport GateCeiling.invert swap (fun _ ha => allowed_swap ha)
    (by intros; simp [run_swap]) (by intros; simp [run_swap, mark])

lemma Necessary.add (h : Necessary s p q) (h' : Necessary s p' q') :
    Necessary s (p + p') (q + q') := by
  intro t ha
  have hg : gap (p + p') (q + q') t = gap p q t + gap p' q' t := by
    unfold gap
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.add_apply]
    ring
  have hc : cost (p + p') t = cost p t + cost p' t := by
    simp only [cost, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hg, hc, mul_add]
  exact add_le_add (h t ha) (h' t ha)

def orbit (p : Mass) : Mass := p + (p ∘ turn) + ((p ∘ turn) ∘ turn)

def pool (p q : Mass) : Mass := orbit (p + (q ∘ invert))

lemma pool_necessary (h : Necessary s p q) (h' : Necessary s q p) :
    Necessary s (pool p q) (pool q p) := by
  have u := h.add h'.invert
  exact (u.add u.turn).add u.turn.turn

structure Conditional (b : Bool) (p : Mass) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
  support : ∀ x, gate x ≠ b → p x = 0

lemma gate_turn (x : Input) : gate (turn x) = gate x := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma gate_invert (x : Input) : gate (invert x) = !(gate x) := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma pool_off {b : Bool} (hp : Conditional b p) (hq : Conditional (!b) q)
    (x : Input) (hx : gate x ≠ b) : pool p q x = 0 := by
  have off (y : Input) (hy : gate y ≠ b) : (p + q ∘ invert) y = 0 := by
    have hv : gate (invert y) ≠ !b := by
      rw [gate_invert]
      intro h
      exact hy (by simpa only [Bool.not_not] using congrArg Bool.not h)
    simp [hp.support y hy, hq.support _ hv]
  have h1 : gate (turn x) ≠ b := by rwa [gate_turn]
  have h2 : gate (turn (turn x)) ≠ b := by rwa [gate_turn]
  unfold pool orbit
  change (p + q ∘ invert) x + (p + q ∘ invert) (turn x) +
    (p + q ∘ invert) (turn (turn x)) = 0
  rw [off _ hx, off _ h1, off _ h2, add_zero, add_zero]

-- A representative on the zero side for each agreement count.
def rep (i : Fin 4) : Input :=
  if i = 0 then (true, false, false, false) else
  if i = 1 then (false, false, true, true) else
  if i = 2 then (false, false, false, true) else
  (false, false, false, false)

def pooledWeights (p q : Mass) : Weights := fun i => pool p q (rep i)

lemma pool_level (p q : Mass) (x : Input) :
    (if gate x then pool q p x else pool p q x) = pooledWeights p q (level x) := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [pooledWeights, pool, orbit, rep, turn, invert, gate, level, Bool.toNat] <;> ring!

lemma pool_laws (hp : Conditional false p) (hq : Conditional true q) :
    pool p q = law (pooledWeights p q) false ∧ pool q p = law (pooledWeights p q) true := by
  constructor
  · funext x
    cases hx : gate x
    · simpa [law, hx] using pool_level p q x
    · simpa [law, hx] using pool_off hp hq x (by simp [hx])
  · funext x
    cases hx : gate x
    · simpa [law, hx] using pool_off hq hp x (by simp [hx])
    · simpa [law, hx] using pool_level p q x

lemma pool_total (hp : Conditional false p) (hq : Conditional true q) :
    ∑ x, pool p q x = 6 := by
  have reindex (e : Input ≃ Input) (f : Mass) : ∑ x, (f ∘ e) x = ∑ x, f x :=
    e.sum_comp f
  simp only [pool, orbit, Pi.add_apply, Finset.sum_add_distrib, reindex, hp.total, hq.total]
  norm_num

lemma pool_weights (hp : Conditional false p) (hq : Conditional true q) :
    (∀ i, 0 ≤ pooledWeights p q i) ∧ pooledWeights p q ≠ 0 := by
  constructor
  · intro i
    have hn (x : Input) : 0 ≤ (p + q ∘ invert) x := add_nonneg (hp.nonneg _) (hq.nonneg _)
    exact add_nonneg (add_nonneg (hn _) (hn _)) (hn _)
  · intro h
    have he := pool_total hp hq
    rw [(pool_laws hp hq).1, law_mass, h] at he
    norm_num at he

theorem upper {z : ℝ} (hz : IsRoot z) (hp : Conditional false p) (hq : Conditional true q)
    (h : Feasible s p q) : s ≤ z := by
  by_cases hs : 0 ≤ s
  · obtain ⟨f, g⟩ := necessary_both hs (hp.total.trans hq.total.symm) h
    have hn := pool_necessary f g
    obtain ⟨ep, eq⟩ := pool_laws hp hq
    rw [ep, eq] at hn
    obtain ⟨hw, hne⟩ := pool_weights hp hq
    exact three_test_ceiling hz hw hne (sub_nonneg.mpr (hn test0 allowed0))
      (sub_nonneg.mpr (hn test1 allowed1)) (sub_nonneg.mpr (hn test2 allowed2))
  · linarith [hz.gt_three]

theorem unrestricted_upper {z : ℝ} (hz : IsRoot z)
    (hp : Conditional false p) (hq : Conditional true q)
    (h : ∀ t, s * tv p q t ≤ cost p t ∧ s * tv p q t ≤ cost q t) : s ≤ z :=
  upper hz hp hq (fun t _ => h t)

theorem gate_ceiling :
    ∃! z : ℝ, IsRoot z ∧ ∀ (p q : Mass) (s : ℝ),
      Conditional false p → Conditional true q → Feasible s p q → s ≤ z := by
  obtain ⟨z, hz, hu⟩ := unique_root
  exact ⟨z, ⟨hz, fun _ _ _ => upper hz⟩, fun y hy => hu y hy.1⟩

#print axioms unique_root
#print axioms paper_root_iff
#print axioms dual_identity
#print axioms three_test_ceiling
#print axioms forced_weights
#print axioms symmetric_ceiling
#print axioms unrestricted_upper
#print axioms gate_ceiling

end

end GateCeiling
