import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The direct cost of a three-bit auxiliary experiment

The least expected bill is `N + d` for deterministic trees and for
finite lotteries of trees. The main result is `Pricing.direct_optimum`.

A tree computes `A ∧ B ∧ (X ∨ H)` on the entire Boolean cube. Only two
auxiliary rows enter the expectation. A change to an unpriced input can
therefore force a purchase on a priced path.

A query may recur at any depth. The cost of a path counts each queried
coordinate once. After the first purchase of `X`, only auxiliary costs
remain, even if the tree asks for `X` again.
-/

noncomputable section
namespace GroupDirect

/-- The four available queries. -/
inductive Bit where
  | x | a | b | h
  deriving DecidableEq, Fintype

structure Input where
  x : Bool
  a : Bool
  b : Bool
  h : Bool
  deriving DecidableEq, Fintype

def Input.read (u : Input) : Bit → Bool
  | .x => u.x
  | .a => u.a
  | .b => u.b
  | .h => u.h

def target (u : Input) : Bool := u.a && u.b && (u.x || u.h)

/-- An arbitrary finite adaptive tree, with both branches at every query. -/
inductive Tree where
  | leaf (answer : Bool)
  | ask (q : Bit) (next : Bool → Tree)

def Tree.eval : Tree → Input → Bool
  | .leaf b, _ => b
  | .ask q next, u => (next (u.read q)).eval u

def Tree.visits : Tree → Input → Bit → Bool
  | .leaf _, _, _ => false
  | .ask q next, u, i =>
    if q = i then true else (next (u.read q)).visits u i

def Tree.Exact (t : Tree) : Prop := ∀ u, t.eval u = target u

/-- The residual specification when only the value of `X` has been fixed. -/
def Tree.ExactAt (t : Tree) (x : Bool) : Prop :=
  ∀ a b h, t.eval ⟨x, a, b, h⟩ = target ⟨x, a, b, h⟩

theorem Tree.Exact.atX {t : Tree} (ht : t.Exact) (x : Bool) : t.ExactAt x :=
  fun a b h => ht ⟨x, a, b, h⟩

/-- Follow the common transcript up to a query on which the inputs disagree. -/
theorem Tree.separates (t : Tree) (u v : Input) (hne : t.eval u ≠ t.eval v) :
    ∃ q, t.visits u q = true ∧ u.read q ≠ v.read q := by
  induction t with
  | leaf _ => exact (hne rfl).elim
  | ask i next ih =>
    by_cases hi : u.read i = v.read i
    · have hnext : (next (u.read i)).eval u ≠ (next (u.read i)).eval v := by
        simpa only [Tree.eval, ← hi] using hne
      obtain ⟨q, hq, hd⟩ := ih (u.read i) hnext
      exact ⟨q, by simp [Tree.visits, hq], hd⟩
    · exact ⟨i, by simp [Tree.visits], hi⟩

/-- Auxiliary rows of mass `1 - ε` and `ε`, respectively, conditional on `X`. -/
def row₀ (x : Bool) : Input := ⟨x, false, false, true⟩

def row₁ (x : Bool) : Input := ⟨x, true, false, false⟩

/-- On the first row, changing just `A,B` to ones changes the answer. -/
theorem Tree.ExactAt.must_visit_a_or_b {t : Tree} {x : Bool} (ht : t.ExactAt x) :
    t.visits (row₀ x) .a = true ∨ t.visits (row₀ x) .b = true := by
  have hne : t.eval (row₀ x) ≠ t.eval ⟨x, true, true, true⟩ := by
    rw [row₀, ht, ht]
    simp [target]
  obtain ⟨q, hq, hd⟩ := t.separates _ _ hne
  cases q with
  | x | h => exact (hd rfl).elim
  | a => exact Or.inl hq
  | b => exact Or.inr hq

/-- On the second row with `X = 1`, flipping `B` alone changes the answer. -/
theorem Tree.ExactAt.must_visit_b {t : Tree} (ht : t.ExactAt true) :
    t.visits (row₁ true) .b = true := by
  have hne : t.eval (row₁ true) ≠ t.eval ⟨true, true, true, false⟩ := by
    rw [row₁, ht, ht]
    exact Bool.false_ne_true
  obtain ⟨q, hq, hd⟩ := t.separates _ _ hne
  cases q with
  | x | a | h => exact (hd rfl).elim
  | b => exact hq

/-- The condition `c ≤ p * N` allows the boundary case `ε = 1`. -/
structure Pricing where
  p : ℝ
  c : ℝ
  N : ℝ
  p_pos : 0 < p
  p_lt : p < 1
  c_pos : 0 < c
  large : c ≤ p * N

namespace Pricing

variable (s : Pricing)

def Q : ℝ := s.c / (s.p * (1 - s.p))
def d : ℝ := s.p * s.Q
def ε : ℝ := s.Q / (s.N + s.d)

theorem Q_pos : 0 < s.Q :=
  div_pos s.c_pos (mul_pos s.p_pos (sub_pos.mpr s.p_lt))

theorem d_pos : 0 < s.d := mul_pos s.p_pos s.Q_pos

theorem N_pos : 0 < s.N :=
  pos_of_mul_pos_right (s.c_pos.trans_le s.large) s.p_pos.le

theorem d_le_Q : s.d ≤ s.Q := mul_le_of_le_one_left s.Q_pos.le s.p_lt.le

theorem price_identity : (1 - s.p) * s.d = s.c := by
  rw [d, ← mul_assoc, mul_comm (1 - s.p), Q,
    mul_div_cancel₀ _ (mul_pos s.p_pos (sub_pos.mpr s.p_lt)).ne']

theorem ε_pos : 0 < s.ε := div_pos s.Q_pos (add_pos s.N_pos s.d_pos)

theorem ε_le_one : s.ε ≤ 1 := by
  apply (div_le_one (add_pos s.N_pos s.d_pos)).mpr
  apply (mul_le_mul_left s.p_pos).mp
  have h := s.price_identity
  change s.d ≤ s.p * (s.N + s.d)
  linarith only [h, s.large]

/-- At the smallest admissible price of `A`, the first row has zero mass. -/
theorem ε_eq_one_iff : s.ε = 1 ↔ s.c = s.p * s.N := by
  rw [ε, div_eq_iff (add_pos s.N_pos s.d_pos).ne', one_mul]
  constructor
  · intro he
    have h : s.d = s.p * (s.N + s.d) := congrArg (s.p * ·) he
    linarith only [h, s.price_identity]
  · intro he
    apply mul_left_cancel₀ s.p_pos.ne'
    change s.d = s.p * (s.N + s.d)
    linarith only [he, s.price_identity]

theorem weighted_b_price : s.ε * (s.N + s.d) = s.Q :=
  div_mul_cancel₀ _ (add_pos s.N_pos s.d_pos).ne'

/-- Pay for `H` on both rows and an additional `N` on the first row. -/
theorem h_price_bound : s.N + s.d ≤ (1 - s.ε) * (s.N + 2 * s.Q) + s.ε * (2 * s.Q) := by
  linarith only [s.weighted_b_price, s.d_le_Q, mul_nonneg s.ε_pos.le s.d_pos.le]

end Pricing

/-- The mean of `lo` and `hi`, with probability `r` assigned to `hi`. -/
def mix (r lo hi : ℝ) : ℝ := (1 - r) * lo + r * hi

theorem mix_mono {r a b a' b' : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : a ≤ a') (hb : b ≤ b') : mix r a b ≤ mix r a' b' :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr'))
    (mul_le_mul_of_nonneg_left hb hr)

theorem mix_self (r a : ℝ) : mix r a a = a := by unfold mix; ring

theorem mix_shift (r a b k : ℝ) : mix r (k + a) (k + b) = k + mix r a b := by
  unfold mix
  ring

/-- Charge a coordinate exactly once on the paths that visit it. -/
def charge (price : ℝ) (seen : Bool) : ℝ := if seen then price else 0

theorem charge_nonneg {price : ℝ} (hp : 0 ≤ price) (seen : Bool) :
    0 ≤ charge price seen := by
  cases seen
  · exact le_rfl
  · exact hp

namespace Pricing

variable (s : Pricing)

def abCost (t : Tree) (u : Input) : ℝ :=
  charge s.N (t.visits u .a) + charge (s.N + s.d) (t.visits u .b)

def auxCost (t : Tree) (u : Input) : ℝ :=
  s.abCost t u + charge (2 * s.Q) (t.visits u .h)

def cost (t : Tree) (u : Input) : ℝ :=
  charge s.c (t.visits u .x) + s.auxCost t u

/-- The same row weights apply for each value of `X`. -/
def rows (x : Bool) (bill : Input → ℝ) : ℝ :=
  mix s.ε (bill (row₀ x)) (bill (row₁ x))

def meanCost (t : Tree) : ℝ :=
  mix s.p (s.rows false (s.cost t)) (s.rows true (s.cost t))

theorem rows_mono (x : Bool) {f g : Input → ℝ} (h : ∀ u, f u ≤ g u) :
    s.rows x f ≤ s.rows x g :=
  mix_mono s.ε_pos.le s.ε_le_one (h _) (h _)

theorem aux_le_cost (t : Tree) (u : Input) : s.auxCost t u ≤ s.cost t u :=
  le_add_of_nonneg_left (charge_nonneg s.c_pos.le _)

private theorem a_charge (t : Tree) (u : Input) (ha : t.visits u .a = true) :
    s.N ≤ s.abCost t u := by
  unfold abCost
  rw [ha]
  exact le_add_of_nonneg_right (charge_nonneg (add_pos s.N_pos s.d_pos).le _)

private theorem b_charge (t : Tree) (u : Input) (hb : t.visits u .b = true) :
    s.N + s.d ≤ s.abCost t u := by
  unfold abCost
  rw [hb]
  exact le_add_of_nonneg_left (charge_nonneg s.N_pos.le _)

private theorem ab_le_aux (t : Tree) (u : Input) : s.abCost t u ≤ s.auxCost t u :=
  le_add_of_nonneg_right (charge_nonneg (mul_pos zero_lt_two s.Q_pos).le _)

/-- Reading `A` first incurs the entire price of `B` on the second row
when `X = 1`. Its contribution to that conditional mean is `Q`. -/
theorem a_first (next : Bool → Tree) (x : Bool) (ht : (Tree.ask .a next).ExactAt x) :
    s.N + (if x then s.Q else 0) ≤ s.rows x (s.auxCost (.ask .a next)) := by
  have base (u : Input) : s.N ≤ s.auxCost (.ask .a next) u :=
    (s.a_charge (.ask .a next) u rfl).trans (s.ab_le_aux _ _)
  cases x with
  | false =>
    change s.N + 0 ≤ _
    rw [add_zero]
    exact (mix_self s.ε s.N).ge.trans
      (mix_mono s.ε_pos.le s.ε_le_one (base _) (base _))
  | true =>
    have extra : s.N + (s.N + s.d) ≤ s.auxCost (.ask .a next) (row₁ true) := by
      apply le_trans _ (s.ab_le_aux _ _)
      unfold abCost
      rw [ht.must_visit_b]
      exact le_rfl
    change s.N + s.Q ≤ _
    have eq : s.N + s.Q = mix s.ε s.N (s.N + (s.N + s.d)) := by
      unfold mix
      linarith only [s.weighted_b_price]
    exact eq.le.trans (mix_mono s.ε_pos.le s.ε_le_one (base _) extra)

/-- The price of `B` alone suffices, regardless of the continuation. -/
theorem b_first (next : Bool → Tree) (x : Bool) :
    s.N + s.d ≤ s.rows x (s.auxCost (.ask .b next)) := by
  have base (u : Input) : s.N + s.d ≤ s.auxCost (.ask .b next) u :=
    (s.b_charge (.ask .b next) u rfl).trans (s.ab_le_aux _ _)
  exact (mix_self s.ε (s.N + s.d)).ge.trans
    (mix_mono s.ε_pos.le s.ε_le_one (base _) (base _))

/-- Reading `H` leaves a separate purchase of `A` or `B` on the first row. -/
theorem h_first (next : Bool → Tree) (x : Bool) (ht : (Tree.ask .h next).ExactAt x) :
    s.N + s.d ≤ s.rows x (s.auxCost (.ask .h next)) := by
  have first : s.N ≤ s.abCost (.ask .h next) (row₀ x) := by
    rcases ht.must_visit_a_or_b with ha | hb
    · exact s.a_charge _ _ ha
    · exact (le_add_of_nonneg_right s.d_pos.le).trans (s.b_charge _ _ hb)
  have second : 0 ≤ s.abCost (.ask .h next) (row₁ x) :=
    add_nonneg (charge_nonneg s.N_pos.le _) (charge_nonneg (add_pos s.N_pos s.d_pos).le _)
  exact s.h_price_bound.trans (mix_mono s.ε_pos.le s.ε_le_one
    (add_le_add first (le_refl (2 * s.Q))) (le_add_of_nonneg_left second))

private theorem no_leaf (answer x : Bool) : ¬ (Tree.leaf answer).ExactAt x := by
  intro ht
  simpa only [Tree.visits, Bool.false_eq_true, or_self] using ht.must_visit_a_or_b

/-- After learning `X`, the auxiliary mean is at least `N` for zero
and at least `N + d` for one. Repeated queries of `X` are free.
The induction moves to the selected child without charging for them. -/
theorem residual_lower (t : Tree) (x : Bool) (ht : t.ExactAt x) :
    (if x then s.N + s.d else s.N) ≤ s.rows x (s.auxCost t) := by
  have weak : (if x then s.N + s.d else s.N) ≤ s.N + s.d := by
    cases x
    · exact le_add_of_nonneg_right s.d_pos.le
    · exact le_rfl
  induction t with
  | leaf b => exact (no_leaf b x ht).elim
  | ask q next ih =>
    cases q with
    | x => exact ih x ht
    | a =>
      apply le_trans _ (s.a_first next x ht)
      cases x
      · exact (add_zero s.N).ge
      · exact add_le_add (le_refl s.N) s.d_le_Q
    | b => exact weak.trans (s.b_first next x)
    | h => exact weak.trans (s.h_first next x ht)

/-- At an initial query of `X`, pay `c` once and apply the residual
bound to the particular subtree selected by the answer. -/
theorem x_first (next : Bool → Tree) (x : Bool) (ht : (Tree.ask .x next).ExactAt x) :
    s.c + (if x then s.N + s.d else s.N) ≤ s.rows x (s.cost (.ask .x next)) := by
  change _ ≤ mix s.ε (s.c + s.auxCost (next x) (row₀ x)) (s.c + s.auxCost (next x) (row₁ x))
  rw [mix_shift]
  exact add_le_add (le_refl s.c) (s.residual_lower (next x) x ht)

private theorem from_aux {t : Tree} {lo hi : ℝ}
    (h₀ : lo ≤ s.rows false (s.auxCost t)) (h₁ : hi ≤ s.rows true (s.auxCost t)) :
    mix s.p lo hi ≤ s.meanCost t :=
  mix_mono s.p_pos.le s.p_lt.le
    (h₀.trans (s.rows_mono false (s.aux_le_cost t)))
    (h₁.trans (s.rows_mono true (s.aux_le_cost t)))

/-- The initial query must be chosen before observing any input bit. -/
theorem deterministic_lower (t : Tree) (ht : t.Exact) : s.N + s.d ≤ s.meanCost t := by
  cases t with
  | leaf b => exact (no_leaf b false (ht.atX false)).elim
  | ask q next =>
    have h₀ := ht.atX false
    have h₁ := ht.atX true
    cases q with
    | x =>
      have eq : s.N + s.d = mix s.p (s.c + s.N) (s.c + (s.N + s.d)) := by
        unfold mix
        linarith only [s.price_identity]
      exact eq.le.trans (mix_mono s.p_pos.le s.p_lt.le
        (s.x_first next false h₀) (s.x_first next true h₁))
    | a =>
      have eq : s.N + s.d = mix s.p (s.N + 0) (s.N + s.Q) := by
        unfold mix d
        ring
      exact eq.le.trans (s.from_aux (s.a_first next false h₀) (s.a_first next true h₁))
    | b =>
      exact (mix_self s.p (s.N + s.d)).ge.trans
        (s.from_aux (s.b_first next false) (s.b_first next true))
    | h =>
      exact (mix_self s.p (s.N + s.d)).ge.trans
        (s.from_aux (s.h_first next false h₀) (s.h_first next true h₁))

end Pricing

/-- Query `B` first. The positive branch is essential for pointwise correctness
even though it has zero probability in the pricing law. -/
def readB : Tree :=
  .ask .b fun b =>
    if b then
      .ask .a fun a =>
        if a then
          .ask .x fun x => if x then .leaf true else .ask .h Tree.leaf
        else .leaf false
    else .leaf false

theorem readB_exact : readB.Exact := by
  rintro ⟨x, a, b, h⟩
  cases b <;> cases a <;> cases x <;> rfl

namespace Pricing

variable (s : Pricing)

theorem readB_mean : s.meanCost readB = s.N + s.d := by
  have onRows (x : Bool) : s.rows x (s.cost readB) = s.N + s.d := by
    simp [rows, cost, auxCost, abCost, readB, row₀, row₁, Tree.visits, Input.read,
      charge, mix_self]
  rw [meanCost, onRows, onRows, mix_self]

theorem deterministic_optimum :
    IsLeast {r : ℝ | ∃ t : Tree, t.Exact ∧ s.meanCost t = r} (s.N + s.d) := by
  refine ⟨⟨readB, readB_exact, s.readB_mean⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact s.deterministic_lower t ht

end Pricing

/-! ## Private randomness

A finite lottery selects a tree independently of the input. Exactness
specifies the output law on each input. A tree of weight zero can err.
-/

/-- Select one witness for each attainable value of a finite observation. -/
theorem finite_witnesses {α β : Type} [Fintype β] (f : α → β) :
    ∃ S : Finset α, ∀ a : α, ∃ r ∈ S, f r = f a := by
  classical
  let pick (v : Set.range f) : α := Classical.choose v.property
  refine ⟨Finset.univ.image pick, fun a => ?_⟩
  let v : Set.range f := ⟨f a, a, rfl⟩
  exact ⟨pick v, Finset.mem_image_of_mem pick (Finset.mem_univ v),
    Classical.choose_spec v.property⟩

/-- There is a finite family of representatives even without a depth bound.
The representative preserves all answers and all charged coordinates
simultaneously, so the choice of family is independent of the prices. -/
theorem Tree.finite_representatives :
    ∃ S : Finset Tree, ∀ t : Tree, ∃ r ∈ S, r.eval = t.eval ∧ r.visits = t.visits := by
  obtain ⟨S, hS⟩ := finite_witnesses (fun t : Tree => (t.eval, t.visits))
  refine ⟨S, fun t => ?_⟩
  obtain ⟨r, hr, he⟩ := hS t
  exact ⟨r, hr, Prod.mk.inj he⟩

structure Lottery where
  trees : Finset Tree
  weight : Tree → ℝ
  nonneg : ∀ t ∈ trees, 0 ≤ weight t
  total : ∑ t ∈ trees, weight t = 1

def Lottery.Exact (L : Lottery) : Prop :=
  ∀ u, (∑ t ∈ L.trees, if t.eval u = target u then 0 else L.weight t) = 0

theorem Lottery.Exact.of_pos {L : Lottery} (hL : L.Exact) {t : Tree}
    (ht : t ∈ L.trees) (hp : 0 < L.weight t) : t.Exact := by
  intro u
  have hn : ∀ i ∈ L.trees, 0 ≤ (if i.eval u = target u then 0 else L.weight i) := by
    intro i hi
    split
    · exact le_rfl
    · exact L.nonneg i hi
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (hL u) t ht
  by_contra he
  rw [if_neg he] at hz
  exact hp.ne' hz

def Lottery.sure (t : Tree) : Lottery where
  trees := {t}
  weight := fun _ => 1
  nonneg := fun _ _ => zero_le_one
  total := by simp

theorem Lottery.sure_exact {t : Tree} (ht : t.Exact) : (Lottery.sure t).Exact := by
  intro u
  simp [Lottery.sure, ht u]

namespace Pricing

variable (s : Pricing)

def expectedCost (L : Lottery) : ℝ := ∑ t ∈ L.trees, L.weight t * s.meanCost t

theorem randomized_lower (L : Lottery) (hL : L.Exact) : s.N + s.d ≤ s.expectedCost L := by
  calc
    s.N + s.d = ∑ t ∈ L.trees, L.weight t * (s.N + s.d) := by
      rw [← Finset.sum_mul, L.total, one_mul]
    _ ≤ s.expectedCost L := by
      apply Finset.sum_le_sum
      intro t ht
      rcases (L.nonneg t ht).eq_or_lt with hw | hw
      · rw [← hw, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (s.deterministic_lower t (hL.of_pos ht hw)) hw.le

/-- The least expected cost over pointwise exact finite lotteries of trees. -/
theorem direct_optimum :
    IsLeast {r : ℝ | ∃ L : Lottery, L.Exact ∧ s.expectedCost L = r} (s.N + s.d) := by
  constructor
  · refine ⟨Lottery.sure readB, Lottery.sure_exact readB_exact, ?_⟩
    simp [expectedCost, Lottery.sure, s.readB_mean]
  · rintro _ ⟨L, hL, rfl⟩
    exact s.randomized_lower L hL

/-- Checking only the priced rows would accept the free constant answer.
It fails on an input that differs from `row₁ true` only at `B`. -/
theorem priced_rows_insufficient :
    let t := Tree.leaf false
    (∀ x, t.eval (row₀ x) = target (row₀ x) ∧ t.eval (row₁ x) = target (row₁ x)) ∧
    s.meanCost t = 0 ∧ 0 < s.N + s.d ∧ ¬ t.Exact := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, add_pos s.N_pos s.d_pos, ?_⟩
  · simp [meanCost, rows, cost, auxCost, abCost, Tree.visits, charge, mix_self]
  · intro ht
    exact Bool.false_ne_true (ht ⟨true, true, true, false⟩)

end Pricing

#print axioms GroupDirect.Tree.separates
#print axioms GroupDirect.Pricing.ε_eq_one_iff
#print axioms GroupDirect.Pricing.residual_lower
#print axioms GroupDirect.Pricing.deterministic_lower
#print axioms GroupDirect.readB_exact
#print axioms GroupDirect.Pricing.readB_mean
#print axioms GroupDirect.Pricing.deterministic_optimum
#print axioms GroupDirect.Tree.finite_representatives
#print axioms GroupDirect.Lottery.Exact.of_pos
#print axioms GroupDirect.Pricing.randomized_lower
#print axioms GroupDirect.Pricing.direct_optimum
#print axioms GroupDirect.Pricing.priced_rows_insufficient

end GroupDirect
