import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common stopping tree for three tosses and three distinct reads

A node holds the private-tape masses that stop there with each answer.
The arguments of a node are exactly the bits already seen, in read order.
We charge each read once. A complete word is for evaluating a tree, never
an argument to a decision made before the third read.
-/

noncomputable section
namespace CoinTrade

structure Stop where
  yes : ℝ
  no : ℝ

def Stop.mass (z : Stop) : ℝ := z.yes + z.no
def Stop.Good (z : Stop) : Prop := 0 ≤ z.yes ∧ 0 ≤ z.no

theorem Stop.nonneg {z : Stop} (h : z.Good) : 0 ≤ z.mass :=
  add_nonneg h.1 h.2

structure Tree where
  root : Stop
  one : Bool → Stop
  two : Bool → Bool → Stop
  three : Bool → Bool → Bool → Stop

namespace Tree

structure Valid (p : Tree) : Prop where
  root : p.root.Good
  one : ∀ a, (p.one a).Good
  two : ∀ a b, (p.two a b).Good
  three : ∀ a b c, (p.three a b c).Good
  total : ∀ a b c, p.root.mass + (p.one a).mass +
    (p.two a b).mass + (p.three a b c).mass = 1

/-! ## From absolute masses to online conditional transitions -/

/-- Incoming tape mass on each prefix, computed by subtraction. -/
def reach₁ (p : Tree) := 1 - p.root.mass
def reach₂ (p : Tree) (a : Bool) := p.reach₁ - (p.one a).mass
def reach₃ (p : Tree) (a b : Bool) := p.reach₂ a - (p.two a b).mass

variable {p : Tree}

theorem Valid.last (h : p.Valid) (a b c : Bool) :
    (p.three a b c).mass = p.reach₃ a b := by
  unfold reach₃ reach₂ reach₁
  linarith only [h.total a b c]

theorem Valid.second (h : p.Valid) (a b : Bool) : (p.two a b).mass ≤ p.reach₂ a := by
  have e := h.last a b false
  unfold reach₃ at e
  linarith only [e, Stop.nonneg (h.three a b false)]

theorem Valid.first (h : p.Valid) (a : Bool) : (p.one a).mass ≤ p.reach₁ := by
  have e := h.second a false
  unfold reach₂ at e
  linarith only [e, Stop.nonneg (h.two a false)]

theorem Valid.start (h : p.Valid) : p.root.mass ≤ 1 := by
  have e := h.first false
  unfold reach₁ at e
  linarith only [e, Stop.nonneg (h.one false)]

end Tree

def Stop.scale (z : Stop) (r : ℝ) : Stop := ⟨r * z.yes, r * z.no⟩

/-- At an unreachable node we specify an immediate no. -/
def Stop.given (z : Stop) (r : ℝ) : Stop :=
  if r = 0 then ⟨0, 1⟩ else ⟨z.yes / r, z.no / r⟩

theorem Stop.normalize {z : Stop} {r : ℝ} (h : z.Good) (hr : z.mass ≤ r) :
    (z.given r).Good ∧ (z.given r).mass ≤ 1 ∧
    (z.mass = r → (z.given r).mass = 1) ∧ (z.given r).scale r = z := by
  obtain ⟨y,n⟩ := z
  change 0 ≤ y ∧ 0 ≤ n at h
  change y + n ≤ r at hr
  by_cases e : r = 0
  · subst r
    have hy : y = 0 := by linarith [h.1,h.2]
    have hn : n = 0 := by linarith [h.1,h.2]
    simp [given, scale, mass, Good, hy, hn]
  · have pos : 0 < r := lt_of_le_of_ne ((add_nonneg h.1 h.2).trans hr) (Ne.symm e)
    simp only [given, if_neg e, Good, mass, scale, ← add_div]
    exact ⟨⟨div_nonneg h.1 pos.le, div_nonneg h.2 pos.le⟩,
      (div_le_one pos).mpr hr, fun hz => by rw [hz, div_self e],
      by rw [mul_div_cancel₀ _ e, mul_div_cancel₀ _ e]⟩

namespace Tree

/-- In a conditional tree, each node draws yes, no, or continue with
probabilities y, n, 1-y-n. Only continue asks for another toss. -/
structure Conditional (q : Tree) : Prop where
  root : q.root.Good ∧ q.root.mass ≤ 1
  one : ∀ a, (q.one a).Good ∧ (q.one a).mass ≤ 1
  two : ∀ a b, (q.two a b).Good ∧ (q.two a b).mass ≤ 1
  three : ∀ a b c, (q.three a b c).Good ∧ (q.three a b c).mass = 1

def compile (p : Tree) : Tree where
  root := p.root
  one a := (p.one a).given p.reach₁
  two a b := (p.two a b).given (p.reach₂ a)
  three a b c := (p.three a b c).given (p.reach₃ a b)

/-- Forward execution multiplies conditional survival probabilities. -/
def survive₂ (q : Tree) (a : Bool) := (1 - q.root.mass) * (1 - (q.one a).mass)
def survive₃ (q : Tree) (a b : Bool) := q.survive₂ a * (1 - (q.two a b).mass)

def execute (q : Tree) : Tree where
  root := q.root
  one a := (q.one a).scale (1 - q.root.mass)
  two a b := (q.two a b).scale (q.survive₂ a)
  three a b c := (q.three a b c).scale (q.survive₃ a b)

variable {p : Tree}

theorem realizable (h : p.Valid) : p.compile.Conditional ∧ p.compile.execute = p := by
  have h₁ := fun a => Stop.normalize (h.one a) (h.first a)
  have h₂ := fun a b => Stop.normalize (h.two a b) (h.second a b)
  have h₃ := fun a b c => Stop.normalize (h.three a b c) (h.last a b c).le
  constructor
  · exact ⟨⟨h.root, h.start⟩, fun a => ⟨(h₁ a).1, (h₁ a).2.1⟩,
      fun a b => ⟨(h₂ a b).1, (h₂ a b).2.1⟩,
      fun a b c => ⟨(h₃ a b c).1, (h₃ a b c).2.2.1 (h.last a b c)⟩⟩
  have sub : ∀ {x y : Stop} {r : ℝ}, x.scale r = y → r * (1 - x.mass) = r - y.mass := by
    rintro x _ r rfl
    simp only [Stop.scale, Stop.mass]
    ring
  have e₂ (a) : p.compile.survive₂ a = p.reach₂ a := sub (h₁ a).2.2.2
  have e₃ (a b) : p.compile.survive₃ a b = p.reach₃ a b := by
    rw [survive₃, e₂]
    exact sub (h₂ a b).2.2.2
  have one : p.compile.execute.one = p.one := funext fun a => (h₁ a).2.2.2
  have two : p.compile.execute.two = p.two := by
    funext a b
    simp only [execute, e₂]
    exact (h₂ a b).2.2.2
  have three : p.compile.execute.three = p.three := by
    funext a b c
    simp only [execute, e₃]
    exact (h₃ a b c).2.2.2
  exact congrArg₂ (fun x y => Tree.mk p.root x y p.compile.execute.three) one two |>.trans
    (congrArg (Tree.mk p.root p.one p.two) three)

end Tree

theorem Stop.scaled {x : Stop} {r : ℝ} (h : x.Good) (hr : 0 ≤ r) :
    (x.scale r).Good := ⟨mul_nonneg hr h.1, mul_nonneg hr h.2⟩

theorem Stop.mass_scale (x : Stop) (r : ℝ) : (x.scale r).mass = r * x.mass :=
  (mul_add _ _ _).symm

theorem Tree.execution_valid {q : Tree} (h : q.Conditional) : q.execute.Valid := by
  have u : 0 ≤ 1 - q.root.mass := sub_nonneg.mpr h.root.2
  have v (a) : 0 ≤ q.survive₂ a := mul_nonneg u (sub_nonneg.mpr (h.one a).2)
  have w (a b) : 0 ≤ q.survive₃ a b := mul_nonneg (v a) (sub_nonneg.mpr (h.two a b).2)
  refine ⟨h.root.1, fun a => Stop.scaled (h.one a).1 u,
    fun a b => Stop.scaled (h.two a b).1 (v a),
    fun a b c => Stop.scaled (h.three a b c).1 (w a b), ?_⟩
  intro a b c
  simp only [Tree.execute, Stop.mass_scale, (h.three a b c).2, Tree.survive₃, Tree.survive₂]
  ring

/-! ## Identification from the output curve, including degenerate biases -/

abbrev Pay := Bool → Bool → Bool → ℝ

def Tree.answer (p : Tree) (v : Stop → ℝ) : Pay := fun a b c =>
  v p.root + v (p.one a) + v (p.two a b) + v (p.three a b c)

def Tree.yes (p : Tree) : Pay := p.answer Stop.yes

def Tree.cost (p : Tree) : Pay := fun a b c =>
  (p.one a).mass + 2 * (p.two a b).mass + 3 * (p.three a b c).mass

/-- Sums over orders, before division by 1,3,3,1. -/
structure Rows where
  zero : ℝ
  one : ℝ
  two : ℝ
  three : ℝ

def rows (f : Pay) : Rows where
  zero := f false false false
  one := f true false false + f false true false + f false false true
  two := f true true false + f true false true + f false true true
  three := f true true true

def Rows.sum (r : Rows) := r.zero + r.one + r.two + r.three
def mean (f : Pay) := (rows f).sum / 8

def draw (t : ℝ) (f : Bool → ℝ) := (1 - t) * f false + t * f true
def iid (t : ℝ) (f : Pay) := draw t fun a => draw t fun b => draw t (f a b)

def curve (r : Rows) (t : ℝ) :=
  r.zero * (1-t)^3 + r.one * t * (1-t)^2 + r.two * t^2 * (1-t) + r.three * t^3

theorem grouped (t : ℝ) (f : Pay) : iid t f = curve (rows f) t := by
  simp only [iid, draw, curve, rows]
  ring

theorem at_zero (f : Pay) : iid 0 f = f false false false := by simp [iid, draw]
theorem at_one (f : Pay) : iid 1 f = f true true true := by simp [iid, draw]

/-- Four bias tests identify all four count totals, for any real payoff. -/
theorem identify (f : Pay) (q : Rows) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → iid t f = curve q t) ↔ rows f = q := by
  simp_rw [grouped]
  generalize rows f = r
  constructor
  · intro h
    have h₀ := h 0 (by norm_num) (by norm_num)
    have h₁ := h (1/3) (by norm_num) (by norm_num)
    have h₂ := h (2/3) (by norm_num) (by norm_num)
    have h₃ := h 1 (by norm_num) (by norm_num)
    cases r
    cases q
    simp only [curve, Rows.mk.injEq] at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₀, h₁, h₂, h₃]
  · rintro rfl t _ _
    rfl

/-- The normalized rows are 1/5, 1/5, 3/5, 1. -/
def target : Rows := ⟨1/5, 3*(1/5), 3*(3/5), 1⟩

def Tree.Exact (p : Tree) : Prop :=
  p.Valid ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → iid t p.yes = curve target t

theorem exact_iff (p : Tree) : p.Exact ↔ p.Valid ∧ rows p.yes = target :=
  and_congr_right fun _ => identify _ _

def H (p : Tree) := iid 1 p.cost
def L (p : Tree) := iid 0 p.cost
def D (p : Tree) := 2 * (p.one false).yes + (p.two false false).yes


/-! ## The price of disjoint commitments

Everything through the two balance identities applies to other tables
whose all-heads row is certain yes. The count-one total includes a root
commitment three times, but each later commitment only on its extensions.
-/

variable {p : Tree}

theorem no_rejection (h : p.Valid) (head : p.yes true true true = 1) :
    p.root.no = 0 ∧ (p.one true).no = 0 := by
  have t := h.total true true true
  simp only [Stop.mass, Tree.yes, Tree.answer] at head t
  constructor <;> linarith only [head, t, h.root.2, (h.one true).2,
    (h.two true true).2, (h.three true true true).2]

/-- All remaining yes stops on the three words with one head. -/
def spare (p : Tree) :=
  (p.two true false).yes + (p.two false true).yes +
  (p.three true false false).yes + (p.three false true false).yes +
  (p.three false false true).yes

def lateNo (p : Tree) := (p.two false false).no + 2 * (p.three false false false).no

theorem nonneg_terms (h : p.Valid) : 0 ≤ D p ∧ 0 ≤ spare p ∧ 0 ≤ lateNo p := by
  unfold D spare lateNo
  refine ⟨?_, ?_, ?_⟩
  · linarith only [(h.one false).1, (h.two false false).1]
  · linarith only [(h.two true false).1, (h.two false true).1, (h.three true false false).1,
      (h.three false true false).1, (h.three false false true).1]
  · linarith only [(h.two false false).2, (h.three false false false).2]

theorem count_one (p : Tree) :
    (rows p.yes).one = 3 * p.root.yes + (p.one true).yes + D p + spare p := by
  simp only [rows, Tree.yes, Tree.answer, D, spare]
  ring

theorem head_balance (h : p.Valid) (head : p.yes true true true = 1) :
    H p = 2 - (rows p.yes).one + p.root.mass + D p + spare p +
      (p.three true true true).mass := by
  obtain ⟨e₀,e₁⟩ := no_rejection h head
  rw [H, at_one, count_one]
  have t := h.total true true true
  simp only [Tree.cost, Stop.mass] at t ⊢
  linarith only [t, e₀, e₁]

theorem tail_balance (h : p.Valid) (head : p.yes true true true = 1) :
    L p = 1 + 2 * (rows p.yes).zero - 3 * p.root.mass - D p + lateNo p := by
  have e₀ := (no_rejection h head).1
  rw [L, at_zero]
  have t := h.total false false false
  simp only [Tree.cost, rows, Tree.yes, Tree.answer, Stop.mass, D, lateNo] at t ⊢
  linarith only [t,e₀]

theorem root_range (h : p.Valid) (head : p.yes true true true = 1) :
    0 ≤ p.root.mass ∧ p.root.mass ≤ (rows p.yes).zero := by
  refine ⟨Stop.nonneg h.root, ?_⟩
  simp only [Stop.mass, rows, Tree.yes, Tree.answer]
  linarith only [(no_rejection h head).1, (h.one false).1, (h.two false false).1,
    (h.three false false false).1]

theorem first_read (h : p.Valid) : 1 - p.root.mass ≤ L p := by
  rw [L, at_zero, Tree.cost]
  linarith only [h.total false false false, Stop.nonneg (h.two false false),
    Stop.nonneg (h.three false false false)]

structure Prices (p : Tree) : Prop where
  free : 0 ≤ p.root.mass ∧ p.root.mass ≤ 1/5
  count : (p.one true).yes + D p ≤ 3/5 - 3 * p.root.mass
  high : 7/5 + p.root.mass + D p ≤ H p
  low : 7/5 - 3 * p.root.mass - D p ≤ L p
  Hmin : 7/5 ≤ H p
  Lmin : 4/5 ≤ L p
  joint : 28/5 ≤ 3 * H p + L p

theorem prices (hp : p.Exact) : Prices p := by
  obtain ⟨h, law⟩ := (exact_iff p).mp hp
  have head : p.yes true true true = 1 := congrArg Rows.three law
  have er : p.root.mass = p.root.yes := by
    rw [Stop.mass, (no_rejection h head).1, add_zero]
  have free := root_range h head
  have ec := count_one p
  have eh := head_balance h head
  have el := tail_balance h head
  rw [law] at free ec eh el
  simp only [target] at free ec eh el
  obtain ⟨hd,hs,hn⟩ := nonneg_terms h
  have ht := Stop.nonneg (h.three true true true)
  refine ⟨free, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [ec, er, hs]
  · linarith only [eh, hs, ht]
  · linarith only [el, hn]
  · linarith only [eh, free.1, hd, hs, ht]
  · linarith only [free.2, first_read h]
  · linarith only [eh, el, hd, hs, ht, hn]

/-- Equality leaves no freedom in the two costs at the given free mass. -/
theorem tight (hp : p.Exact) :
    3 * H p + L p = 28/5 ↔
      H p = 7/5 + p.root.mass ∧ L p = 7/5 - 3 * p.root.mass := by
  have b := prices hp
  constructor
  · intro e
    have hd := (nonneg_terms hp.1).1
    constructor <;> linarith only [e, b.high, b.low, hd]
  · rintro ⟨e,f⟩
    linarith only [e,f]


/-! ## A common witness

In read order the masses interpolate the two ticket plans of Chapter 6.
A mismatch can be settled at time two. This differs from always waiting
for the deadline on a mismatch, which is unnecessary for endpoint costs.
-/

def tickets (s : ℝ) : Tree where
  root := ⟨s, 0⟩
  one a := if a then ⟨3/5 - 3*s, 0⟩ else ⟨0, 4/5⟩
  two a b := if a then (if b then ⟨2/5 + 2*s, 0⟩ else ⟨0, 2/5⟩) else ⟨0, 0⟩
  three a b c :=
    if a then
      if b then ⟨0, 0⟩ else if c then ⟨2*s, 0⟩ else ⟨0, 2*s⟩
    else if b = c then ⟨1/5 - s, 0⟩ else ⟨0, 1/5 - s⟩

variable {s : ℝ}

theorem tickets_valid (hs : 0 ≤ s) (hu : s ≤ 1/5) : (tickets s).Valid := by
  have a : 0 ≤ 3/5 - 3*s := by linarith
  have b : 0 ≤ 2/5 + 2*s := by linarith
  have c : 0 ≤ 2*s := by linarith
  have d : s ≤ (5 : ℝ)⁻¹ := by simpa only [one_div] using hu
  refine ⟨⟨hs, le_rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    cases x <;> norm_num [tickets, Stop.Good, a]
  · intro x y
    cases x <;> cases y <;> norm_num [tickets, Stop.Good, b]
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [tickets, Stop.Good, c, d]
  · intro x y z
    cases x <;> cases y <;> cases z <;> simp [tickets, Stop.mass] <;> ring

theorem tickets_rows (s : ℝ) : rows (tickets s).yes = target := by
  simp [rows, Tree.yes, Tree.answer, tickets, target]
  repeat' first | apply And.intro | ring1

theorem tickets_exact (hs : 0 ≤ s) (hu : s ≤ 1/5) : (tickets s).Exact :=
  (exact_iff _).mpr ⟨tickets_valid hs hu, tickets_rows s⟩

theorem tickets_root (s : ℝ) : (tickets s).root.mass = s := add_zero _

/-- The middle two totals also price a random ordering of three fixed bits. -/
theorem tickets_cost (s : ℝ) : rows (tickets s).cost =
    ⟨7/5 - 3*s, 3 * (7/5 - s), 3 * (7/5 + s/3), 7/5 + s⟩ := by
  simp [rows, Tree.cost, Stop.mass, tickets]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem tickets_H (s : ℝ) : H (tickets s) = 7/5 + s := by
  rw [H, at_one]
  exact congrArg Rows.three (tickets_cost s)

theorem tickets_L (s : ℝ) : L (tickets s) = 7/5 - 3*s := by
  rw [L, at_zero]
  exact congrArg Rows.zero (tickets_cost s)

/-- Concrete conditional probabilities for every real parameter, including
both endpoints. Execution returns the displayed joint stopping masses. -/
theorem segment (hs : 0 ≤ s) (hu : s ≤ 1/5) :
    ∃ q : Tree, q.Conditional ∧ q.execute.Exact ∧ q.root.mass = s ∧
      H q.execute = 7/5 + s ∧ L q.execute = 7/5 - 3*s := by
  have h := tickets_exact hs hu
  obtain ⟨legal,e⟩ := Tree.realizable h.1
  refine ⟨(tickets s).compile, legal, ?_⟩
  rw [e]
  exact ⟨h, tickets_root s, tickets_H s, tickets_L s⟩

theorem fit {u v : ℝ} (hu : 7/5 ≤ u) (hv : 4/5 ≤ v) (hj : 28/5 ≤ 3*u + v) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1/5 ∧ 7/5 + x ≤ u ∧ 7/5 - 3*x ≤ v := by
  let x := min (1/5 : ℝ) (u - 7/5)
  have e : (7/5 - v)/3 ≤ x := le_min (by linarith only [hv]) (by linarith only [hj])
  refine ⟨x, le_min (by norm_num) (sub_nonneg.mpr hu), min_le_left _ _, ?_, ?_⟩
  · linarith only [show x ≤ u - 7/5 from min_le_right _ _]
  · linarith only [e]

/-- Complete feasible region of upper budgets. Costs on the line are
attainable, and a feasible point strictly above it can be improved. -/
theorem budgets (u v : ℝ) :
    (∃ q : Tree, q.Conditional ∧ q.execute.Exact ∧ H q.execute ≤ u ∧ L q.execute ≤ v) ↔
      7/5 ≤ u ∧ 4/5 ≤ v ∧ 28/5 ≤ 3*u + v := by
  constructor
  · rintro ⟨q, _, hx, hu, hv⟩
    have b := prices hx
    exact ⟨b.Hmin.trans hu, b.Lmin.trans hv, by linarith only [hu, hv, b.joint]⟩
  · rintro ⟨hu,hv,hj⟩
    obtain ⟨x,x₀,x₁,ex,fx⟩ := fit hu hv hj
    obtain ⟨q,hq,hx,_,eh,el⟩ := segment x₀ x₁
    exact ⟨q,hq,hx,eh.le.trans ex,el.le.trans fx⟩

def Efficient (p : Tree) : Prop :=
  ∀ q : Tree, q.Exact → H q ≤ H p → L q ≤ L p → H q = H p ∧ L q = L p

theorem frontier (hp : p.Exact) : Efficient p ↔ 3 * H p + L p = 28/5 := by
  constructor
  · intro h
    have b := prices hp
    obtain ⟨x,x₀,x₁,ex,fx⟩ := fit b.Hmin b.Lmin b.joint
    obtain ⟨eh,el⟩ := h (tickets x) (tickets_exact x₀ x₁)
      ((tickets_H x).le.trans ex) ((tickets_L x).le.trans fx)
    rw [← eh, ← el, tickets_H, tickets_L]
    ring
  · intro e q hq hh hl
    constructor <;> linarith only [e, hh, hl, (prices hq).joint]


/-! ## The budget for each answer in each count

Only commitments on unmixed prefixes are charged to the two endpoint
plans. The time-zero mass is counted once per word. -/

def reserved₁ (p : Tree) (v : Stop → ℝ) :=
  3 * v p.root + v (p.one true) + 2 * v (p.one false) + v (p.two false false)

def reserved₂ (p : Tree) (v : Stop → ℝ) :=
  3 * v p.root + 2 * v (p.one true) + v (p.one false) + v (p.two true true)

theorem reservations (h : p.Valid) (v : Stop → ℝ) (hv : ∀ z : Stop, z.Good → 0 ≤ v z) :
    reserved₁ p v ≤ (rows (p.answer v)).one ∧ reserved₂ p v ≤ (rows (p.answer v)).two := by
  have xy := hv _ (h.two true false)
  have yx := hv _ (h.two false true)
  simp only [reserved₁, reserved₂, rows, Tree.answer]
  constructor
  · linarith only [xy, yx, hv _ (h.three true false false), hv _ (h.three false true false),
      hv _ (h.three false false true)]
  · linarith only [xy, yx, hv _ (h.three true true false), hv _ (h.three true false true),
      hv _ (h.three false true true)]

theorem ledger (hp : p.Exact) :
    rows (p.answer Stop.yes) = target ∧ rows (p.answer Stop.no) = ⟨4/5, 12/5, 6/5, 0⟩ ∧
    reserved₁ p Stop.yes ≤ 3/5 ∧ reserved₁ p Stop.no ≤ 12/5 ∧
    reserved₂ p Stop.yes ≤ 9/5 ∧ reserved₂ p Stop.no ≤ 6/5 := by
  have hy : rows (p.answer Stop.yes) = target := ((exact_iff _).mp hp).2
  have hn : rows (p.answer Stop.no) = ⟨4/5, 12/5, 6/5, 0⟩ := by
    have no (a b c) : p.answer Stop.no a b c = 1 - p.answer Stop.yes a b c := by
      have t := hp.1.total a b c
      simp only [Tree.answer, Stop.mass] at t ⊢
      linarith only [t]
    simp only [rows, no, target, Rows.mk.injEq] at hy ⊢
    obtain ⟨e,f,g,k⟩ := hy
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [e,f,g,k]
  have a := reservations hp.1 Stop.yes (fun _ h => h.1)
  have b := reservations hp.1 Stop.no (fun _ h => h.2)
  rw [hy] at a
  rw [hn] at b
  simp only [target] at a
  exact ⟨hy, hn, by linarith only [a.1], b.1, by linarith only [a.2], b.2⟩

theorem tickets_reserved (s : ℝ) :
    reserved₁ (tickets s) Stop.yes / 3 = 1/5 ∧ reserved₁ (tickets s) Stop.no / 3 = 8/15 ∧
    reserved₂ (tickets s) Stop.yes / 3 = 8/15 - s/3 ∧ reserved₂ (tickets s) Stop.no / 3 = 4/15 := by
  simp only [reserved₁, reserved₂, tickets, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

/-! ## The average in Chapter 6, (4b)

The reward proof can be certified by an identity. Each term in the
difference is a nonnegative multiple of a stopping mass.
-/

def reward (r : Rows) := 6*r.zero - 6*r.one + 2*r.two + 2*r.three

def penalty (p : Tree) :=
  4 * (p.one false).yes +
  4 * ((p.two false true).yes + (p.two true false).yes) +
  4 * (p.two false false).mass + 4 * (p.two true true).no +
  6 * (p.three false false false).no + 6 * (p.three false false true).yes +
  6 * (p.three false true false).yes + 2 * (p.three false true true).no +
  6 * (p.three true false false).yes + 2 * (p.three true false true).no +
  2 * (p.three true true false).mass + 2 * (p.three true true false).no +
  2 * (p.three true true true).no

theorem reward_balance (h : p.Valid) :
    (rows p.cost).sum - reward (rows p.yes) =
      8 * (1 - p.root.mass) + 4 * p.root.yes + penalty p := by
  have e (a b c) := h.total a b c
  simp only [Tree.yes, Tree.answer, Tree.cost, Stop.mass, rows, Rows.sum, reward, penalty] at e ⊢
  linarith only [e false false false, e false false true, e false true false, e false true true,
    e true false false, e true false true, e true true false, e true true true]

theorem penalty_nonneg (h : p.Valid) : 0 ≤ penalty p := by
  unfold penalty
  linarith only [(h.one false).1, (h.two false true).1, (h.two true false).1,
    Stop.nonneg (h.two false false), (h.two true true).2, (h.three false false false).2,
    (h.three false false true).1, (h.three false true false).1, (h.three false true true).2,
    (h.three true false false).1, (h.three true false true).2, Stop.nonneg (h.three true true false),
    (h.three true true false).2, (h.three true true true).2]

theorem mean_bound (hp : p.Exact) : 7/5 - p.root.mass/2 ≤ mean p.cost := by
  obtain ⟨h, law⟩ := (exact_iff p).mp hp
  have head : p.yes true true true = 1 := congrArg Rows.three law
  have e := reward_balance h
  rw [law] at e
  have r : p.root.mass = p.root.yes := by rw [Stop.mass, (no_rejection h head).1, add_zero]
  simp only [target, reward] at e
  unfold mean
  linarith only [e, r, penalty_nonneg h]

theorem tickets_mean (s : ℝ) : mean (tickets s).cost = 7/5 - s/2 := by
  rw [mean, tickets_cost]
  simp only [Rows.sum]
  ring


/-! ## From adaptive distinct reads to a single toss tree

Conditional on the private plan, the first address is fixed. The second
address can depend on the first value, and the last address is forced.
An early stop can be padded with any legal remaining order for analysis.
-/

inductive First
  | a | b | c

structure Order where
  start : First
  swap : Bool → Bool

def afterFirst (swap : Bool → Bool) (f : Pay) : Pay := fun a b c =>
  if swap a then f a c b else f a b c

def permute (o : Order) (f : Pay) : Pay :=
  let g := afterFirst o.swap f
  match o.start with
  | .a => g
  | .b => fun a b c => g b c a
  | .c => fun a b c => g c a b

theorem rows_permute (o : Order) (f : Pay) : rows (permute o f) = rows f := by
  have e : rows (afterFirst o.swap f) = rows f := by
    cases v : o.swap false <;> cases w : o.swap true <;>
      simp [rows, afterFirst, v, w, add_comm, add_left_comm, add_assoc]
  rw [← e]
  unfold permute
  cases o.start <;> simp [rows, add_comm, add_left_comm, add_assoc]

/-- Finite private mixtures of adaptive orders and conditional-on-order
stopping kernels. The component weight is independent of the input. -/
structure Reader (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  order : ι → Order
  tree : ι → Tree
  nn : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  valid : ∀ i, (tree i).Valid

namespace Reader
variable {ι : Type*} [Fintype ι] (r : Reader ι)

def avg (f : ι → ℝ) := ∑ i, r.weight i * f i
def eval (g : Tree → Pay) : Pay :=
  fun a b c => r.avg fun i => permute (r.order i) (g (r.tree i)) a b c

def free := r.avg fun i => (r.tree i).root.mass
def yes := r.eval Tree.yes
def cost := r.eval Tree.cost

theorem avg_const (c : ℝ) : r.avg (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, r.total, one_mul]

theorem avg_add (f g : ι → ℝ) : r.avg (fun i => f i + g i) = r.avg f + r.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_mul (c : ℝ) (f : ι → ℝ) : r.avg (fun i => c * f i) = c * r.avg f := by
  simp only [avg, Finset.mul_sum, mul_left_comm c]

theorem avg_nn {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ r.avg f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (r.nn i) (h i)

def node (g : ι → Stop) : Stop := ⟨r.avg fun i => (g i).yes, r.avg fun i => (g i).no⟩

theorem node_mass (g : ι → Stop) : (r.node g).mass = r.avg (fun i => (g i).mass) :=
  (r.avg_add _ _).symm

theorem node_good {g : ι → Stop} (h : ∀ i, (g i).Good) : (r.node g).Good :=
  ⟨r.avg_nn fun i => (h i).1, r.avg_nn fun i => (h i).2⟩

/-- Average in read order, forgetting which address was chosen. -/
def pool : Tree where
  root := r.node fun i => (r.tree i).root
  one a := r.node fun i => (r.tree i).one a
  two a b := r.node fun i => (r.tree i).two a b
  three a b c := r.node fun i => (r.tree i).three a b c

theorem pool_valid : r.pool.Valid := by
  refine ⟨r.node_good fun i => (r.valid i).root,
    fun a => r.node_good fun i => (r.valid i).one a,
    fun a b => r.node_good fun i => (r.valid i).two a b,
    fun a b c => r.node_good fun i => (r.valid i).three a b c, ?_⟩
  intro a b c
  simp only [pool, node_mass, ← avg_add, fun i => (r.valid i).total a b c, avg_const]

theorem pool_free : r.pool.root.mass = r.free := r.node_mass _

def avgRows (g : ι → Rows) : Rows where
  zero := r.avg fun i => (g i).zero
  one := r.avg fun i => (g i).one
  two := r.avg fun i => (g i).two
  three := r.avg fun i => (g i).three

theorem rows_avg (g : ι → Pay) :
    rows (fun a b c => r.avg fun i => g i a b c) = r.avgRows (fun i => rows (g i)) := by
  simp only [avgRows, rows, avg_add]

theorem rows_eval (g : Tree → Pay) :
    rows (r.eval g) = rows (fun a b c => r.avg fun i => g (r.tree i) a b c) := by
  unfold eval
  rw [r.rows_avg (fun i => permute (r.order i) (g (r.tree i))),
    r.rows_avg (fun i => g (r.tree i))]
  simp only [rows_permute]

theorem pool_yes : rows r.yes = rows r.pool.yes := by
  rw [yes, rows_eval]
  congr 1
  funext a b c
  simp only [pool, node, Tree.yes, Tree.answer, avg_add]

theorem pool_cost : rows r.cost = rows r.pool.cost := by
  rw [cost, rows_eval]
  congr 1
  funext a b c
  simp only [pool, Tree.cost, node_mass, avg_add, avg_mul]

end Reader


/-- The law required separately at all eight inputs, expressed in terms of
row totals. Dividing the two middle rows accounts for their three orders. -/
def symmetric (q : Rows) : Pay := fun a b c =>
  if a then
    if b then (if c then q.three else q.two/3)
    else (if c then q.two/3 else q.one/3)
  else
    if b then (if c then q.two/3 else q.one/3)
    else (if c then q.one/3 else q.zero)

theorem rows_symmetric (q : Rows) : rows (symmetric q) = q := by
  cases q
  simp [rows, symmetric]
  constructor <;> ring

def Reader.Exact {ι : Type*} [Fintype ι] (r : Reader ι) : Prop := r.yes = symmetric target

/-- The endpoint bills and the uniform average of any exact reader are
preserved by pooling. Individual mixed words need not be preserved. -/
theorem transfer {ι : Type*} [Fintype ι] {r : Reader ι} (h : r.Exact) :
    r.pool.Exact ∧ r.pool.root.mass = r.free ∧ H r.pool = r.cost true true true ∧
      L r.pool = r.cost false false false ∧ mean r.pool.cost = mean r.cost := by
  refine ⟨(exact_iff _).mpr ⟨r.pool_valid, ?_⟩, r.pool_free, ?_, ?_, ?_⟩
  · rw [← r.pool_yes, show r.yes = _ from h, rows_symmetric]
  · rw [H, at_one]
    exact congrArg Rows.three r.pool_cost.symm
  · rw [L, at_zero]
    exact congrArg Rows.zero r.pool_cost.symm
  · rw [mean, mean, r.pool_cost]

theorem chapter6_lower {ι : Type*} [Fintype ι] {r : Reader ι} (h : r.Exact) :
    (0 ≤ r.free ∧ r.free ≤ 1/5) ∧ 7/5 + r.free ≤ r.cost true true true ∧
      7/5 - r.free/2 ≤ mean r.cost ∧ 28/5 ≤ 3*r.cost true true true + r.cost false false false := by
  obtain ⟨hp,ef,eh,el,em⟩ := transfer h
  rw [← ef, ← eh, ← el, ← em]
  have b := prices hp
  exact ⟨b.free, (le_add_of_nonneg_right (nonneg_terms hp.1).1).trans b.high,
    mean_bound hp, b.joint⟩

/-- Three cyclic rotations suffice. No random swap after the first bit
is needed to make the orders within each count equiprobable here. -/
def cycle (p : Tree) (h : p.Valid) : Reader (Fin 3) where
  weight _ := 1/3
  order i := ⟨if i = 0 then .a else if i = 1 then .b else .c, fun _ => false⟩
  tree _ := p
  nn _ := by norm_num
  total := by rw [Fin.sum_univ_three]; norm_num
  valid _ := h

theorem cycle_eval (h : p.Valid) (g : Tree → Pay) :
    (cycle p h).eval g = symmetric (rows (g p)) := by
  have e (a b c) : (cycle p h).eval g a b c =
      1/3 * g p a b c + 1/3 * g p b c a + 1/3 * g p c a b := by
    rw [Reader.eval, Reader.avg, Fin.sum_univ_three]
    rfl
  funext a b c
  rw [e]
  cases a <;> cases b <;> cases c <;> simp [rows, symmetric] <;> ring

theorem cycle_exact (h : p.Exact) : (cycle p h.1).Exact := by
  rw [Reader.Exact, Reader.yes, cycle_eval, ((exact_iff _).mp h).2]

theorem cycle_free (h : p.Valid) : (cycle p h).free = p.root.mass :=
  (cycle p h).avg_const _

theorem cycle_mean (h : p.Valid) : mean (cycle p h).cost = mean p.cost := by
  rw [Reader.cost, cycle_eval, mean, rows_symmetric]
  rfl

/-- One sampler attains both optima at fixed free mass and lies on the
two-endpoint frontier. In particular, 111 witnesses the maximum. -/
theorem chapter6_attain (hs : 0 ≤ s) (hu : s ≤ 1/5) :
    ∃ r : Reader (Fin 3), r.Exact ∧ r.free = s ∧
      (∀ a b c, r.cost a b c ≤ 7/5 + s) ∧ r.cost true true true = 7/5 + s ∧
      mean r.cost = 7/5 - s/2 ∧ r.cost false false false = 7/5 - 3*s := by
  have h := tickets_exact hs hu
  refine ⟨cycle _ h.1, cycle_exact h, (cycle_free h.1).trans (tickets_root s),
    ?_, ?_, (cycle_mean h.1).trans (tickets_mean s), ?_⟩
  · intro a b c
    rw [Reader.cost, cycle_eval, tickets_cost]
    cases a <;> cases b <;> cases c <;> simp only [symmetric, ↓reduceIte, Bool.false_eq_true]
      <;> linarith only [hs]
  · rw [Reader.cost, cycle_eval, tickets_cost]
    rfl
  · rw [Reader.cost, cycle_eval, tickets_cost]
    rfl


/-! ## A limit on the comparison

Moving a decision on a mixed prefix to the deadline preserves even the
wordwise answer law and both endpoint costs. It can lose average optimality.
-/

def waitMixed (p : Tree) : Tree :=
  { p with
    two := fun a b => if a = b then p.two a b else ⟨0,0⟩
    three := fun a b c => if a = b then p.three a b c else
      ⟨(p.two a b).yes + (p.three a b c).yes, (p.two a b).no + (p.three a b c).no⟩ }

theorem wait_valid (h : p.Valid) : (waitMixed p).Valid := by
  refine ⟨h.root, h.one, ?_, ?_, ?_⟩
  · intro a b
    by_cases e : a = b
    · simpa only [waitMixed, if_pos e] using h.two a b
    · simp [waitMixed, e, Stop.Good]
  · intro a b c
    by_cases e : a = b
    · simpa only [waitMixed, if_pos e] using h.three a b c
    · simp only [waitMixed, if_neg e]
      exact ⟨add_nonneg (h.two a b).1 (h.three a b c).1,
        add_nonneg (h.two a b).2 (h.three a b c).2⟩
  · intro a b c
    by_cases e : a = b
    · simpa only [waitMixed, if_pos e] using h.total a b c
    · have t := h.total a b c
      simp only [waitMixed, Stop.mass, if_neg e] at t ⊢
      linarith only [t]

theorem wait_yes (p : Tree) : (waitMixed p).yes = p.yes := by
  funext a b c
  by_cases e : a = b <;> simp [waitMixed, Tree.yes, Tree.answer, e, add_assoc]

theorem wait_cost (p : Tree) :
    H (waitMixed p) = H p ∧ L (waitMixed p) = L p ∧
    mean (waitMixed p).cost = mean p.cost + ((p.two true false).mass + (p.two false true).mass)/4 := by
  rw [H, H, L, L, at_one, at_one, at_zero, at_zero]
  refine ⟨rfl, rfl, ?_⟩
  simp [mean, rows, Rows.sum, Tree.cost, waitMixed, Stop.mass]
  ring

/-- For every free mass, even a point on the efficient line can cost
an extra tenth under the uniform input. -/
theorem separation (hs : 0 ≤ s) (hu : s ≤ 1/5) :
    ∃ p : Tree, p.Exact ∧ Efficient p ∧ p.root.mass = s ∧
      p.yes = (tickets s).yes ∧ mean p.cost = (7/5 - s/2) + 1/10 := by
  have h := tickets_exact hs hu
  have hx : (waitMixed (tickets s)).Exact :=
    ⟨wait_valid h.1, by rw [wait_yes]; exact h.2⟩
  obtain ⟨eh,el,em⟩ := wait_cost (tickets s)
  refine ⟨_, hx, (frontier hx).mpr ?_, tickets_root s, wait_yes _, ?_⟩
  · rw [eh, el, tickets_H, tickets_L]
    ring
  · rw [em, tickets_mean]
    simp [tickets, Stop.mass]
    ring

#print axioms Tree.realizable
#print axioms Tree.execution_valid
#print axioms identify
#print axioms exact_iff
#print axioms ledger
#print axioms prices
#print axioms tight
#print axioms tickets_reserved
#print axioms segment
#print axioms budgets
#print axioms frontier
#print axioms reward_balance
#print axioms mean_bound
#print axioms transfer
#print axioms chapter6_lower
#print axioms chapter6_attain
#print axioms separation

end CoinTrade
