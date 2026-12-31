import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith

/-!
# Four cards, two private clues

Each clue label identifies both a line and a group. A fixed seed gives an
action at *every* label. A paid action may use the true card. The choice
of that action cannot use the card. The two output types also allow a
shared immediate bit with two different continuations after buying.
-/

namespace FourClues

inductive Card where
  | a | b | c | d
  deriving DecidableEq

open Card

inductive AView where
  | ab | cd | bc | a2 | d2 | bd | a3 | c3

inductive BView where
  | abc | d1 | abd | c2 | bcd | a3

structure Row (G : Type) where
  x : G
  y : G
  z : G

abbrev Device (G : Type) := Card → Row G

def A : Device AView
  | a => ⟨.ab, .a2, .a3⟩
  | b => ⟨.ab, .bc, .bd⟩
  | c => ⟨.cd, .bc, .c3⟩
  | d => ⟨.cd, .d2, .bd⟩

def B : Device BView
  | a => ⟨.abc, .abd, .a3⟩
  | b => ⟨.abc, .abd, .bcd⟩
  | c => ⟨.abc, .c2, .bcd⟩
  | d => ⟨.d1, .abd, .bcd⟩

variable {G U V : Type}

def Row.list (r : Row G) := [r.x, r.y, r.z]

noncomputable def Row.avg (r : Row G) (f : G → ℝ) : ℝ := (f r.x + f r.y + f r.z) / 3

lemma Row.reorder {r s : Row G} (h : List.Perm r.list s.list) (f : G → ℝ) :
    r.avg f = s.avg f := by
  have he := (h.map f).sum_eq
  simp only [Row.list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, ← add_assoc] at he
  unfold avg
  rw [he]

inductive Move (U V : Type) where
  | send (value : U)
  | buy (after : Card → V)

open Move

def Move.cost : Move U V → ℝ
  | send _ => 0
  | buy _ => 1

def Move.out (m : Move U V) (immediate : U → V) (i : Card) : V :=
  match m with
  | send u => immediate u
  | buy k => k i

lemma Move.nonneg (m : Move U V) : 0 ≤ m.cost := by
  cases m <;> simp [cost]

/-! ## Routing the tickets of a deterministic binary rule -/

abbrev Bit := Move Bool Bool
abbrev Rule (G : Type) := G → Bit

/-- The first ticket keeps the answer of the second, at no greater cost. -/
def Takes (i : Card) (t s : Bit) : Prop :=
  t.out id i = s.out id i ∧ t.cost ≤ s.cost

lemma takeFree (i : Card) (s : Bit) {v : Bool} (h : v = s.out id i) :
    Takes i (send v) s := ⟨h, s.nonneg⟩

def single (i : Card) (s : Bit) : Bit := send (s.out id i)

lemma takeSingle (i : Card) (s : Bit) : Takes i (single i s) s :=
  takeFree i s rfl

/-- Reuse two entries of one B group. Even an unnecessary purchase by
B can disappear. Only the two named cards visit this A group. -/
def pair (i j : Card) (s : Bit) : Bit :=
  if s.out id i = s.out id j then send (s.out id i)
  else buy (fun k => if k = i then s.out id i else s.out id j)

lemma takePair (i j : Card) (s : Bit) :
    Takes i (pair i j s) s ∧ Takes j (pair i j s) s := by
  unfold pair
  split
  · next h => exact ⟨takeFree i s rfl, takeFree j s h⟩
  · next h =>
      have hji : j ≠ i := fun e => h (congrArg (s.out id) e.symm)
      cases s with
      | send _ => exact False.elim (h rfl)
      | buy _ => simp [Takes, cost, out, hji]

/-- A certificate names the source B clue of each A ticket, in A line
order. The permutation is card specific. No B ticket may be used twice. -/
def Routed (t : Rule AView) (s : Rule BView) (i : Card) : Prop :=
  ∃ x y z : BView, List.Perm [x, y, z] (B i).list ∧
    Takes i (t (A i).x) (s x) ∧ Takes i (t (A i).y) (s y) ∧
    Takes i (t (A i).z) (s z)

private lemma perm132 (x y z : G) : List.Perm [x,z,y] [x,y,z] :=
  .cons x (.swap y z [])

private lemma perm213 (x y z : G) : List.Perm [y,x,z] [x,y,z] :=
  .swap x y [z]

private lemma perm312 (x y z : G) : List.Perm [z,x,y] [x,y,z] :=
  (perm213 x z y).trans (perm132 x y z)

private lemma perm231 (x y z : G) : List.Perm [y,z,x] [x,y,z] :=
  (perm312 y z x).symm

private lemma perm321 (x y z : G) : List.Perm [z,y,x] [x,y,z] :=
  (perm132 z x y).trans (perm312 x y z)

namespace Routing

variable (s : Rule BView)

def useBC : Rule AView
  | .bc => single b (s .bcd)
  | .ab => pair a b (s .abc)
  | .bd => pair b d (s .abd)
  | .cd => pair c d (s .bcd)
  | .a2 => single a (s .abd)
  | .a3 => single a (s .a3)
  | .c3 => single c (s .abc)
  | .d2 => single d (s .d1)

def useBD : Rule AView
  | .bd => single b (s .bcd)
  | .bc => pair b c (s .abc)
  | .ab => pair a b (s .abd)
  | .cd => pair c d (s .bcd)
  | .a2 => single a (s .abc)
  | .a3 => single a (s .a3)
  | .c3 => single c (s .c2)
  | .d2 => single d (s .abd)

def useCD : Rule AView
  | .cd => single c (s .c2)
  | .ab => pair a b (s .abc)
  | .bd => pair b d (s .abd)
  | .bc => pair b c (s .bcd)
  | .a2 => single a (s .abd)
  | .a3 => single a (s .a3)
  | .c3 => single c (s .abc)
  | .d2 => single d (s .bcd)

lemma routeBC (h : (s .bcd).out id b = (s .c2).out id c) :
    ∀ i, Routed (useBC s) s i
  | a => ⟨.abc, .abd, .a3, .refl _, (takePair a b _).1, takeSingle a _, takeSingle a _⟩
  | b => ⟨.abc, .bcd, .abd, perm132 _ _ _, (takePair a b _).2, takeSingle b _,
          (takePair b d _).1⟩
  | c => ⟨.bcd, .c2, .abc, perm321 _ _ _, (takePair c d _).1, takeFree c _ h, takeSingle c _⟩
  | d => ⟨.bcd, .d1, .abd, perm312 _ _ _, (takePair c d _).2, takeSingle d _,
          (takePair b d _).2⟩

lemma routeBD (h : (s .bcd).out id b = (s .d1).out id d) :
    ∀ i, Routed (useBD s) s i
  | a => ⟨.abd, .abc, .a3, perm213 _ _ _, (takePair a b _).1, takeSingle a _, takeSingle a _⟩
  | b => ⟨.abd, .abc, .bcd, perm213 _ _ _, (takePair a b _).2, (takePair b c _).1,
          takeSingle b _⟩
  | c => ⟨.bcd, .abc, .c2, perm312 _ _ _, (takePair c d _).1, (takePair b c _).2,
          takeSingle c _⟩
  | d => ⟨.bcd, .abd, .d1, perm321 _ _ _, (takePair c d _).2, takeSingle d _, takeFree d _ h⟩

lemma routeCD (h : (s .c2).out id c = (s .d1).out id d) :
    ∀ i, Routed (useCD s) s i
  | a => ⟨.abc, .abd, .a3, .refl _, (takePair a b _).1, takeSingle a _, takeSingle a _⟩
  | b => ⟨.abc, .bcd, .abd, perm132 _ _ _, (takePair a b _).2, (takePair b c _).1,
          (takePair b d _).1⟩
  | c => ⟨.c2, .bcd, .abc, perm231 _ _ _, takeSingle c _, (takePair b c _).2, takeSingle c _⟩
  | d => ⟨.d1, .bcd, .abd, perm132 _ _ _, takeFree d _ h, takeSingle d _, (takePair b d _).2⟩

end Routing

open Routing

def convertBit (s : Rule BView) : Rule AView :=
  if (s .bcd).out id b = (s .c2).out id c then useBC s
  else if (s .bcd).out id b = (s .d1).out id d then useBD s
  else useCD s

private lemma twoValues (x y z : Bool) (hy : x ≠ y) (hz : x ≠ z) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem deterministic_routes (s : Rule BView) : ∀ i, Routed (convertBit s) s i := by
  unfold convertBit
  split
  · next h => exact routeBC s h
  · next h =>
      split
      · next k => exact routeBD s k
      · next k => exact routeCD s (twoValues _ _ _ h k)

/-- Fixed coins preserve the whole bit law, tested against any real score. -/
theorem fixed_bit (s : Rule BView) (i : Card) (f : Bool → ℝ) :
    (A i).avg (fun g => f ((convertBit s g).out id i)) =
      (B i).avg (fun g => f ((s g).out id i)) ∧
    (A i).avg (fun g => (convertBit s g).cost) ≤ (B i).avg (fun g => (s g).cost) := by
  obtain ⟨x, y, z, h, hx, hy, hz⟩ := deterministic_routes s i
  have hp : (Row.mk x y z).list.Perm (B i).list := h
  constructor
  · rw [← Row.reorder hp]
    simp only [Row.avg, hx.1, hy.1, hz.1]
  · rw [← Row.reorder hp]
    exact div_le_div_of_nonneg_right (add_le_add (add_le_add hx.2 hy.2) hz.2) (by norm_num)

/-! ## Mixing after conditioning on a deterministic B rule -/

/-- Any expectation on observables of the B rule preserves this comparison.
For an arbitrary random source one needs monotonicity only on functions of
the sampled rule. The theorem uses no sum over the underlying seed space. -/
theorem mixture_lift (E : (Rule BView → ℝ) → ℝ) (hE : Monotone E)
    (i : Card) :
    (∀ f : Bool → ℝ,
      E (fun s => (A i).avg (fun g => f ((convertBit s g).out id i))) =
      E (fun s => (B i).avg (fun g => f ((s g).out id i)))) ∧
    E (fun s => (A i).avg (fun g => (convertBit s g).cost)) ≤
      E (fun s => (B i).avg (fun g => (s g).cost)) := by
  constructor
  · intro f
    exact congrArg E (funext fun s => (fixed_bit s i f).1)
  · exact hE (fun s => (fixed_bit s i (fun _ => 0)).2)

/-! ## Finite private randomness independent of the card and line -/

noncomputable section

structure Coins where
  Seed : Type
  support : Finset Seed
  mass : Seed → ℝ
  nonneg : ∀ w ∈ support, 0 ≤ mass w
  total : ∑ w ∈ support, mass w = 1

namespace Coins

variable (μ : Coins)

def mean (f : μ.Seed → ℝ) : ℝ := ∑ w ∈ μ.support, μ.mass w * f w

lemma mono {f g : μ.Seed → ℝ} (h : ∀ w, f w ≤ g w) : μ.mean f ≤ μ.mean g :=
  Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h w) (μ.nonneg w hw)

lemma const (r : ℝ) : μ.mean (fun _ => r) = r := by
  unfold mean
  rw [← Finset.sum_mul, μ.total, one_mul]

lemma add (f g : μ.Seed → ℝ) :
    μ.mean (fun w => f w + g w) = μ.mean f + μ.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

lemma avg (r : Row G) (f : μ.Seed → G → ℝ) :
    r.avg (fun g => μ.mean (fun w => f w g)) =
      μ.mean (fun w => r.avg (f w)) := by
  simp only [Row.avg, mean, ← Finset.sum_add_distrib, Finset.sum_div,
    ← mul_div_assoc, mul_add]

end Coins

structure Plan (G U V : Type) where
  coins : Coins
  act : coins.Seed → G → Move U V

def value (D : Device G) (s : Plan G U V) (i : Card) (f : Move U V → ℝ) : ℝ :=
  (D i).avg fun g => s.coins.mean fun w => f (s.act w g)

lemma bySeed (D : Device G) (s : Plan G U V) (i : Card) (f : Move U V → ℝ) :
    value D s i f = s.coins.mean (fun w => (D i).avg (fun g => f (s.act w g))) :=
  s.coins.avg (D i) (fun w g => f (s.act w g))

def rowCost (D : Device G) (s : Plan G U V) (i : Card) : ℝ := value D s i cost

def weighted (p : Card → ℝ) (D : Device G) (s : Plan G U V) : ℝ :=
  p a * rowCost D s a + p b * rowCost D s b +
  p c * rowCost D s c + p d * rowCost D s d

def bill (D : Device G) (s : Plan G U V) : ℝ :=
  (rowCost D s a + rowCost D s b + rowCost D s c + rowCost D s d) / 4

lemma rowCost_nonneg (D : Device G) (s : Plan G U V) (i : Card) : 0 ≤ rowCost D s i := by
  rw [rowCost, bySeed, ← s.coins.const 0]
  apply Coins.mono
  intro w
  exact div_nonneg (add_nonneg (add_nonneg (Move.nonneg _) (Move.nonneg _)) (Move.nonneg _))
    (by norm_num)

lemma bill_nonneg (D : Device G) (s : Plan G U V) : 0 ≤ bill D s := by
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (rowCost_nonneg D s a)
    (rowCost_nonneg D s b)) (rowCost_nonneg D s c)) (rowCost_nonneg D s d)) (by norm_num)

abbrev Binary (G : Type) := Plan G Bool Bool

def bitProb (D : Device G) (s : Binary G) (i : Card) (v : Bool) : ℝ :=
  value D s i (fun m => if m.out id i = v then 1 else 0)

/-- The converter uses the original seed, with no extra randomness. -/
def transfer (s : Binary BView) : Binary AView :=
  ⟨s.coins, fun w => convertBit (s.act w)⟩

theorem paid_binary (s : Binary BView) (i : Card) :
    (∀ v, bitProb A (transfer s) i v = bitProb B s i v) ∧
    rowCost A (transfer s) i ≤ rowCost B s i := by
  let E := fun f : Rule BView → ℝ => s.coins.mean fun w => f (s.act w)
  have hE : Monotone E := fun _ _ h => s.coins.mono fun w => h (s.act w)
  obtain ⟨law, charge⟩ := mixture_lift E hE i
  constructor
  · intro v
    unfold bitProb
    rw [bySeed, bySeed]
    exact law (fun x => if x = v then 1 else 0)
  · unfold rowCost
    rw [bySeed, bySeed]
    exact charge

theorem weighted_binary (s : Binary BView) (p : Card → ℝ) (hp : ∀ i, 0 ≤ p i) :
    weighted p A (transfer s) ≤ weighted p B s := by
  have h := fun i => mul_le_mul_of_nonneg_left (paid_binary s i).2 (hp i)
  exact add_le_add (add_le_add (add_le_add (h a) (h b)) (h c)) (h d)

/-! ## A third answer and two binary tasks with one first decision -/

inductive Answer where
  | zero | one | star
  deriving DecidableEq

open Answer

abbrev Ternary (G : Type) := Plan G Answer Answer

def target : Card → Answer → ℝ
  | a, zero => 3/6
  | a, one  => 3/6
  | a, star => 0
  | b, _    => 2/6
  | c, zero => 4/6
  | c, one  => 0
  | c, star => 2/6
  | d, zero => 0
  | d, one  => 4/6
  | d, star => 2/6

def freq (D : Device G) (s : Ternary G) (i : Card) (v : Answer) : ℝ :=
  value D s i (fun m => if m.out id i = v then 1 else 0)

def Exact (D : Device G) (s : Ternary G) : Prop :=
  ∀ i v, freq D s i v = target i v

def replace : Answer → Bool → Bool
  | zero, _ => false
  | one,  _ => true
  | star, h => h

def folded (i : Card) (h : Bool) : ℝ :=
  target i one + (if h then target i star else 0)

/-- A common strategy sends a single immediate bit. A paid continuation
may use both the revealed card and the choice of table, in any way. -/
abbrev Common (G : Type) := Plan G Bool (Bool → Bool)

def hit (m : Move Bool (Bool → Bool)) (i : Card) (h : Bool) : ℝ :=
  if m.out (fun u _ => u) i h then 1 else 0

def success (s : Common G) (g : G) (i : Card) (h : Bool) : ℝ :=
  s.coins.mean fun w => hit (s.act w g) i h

def prob (D : Device G) (s : Common G) (i : Card) (h : Bool) : ℝ :=
  (D i).avg fun g => success s g i h

def Both (D : Device G) (s : Common G) : Prop :=
  ∀ i h, prob D s i h = folded i h

def expense (s : Plan G U V) (g : G) : ℝ :=
  s.coins.mean fun w => (s.act w g).cost

lemma expense_bounds (s : Plan G U V) (g : G) :
    0 ≤ expense s g ∧ expense s g ≤ 1 := by
  constructor
  · rw [← s.coins.const 0]
    exact s.coins.mono fun w => (s.act w g).nonneg
  · rw [← s.coins.const 1]
    apply Coins.mono
    intro w
    cases s.act w g <;> simp [cost]

lemma success_bounds (s : Common G) (g : G) (i : Card) (h : Bool) :
    0 ≤ success s g i h ∧ success s g i h ≤ 1 := by
  constructor
  · rw [← s.coins.const 0]
    apply Coins.mono
    intro w
    unfold hit
    split <;> norm_num
  · rw [← s.coins.const 1]
    apply Coins.mono
    intro w
    unfold hit
    split <;> norm_num

/-- At a shared label, any two continuations can differ in success
probability by at most the probability of purchase at that label. -/
theorem shared_gap (s : Common G) (g : G) (i j : Card) (h k : Bool) :
    success s g i h ≤ success s g j k + expense s g := by
  unfold success expense
  rw [← Coins.add]
  apply Coins.mono
  intro w
  cases s.act w g with
  | send u => simp [hit, out, cost]
  | buy t =>
    simp only [hit, out, cost]
    split <;> split <;> norm_num

theorem row_gap (D : Device G) (s : Common G) (i : Card) (h k : Bool) :
    prob D s i h - prob D s i k ≤ rowCost D s i := by
  change _ ≤ (D i).avg (expense s)
  unfold prob Row.avg
  linarith only [shared_gap s (D i).x i i h k, shared_gap s (D i).y i i h k,
    shared_gap s (D i).z i i h k]

/-- Two of d's three clues can contribute at most two successes.
Subtracting the entire first row probability on c is conservative. -/
theorem cd_gap (s : Common AView) :
    3 * (prob A s d true - prob A s c false) - 2 ≤ expense s .cd := by
  simp only [prob, A, Row.avg]
  linarith only [shared_gap s .cd d c true false, (success_bounds s .d2 d true).2,
    (success_bounds s .bd d true).2, (success_bounds s .bc c false).1,
    (success_bounds s .c3 c false).1]

/-- Each b purchase has a partner. The two cd entries are disjoint
from those six entries. Only the four singleton charges are discarded. -/
theorem pair_accounting (s : Plan AView U V) :
    6 * rowCost A s b + 2 * expense s .cd ≤ 12 * bill A s := by
  have repr (i : Card) : rowCost A s i = (A i).avg (expense s) := rfl
  simp only [bill, repr, A, Row.avg]
  linarith only [(expense_bounds s .a2).1, (expense_bounds s .a3).1,
    (expense_bounds s .c3).1, (expense_bounds s .d2).1]

theorem forced_cd (s : Common AView) (hs : Both A s) : expense s .cd = 1 := by
  have h := cd_gap s
  rw [hs, hs] at h
  norm_num [folded, target] at h
  linarith only [h, (expense_bounds s .cd).2]

theorem forced_row (D : Device G) (s : Common G) (hs : Both D s) (i : Card) :
    target i star ≤ rowCost D s i := by
  have h := row_gap D s i true false
  rw [hs, hs] at h
  simpa [folded] using h

theorem common_A_lower (s : Common AView) (hs : Both A s) : 1/3 ≤ bill A s := by
  have hb := forced_row A s hs b
  simp only [target] at hb
  linarith only [hb, forced_cd s hs, pair_accounting s]

theorem common_lower (D : Device G) (s : Common G) (hs : Both D s) : 1/4 ≤ bill D s := by
  have h := forced_row D s hs
  unfold bill
  have ha := h a
  have hb := h b
  have hc := h c
  have hd := h d
  simp only [target] at ha hb hc hd
  linarith only [ha, hb, hc, hd]

/-! ## Paying before replacing a free star -/

def Plan.mapMove {X Y : Type} (s : Plan G U V) (f : Move U V → Move X Y) : Plan G X Y :=
  ⟨s.coins, fun w g => f (s.act w g)⟩

lemma value_map {X Y : Type} (D : Device G) (s : Plan G U V) (i : Card)
    (f : Move U V → Move X Y) (k : Move X Y → ℝ) :
    value D (s.mapMove f) i k = value D s i (fun m => k (f m)) := rfl

lemma value_add (D : Device G) (s : Plan G U V) (i : Card) (f k : Move U V → ℝ) :
    value D s i (fun m => f m + k m) = value D s i f + value D s i k := by
  simp only [value, Row.avg, Coins.add]
  linarith

lemma value_mono (D : Device G) (s : Plan G U V) (i : Card)
    {f k : Move U V → ℝ} (h : ∀ m, f m ≤ k m) :
    value D s i f ≤ value D s i k := by
  have aux (g : G) : s.coins.mean (fun w => f (s.act w g)) ≤
      s.coins.mean (fun w => k (s.act w g)) :=
    s.coins.mono fun w => h (s.act w g)
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add (aux _) (aux _)) (aux _)) (by norm_num)

def openStar : Move Answer Answer → Move Bool (Bool → Bool)
  | send zero => send false
  | send one  => send true
  | send star => buy (fun _ h => h)
  | buy k     => buy (fun i => replace (k i))

lemma openStar_out (m : Move Answer Answer) (i : Card) (h : Bool) :
    (openStar m).out (fun v _ => v) i h = replace (m.out id i) h := by
  cases m with
  | send v => cases v <;> rfl
  | buy _ => rfl

lemma openStar_charge (m : Move Answer Answer) (i : Card) :
    (openStar m).cost ≤ m.cost + (if m.out id i = star then 1 else 0) := by
  cases m with
  | send v => cases v <;> norm_num [out, cost, openStar]
  | buy k => simp only [openStar, cost, out]; split <;> norm_num

/-- A binary task fixed in advance requires no extra purchases. -/
def foldMove (h : Bool) : Move Answer Answer → Bit
  | send v => send (replace v h)
  | buy k  => buy (fun i => replace (k i) h)

lemma fold_out (m : Move Answer Answer) (i : Card) (h : Bool) :
    (foldMove h m).out id i = replace (m.out id i) h := by
  cases m <;> rfl

lemma folded_freq (D : Device G) (s : Ternary G) (i : Card) (h : Bool) :
    value D s i (fun m => if replace (m.out id i) h then 1 else 0) =
      freq D s i one + (if h then freq D s i star else 0) := by
  cases h
  · simp only [Bool.false_eq_true, if_false, add_zero, freq]
    apply congrArg (value D s i)
    funext m
    cases m.out id i <;> simp [replace]
  · simp only [if_true, freq, ← value_add]
    apply congrArg (value D s i)
    funext m
    cases m.out id i <;> simp [replace]

theorem separate_fold (D : Device G) (s : Ternary G) (hs : Exact D s)
    (i : Card) (h : Bool) :
    bitProb D (s.mapMove (foldMove h)) i true = folded i h ∧
    rowCost D (s.mapMove (foldMove h)) i = rowCost D s i := by
  constructor
  · unfold Exact at hs
    simp only [bitProb, value_map, fold_out, folded_freq, hs, folded]
  · rw [rowCost, value_map, rowCost]
    apply congrArg (value D s i)
    funext m
    cases m <;> rfl

theorem openStar_both (D : Device G) (s : Ternary G) (hs : Exact D s) :
    Both D (s.mapMove openStar) := by
  intro i h
  change value D (s.mapMove openStar) i (fun m => hit m i h) = _
  unfold Exact at hs
  simp only [value_map, hit, openStar_out, folded_freq, hs, folded]

theorem openStar_row (D : Device G) (s : Ternary G) (i : Card) :
    rowCost D (s.mapMove openStar) i ≤ rowCost D s i + freq D s i star := by
  rw [rowCost, value_map, rowCost, freq, ← value_add]
  exact value_mono D s i (fun m => openStar_charge m i)

theorem openStar_bill (D : Device G) (s : Ternary G) (hs : Exact D s) :
    bill D (s.mapMove openStar) ≤ bill D s + 1/4 := by
  have h (i : Card) := openStar_row D s i
  have ha := h a
  have hb := h b
  have hc := h c
  have hd := h d
  unfold Exact at hs
  simp only [hs, target] at ha hb hc hd
  unfold bill
  linarith only [ha, hb, hc, hd]

theorem ternary_A_lower (s : Ternary AView) (hs : Exact A s) : 1/12 ≤ bill A s := by
  linarith only [common_A_lower _ (openStar_both A s hs), openStar_bill A s hs]

/-! ## Attainment by explicit fair-coin policies -/

def fair : Coins where
  Seed := Bool
  support := {false, true}
  mass := fun _ => 1/2
  nonneg := by intros; norm_num
  total := by norm_num

def fairPlan (r : Bool → G → Move U V) : Plan G U V := ⟨fair, r⟩

lemma fair_mean (f : Bool → ℝ) : fair.mean f = (f false + f true) / 2 := by
  change (∑ w ∈ ({false, true} : Finset Bool), (1/2 : ℝ) * f w) = _
  norm_num
  linarith

lemma fair_value (D : Device G) (r : Bool → G → Move U V) (i : Card)
    (f : Move U V → ℝ) :
    value D (fairPlan r) i f =
      ((D i).avg (fun g => f (r false g)) + (D i).avg (fun g => f (r true g))) / 2 := by
  rw [bySeed]
  exact fair_mean (fun w => (D i).avg (fun g => f (r w g)))

def freeB (w : Bool) : BView → Move Answer Answer
  | .abc => send zero
  | .abd => send one
  | .bcd => send star
  | .a3  => send (if w then one else zero)
  | .c2  => send zero
  | .d1  => send one

def halfCD (w : Bool) : AView → Move Answer Answer
  | .cd => if w then buy (fun i => if i = c then zero else one) else send star
  | .bc => send (if w then star else zero)
  | .bd => send (if w then star else one)
  | .ab | .a2 | .a3 => send (if w then one else zero)
  | .c3 => send zero
  | .d2 => send one

def firstLine (w : Bool) : AView → Move Bool (Bool → Bool)
  | .ab | .cd => buy (fun i h => if i = a then w else h)
  | .bc | .c3 => send false
  | .bd | .d2 => send true
  | .a2 | .a3 => send w

theorem B_exact : Exact B (fairPlan freeB) := by
  intro i v
  cases i <;> cases v <;>
    norm_num [freq, fair_value, B, Row.avg, freeB, out, target]

theorem B_free (i : Card) : rowCost B (fairPlan freeB) i = 0 := by
  cases i <;> norm_num [rowCost, fair_value, B, Row.avg, freeB, cost]

theorem A_exact : Exact A (fairPlan halfCD) := by
  intro i v
  cases i <;> cases v <;>
    norm_num [freq, fair_value, A, Row.avg, halfCD, out, target]

theorem A_attains : bill A (fairPlan halfCD) = 1/12 := by
  norm_num [bill, rowCost, fair_value, A, Row.avg, halfCD, cost]

theorem A_both : Both A (fairPlan firstLine) := by
  intro i h
  change value A (fairPlan firstLine) i (fun m => hit m i h) = _
  cases i <;> cases h <;>
    norm_num [fair_value, A, Row.avg, firstLine, hit, out, folded, target]

theorem A_both_attains : bill A (fairPlan firstLine) = 1/3 := by
  norm_num [bill, rowCost, fair_value, A, Row.avg, firstLine, cost]

theorem B_both : Both B ((fairPlan freeB).mapMove openStar) :=
  openStar_both B _ B_exact

theorem B_both_attains : bill B ((fairPlan freeB).mapMove openStar) = 1/4 := by
  have h := openStar_bill B _ B_exact
  have hfree : bill B (fairPlan freeB) = 0 := by norm_num [bill, B_free]
  linarith only [h, hfree, common_lower B _ B_both]

/-- Separate bit tests remain free on each card, even with A. -/
theorem separate_free (h : Bool) :
    ∃ s : Binary AView, ∀ i, bitProb A s i true = folded i h ∧ rowCost A s i = 0 := by
  let t := (fairPlan freeB).mapMove (foldMove h)
  refine ⟨transfer t, fun i => ?_⟩
  obtain ⟨he, hc⟩ := separate_fold B _ B_exact i h
  have hh := paid_binary t i
  exact ⟨(hh.1 true).trans he, le_antisymm (hh.2.trans_eq (hc.trans (B_free i)))
    (rowCost_nonneg A _ i)⟩

/-! ## Exact prices and the failed converse -/

/-- The set ranges over all finite real mixtures, with arbitrary support. -/
def bills (D : Device G) (valid : Plan G U V → Prop) : Set ℝ :=
  {r | ∃ s, valid s ∧ bill D s = r}

theorem common_prices :
    IsLeast (bills A (Both A)) (1/3) ∧ IsLeast (bills B (Both B)) (1/4) := by
  constructor
  · refine ⟨⟨_, A_both, A_both_attains⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact common_A_lower s hs
  · refine ⟨⟨_, B_both, B_both_attains⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact common_lower B s hs

theorem ternary_prices :
    IsLeast (bills A (Exact A)) (1/12) ∧ IsLeast (bills B (Exact B)) 0 := by
  constructor
  · refine ⟨⟨_, A_exact, A_attains⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ternary_A_lower s hs
  · refine ⟨⟨_, B_exact, ?_⟩, ?_⟩
    · norm_num [bill, B_free]
    · rintro _ ⟨s, _, rfl⟩
      exact bill_nonneg B s

/-- The three chosen tickets already defeat the local agreement step. -/
theorem distinct_tickets (w : Bool) :
    (freeB w .bcd).out id b = star ∧ (freeB w .c2).out id c = zero ∧
    (freeB w .d1).out id d = one := ⟨rfl, rfl, rfl⟩

/-- The obstruction applies to *all* A procedures with that law. -/
theorem strict_separation :
    (∀ s : Binary BView, ∃ t : Binary AView, ∀ i,
      (∀ v, bitProb A t i v = bitProb B s i v) ∧ rowCost A t i ≤ rowCost B s i) ∧
    (∃ s : Ternary BView, (∀ i, rowCost B s i = 0) ∧
      ∀ t : Ternary AView, (∀ i v, freq A t i v = freq B s i v) →
        bill B s < bill A t) := by
  refine ⟨fun s => ⟨transfer s, paid_binary s⟩, fairPlan freeB, B_free, ?_⟩
  intro t h
  have ht : Exact A t := fun i v => (h i v).trans (B_exact i v)
  have hfree : bill B (fairPlan freeB) = 0 := by norm_num [bill, B_free]
  linarith only [hfree, ternary_A_lower t ht]

end
end FourClues

#print axioms FourClues.deterministic_routes
#print axioms FourClues.fixed_bit
#print axioms FourClues.mixture_lift
#print axioms FourClues.paid_binary
#print axioms FourClues.weighted_binary
#print axioms FourClues.forced_cd
#print axioms FourClues.common_prices
#print axioms FourClues.openStar_both
#print axioms FourClues.openStar_bill
#print axioms FourClues.ternary_A_lower
#print axioms FourClues.ternary_prices
#print axioms FourClues.separate_free
#print axioms FourClues.strict_separation
