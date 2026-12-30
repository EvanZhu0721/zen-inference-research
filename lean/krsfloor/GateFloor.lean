import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Continuity

/-!
# A sharp single-gate read bound for recursive 4-MAJ

All masses are per row. A box fixes any subset of the four positions.
We keep the masses unnormalized after restrictions, including empty support.
-/

noncomputable section
namespace GateFloor

/-- Root isolation data. The certified interval has rational endpoints. -/
def poly (x : ℝ) := 3*x^3 + 7*x^2 - 27*x - 79

structure Root (z : ℝ) : Prop where
  lo : (315773252/100000000) < z
  hi : z < (315773253/100000000)
  eq : poly z = 0

theorem exists_root : ∃ z, Root z := by
  have hc : Continuous poly := by unfold poly; continuity
  have hs : 0 ∈ Set.Ioo (poly (315773252/100000000)) (poly (315773253/100000000)) := by
    constructor <;> norm_num [poly]
  obtain ⟨z, hz, he⟩ :=
    intermediate_value_Ioo (by norm_num : ((315773252/100000000) : ℝ) ≤ (315773253/100000000)) hc.continuousOn hs
  exact ⟨z, hz.1, hz.2, he⟩

variable {z : ℝ}

theorem Root.pos (h : Root z) : 0 < z := by linarith [h.lo]

/-- Bounds used to check the signs of the polynomial certificates. -/
theorem Root.bounds (h : Root z) :
    31577/10000 < z ∧ z < 31578/10000 ∧ 9970/1000 < z^2 ∧ z^2 < 9972/1000 := by
  have l := h.lo
  have u := h.hi
  have h₁ := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ (315773252/100000000)) l
  have h₂ := mul_self_lt_mul_self h.pos.le u
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

inductive Bit where
  | a | b | c | d

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

abbrev Row := Four Bool
abbrev Box := Four (Option Bool)
abbrev Mass := Row → ℝ

def Four.get {α : Type} (x : Four α) : Bit → α
  | .a => x.a
  | .b => x.b
  | .c => x.c
  | .d => x.d

def gate (x : Row) : Bool :=
  decide (3 ≤ 2*x.a.toNat + x.b.toNat + x.c.toNat + x.d.toNat)

def level (x : Row) : Nat :=
  (x.a == x.b).toNat + (x.a == x.c).toNat + (x.a == x.d).toNat

def full : Box := ⟨none, none, none, none⟩

def fixBit (b : Box) (i : Bit) (v : Bool) : Box :=
  match i with
  | .a => {b with a := some v}
  | .b => {b with b := some v}
  | .c => {b with c := some v}
  | .d => {b with d := some v}

def pick : Option Bool → (Bool → ℝ) → ℝ
  | none, f => f false + f true
  | some v, f => f v

/-- Sum over the rows compatible with a transcript. -/
def total (b : Box) (f : Mass) : ℝ :=
  pick b.a fun a => pick b.b fun u => pick b.c fun v => pick b.d fun w => f ⟨a,u,v,w⟩

theorem total_mono {f g : Mass} (b : Box) (h : ∀ x, f x ≤ g x) :
    total b f ≤ total b g := by
  have step (e) (s t : Bool → ℝ) (he : ∀ a, s a ≤ t a) : pick e s ≤ pick e t := by
    cases e with
    | none => exact add_le_add (he _) (he _)
    | some a => exact he a
  unfold total
  apply step; intro a; apply step; intro u; apply step; intro v; apply step; intro w
  exact h _

theorem total_linear (b : Box) (f g : Mass) (r : ℝ) :
    total b (fun x => r * f x + g x) = r * total b f + total b g := by
  have step (e) (s t : Bool → ℝ) :
      pick e (fun a => r * s a + t a) = r * pick e s + pick e t := by
    cases e with
    | some => rfl
    | none => simp only [pick]; ring
  simp only [total, step]

theorem total_zero (b : Box) : total b (fun _ => 0) = 0 := by
  have step (e) : pick e (fun _ => 0) = 0 := by cases e <;> simp [pick]
  simp only [total, step]

theorem total_nonneg {f : Mass} (h : ∀ x, 0 ≤ f x) (b : Box) : 0 ≤ total b f :=
  (total_zero b).symm.trans_le (total_mono b h)

def branch (i : Bit) (l r : Mass) : Mass := fun x => if x.get i then r x else l x

theorem total_branch (b : Box) (i : Bit) (l r : Mass) :
    total b (branch i l r) =
    match b.get i with
    | none => total (fixBit b i false) l + total (fixBit b i true) r
    | some false => total b l
    | some true => total b r := by
  have step (e) (s t : Bool → ℝ) :
      pick e (fun a => s a + t a) = pick e s + pick e t := by
    cases e with
    | some => rfl
    | none => simp only [pick]; ring
  have p₀ (f) : pick none f = f false + f true := rfl
  have p₁ (e f) : pick (some e) f = f e := rfl
  rcases b with ⟨a,u,v,w⟩
  cases i
  · rcases a with _ | (_|_) <;> simp [total, branch, fixBit, Four.get, p₀, p₁, step]
  · rcases u with _ | (_|_) <;> simp [total, branch, fixBit, Four.get, p₀, p₁, step]
  · rcases v with _ | (_|_) <;> simp [total, branch, fixBit, Four.get, p₀, p₁, step]
  · rcases w with _ | (_|_) <;> simp [total, branch, fixBit, Four.get, p₀, p₁, step]

theorem total_sub (b : Box) (f g : Mass) :
    total b (fun x => f x - g x) = total b f - total b g := by
  simpa only [neg_one_mul, sub_eq_neg_add] using total_linear b g f (-1)

theorem total_add (b : Box) (f g : Mass) :
    total b (fun x => f x + g x) = total b f + total b g := by
  simpa only [one_mul] using total_linear b f g 1

theorem total_scale (b : Box) (r : ℝ) (f : Mass) :
    total b (fun x => r * f x) = r * total b f := by
  simpa only [total_zero, add_zero] using total_linear b f (fun _ => 0) r

/-! ## The orbit table

The two digits in each name count fixed zero tails and fixed one tails.
For each query we keep the original position, even though its continuation
bound depends only on the orbit.
-/

inductive Tail where
  | t00 | t01 | t02 | t03 | t10 | t11 | t12 | t20 | t21 | t30

open Tail

def Tail.rep (a : Option Bool) : Tail → Box
  | t00 => ⟨a, none, none, none⟩
  | t01 => ⟨a, true, none, none⟩
  | t02 => ⟨a, true, true, none⟩
  | t03 => ⟨a, true, true, true⟩
  | t10 => ⟨a, false, none, none⟩
  | t11 => ⟨a, false, true, none⟩
  | t12 => ⟨a, false, true, true⟩
  | t20 => ⟨a, false, false, none⟩
  | t21 => ⟨a, false, false, true⟩
  | t30 => ⟨a, false, false, false⟩

def orbit (b : Box) : Tail :=
  let count := fun v : Bool =>
    (b.b == some v).toNat + (b.c == some v).toNat + (b.d == some v).toNat
  match count false, count true with
  | 0, 0 => t00
  | 0, 1 => t01
  | 0, 2 => t02
  | 0, 3 => t03
  | 1, 0 => t10
  | 1, 1 => t11
  | 1, 2 => t12
  | 2, 0 => t20
  | 2, 1 => t21
  | _, _ => t30

def children : Tail → Option (Tail × Tail)
  | t00 => some (t10, t01)
  | t01 => some (t11, t02)
  | t02 => some (t12, t03)
  | t10 => some (t20, t11)
  | t11 => some (t21, t12)
  | t20 => some (t30, t21)
  | _ => none

/-- Script W, before division by the common mass. -/
def weight (z : ℝ) : Nat → ℝ
  | 0 => -6 + 6*z
  | 1 => -17 - 2*z + 3*z^2
  | 2 => 25 + 2*z - 3*z^2
  | _ => 0

def raw (z : ℝ) (y : Bool) : Mass := fun x =>
  if gate x == y then weight z (level x) else 0

def massAt (z : ℝ) (a : Option Bool) (k : Tail) (y : Bool) :=
  total (Tail.rep a k) (raw z y)

/- The reduction to 30 states preserves the actual sums, including multiplicities. -/
set_option maxHeartbeats 800000 in
theorem orbit_mass (z : ℝ) (b : Box) (y : Bool) :
    total b (raw z y) = massAt z b.a (orbit b) y := by
  rcases b with ⟨a,u,v,w⟩
  rcases a with _ | (_|_) <;> rcases u with _ | (_|_) <;>
    rcases v with _ | (_|_) <;> rcases w with _ | (_|_) <;> rfl

/-- Candidate upper bound for the maximum local net gain, in raw units. -/
def value (z : ℝ) : Option Bool → Tail → ℝ
  | none, t00 => 0
  | none, t01 => 176 + 24*z - 24*z^2
  | none, t02 => 175 + 14*z - 21*z^2
  | none, t03 => 0
  | none, t10 => -158 - 18*z + 24*z^2
  | none, t11 => -8 + 8*z
  | none, t12 => 158 + 12*z - 18*z^2
  | none, t20 => -123 - 18*z + 21*z^2
  | none, t21 => -104 - 4*z + 12*z^2
  | none, t30 => -6*z + 6*z^2
  | some false, t00 => 30*z - 6*z^2
  | some false, t01 => 105 + 22*z - 15*z^2
  | some false, t02 => 96 + 12*z - 12*z^2
  | some false, t03 => 0
  | some false, t10 => -79 + 6*z + 9*z^2
  | some false, t11 => 8*z
  | some false, t12 => 79 + 10*z - 9*z^2
  | some false, t20 | some false, t21 => -79 - 2*z + 9*z^2
  | some false, t30 => 0
  | some true, t00 => 18 - 24*z + 6*z^2
  | some true, t10 => 12 - 18*z + 6*z^2
  | some true, t20 => 6 - 12*z + 6*z^2
  | some true, t30 => -6*z + 6*z^2
  | some true, _ => 0

def Check (z : ℝ) (a : Option Bool) (k : Tail) : Prop :=
  let m := massAt z a k false
  let n := massAt z a k true
  let V := value z a k
  0 ≤ V ∧ z * (m - n) ≤ V ∧
    (match a with
     | none => value z (some false) k + value z (some true) k - m ≤ V
     | some _ => True) ∧
    (match children k with
     | none => True
     | some (u,v) => value z a u + value z a v - m ≤ V)

set_option maxHeartbeats 3000000 in
/-- All stopping and query inequalities for all 30 reachable orbit states. -/
theorem bellman30 (h : Root z) (a : Option Bool) (k : Tail) : Check z a k := by
  obtain ⟨l,u,s,t⟩ := h.bounds
  have e := h.eq
  unfold poly at e
  rcases a with _ | (_|_) <;> cases k <;>
    norm_num [Check, value, children, massAt, Tail.rep, total, pick, raw,
      gate, level, Bool.toNat, weight]
  all_goals repeat' apply And.intro
  all_goals linarith only [l,u,s,t,e]

#print axioms bellman30

/-- A free coordinate implements one of the two transitions of the orbit table. -/
theorem follows (b : Box) (i : Bit) (h : b.get i = none) :
    let l := fixBit b i false
    let r := fixBit b i true
    (b.a = none ∧ l.a = some false ∧ r.a = some true ∧
      orbit l = orbit b ∧ orbit r = orbit b) ∨
    (l.a = b.a ∧ r.a = b.a ∧ children (orbit b) = some (orbit l, orbit r)) := by
  rcases b with ⟨a,u,v,w⟩
  cases i
  · exact Or.inl ⟨h,rfl,rfl,rfl,rfl⟩
  · change u = none at h
    subst u
    rcases v with _ | (_|_) <;> rcases w with _ | (_|_) <;> exact Or.inr ⟨rfl,rfl,rfl⟩
  · change v = none at h
    subst v
    rcases u with _ | (_|_) <;> rcases w with _ | (_|_) <;> exact Or.inr ⟨rfl,rfl,rfl⟩
  · change w = none at h
    subst w
    rcases u with _ | (_|_) <;> rcases v with _ | (_|_) <;> exact Or.inr ⟨rfl,rfl,rfl⟩

structure Bellman (z : ℝ) (m n : Mass) (P : Box → ℝ) : Prop where
  reject : ∀ b, 0 ≤ P b
  accept : ∀ b, z * (total b m - total b n) ≤ P b
  query : ∀ b i, b.get i = none →
    P (fixBit b i false) + P (fixBit b i true) - total b m ≤ P b

def potential (z : ℝ) (b : Box) := value z b.a (orbit b)

theorem certificate (h : Root z) :
    Bellman z (raw z false) (raw z true) (potential z) where
  reject b := (bellman30 h b.a (orbit b)).1
  accept b := by
    rw [orbit_mass, orbit_mass]
    exact (bellman30 h b.a (orbit b)).2.1
  query b i hi := by
    have q := (bellman30 h b.a (orbit b)).2.2
    unfold potential
    rw [orbit_mass]
    rcases follows b i hi with ⟨a,l,r,ol,orr⟩ | ⟨l,r,k⟩
    · rw [a,l,r,ol,orr]
      rw [a] at q
      exact q.1
    · rw [l,r]
      rw [k] at q
      exact q.2

/-! ## Trees and their leaf events -/

/-- Branch left on zero. No depth or correctness condition is imposed. -/
inductive Tree where
  | stop
  | read (i : Bit) (l r : Tree)

namespace Tree

/-- A choice at every leaf, with both child events specified independently. -/
def Event : Tree → Type
  | stop => Bool
  | read _ l r => Event l × Event r

instance (t : Tree) : Finite t.Event := by
  induction t with
  | stop => exact inferInstanceAs (Finite Bool)
  | read _ l r _ _ => exact inferInstanceAs (Finite (l.Event × r.Event))

instance (t : Tree) : Nonempty t.Event := by
  induction t with
  | stop => exact ⟨false⟩
  | read i l r il ir => exact ⟨(Classical.choice il, Classical.choice ir)⟩

def vote : (t : Tree) → t.Event → Row → Bool
  | stop, e, _ => e
  | read i l r, e, x => if x.get i then vote r e.2 x else vote l e.1 x

def reads : Tree → Row → Nat
  | stop, _ => 0
  | read i l r, x => (if x.get i then reads r x else reads l x) + 1

def cost (t : Tree) (m : Mass) : ℝ := total full fun x => m x * (t.reads x : ℝ)

def gap (t : Tree) (m n : Mass) (e : t.Event) : ℝ :=
  total full fun x => if t.vote e x then m x - n x else 0

/-- Total variation of the two pushforwards to the leaves (event convention). -/
def tv (t : Tree) (m n : Mass) : ℝ :=
  sSup (Set.range fun e : t.Event => |t.gap m n e|)

theorem gap_le_tv (t : Tree) (m n : Mass) (e : t.Event) :
    t.gap m n e ≤ t.tv m n :=
  (le_abs_self _).trans
    (le_csSup (Set.finite_range (fun f => |t.gap m n f|)).bddAbove ⟨e, rfl⟩)

def score (t : Tree) (z : ℝ) (m n : Mass) (e : t.Event) : Mass := fun x =>
  z * (if t.vote e x then m x - n x else 0) - m x * (t.reads x : ℝ)

theorem score_total (t : Tree) (e : t.Event) (z : ℝ) (m n : Mass) :
    total full (t.score z m n e) = z * t.gap m n e - t.cost m := by
  unfold score gap cost
  rw [total_sub, total_scale]

theorem score_read (i : Bit) (l r : Tree) (e : (read i l r).Event)
    (z : ℝ) (m n : Mass) :
    (read i l r).score z m n e = fun x =>
      branch i (l.score z m n e.1) (r.score z m n e.2) x - m x := by
  funext x
  cases h : x.get i <;> simp [score, vote, reads, branch, h] <;> ring

end Tree

/-- Verification lemma for arbitrary masses and potentials. A repeated read
has one possible child and still incurs the whole current mass in cost. -/
theorem Bellman.bound {m n : Mass} {P : Box → ℝ} (B : Bellman z m n P)
    (hm : ∀ x, 0 ≤ m x) (t : Tree) (e : t.Event) (b : Box) :
    total b (t.score z m n e) ≤ P b := by
  induction t generalizing b with
  | stop =>
    unfold Tree.score
    change Bool at e
    cases e
    · simp [Tree.vote, Tree.reads, total_zero, B.reject b]
    · simp [Tree.vote, Tree.reads, total_scale, total_sub, B.accept b]
  | read i l r il ir =>
    rw [Tree.score_read, total_sub, total_branch]
    rcases h : b.get i with _ | (_|_)
    · exact (sub_le_sub_right (add_le_add (il e.1 _) (ir e.2 _)) _).trans (B.query b i h)
    · exact (sub_le_self _ (total_nonneg hm b)).trans (il e.1 b)
    · exact (sub_le_self _ (total_nonneg hm b)).trans (ir e.2 b)


/-- A conditional input law for one output of the gate. -/
structure Law (y : Bool) (m : Mass) : Prop where
  nonneg : ∀ x, 0 ≤ m x
  one : total full m = 1
  support : ∀ x, gate x ≠ y → m x = 0

def Good (z : ℝ) (m n : Mass) : Prop :=
  ∀ (t : Tree) (e : t.Event), z * t.gap m n e ≤ t.cost m

def Floor (z : ℝ) (m n : Mass) : Prop :=
  ∀ t : Tree, z * t.tv m n ≤ t.cost m ∧ z * t.tv m n ≤ t.cost n

theorem Tree.opposite (t : Tree) (e : t.Event) :
    ∃ f : t.Event, ∀ x, t.vote f x = !(t.vote e x) := by
  induction t with
  | stop => exact ⟨!e, fun _ => rfl⟩
  | read i l r il ir =>
    obtain ⟨u,hu⟩ := il e.1
    obtain ⟨v,hv⟩ := ir e.2
    exact ⟨(u,v), fun x => by cases h : x.get i <;> simp [Tree.vote, h, hu, hv]⟩

theorem Tree.tv_comm (t : Tree) (m n : Mass) : t.tv m n = t.tv n m := by
  have hf (e : t.Event) : |t.gap m n e| = |t.gap n m e| := by
    rw [← abs_neg (t.gap n m e)]
    congr 1
    apply eq_neg_of_add_eq_zero_left
    unfold gap
    rw [← total_add]
    convert total_zero full using 2
    funext x
    cases t.vote e x <;> simp
  unfold tv
  rw [funext hf]

theorem Good.tv_bound {m n : Mass} (H : Good z m n) (hz : 0 < z)
    (mass : total full m = total full n) (t : Tree) :
    z * t.tv m n ≤ t.cost m := by
  apply (le_div_iff' hz).mp
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨e,rfl⟩
  obtain ⟨f,hf⟩ := t.opposite e
  have he : t.gap m n f + t.gap m n e = 0 := by
    unfold Tree.gap
    have h0 := sub_eq_zero.mpr mass
    refine Eq.trans ?_ h0
    rw [← total_add, ← total_sub]
    congr 1
    funext x
    rw [hf]
    cases t.vote e x <;> simp
  apply abs_le.mpr
  exact ⟨neg_le.mpr (by rw [← eq_neg_of_add_eq_zero_left he]; exact (le_div_iff' hz).mpr (H t f)),
    (le_div_iff' hz).mpr (H t e)⟩

theorem floor_iff {m n : Mass} (hz : 0 < z) (mass : total full m = total full n) :
    Floor z m n ↔ Good z m n ∧ Good z n m := by
  constructor
  · intro F
    constructor
    · exact fun t e => (mul_le_mul_of_nonneg_left (t.gap_le_tv m n e) hz.le).trans (F t).1
    · intro t e
      have h := (F t).2
      rw [Tree.tv_comm] at h
      exact (mul_le_mul_of_nonneg_left (t.gap_le_tv n m e) hz.le).trans h
  · rintro ⟨L,R⟩ t
    exact ⟨L.tv_bound hz mass t, by rw [Tree.tv_comm]; exact R.tv_bound hz mass.symm t⟩

theorem raw_nonneg (h : Root z) (y : Bool) (x : Row) : 0 ≤ raw z y x := by
  obtain ⟨l,u,s,t⟩ := h.bounds
  unfold raw
  split
  · unfold weight
    split <;> linarith only [l,u,s,t]
  · exact le_rfl

theorem raw_bound (h : Root z) : Good z (raw z false) (raw z true) := by
  intro t e
  have hb := (certificate h).bound (raw_nonneg h false) t e full
  rw [Tree.score_total] at hb
  exact sub_nonpos.mp hb

/-! ## Transport of a tree along a signed coordinate map -/

def flip (x : Row) : Row := ⟨!x.a,!x.b,!x.c,!x.d⟩
def rot (x : Row) : Row := ⟨x.a,x.c,x.d,x.b⟩

theorem flip_gate (x : Row) : gate (flip x) = !(gate x) := by
  rcases x with ⟨_|_,_|_,_|_,_|_⟩ <;> rfl

theorem flip_level (x : Row) : level (flip x) = level x := by
  rcases x with ⟨_|_,_|_,_|_,_|_⟩ <;> rfl

theorem flip_flip (x : Row) : flip (flip x) = x := by simp [flip]

theorem total_flip (f : Mass) : total full (f ∘ flip) = total full f := by
  simp only [full, total, pick, Function.comp_apply, flip, Bool.not_false, Bool.not_true]
  ac_rfl

theorem total_rot (f : Mass) : total full (f ∘ rot) = total full f := by
  simp only [full, total, pick, Function.comp_apply, rot]
  ac_rfl

/-- Each requested coordinate of the transformed row is a single read,
possibly with exchanged branches. -/
structure Relabel (f : Row → Row) : Prop where
  sums : ∀ w : Mass, total full (w ∘ f) = total full w
  bits : ∀ i, ∃ j, (∀ x, (f x).get i = x.get j) ∨ (∀ x, (f x).get i = !(x.get j))

theorem Relabel.tree {f : Row → Row} (F : Relabel f) (t : Tree) (e : t.Event) :
    ∃ (s : Tree) (d : s.Event), ∀ x, s.vote d x = t.vote e (f x) ∧ s.reads x = t.reads (f x) := by
  induction t with
  | stop => exact ⟨.stop, e, fun _ => ⟨rfl, rfl⟩⟩
  | read i l r il ir =>
    obtain ⟨u,a,hu⟩ := il e.1
    obtain ⟨v,b,hv⟩ := ir e.2
    obtain ⟨j,hj|hj⟩ := F.bits i
    · refine ⟨.read j u v,(a,b),fun x => ?_⟩
      cases h : x.get j <;> simp [Tree.vote, Tree.reads, hj, h, (hu x).1,
        (hu x).2, (hv x).1, (hv x).2]
    · refine ⟨.read j v u,(b,a),fun x => ?_⟩
      cases h : x.get j <;> simp [Tree.vote, Tree.reads, hj, h, (hu x).1,
        (hu x).2, (hv x).1, (hv x).2]

theorem Good.pull {m n : Mass} (G : Good z m n) {f g : Row → Row}
    (F : Relabel f) (inv : ∀ x, g (f x) = x) : Good z (m ∘ g) (n ∘ g) := by
  intro t e
  obtain ⟨s,d,hs⟩ := F.tree t e
  rw [← sub_nonpos, ← Tree.score_total, ← F.sums]
  have eq : t.score z (m ∘ g) (n ∘ g) e ∘ f = s.score z m n d := by
    funext x
    simp only [Function.comp_apply, Tree.score, inv, (hs x).1, (hs x).2]
  rw [eq, Tree.score_total]
  exact sub_nonpos.mpr (G s d)

theorem flip_relabel : Relabel flip where
  sums := total_flip
  bits i := ⟨i, Or.inr (fun x => by cases i <;> rfl)⟩

theorem rot_relabel : Relabel rot where
  sums := total_rot
  bits i := by
    cases i
    · exact ⟨.a, Or.inl fun _ => rfl⟩
    · exact ⟨.c, Or.inl fun _ => rfl⟩
    · exact ⟨.d, Or.inl fun _ => rfl⟩
    · exact ⟨.b, Or.inl fun _ => rfl⟩


theorem Good.scale {m n : Mass} (G : Good z m n) {r : ℝ} (hr : 0 ≤ r) :
    Good z (fun x => r * m x) (fun x => r * n x) := by
  intro t e
  rw [← sub_nonpos, ← Tree.score_total]
  have eq : t.score z (fun x => r * m x) (fun x => r * n x) e =
      fun x => r * t.score z m n e x := by
    funext x
    unfold Tree.score
    cases t.vote e x <;> simp <;> ring
  rw [eq, total_scale, Tree.score_total]
  exact mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr (G t e))

def layers (w : Nat → ℝ) (y : Bool) : Mass := fun x =>
  if gate x == y then w (level x) else 0

theorem layers_flip (w : Nat → ℝ) (y : Bool) :
    layers w y ∘ flip = layers w (!y) := by
  funext x
  simp only [layers, Function.comp_apply, flip_gate, flip_level]
  cases gate x <;> cases y <;> rfl

theorem layer_mass (w : Nat → ℝ) (y : Bool) :
    total full (layers w y) = w 0 + 3*w 1 + 3*w 2 + w 3 := by
  suffices h : total full (layers w false) = w 0 + 3*w 1 + 3*w 2 + w 3 by
    cases y
    · exact h
    · rw [← total_flip, layers_flip]; exact h
  change
    (((w 3 + w 2) + (w 2 + w 1)) + ((w 2 + w 1) + (w 1 + 0))) +
    (((w 0 + 0) + (0 + 0)) + ((0 + 0) + (0 + 0))) = _
  ring

def normalizer (z : ℝ) := 18 + 6*z

theorem normalizer_pos (h : Root z) : 0 < normalizer z := by
  unfold normalizer
  linarith [h.pos]

def μ (z : ℝ) (y : Bool) : Mass := fun x => (normalizer z)⁻¹ * raw z y x

theorem law (h : Root z) (y : Bool) : Law y (μ z y) where
  nonneg x := mul_nonneg (inv_pos.mpr (normalizer_pos h)).le (raw_nonneg h y x)
  one := by
    have hs : total full (raw z y) = normalizer z := by
      change total full (layers (weight z) y) = _
      rw [layer_mass]
      simp only [weight, normalizer]
      ring
    unfold μ
    rw [total_scale, hs, inv_mul_cancel (normalizer_pos h).ne']
  support x hx := by simp [μ, raw, hx]

theorem attainable (h : Root z) : Floor z (μ z false) (μ z true) := by
  apply (floor_iff h.pos ((law h false).one.trans (law h true).one.symm)).mpr
  have F := (raw_bound h).pull flip_relabel flip_flip
  change Good z (layers (weight z) false ∘ flip) (layers (weight z) true ∘ flip) at F
  rw [layers_flip, layers_flip] at F
  have hp := (inv_pos.mpr (normalizer_pos h)).le
  exact ⟨(raw_bound h).scale hp, F.scale hp⟩

#print axioms certificate
#print axioms Bellman.bound
#print axioms floor_iff
#print axioms attainable

/-! ## Upper bound by cyclic and complement averaging -/


theorem Good.add {m n u v : Mass} (H : Good z m n) (K : Good z u v) :
    Good z (m + u) (n + v) := by
  intro t e
  rw [← sub_nonpos, ← Tree.score_total]
  have eq : t.score z (m + u) (n + v) e =
      fun x => t.score z m n e x + t.score z u v e x := by
    funext x
    unfold Tree.score
    cases t.vote e x <;> simp <;> ring
  rw [eq, total_add, Tree.score_total, Tree.score_total]
  exact add_nonpos (sub_nonpos.mpr (H t e)) (sub_nonpos.mpr (K t e))

/-- Sum the three cyclic permutations. No division is needed for homogeneous bounds. -/
def cyclic (m : Mass) : Mass := m + m ∘ rot + m ∘ rot ∘ rot

theorem Good.cyclic_sum {m n : Mass} (H : Good z m n) :
    Good z (cyclic m) (cyclic n) := by
  have H₂ := H.pull (g := rot ∘ rot) rot_relabel (fun _ => rfl)
  have H₁ := H₂.pull (g := rot ∘ rot) rot_relabel (fun _ => rfl)
  exact (H.add H₁).add H₂

theorem total_cyclic (u : Mass) : total full (cyclic u) = 3 * total full u := by
  unfold cyclic
  change total full (fun x => (u x + (u ∘ rot) x) + ((u ∘ rot) ∘ rot) x) = _
  rw [total_add, total_add, total_rot, total_rot, total_rot]
  ring

theorem rot_gate (x : Row) : gate (rot x) = gate x := by
  rcases x with ⟨_|_,_|_,_|_,_|_⟩ <;> rfl

def representatives : Nat → Row
  | 0 => ⟨true,false,false,false⟩
  | 1 => ⟨false,false,true,true⟩
  | 2 => ⟨false,false,false,true⟩
  | _ => ⟨false,false,false,false⟩

/-- On the zero side the cyclic orbits are exactly the agreement levels. -/
theorem orbit_layers (m : Mass) (hs : ∀ x, gate x = true → m x = 0) :
    cyclic m = layers (cyclic m ∘ representatives) false := by
  have hr (x : Row) : cyclic m x = cyclic m (rot x) := by
    change m x + m (rot x) + m (rot (rot x)) = m (rot x) + m (rot (rot x)) + m x
    ring
  funext x
  by_cases h : gate x = true
  · simp [cyclic, layers, h, hs x h, hs (rot x) ((rot_gate x).trans h),
      hs (rot (rot x)) ((rot_gate (rot x)).trans ((rot_gate x).trans h))]
  · have hc : ∀ y, gate y ≠ true → cyclic m y = cyclic m (representatives (level y)) := by
      rintro ⟨a,b,c,d⟩ hy
      cases a <;> cases b <;> cases c <;> cases d <;>
        first | exact (hy rfl).elim | rfl | exact hr _ | exact (hr _).trans (hr _)
    have hf : gate x = false := by
      cases g : gate x
      · rfl
      · exact (h g).elim
    simpa [layers, hf] using hc x h

/-- Reduction of *arbitrary* feasible laws to four nonnegative per-row weights.
The resulting measure has total mass six. -/
theorem symmetrize {m n : Mass} (M : Law false m) (N : Law true n)
    (H : Good z m n) (K : Good z n m) :
    ∃ w : Nat → ℝ, (∀ k, 0 ≤ w k) ∧ w 0 + 3*w 1 + 3*w 2 + w 3 = 6 ∧
      Good z (layers w false) (layers w true) := by
  let u := m + n ∘ flip
  have hu (x : Row) : 0 ≤ u x := add_nonneg (M.nonneg x) (N.nonneg _)
  have hs (x : Row) (hx : gate x = true) : u x = 0 := by
    have h₀ : gate x ≠ false := by simp [hx]
    have h₁ : gate (flip x) ≠ true := by simp [flip_gate, hx]
    change m x + n (flip x) = 0
    rw [M.support x h₀, N.support _ h₁, add_zero]
  have hmass : total full u = 2 := by
    change total full (fun x => m x + (n ∘ flip) x) = 2
    rw [total_add, total_flip, M.one, N.one]
    norm_num
  have E : n + m ∘ flip = u ∘ flip := by
    funext x
    simp [u, flip_flip, add_comm]
  have G := H.add (K.pull flip_relabel flip_flip)
  rw [E] at G
  have R : Good z (cyclic u) (cyclic u ∘ flip) := G.cyclic_sum
  have L := orbit_layers u hs
  refine ⟨cyclic u ∘ representatives, fun _ =>
    add_nonneg (add_nonneg (hu _) (hu _)) (hu _), ?_, ?_⟩
  · rw [← layer_mass _ false, ← L, total_cyclic, hmass]
    norm_num
  · rw [L, layers_flip] at R
    exact R


/-! ## Three necessary inequalities

A marked tree specifies one event. The events below need not compute the gate.
The moment formula keeps the per-row multiplicities visible.
-/

structure Test where
  tree : Tree
  event : tree.Event

namespace Test

def yes : Test := ⟨.stop, true⟩
def no : Test := ⟨.stop, false⟩
def ask (i : Bit) (l r : Test) : Test :=
  ⟨.read i l.tree r.tree, (l.event,r.event)⟩
def zero (i : Bit) := ask i yes no

def first := ask .b yes (ask .c (zero .a) (zero .d))
def second := ask .b (ask .c (ask .d yes (zero .a)) (zero .a))
  (ask .c (zero .a) (zero .d))
def third := ask .a yes (ask .b (ask .c (zero .d) no) no)

def mark (s : Test) (x : Row) : ℝ :=
  if s.tree.vote s.event x then 1 else 0

def depth (s : Test) (x : Row) : ℝ := s.tree.reads x

theorem mark_ask (i : Bit) (l r : Test) (x : Row) :
    (ask i l r).mark x = if x.get i then r.mark x else l.mark x := by
  unfold mark ask
  rw [Tree.vote]
  cases x.get i <;> rfl

theorem depth_ask (i : Bit) (l r : Test) (x : Row) :
    (ask i l r).depth x = (if x.get i then r.depth x else l.depth x) + 1 := by
  unfold depth ask
  rw [Tree.reads]
  cases x.get i <;> simp

theorem mark_yes (x) : yes.mark x = 1 := rfl
theorem mark_no (x) : no.mark x = 0 := rfl
theorem depth_yes (x) : yes.depth x = 0 := by simp [depth, yes, Tree.reads]
theorem depth_no (x) : no.depth x = 0 := by simp [depth, no, Tree.reads]

end Test

def moment (w : Nat → ℝ) (f : Mass) : ℝ :=
  w 0 * f ⟨true,false,false,false⟩ +
  w 1 * (f ⟨false,false,true,true⟩ + f ⟨false,true,false,true⟩ + f ⟨false,true,true,false⟩) +
  w 2 * (f ⟨false,false,false,true⟩ + f ⟨false,false,true,false⟩ + f ⟨false,true,false,false⟩) +
  w 3 * f ⟨false,false,false,false⟩

theorem moment_zero (w : Nat → ℝ) (f : Mass) :
    total full (fun x => layers w false x * f x) = moment w f := by
  simp only [total, full, pick]
  norm_num [layers, gate, level, Bool.toNat, moment]
  ring

theorem moment_one (w : Nat → ℝ) (f : Mass) :
    total full (fun x => layers w true x * f x) = moment w (f ∘ flip) := by
  rw [← total_flip, ← moment_zero]
  congr 1
  funext x
  exact congrArg (fun r => r * f (flip x)) (congrFun (layers_flip w true) x)

theorem test_bound {w : Nat → ℝ} (H : Good z (layers w false) (layers w true))
    (s : Test) :
    z * (moment w s.mark - moment w (s.mark ∘ flip)) ≤ moment w s.depth := by
  rw [← moment_zero, ← moment_one, ← moment_zero, ← total_sub]
  have E : (fun x => layers w false x * s.mark x - layers w true x * s.mark x) =
      (fun x => if s.tree.vote s.event x then layers w false x - layers w true x else 0) := by
    funext x
    unfold Test.mark
    cases s.tree.vote s.event x <;> simp
  rw [E]
  exact H s.tree s.event

/-- The rows of the cost and signed event matrices, in agreement order 0 to 3. -/
theorem necessary {w : Nat → ℝ} (H : Good z (layers w false) (layers w true)) :
    z * (w 0 + w 1 + w 2 + w 3) ≤ w 0 + 7*w 1 + 5*w 2 + w 3 ∧
    z * (w 0 + 3*w 1 + 2*w 2 + w 3) ≤ 3*w 0 + 9*w 1 + 10*w 2 + 3*w 3 ∧
    z * (3*w 1 + 3*w 2 + w 3) ≤ 4*w 0 + 3*w 1 + 3*w 2 + w 3 := by
  have A := test_bound H Test.first
  have B := test_bound H Test.second
  have C := test_bound H Test.third
  norm_num [moment, Test.first, Test.second, Test.third, Test.zero, Test.mark_ask,
    Test.depth_ask, Test.mark_yes, Test.mark_no, Test.depth_yes, Test.depth_no,
    Four.get, flip] at A B C
  exact ⟨by linarith only [A], by linarith only [B], by linarith only [C]⟩


/-! ## Dual certificate and sharpness -/

/-- Algebraic dual argument independent of the tree representation. -/
theorem dual (h : Root z) {r a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (mass : 0 < a + 3*b + 3*c + d)
    (first : r * (a + b + c + d) ≤ a + 7*b + 5*c + d)
    (second : r * (a + 3*b + 2*c + d) ≤ 3*a + 9*b + 10*c + 3*d)
    (third : r * (3*b + 3*c + d) ≤ 4*a + 3*b + 3*c + d) : r ≤ z := by
  by_contra! hr
  let A := -27 + 3*z^2
  let B := 25 + 2*z - 3*z^2
  let C := -12 - 2*z + 2*z^2
  obtain ⟨l,u,s,t⟩ := h.bounds
  have hA : 0 < A := by dsimp only [A]; linarith only [s]
  have hB : 0 < B := by dsimp only [B]; linarith only [l,t]
  have hC : 0 < C := by dsimp only [C]; linarith only [u,s]
  have f := (mul_lt_mul_of_pos_right hr (by linarith only [ha,hb,hc,hd,mass] :
    0 < a + b + c + d)).trans_le first
  have g := (mul_le_mul_of_nonneg_right hr.le (by linarith only [ha,hb,hc,hd] :
    0 ≤ a + 3*b + 2*c + d)).trans second
  have j := (mul_le_mul_of_nonneg_right hr.le (by linarith only [hb,hc,hd] :
    0 ≤ 3*b + 3*c + d)).trans third
  have pos := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hA (sub_pos.mpr f))
      (mul_nonneg hB.le (sub_nonneg.mpr g))) (mul_nonneg hC.le (sub_nonneg.mpr j))
  have identity :
      A * (a + 7*b + 5*c + d - z * (a + b + c + d)) +
      B * (3*a + 9*b + 10*c + 3*d - z * (a + 3*b + 2*c + d)) +
      C * (4*a + 3*b + 3*c + d - z * (3*b + 3*c + d)) =
      -(poly z) * c - (3 + z) * C * d := by
    dsimp only [A, B, C, poly]
    ring
  rw [identity, h.eq, neg_zero, zero_mul] at pos
  have nonneg := mul_nonneg (mul_nonneg (by linarith only [h.pos] : 0 ≤ 3 + z) hC.le) hd
  exact (not_lt.mpr (sub_nonpos.mpr nonneg)) pos

theorem upper (h : Root z) {r : ℝ} {m n : Mass} (M : Law false m) (N : Law true n)
    (F : Floor r m n) : r ≤ z := by
  by_cases hr : 0 < r
  · obtain ⟨H,K⟩ := (floor_iff hr (M.one.trans N.one.symm)).mp F
    obtain ⟨w, hw, hw6, G⟩ := symmetrize M N H K
    obtain ⟨f,g,j⟩ := necessary G
    exact dual h (hw 0) (hw 1) (hw 2) (hw 3) (by rw [hw6]; norm_num) f g j
  · exact (le_of_not_gt hr).trans h.pos.le

/-- Constants realized simultaneously on both output sides by some pair of laws. -/
def feasible : Set ℝ :=
  {r | ∃ m n : Mass, Law false m ∧ Law true n ∧ Floor r m n}

theorem sharp (h : Root z) : IsGreatest feasible z := by
  refine ⟨⟨μ z false, μ z true, law h false, law h true, attainable h⟩, ?_⟩
  rintro r ⟨m,n,M,N,F⟩
  exact upper h M N F

theorem unique_root {s : ℝ} (h : Root z) (k : Root s) : z = s :=
  (sharp h).unique (sharp k)

/-- No supplied root or symmetry assumption. -/
theorem gate_floor : ∃ z : ℝ, Root z ∧ IsGreatest feasible z := by
  obtain ⟨x,hx⟩ := exists_root
  exact ⟨x,hx,sharp hx⟩

#print axioms symmetrize
#print axioms necessary
#print axioms upper
#print axioms sharp
#print axioms unique_root
#print axioms gate_floor

end GateFloor
