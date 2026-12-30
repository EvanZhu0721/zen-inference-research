import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct query complexity of B ∧ (¬A ∨ X)

Queries are ordinary bit reads. A cache charges each bit once per path.
First we compare finite trees path by path, before assigning probabilities
or prices. Then we minimize over the two possible orders for each root.
-/

namespace TwoDirect

inductive Bit where
  | X | A | B
  deriving DecidableEq

open Bit

/-- Coordinates in the order X, A, B. All eight inputs are legal. -/
abbrev Input := Bool × Bool × Bool

def value (i : Input) : Bit → Bool
  | X => i.1
  | A => i.2.1
  | B => i.2.2

def flip (i : Input) : Bit → Input
  | X => (!i.1, i.2.1, i.2.2)
  | A => (i.1, !i.2.1, i.2.2)
  | B => (i.1, i.2.1, !i.2.2)

def F (i : Input) : Bool := i.2.2 && (!i.2.1 || i.1)

/-- Finite by construction. The two children answer false and true, respectively. -/
inductive Tree where
  | leaf (answer : Bool)
  | ask (bit : Bit) (lo hi : Tree)

open Tree

def Tree.eval : Tree → Input → Bool
  | leaf o, _ => o
  | ask k l r, i => if value i k then r.eval i else l.eval i

/-- Whether the visited path contains this query, even if it occurs repeatedly. -/
def Tree.reads : Tree → Input → Bit → Bool
  | leaf _, _, _ => false
  | ask q l r, i, k =>
      decide (q = k) || (if value i q then r.reads i k else l.reads i k)

def Correct (t : Tree) : Prop := ∀ i, t.eval i = F i

def First (q : Bit) (t : Tree) : Prop := ∃ l r, t = ask q l r

theorem unread_flip (t : Tree) (i : Input) (k : Bit)
    (h : t.reads i k = false) : t.eval i = t.eval (flip i k) := by
  induction t with
  | leaf => rfl
  | ask q l r ihl ihr =>
    have ne : q ≠ k := by
      intro e
      simp [Tree.reads, e] at h
    have same : value (flip i k) q = value i q := by
      cases k <;> cases q <;> first | rfl | exact (ne rfl).elim
    simp only [Tree.eval, same]
    cases v : value i q
    · simp [Tree.reads, ne, v] at h
      exact ihl h
    · simp [Tree.reads, ne, v] at h
      exact ihr h

theorem sensitive_read {t : Tree} (ht : Correct t) (i : Input) (k : Bit)
    (h : F i ≠ F (flip i k)) : t.reads i k = true := by
  cases e : t.reads i k with
  | true => rfl
  | false => exact (h ((ht i).symm.trans ((unread_flip t i k e).trans (ht _)))).elim

theorem has_first {t : Tree} (ht : Correct t) : ∃ q, First q t := by
  cases t with
  | ask q l r => exact ⟨q, l, r, rfl⟩
  | leaf o =>
    have e := (ht (false,false,false)).symm.trans (ht (false,false,true))
    exact (Bool.false_ne_true e).elim

/-- The branch where the residual formula depends on both other bits. -/
def hard : Bit → Bool
  | X => false
  | A | B => true

theorem hard_nonconstant (q : Bit) :
    ∃ i j, value i q = hard q ∧ value j q = hard q ∧ F i ≠ F j := by
  cases q with
  | X => exact ⟨(false,true,true), (false,false,true), rfl, rfl, by decide⟩
  | A => exact ⟨(false,true,true), (true,true,true), rfl, rfl, by decide⟩
  | B => exact ⟨(false,true,true), (false,false,true), rfl, rfl, by decide⟩

/-- On the hard branch, some *one* other bit is read on every input there.
Repeated tests of the known bit have a fixed answer and can be followed
until the first fresh query. A leaf there would be incorrect. -/
theorem common_read (q r s : Bit) (cover : ∀ k : Bit, k = q ∨ k = r ∨ k = s)
    (t : Tree) (ht : ∀ i, value i q = hard q → t.eval i = F i) :
    (∀ i, value i q = hard q → t.reads i r = true) ∨
    (∀ i, value i q = hard q → t.reads i s = true) := by
  induction t with
  | leaf o =>
    obtain ⟨i,j,hi,hj,d⟩ := hard_nonconstant q
    exact (d ((ht i hi).symm.trans (ht j hj))).elim
  | ask k l u ihl ihu =>
    rcases cover k with e | e | e
    · subst k
      cases v : hard q with
      | false =>
        have step := ihl (fun i hi => by simpa [Tree.eval, hi, v] using ht i hi)
        rw [← v]
        rcases step with h | h
        · left; intro i hi; simp [Tree.reads, hi, v, h i hi]
        · right; intro i hi; simp [Tree.reads, hi, v, h i hi]
      | true =>
        have step := ihu (fun i hi => by simpa [Tree.eval, hi, v] using ht i hi)
        rw [← v]
        rcases step with h | h
        · left; intro i hi; simp [Tree.reads, hi, v, h i hi]
        · right; intro i hi; simp [Tree.reads, hi, v, h i hi]
    · left; intro i _; simp [Tree.reads, e]
    · right; intro i _; simp [Tree.reads, e]

/-- The side parameter selects the next bit on the hard branch. -/
def nextBit : Bit → Bool → Bit
  | X, false => A
  | X, true  => B
  | A, false => X
  | A, true  => B
  | B, false => X
  | B, true  => A

def readBit (q : Bit) : Tree := ask q (leaf false) (leaf true)

def readNotA : Tree := ask A (leaf true) (leaf false)

/-- Each row gives a concrete short-circuit tree, including its easy branch. -/
def plan : Bit → Bool → Tree
  | X, false => ask X (ask A (readBit B) (leaf false)) (readBit B)
  | X, true  => ask X (ask B (leaf false) readNotA) (readBit B)
  | A, false => ask A (readBit B) (ask X (leaf false) (readBit B))
  | A, true  => ask A (readBit B) (ask B (leaf false) (readBit X))
  | B, false => ask B (leaf false) (ask X readNotA (leaf true))
  | B, true  => ask B (leaf false) (ask A (leaf true) (readBit X))

theorem plan_first (q : Bit) (s : Bool) : First q (plan q s) := by
  cases q <;> cases s <;> exact ⟨_, _, rfl⟩

theorem plan_correct (q : Bit) (s : Bool) : Correct (plan q s) := by
  rintro ⟨x,a,b⟩
  cases q <;> revert s x a b <;> decide

/-- Every read by the candidate is the root, the common query, or
a query whose answer can change F on this particular input. -/
theorem plan_reads (q : Bit) (s : Bool) (i : Input) (k : Bit)
    (h : (plan q s).reads i k = true) :
    k = q ∨ (value i q = hard q ∧ k = nextBit q s) ∨ F i ≠ F (flip i k) := by
  rcases i with ⟨x,a,b⟩
  cases q <;> cases k <;> revert s x a b <;> decide

def Included (u t : Tree) : Prop :=
  ∀ i k, u.reads i k = true → t.reads i k = true

/-- The choice of candidate is uniform in the input, prices and prior. -/
theorem plan_dominates {q : Bit} {t : Tree} (ht : Correct t) (hq : First q t) :
    ∃ s, Included (plan q s) t := by
  have cover : ∀ k : Bit, k = q ∨ k = nextBit q false ∨ k = nextBit q true := by
    intro k
    cases q <;> cases k <;> decide
  have second : ∃ s, ∀ i, value i q = hard q → t.reads i (nextBit q s) = true := by
    rcases common_read q _ _ cover t (fun i _ => ht i) with l | r
    · exact ⟨false, l⟩
    · exact ⟨true, r⟩
  obtain ⟨s, hs⟩ := second
  refine ⟨s, ?_⟩
  intro i k read
  rcases plan_reads q s i k read with e | ⟨hi,e⟩ | sens
  · obtain ⟨l,r,rfl⟩ := hq
    simp [Tree.reads, e]
  · rw [e]
    exact hs i hi
  · exact sensitive_read ht i k sens

noncomputable section

/-- Prices of X, A, B. -/
structure Prices where
  c : ℝ
  a : ℝ
  b : ℝ

def Prices.Nonnegative (w : Prices) : Prop := 0 ≤ w.c ∧ 0 ≤ w.a ∧ 0 ≤ w.b

/-- Independent Bernoulli parameters in coordinate order. -/
structure Prior where
  p : ℝ
  α : ℝ
  β : ℝ

def Prior.Valid (π : Prior) : Prop :=
  π.p ∈ Set.Icc (0 : ℝ) 1 ∧ π.α ∈ Set.Icc (0 : ℝ) 1 ∧ π.β ∈ Set.Icc (0 : ℝ) 1

def charge (d : ℝ) (read : Bool) : ℝ := if read then d else 0

def cost (w : Prices) (t : Tree) (i : Input) : ℝ :=
  charge w.c (t.reads i X) + charge w.a (t.reads i A) + charge w.b (t.reads i B)

theorem charge_mono {d : ℝ} (hd : 0 ≤ d) {a b : Bool} (h : a = true → b = true) :
    charge d a ≤ charge d b := by
  cases a <;> cases b <;> simp_all [charge]

theorem cost_mono {w : Prices} (hw : w.Nonnegative) {t u : Tree}
    (h : Included u t) (i : Input) : cost w u i ≤ cost w t i :=
  add_le_add (add_le_add (charge_mono hw.1 (h i X)) (charge_mono hw.2.1 (h i A)))
    (charge_mono hw.2.2 (h i B))

def avg (p : ℝ) (f : Bool → ℝ) : ℝ := (1-p) * f false + p * f true

def mean (π : Prior) (f : Input → ℝ) : ℝ :=
  avg π.p fun x => avg π.α fun a => avg π.β fun b => f (x,a,b)

def expected (π : Prior) (w : Prices) (t : Tree) : ℝ := mean π (cost w t)

theorem avg_mono {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {f g : Bool → ℝ} (h : ∀ i, f i ≤ g i) : avg p f ≤ avg p g :=
  add_le_add (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (h true) hp.1)

theorem mean_mono {π : Prior} (hπ : π.Valid) {f g : Input → ℝ}
    (h : ∀ i, f i ≤ g i) : mean π f ≤ mean π g :=
  avg_mono hπ.1 fun x => avg_mono hπ.2.1 fun a => avg_mono hπ.2.2 fun b => h (x,a,b)

theorem expected_mono {π : Prior} (hπ : π.Valid) {w : Prices} (hw : w.Nonnegative)
    {t u : Tree} (h : Included u t) : expected π w u ≤ expected π w t :=
  mean_mono hπ (cost_mono hw h)

/-- Closed forms, with no optimality built into the cost semantics. -/
def orderCost (π : Prior) (w : Prices) : Bit → Bool → ℝ
  | X, false => w.c + (1-π.p) * (w.a + (1-π.α)*w.b) + π.p*w.b
  | X, true  => w.c + (1-π.p) * (w.b + π.β*w.a) + π.p*w.b
  | A, false => w.a + (1-π.α)*w.b + π.α * (w.c + π.p*w.b)
  | A, true  => w.a + (1-π.α)*w.b + π.α * (w.b + π.β*w.c)
  | B, false => w.b + π.β * (w.c + (1-π.p)*w.a)
  | B, true  => w.b + π.β * (w.a + π.α*w.c)

theorem plan_cost (π : Prior) (w : Prices) (q : Bit) (s : Bool) :
    expected π w (plan q s) = orderCost π w q s := by
  cases q <;> cases s <;>
    simp [expected, mean, avg, cost, charge, plan, readBit, readNotA, Tree.reads,
      value, orderCost] <;> ring

def firstCosts (π : Prior) (w : Prices) (q : Bit) : Set ℝ :=
  {z | ∃ t, Correct t ∧ First q t ∧ expected π w t = z}

def directCosts (π : Prior) (w : Prices) : Set ℝ :=
  {z | ∃ t, Correct t ∧ expected π w t = z}

def rootBest (π : Prior) (w : Prices) (q : Bit) : ℝ :=
  min (orderCost π w q false) (orderCost π w q true)

def best (π : Prior) (w : Prices) : ℝ :=
  min (rootBest π w X) (min (rootBest π w A) (rootBest π w B))

theorem first_optimal {π : Prior} (hπ : π.Valid) {w : Prices}
    (hw : w.Nonnegative) (q : Bit) :
    IsLeast (firstCosts π w q) (rootBest π w q) := by
  constructor
  · have member (s : Bool) : orderCost π w q s ∈ firstCosts π w q :=
      ⟨plan q s, plan_correct q s, plan_first q s, plan_cost π w q s⟩
    unfold rootBest
    rcases min_choice (orderCost π w q false) (orderCost π w q true) with h | h
    · rw [h]; exact member false
    · rw [h]; exact member true
  · rintro z ⟨t,ht,hq,rfl⟩
    obtain ⟨s,inc⟩ := plan_dominates ht hq
    apply le_trans _ (expected_mono hπ hw inc)
    rw [plan_cost]
    cases s
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem direct_optimal {π : Prior} (hπ : π.Valid) {w : Prices}
    (hw : w.Nonnegative) : IsLeast (directCosts π w) (best π w) := by
  constructor
  · have member (q : Bit) : rootBest π w q ∈ directCosts π w := by
      obtain ⟨t,ht,_,e⟩ := (first_optimal hπ hw q).1
      exact ⟨t,ht,e⟩
    have choose {u v : ℝ} (hu : u ∈ directCosts π w) (hv : v ∈ directCosts π w) :
        min u v ∈ directCosts π w := by
      rcases min_choice u v with h | h
      · exact h.symm ▸ hu
      · exact h.symm ▸ hv
    exact choose (member X) (choose (member A) (member B))
  · rintro z ⟨t,ht,rfl⟩
    obtain ⟨q,hq⟩ := has_first ht
    have h : rootBest π w q ≤ expected π w t := (first_optimal hπ hw q).2 ⟨t,ht,hq,rfl⟩
    refine le_trans ?_ h
    unfold best
    cases q
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)

/-! ## The prices in §3 -/

def iid (p ε : ℝ) : Prior := ⟨p, ε, ε⟩

def Q (p c : ℝ) : ℝ := c / (p * (1-p))

def posted (p ε c : ℝ) : Prices := ⟨c, (1-p) * Q p c, Q p c / ε⟩

/-- The excess over b in the three root-constrained problems. -/
def excess (ε : ℝ) (w : Prices) : Bit → ℝ
  | X => 0
  | A => ε*w.c
  | B => ε*w.a

section Posted

variable {p ε c : ℝ}

theorem iid_valid (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1) : (iid p ε).Valid :=
  ⟨⟨hp.1.le, hp.2.le⟩, ⟨he.1.le, he.2.le⟩, ⟨he.1.le, he.2.le⟩⟩

theorem posted_positive (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) :
    0 < (posted p ε c).c ∧ 0 < (posted p ε c).a ∧ 0 < (posted p ε c).b := by
  have hq : 0 < Q p c := div_pos hc (mul_pos hp.1 (sub_pos.mpr hp.2))
  exact ⟨hc, mul_pos (sub_pos.mpr hp.2) hq, div_pos hq he.1⟩

theorem posted_nonnegative (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) : (posted p ε c).Nonnegative := by
  obtain ⟨h₁,h₂,h₃⟩ := posted_positive hp he hc
  exact ⟨h₁.le,h₂.le,h₃.le⟩

theorem posted_identities (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    (posted p ε c).c = p * (posted p ε c).a ∧
    (posted p ε c).a = (1-p) * ε * (posted p ε c).b := by
  have pn := hp.1.ne'
  have np := (sub_pos.mpr hp.2).ne'
  have en := he.1.ne'
  constructor
  · change c = p * ((1-p) * (c / (p * (1-p))))
    field_simp [pn, np]
    ring
  · change (1-p) * Q p c = (1-p) * ε * (Q p c / ε)
    field_simp [en]
    ring

/-- These two price identities suffice for the three attainable values. -/
theorem calibrated_cost (p ε : ℝ) (w : Prices)
    (ha : w.c = p * w.a) (hb : w.a = (1-p) * ε * w.b) (q : Bit) :
    orderCost (iid p ε) w q false = w.b + excess ε w q := by
  cases q <;> simp only [orderCost, iid, excess, ha, hb] <;> ring

theorem posted_attainment (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) (q : Bit) :
    expected (iid p ε) (posted p ε c) (plan q false) =
      (posted p ε c).b + excess ε (posted p ε c) q := by
  obtain ⟨ha,hb⟩ := posted_identities hp he c
  rw [plan_cost, calibrated_cost p ε _ ha hb]

theorem posted_order_strict (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) (q : Bit) :
    orderCost (iid p ε) (posted p ε c) q false <
      orderCost (iid p ε) (posted p ε c) q true := by
  obtain ⟨h₁,h₂,_⟩ := posted_positive hp he hc
  obtain ⟨ha,hb⟩ := posted_identities hp he c
  have ca : (posted p ε c).c < (posted p ε c).a := by
    rw [ha]
    exact mul_lt_of_lt_one_left h₂ hp.2
  have eca := lt_trans (mul_lt_of_lt_one_left h₁ he.2) ca
  have eec := mul_pos he.1 (mul_pos he.1 h₁)
  rw [calibrated_cost p ε _ ha hb]
  cases q <;> simp only [orderCost, iid, excess]
  · linarith only [h₁, mul_pos (sub_pos.mpr hp.2) (mul_pos he.1 h₂)]
  · linarith only [eca, eec]
  · linarith only [eec]

theorem posted_first (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) (q : Bit) :
    IsLeast (firstCosts (iid p ε) (posted p ε c) q)
      ((posted p ε c).b + excess ε (posted p ε c) q) := by
  have h := first_optimal (iid_valid hp he) (posted_nonnegative hp he hc) q
  obtain ⟨ha,hb⟩ := posted_identities hp he c
  rw [rootBest, min_eq_left (posted_order_strict hp he hc q).le,
    calibrated_cost p ε _ ha hb] at h
  exact h

theorem positive_excess (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) {q : Bit} (h : q ≠ X) : 0 < excess ε (posted p ε c) q := by
  have ha := (posted_positive hp he hc).2.1
  cases q
  · exact (h rfl).elim
  · exact mul_pos he.1 hc
  · exact mul_pos he.1 ha

/-- The explicit X-first witness reads B immediately on one, and on zero
reads A followed by B only if A is false. -/
theorem posted_witness (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    Correct (plan X false) ∧ First X (plan X false) ∧
    expected (iid p ε) (posted p ε c) (plan X false) = (posted p ε c).b :=
  ⟨plan_correct X false, plan_first X false,
    by simpa only [excess, add_zero] using posted_attainment hp he c X⟩

theorem posted_direct (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) :
    IsLeast (directCosts (iid p ε) (posted p ε c)) (posted p ε c).b := by
  constructor
  · obtain ⟨ht,_,e⟩ := posted_witness hp he c
    exact ⟨_,ht,e⟩
  · rintro z ⟨t,ht,rfl⟩
    obtain ⟨q,hq⟩ := has_first ht
    have h := (posted_first hp he hc q).2
      (show expected (iid p ε) (posted p ε c) t ∈
        firstCosts (iid p ε) (posted p ε c) q from ⟨t,ht,hq,rfl⟩)
    refine le_trans (le_add_of_nonneg_right ?_) h
    by_cases e : q = X
    · rw [e]; exact le_rfl
    · exact (positive_excess hp he hc e).le

theorem optimal_starts_X (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) {t : Tree} (ht : Correct t)
    (h : expected (iid p ε) (posted p ε c) t ≤ (posted p ε c).b) : First X t := by
  obtain ⟨q,hq⟩ := has_first ht
  by_cases e : q = X
  · exact e ▸ hq
  · have lb : (posted p ε c).b + excess ε (posted p ε c) q ≤
        expected (iid p ε) (posted p ε c) t :=
      (posted_first hp he hc q).2 ⟨t,ht,hq,rfl⟩
    exact (not_lt_of_ge (lb.trans h) (lt_add_of_pos_right _ (positive_excess hp he hc e))).elim

end Posted

/-! ## Stress test for the independence assumption

Give A different biases on the two X fibers. Their weighted average stays
at ε, and B remains an independent Bernoulli(ε) bit. -/

def coupled (p ε δ : ℝ) (f : Input → ℝ) : ℝ :=
  (1-p) * mean ⟨0, ε+p*δ, ε⟩ f + p * mean ⟨1, ε-(1-p)*δ, ε⟩ f

theorem coupled_marginals (p ε δ : ℝ) :
    (∀ g : Bool → ℝ, coupled p ε δ (fun i => g i.1) = avg p g) ∧
    (∀ g : Bool → Bool → ℝ, coupled p ε δ (fun i => g i.2.1 i.2.2) =
      avg ε (fun a => avg ε (g a))) := by
  constructor <;> intro g <;> simp only [coupled, mean, avg] <;> ring

def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

theorem coupled_point (p ε δ : ℝ) (i : Input) :
    coupled p ε δ (fun j => if j = i then 1 else 0) =
      bitMass p i.1 * bitMass (if i.1 then ε-(1-p)*δ else ε+p*δ) i.2.1 *
        bitMass ε i.2.2 := by
  rcases i with ⟨x,a,b⟩
  cases x <;> cases a <;> cases b <;> simp [coupled, mean, avg, bitMass] <;> ring

theorem coupled_full_support {p ε δ : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (he : ε ∈ Set.Ioo (0 : ℝ) 1) (hd : δ ∈ Set.Ioo (0 : ℝ) (min ε (1-ε)))
    (i : Input) : 0 < coupled p ε δ (fun j => if j = i then 1 else 0) := by
  have pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) : 0 < bitMass r b := by
    cases b
    · exact sub_pos.mpr hr.2
    · exact hr.1
  have h0 : ε + p * δ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨add_pos he.1 (mul_pos hp.1 hd.1), ?_⟩
    linarith only [mul_lt_of_lt_one_left hd.1 hp.2, (lt_min_iff.mp hd.2).2]
  have h1 : ε - (1-p) * δ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := mul_lt_of_lt_one_left hd.1 (sub_lt_self (1 : ℝ) hp.1)
    exact ⟨sub_pos.mpr (h.trans (lt_min_iff.mp hd.2).1),
      (sub_lt_self ε (mul_pos (sub_pos.mpr hp.2) hd.1)).trans he.2⟩
  rw [coupled_point]
  exact mul_pos (mul_pos (pos hp _) (pos (by split <;> assumption) _)) (pos he _)

theorem coupled_gap {p ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (he : ε ∈ Set.Ioo (0 : ℝ) 1) (c δ : ℝ) :
    coupled p ε δ (cost (posted p ε c) (plan X false)) =
      (posted p ε c).b - (1-p) * p * δ * (posted p ε c).b := by
  change (1-p) * expected ⟨0, ε+p*δ, ε⟩ (posted p ε c) (plan X false) +
    p * expected ⟨1, ε-(1-p)*δ, ε⟩ (posted p ε c) (plan X false) = _
  have h := (posted_witness hp he c).2.2
  simp only [plan_cost, orderCost, iid] at h ⊢
  linarith only [h]

/-- Even with the same X marginal, iid A,B and all eight inputs priced,
allowing dependence on X invalidates the lower bound b. -/
theorem dependence_counterexample {p ε c : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (he : ε ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) :
    ∃ δ : ℝ, (∀ i, 0 < coupled p ε δ (fun j => if j = i then 1 else 0)) ∧
      Correct (plan X false) ∧
      coupled p ε δ (cost (posted p ε c) (plan X false)) < (posted p ε c).b := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min he.1 (sub_pos.mpr he.2))
  refine ⟨δ, coupled_full_support hp he ⟨hδ,hδ'⟩, plan_correct X false, ?_⟩
  have gain := mul_pos (mul_pos (mul_pos (sub_pos.mpr hp.2) hp.1) hδ)
    (posted_positive hp he hc).2.2
  rw [coupled_gap hp he]
  exact sub_lt_self _ gain

/-! ## Private randomness

A tape selects an entire finite tree. The law of the tape is the same at
every input. Exactness is imposed separately at each input. The probability
space need not be finite or discrete.
-/

open MeasureTheory Filter

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def Exact (μ : Measure Ω) (T : Ω → Tree) : Prop :=
  ∀ i, ∀ᵐ ω ∂μ, (T ω).eval i = F i

theorem correct_ae {T : Ω → Tree} (h : Exact μ T) :
    ∀ᵐ ω ∂μ, Correct (T ω) := by
  unfold Correct
  exact ae_all_iff.mpr h

def MeasurableCost (μ : Measure Ω) (w : Prices) (T : Ω → Tree) : Prop :=
  ∀ i, AEStronglyMeasurable (fun ω => cost w (T ω) i) μ

/-- First take the tape expectation at each input, then average over the prior. -/
def randomCost (μ : Measure Ω) (π : Prior) (w : Prices) (T : Ω → Tree) : ℝ :=
  mean π (fun i => ∫ ω, cost w (T ω) i ∂μ)

/-- P can impose a fixed first query, or leave the root unrestricted. -/
def randomCosts (μ : Measure Ω) (π : Prior) (w : Prices)
    (P : Tree → Prop := fun _ => True) : Set ℝ :=
  {z | ∃ T, Exact μ T ∧ (∀ᵐ ω ∂μ, P (T ω)) ∧ MeasurableCost μ w T ∧
    randomCost μ π w T = z}

theorem cost_bound (w : Prices) (t : Tree) (i : Input) :
    ‖cost w t i‖ ≤ ‖w.c‖ + ‖w.a‖ + ‖w.b‖ := by
  have single (d : ℝ) (r : Bool) : ‖charge d r‖ ≤ ‖d‖ := by
    cases r <;> simp [charge]
  unfold cost
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (single _ _) (single _ _))) (single _ _))

theorem avg_integral (p : ℝ) (f : Ω → Bool → ℝ)
    (hf : ∀ i, Integrable (fun ω => f ω i) μ) :
    Integrable (fun ω => avg p (f ω)) μ ∧
    (∫ ω, avg p (f ω) ∂μ) = avg p (fun i => ∫ ω, f ω i ∂μ) := by
  have hl := (hf false).const_mul (1-p)
  have hr := (hf true).const_mul p
  refine ⟨hl.add hr, ?_⟩
  unfold avg
  rw [integral_add hl hr, integral_mul_left, integral_mul_left]

theorem mean_integral (π : Prior) (f : Ω → Input → ℝ)
    (hf : ∀ i, Integrable (fun ω => f ω i) μ) :
    Integrable (fun ω => mean π (f ω)) μ ∧
    (∫ ω, mean π (f ω) ∂μ) = mean π (fun i => ∫ ω, f ω i ∂μ) := by
  have hb (x a : Bool) := avg_integral (μ := μ) π.β
    (fun ω b => f ω (x,a,b)) (fun b => hf (x,a,b))
  have ha (x : Bool) := avg_integral (μ := μ) π.α
    (fun ω a => avg π.β (fun b => f ω (x,a,b))) (fun a => (hb x a).1)
  have hx := avg_integral (μ := μ) π.p
    (fun ω x => avg π.α fun a => avg π.β fun b => f ω (x,a,b)) (fun x => (ha x).1)
  refine ⟨hx.1, ?_⟩
  unfold mean
  rw [hx.2]
  have ea (x : Bool) := (ha x).2
  have eb (x a : Bool) := (hb x a).2
  simp only [ea, eb]

variable [IsProbabilityMeasure μ]

theorem random_cost_eq {π : Prior} {w : Prices} {T : Ω → Tree}
    (hm : MeasurableCost μ w T) :
    Integrable (fun ω => expected π w (T ω)) μ ∧
    randomCost μ π w T = ∫ ω, expected π w (T ω) ∂μ := by
  have hi (i : Input) : Integrable (fun ω => cost w (T ω) i) μ :=
    (integrable_const (‖w.c‖ + ‖w.a‖ + ‖w.b‖)).mono' (hm i)
      (eventually_of_forall (fun ω => cost_bound w (T ω) i))
  have h := mean_integral π (fun ω => cost w (T ω)) hi
  exact ⟨h.1, h.2.symm⟩

/-- Lift an attained deterministic minimum under any a.s. tree restriction. -/
theorem random_lift (μ : Measure Ω) [IsProbabilityMeasure μ]
    {π : Prior} {w : Prices} {P : Tree → Prop} {d : ℝ}
    (ho : IsLeast {z | ∃ t, Correct t ∧ P t ∧ expected π w t = z} d) :
    IsLeast (randomCosts μ π w P) d := by
  constructor
  · obtain ⟨t,ht,hp,e⟩ := ho.1
    refine ⟨fun _ => t, fun i => eventually_of_forall (fun _ => ht i),
      eventually_of_forall (fun _ => hp), fun _ => aestronglyMeasurable_const, ?_⟩
    simpa [randomCost, integral_const, expected] using e
  · rintro z ⟨T,ht,hp,hm,rfl⟩
    obtain ⟨hi,e⟩ := random_cost_eq (π := π) hm
    have lb : (fun _ : Ω => d) ≤ᶠ[ae μ] (fun ω => expected π w (T ω)) := by
      filter_upwards [correct_ae ht, hp] with ω hω pω
      exact ho.2 ⟨T ω,hω,pω,rfl⟩
    rw [e]
    simpa [integral_const] using integral_mono_ae (integrable_const d) hi lb

theorem random_direct (μ : Measure Ω) [IsProbabilityMeasure μ]
    {π : Prior} {w : Prices} {d : ℝ} (ho : IsLeast (directCosts π w) d) :
    IsLeast (randomCosts μ π w) d := by
  apply random_lift
  simpa only [directCosts, true_and] using ho

theorem random_first (μ : Measure Ω) [IsProbabilityMeasure μ]
    {π : Prior} {w : Prices} {q : Bit} {d : ℝ} (ho : IsLeast (firstCosts π w q) d) :
    IsLeast (randomCosts μ π w (First q)) d :=
  random_lift μ ho

theorem posted_random (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p ε c : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) :
    IsLeast (randomCosts μ (iid p ε) (posted p ε c)) (posted p ε c).b :=
  random_direct μ (posted_direct hp he hc)

theorem posted_random_first (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p ε c : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (he : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < c) (q : Bit) :
    IsLeast (randomCosts μ (iid p ε) (posted p ε c) (First q))
      ((posted p ε c).b + excess ε (posted p ε c) q) :=
  random_first μ (posted_first hp he hc q)

end Random
end
end TwoDirect

#print axioms TwoDirect.plan_dominates
#print axioms TwoDirect.plan_cost
#print axioms TwoDirect.first_optimal
#print axioms TwoDirect.direct_optimal
#print axioms TwoDirect.posted_first
#print axioms TwoDirect.posted_order_strict
#print axioms TwoDirect.posted_witness
#print axioms TwoDirect.posted_direct
#print axioms TwoDirect.optimal_starts_X
#print axioms TwoDirect.correct_ae
#print axioms TwoDirect.random_cost_eq
#print axioms TwoDirect.random_lift
#print axioms TwoDirect.posted_random_first
#print axioms TwoDirect.posted_random
#print axioms TwoDirect.coupled_marginals
#print axioms TwoDirect.coupled_gap
#print axioms TwoDirect.dependence_counterexample
