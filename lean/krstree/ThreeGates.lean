import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# An exact tree for three levels of 4-MAJ

Only the interpreter takes an input. Each branch in the syntax is indexed by
one reply. Costs count the entries of the actual query trace, including repeats.
-/
namespace ThreeGates

inductive Plan (I R : Type) where
  | done : R → Plan I R
  | ask : I → (Bool → Plan I R) → Plan I R

namespace Plan
variable {I J R T : Type}

def read (i : I) : Plan I Bool := .ask i .done

def bind : Plan I R → (R → Plan I T) → Plan I T
  | .done r, k => k r
  | .ask i next, k => .ask i (fun b => (next b).bind k)

def rename (f : I → J) : Plan I R → Plan J R
  | .done r => .done r
  | .ask i next => .ask (f i) (fun b => (next b).rename f)

def out : Plan I R → (I → Bool) → R
  | .done r, _ => r
  | .ask i next, x => (next (x i)).out x

def path : Plan I R → (I → Bool) → List I
  | .done _, _ => []
  | .ask i next, x => i :: (next (x i)).path x

def cost (p : Plan I R) (x : I → Bool) : ℚ := (p.path x).length

def distinct [DecidableEq I] (p : Plan I R) (x : I → Bool) : ℚ :=
  (p.path x).toFinset.card

theorem distinct_eq [DecidableEq I] (p : Plan I R) (x : I → Bool)
    (h : (p.path x).Nodup) : p.distinct x = p.cost x := by
  rw [distinct, cost, List.toFinset_card_of_nodup h]

theorem transcript (p : Plan I R) (x y : I → Bool)
    (h : ∀ i ∈ p.path x, x i = y i) :
    p.path x = p.path y ∧ p.out x = p.out y := by
  induction p with
  | done => exact ⟨rfl, rfl⟩
  | ask i next ih =>
    simp only [path, out] at *
    rw [← h i (by simp)]
    obtain ⟨hp, ho⟩ := ih (x i) (fun j hj => h j (by simp [hj]))
    exact ⟨congrArg (List.cons i) hp, ho⟩

@[simp] theorem out_bind (p : Plan I R) (k : R → Plan I T) (x : I → Bool) :
    (p.bind k).out x = (k (p.out x)).out x := by
  induction p with
  | done => rfl
  | ask _ _ ih => exact ih _

@[simp] theorem path_bind (p : Plan I R) (k : R → Plan I T) (x : I → Bool) :
    (p.bind k).path x = p.path x ++ (k (p.out x)).path x := by
  induction p with
  | done => rfl
  | ask i _ ih => exact congrArg (List.cons i) (ih (x i))

@[simp] theorem cost_bind (p : Plan I R) (k : R → Plan I T) (x : I → Bool) :
    (p.bind k).cost x = p.cost x + (k (p.out x)).cost x := by
  simp [cost]

@[simp] theorem out_read (i : I) (x : I → Bool) : (read i).out x = x i := rfl
@[simp] theorem path_read (i : I) (x : I → Bool) : (read i).path x = [i] := rfl
@[simp] theorem cost_read (i : I) (x : I → Bool) : (read i).cost x = 1 := rfl
@[simp] theorem out_done (r : R) (x : I → Bool) : (done r).out x = r := rfl
@[simp] theorem path_done (r : R) (x : I → Bool) : (done r).path x = [] := rfl
@[simp] theorem cost_done (r : R) (x : I → Bool) : (done r).cost x = 0 := rfl

@[simp] theorem out_rename (p : Plan I R) (f : I → J) (x : J → Bool) :
    (p.rename f).out x = p.out (x ∘ f) := by
  induction p with
  | done => rfl
  | ask i _ ih => exact ih (x (f i))

@[simp] theorem path_rename (p : Plan I R) (f : I → J) (x : J → Bool) :
    (p.rename f).path x = (p.path (x ∘ f)).map f := by
  induction p with
  | done => rfl
  | ask i _ ih => exact congrArg (List.cons (f i)) (ih (x (f i)))

@[simp] theorem cost_rename (p : Plan I R) (f : I → J) (x : J → Bool) :
    (p.rename f).cost x = p.cost (x ∘ f) := by simp [cost]
end Plan

/-! A slot is the head A or one of the three tails. -/
inductive Slot where
  | A | B | C | D
  deriving DecidableEq, Fintype

open Slot Plan

abbrev Row (X : Type) := Slot → X
abbrev Bits := Row Bool
abbrev Two := Slot × Slot → Bool
abbrev Three := Slot × Slot × Slot → Bool

variable {I X : Type}

def row (a b c d : X) : Row X
  | A => a
  | B => b
  | C => c
  | D => d

def slice (x : Slot × I → Bool) (i : Slot) : I → Bool := x ∘ Prod.mk i

def joinRows (x : Row (I → Bool)) : Slot × I → Bool := fun ij => x ij.1 ij.2

@[simp] theorem slice_join (x : Row (I → Bool)) (i : Slot) :
    slice (joinRows x) i = x i := rfl

def maj (a b c d : Bool) : Bool := if b = c ∧ c = d then b else a

theorem majority_rule (a b c d : Bool) :
    maj a b c d = decide (3 ≤ 2 * a.toNat + b.toNat + c.toNat + d.toNat) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def g (x : Bits) := maj (x A) (x B) (x C) (x D)
def g₂ (x : Two) := g (fun i => g (slice x i))
def g₃ (x : Three) := g (fun i => g₂ (slice x i))

/-- The only nonconstant case that actually sees all three tails is
    'late t', with replies t, t, !t, in that order. -/
inductive Seen where
  | early
  | same (t : Bool)
  | late (t : Bool)
  deriving DecidableEq

def tag (b c d : Bool) : Seen :=
  if b = c then (if b = d then .same b else .late b) else .early

def tails (x : Bits) := tag (x B) (x C) (x D)

def scan (p q r : Plan I Bool) : Plan I Seen :=
  p.bind fun b => q.bind fun c =>
    if b = c then r.bind fun d => .done (if b = d then .same b else .late b)
    else .done .early

def close (a : Plan I Bool) : Seen → Plan I Bool
  | .same b => .done b
  | _ => a

def takeD (b c : Bool) (z : ℚ) := if b = c then z else 0
def takeA (b c d : Bool) (z : ℚ) := if b = c ∧ c = d then 0 else z

@[simp] theorem scan_out (p q r : Plan I Bool) (x : I → Bool) :
    (scan p q r).out x = tag (p.out x) (q.out x) (r.out x) := by
  by_cases h : p.out x = q.out x <;> simp [scan, tag, h]

theorem scan_cost (p q r : Plan I Bool) (x : I → Bool) :
    (scan p q r).cost x =
      p.cost x + q.cost x + takeD (p.out x) (q.out x) (r.cost x) := by
  by_cases h : p.out x = q.out x <;> simp [scan, takeD, h, add_assoc]

@[simp] theorem close_out (a : Plan I Bool) (b c d : Bool) (x : I → Bool) :
    (close a (tag b c d)).out x = maj (a.out x) b c d := by
  cases b <;> cases c <;> cases d <;> rfl

theorem close_cost (a : Plan I Bool) (b c d : Bool) (x : I → Bool) :
    (close a (tag b c d)).cost x = takeA b c d (a.cost x) := by
  cases b <;> cases c <;> cases d <;> rfl

def probe : Plan Slot Seen := scan (read B) (read C) (read D)
def one : Plan Slot Bool := probe.bind (close (read A))

def price (x : Bits) : ℚ := 1 + 1 + takeD (x B) (x C) 1 + takeA (x B) (x C) (x D) 1

@[simp] theorem one_out (x : Bits) : one.out x = g x := by
  simp [one, probe, g]

theorem one_cost (x : Bits) : one.cost x = price x := by
  simp [one, probe, scan_cost, close_cost, price]

/-- With b known, inspect p first, then q only on agreement. -/
def finish (b : Bool) (a p q : Plan I Bool) : Plan I Bool :=
  p.bind fun c => if b = c then q.bind fun d => if c = d then .done b else a
    else a

theorem finish_out (b : Bool) (a p q : Plan I Bool) (x : I → Bool) :
    (finish b a p q).out x = maj (a.out x) b (p.out x) (q.out x) := by
  by_cases h : b = p.out x
  · by_cases h' : p.out x = q.out x <;> simp [finish, maj, h, h']
  · simp [finish, maj, h]

theorem finish_cost (b : Bool) (a p q : Plan I Bool) (x : I → Bool) :
    (finish b a p q).cost x = p.cost x + takeD b (p.out x) (q.cost x) +
      takeA b (p.out x) (q.out x) (a.cost x) := by
  by_cases h : b = p.out x
  · by_cases h' : p.out x = q.out x <;> simp [finish, takeD, takeA, h, h', add_assoc]
  · simp [finish, takeD, takeA, h]

/-- 'mode' is the root scan. A switch requires b = t and C tails !t,!t,t. -/
def switch (mode : Seen) (b : Bool) (s : Seen) : Prop :=
  mode = .late b ∧ s = .late (!b)

instance (mode : Seen) (b : Bool) (s : Seen) : Decidable (switch mode b s) :=
  by unfold switch; infer_instance

def order (mode : Seen) (b : Bool) (s : Seen) (a c d : Plan I Bool) :=
  if switch mode b s then finish b a d c else finish b a c d

def child (i : Slot) : Plan (Slot × Slot) Bool := one.rename (Prod.mk i)
def cPrefix : Plan (Slot × Slot) Seen := probe.rename (Prod.mk C)
def cRest (s : Seen) : Plan (Slot × Slot) Bool := (close (read A) s).rename (Prod.mk C)

def two (mode : Seen) : Plan (Slot × Slot) Bool :=
  (child B).bind fun b => cPrefix.bind fun s =>
    order mode b s (child A) (cRest s) (child D)

def base (i : Slot) : Plan (Slot × Slot × Slot) Bool := (two .early).rename (Prod.mk i)

def rootRest (s : Seen) : Plan (Slot × Slot × Slot) Bool :=
  close ((two s).rename (Prod.mk A)) s

def three : Plan (Slot × Slot × Slot) Bool :=
  (scan (base B) (base C) (base D)).bind rootRest


theorem order_out (m : Seen) (b : Bool) (s : Seen) (a c d : Plan I Bool) (x : I → Bool) :
    (order m b s a c d).out x = maj (a.out x) b (c.out x) (d.out x) := by
  unfold order
  split
  · rw [finish_out]
    cases b <;> cases (c.out x) <;> cases (d.out x) <;> rfl
  · apply finish_out

def outputs (x : Two) : Bits := fun i => g (slice x i)
def roots (x : Three) : Bits := fun i => g₂ (slice x i)

@[simp] theorem child_out (i : Slot) (x : Two) : (child i).out x = outputs x i := by
  simp [child, outputs, slice]

@[simp] theorem cPrefix_out (x : Two) : cPrefix.out x = tails (slice x C) := by
  simp [cPrefix, probe, tails, slice]

@[simp] theorem cRest_out (x : Two) :
    (cRest (tails (slice x C))).out x = outputs x C := by
  simp [cRest, outputs, g, tails, slice]

@[simp] theorem two_out (m : Seen) (x : Two) : (two m).out x = g₂ x := by
  simp only [two, out_bind, child_out, cPrefix_out, order_out, cRest_out]
  rfl

@[simp] theorem base_out (i : Slot) (x : Three) : (base i).out x = roots x i := by
  simp [base, roots, slice]

theorem three_exact (x : Three) : three.out x = g₃ x := by
  simp only [three, out_bind, rootRest, scan_out, close_out, out_rename, two_out, base_out]
  rfl

/-! Pointwise accounting. The correction is charged only at the observed
    switch. It adds D when C differs from B and saves one when D differs. -/

def bill (v : Bits) (a b c d : ℚ) :=
  b + c + takeD (v B) (v C) d + takeA (v B) (v C) (v D) a

def extra (b c d : Bool) (z : ℚ) : ℚ :=
  (if b = c then 0 else z) - (if b = d then 0 else 1)

def correction (m : Seen) (v : Bits) (s : Seen) (z : ℚ) :=
  if switch m (v B) s then extra (v B) (v C) (v D) z else 0

theorem order_cost (m : Seen) (b : Bool) (s : Seen) (a c d : Plan I Bool) (x : I → Bool)
    (h : switch m b s → c.cost x = 1) :
    (order m b s a c d).cost x =
      c.cost x + takeD b (c.out x) (d.cost x) + takeA b (c.out x) (d.out x) (a.cost x)
      + (if switch m b s then extra b (c.out x) (d.out x) (d.cost x) else 0) := by
  by_cases hs : switch m b s
  · rw [order, if_pos hs, finish_cost, if_pos hs, h hs]
    cases b <;> cases (c.out x) <;> cases (d.out x) <;>
      simp only [takeA, takeD, extra, Bool.false_eq_true, Bool.true_eq_false,
        not_false_eq_true, and_self, and_false, false_and, if_true, if_false] <;> ring
  · simp [order, hs, finish_cost]

theorem c_total (x : Two) :
    cPrefix.cost x + (cRest (tails (slice x C))).cost x = one.cost (slice x C) := by
  simp only [cPrefix, cRest, cost_rename, one, cost_bind]
  simp [probe, tails, slice]

theorem two_cost (m : Seen) (x : Two) :
    (two m).cost x =
      bill (outputs x) (one.cost (slice x A)) (one.cost (slice x B))
        (one.cost (slice x C)) (one.cost (slice x D)) +
      correction m (outputs x) (tails (slice x C)) (one.cost (slice x D)) := by
  have h : switch m (outputs x B) (tails (slice x C)) →
      (cRest (tails (slice x C))).cost x = 1 := by
    intro hs
    rw [hs.2]
    simp [cRest, close]
  rw [two, cost_bind, cost_bind, child_out, cPrefix_out, order_cost _ _ _ _ _ _ _ h,
    child_out, cRest_out, ← c_total]
  simp only [bill, correction, child, cost_rename, slice, add_assoc]

theorem three_cost (x : Three) :
    three.cost x = bill (roots x)
      ((two (tails (roots x))).cost (slice x A))
      ((two .early).cost (slice x B)) ((two .early).cost (slice x C))
      ((two .early).cost (slice x D)) := by
  simp only [three, cost_bind, scan_cost, rootRest, scan_out, base_out, close_cost,
    cost_rename, bill, tails]
  simp only [base, cost_rename, slice]


/-! Distinctness. Bound each trace by a sublist of a concatenation of
    disjoint blocks. The switch permutes just two blocks in this bound. -/

theorem blocks {a b c d : List I} (ha : a.Nodup) (hb : b.Nodup)
    (hc : c.Nodup) (hd : d.Nodup) :
    (b.map (Prod.mk B) ++ c.map (Prod.mk C) ++ d.map (Prod.mk D) ++ a.map (Prod.mk A)).Nodup := by
  have inj (i : Slot) : Function.Injective (Prod.mk i : I → Slot × I) :=
    fun _ _ h => congrArg Prod.snd h
  have dis {i j : Slot} (h : i ≠ j) (u v : List I) :
      (u.map (Prod.mk i)).Disjoint (v.map (Prod.mk j)) := by
    rw [List.disjoint_left]
    intro p hp hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, eq⟩ := List.mem_map.mp hq
    exact h (congrArg Prod.fst eq.symm)
  simp only [List.nodup_append, List.disjoint_append_left, List.nodup_map_iff (inj _)]
  exact ⟨⟨⟨hb, hc, dis (by decide) _ _⟩, hd, dis (by decide) _ _, dis (by decide) _ _⟩,
         ha, ⟨dis (by decide) _ _, dis (by decide) _ _⟩, dis (by decide) _ _⟩

theorem scan_clean (p q r : Plan I Bool) (f : Seen → Plan I Bool) (x : I → Bool)
    (h : ∀ s, (p.path x ++ q.path x ++ r.path x ++ (f s).path x).Nodup) :
    ((scan p q r).bind (fun s => close (f s) s) |>.path x).Nodup := by
  rw [path_bind]
  generalize (scan p q r).out x = s
  apply (h s).sublist
  apply List.Sublist.append
  · by_cases he : p.out x = q.out x
    · simp [scan, he]
    · simp only [scan, path_bind, if_neg he, path_done, List.append_nil]
      exact List.sublist_append_left _ _
  · cases s with
    | same => exact List.nil_sublist _
    | _ => exact List.Sublist.refl _

theorem one_clean (x : Bits) : (one.path x).Nodup := by
  apply scan_clean (read B) (read C) (read D) (fun _ => read A)
  intro _
  simp

theorem finish_sub (b : Bool) (a p q : Plan I Bool) (x : I → Bool) :
    ((finish b a p q).path x).Sublist (p.path x ++ q.path x ++ a.path x) := by
  rw [finish, path_bind, List.append_assoc]
  apply List.Sublist.append_left
  split
  · rw [path_bind]
    apply List.Sublist.append_left
    split
    · exact List.nil_sublist _
    · exact List.Sublist.refl _
  · exact List.sublist_append_right _ _

theorem order_clean (m : Seen) (b : Bool) (s : Seen) (a c d : Plan I Bool) (x : I → Bool)
    (l : List I) (h : (l ++ (c.path x ++ d.path x ++ a.path x)).Nodup) :
    (l ++ (order m b s a c d).path x).Nodup := by
  unfold order
  split
  · have hp : (c.path x ++ d.path x).Perm (d.path x ++ c.path x) := List.perm_append_comm
    exact (((hp.append_right (a.path x)).append_left l).nodup_iff.mp h).sublist
      ((finish_sub b a d c x).append_left l)
  · exact h.sublist ((finish_sub b a c d x).append_left l)

theorem two_clean (m : Seen) (x : Two) : ((two m).path x).Nodup := by
  rw [two, path_bind, path_bind, ← List.append_assoc]
  apply order_clean
  have h := blocks (one_clean (slice x A)) (one_clean (slice x B))
    (one_clean (slice x C)) (one_clean (slice x D))
  have hc : (one.path (slice x C)).map (Prod.mk C) =
      cPrefix.path x ++ (cRest (cPrefix.out x)).path x := by
    simp [one, cPrefix, cRest, slice]
  rw [hc] at h
  simp only [child, path_rename, List.append_assoc, slice] at h ⊢
  exact h

theorem three_clean (x : Three) : (three.path x).Nodup := by
  apply scan_clean (base B) (base C) (base D) (fun s => (two s).rename (Prod.mk A))
  intro s
  simp only [base, path_rename]
  exact blocks (two_clean _ _) (two_clean _ _) (two_clean _ _) (two_clean _ _)


/-! The elementary draw. The three flags say which tails agree with A.
    Every mask is used once, even the unanimous mask of weight zero. -/

abbrev Mask := Bool × Bool × Bool

def agree (v : Bits) : Mask := (v B == v A, v C == v A, v D == v A)

def realize (t : Bool) (m : Mask) : Bits :=
  let a := if m.1 || m.2.1 || m.2.2 then t else !t
  row a (if m.1 then a else !a) (if m.2.1 then a else !a) (if m.2.2 then a else !a)

@[simp] theorem g_realize (t : Bool) (m : Mask) : g (realize t m) = t := by
  rcases m with ⟨i,j,k⟩
  cases t <;> cases i <;> cases j <;> cases k <;> rfl

@[simp] theorem agree_realize (t : Bool) (m : Mask) : agree (realize t m) = m := by
  rcases m with ⟨i,j,k⟩
  cases t <;> cases i <;> cases j <;> cases k <;> rfl

theorem realize_agree (v : Bits) : realize (g v) (agree v) = v := by
  have hv : row (v A) (v B) (v C) (v D) = v := by funext i; cases i <;> rfl
  conv => lhs; rw [← hv]
  conv => rhs; rw [← hv]
  generalize v A = a, v B = b, v C = c, v D = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def weight (m : Mask) : ℕ :=
  match m.1.toNat + m.2.1.toNat + m.2.2.toNat with
  | 0 => 12
  | 1 => 5
  | 2 => 1
  | _ => 0

def sum8 (f : Mask → ℚ) :=
  f (false,false,false) + f (false,false,true) + f (false,true,false) +
  f (false,true,true) + f (true,false,false) + f (true,false,true) +
  f (true,true,false) + f (true,true,true)

theorem total_weight : sum8 (fun m => (weight m : ℚ)) = 30 := by
  norm_num [sum8, weight, Bool.toNat]

def meanK (f : Mask → ℚ) := sum8 (fun m => (weight m : ℚ) * f m) / 30

theorem meanK_expand (f : Mask → ℚ) :
    meanK f =
      (12 * f (false,false,false) + 5 * f (false,false,true) + 5 * f (false,true,false) +
       f (false,true,true) + 5 * f (true,false,false) + f (true,false,true) +
       f (true,true,false)) / 30 := by
  norm_num [meanK, sum8, weight, Bool.toNat]

/-- Expectations on finite seeds. All instances below are explicit finite sums. -/
structure Law (Ω : Type) where
  E : (Ω → ℚ) → ℚ
  const : ∀ z, E (fun _ => z) = z
  add : ∀ f h, E (fun u => f u + h u) = E f + E h
  nonneg : ∀ f, (∀ u, 0 ≤ f u) → 0 ≤ E f

def K : Law Mask where
  E := meanK
  const := by intro z; rw [meanK_expand]; ring
  add := by intro f h; simp only [meanK_expand]; ring
  nonneg := by
    intro f h
    rw [meanK_expand]
    linarith [h (false,false,false), h (false,false,true), h (false,true,false),
              h (false,true,true), h (true,false,false), h (true,false,true), h (true,true,false)]

namespace Law
variable {Ω Ψ : Type}

def pair (p : Law Ω) (q : Law Ψ) : Law (Ω × Ψ) where
  E f := p.E fun u => q.E fun v => f (u,v)
  const := by intro z; simp only [q.const, p.const]
  add := by intro f h; simp only [q.add, p.add]
  nonneg := by
    intro f h
    exact p.nonneg _ (fun u => q.nonneg _ (fun v => h (u,v)))

def four (p : Law Ω) : Law (Row Ω) where
  E f := p.E fun a => p.E fun b => p.E fun c => p.E fun d => f (row a b c d)
  const := by intro z; simp only [p.const]
  add := by intro f h; simp only [p.add]
  nonneg := by
    intro f h
    exact p.nonneg _ (fun a => p.nonneg _ (fun b => p.nonneg _
      (fun c => p.nonneg _ (fun d => h (row a b c d)))))

theorem marginal (p : Law Ω) (f : Ω → ℚ) (i : Slot) :
    p.four.E (fun w => f (w i)) = p.E f := by
  cases i <;> simp only [four, row, p.const]

theorem cd (p : Law Ω) (f : Ω → Ω → ℚ) :
    p.four.E (fun w => f (w C) (w D)) = p.E (fun c => p.E (f c)) := by
  simp only [four, row, p.const]

theorem avg_bill (p : Law Ω) (v : Bits) (a b c d : Ω → ℚ) :
    p.four.E (fun w => bill v (a (w A)) (b (w B)) (c (w C)) (d (w D))) =
    bill v (p.E a) (p.E b) (p.E c) (p.E d) := by
  unfold bill takeA takeD
  split_ifs <;> simp only [p.four.add, marginal, p.four.const]
end Law


/-! One mask per internal node. At each level the four seed blocks are
    independent, with the requested outputs supplied by the parent row. -/

abbrev Seed₂ := Mask × Row Mask
abbrev Seed₃ := Mask × Row Seed₂

def law₂ : Law Seed₂ := K.pair K.four
def law₃ : Law Seed₃ := K.pair law₂.four

def fill₂ (v : Bits) (w : Row Mask) : Two :=
  joinRows (fun i => realize (v i) (w i))

def draw₂ (t : Bool) (u : Seed₂) : Two := fill₂ (realize t u.1) u.2

def fill₃ (v : Bits) (w : Row Seed₂) : Three :=
  joinRows (fun i => draw₂ (v i) (w i))

def draw₃ (t : Bool) (u : Seed₃) : Three := fill₃ (realize t u.1) u.2

@[simp] theorem slice_fill₂ (v : Bits) (w : Row Mask) (i : Slot) :
    slice (fill₂ v w) i = realize (v i) (w i) := rfl

@[simp] theorem slice_fill₃ (v : Bits) (w : Row Seed₂) (i : Slot) :
    slice (fill₃ v w) i = draw₂ (v i) (w i) := rfl

@[simp] theorem outputs_fill (v : Bits) (w : Row Mask) : outputs (fill₂ v w) = v := by
  funext i
  simp [outputs]

@[simp] theorem g₂_draw (t : Bool) (u : Seed₂) : g₂ (draw₂ t u) = t := by
  change g (outputs (fill₂ (realize t u.1) u.2)) = t
  rw [outputs_fill, g_realize]

@[simp] theorem roots_fill (v : Bits) (w : Row Seed₂) : roots (fill₃ v w) = v := by
  funext i
  simp [roots]

theorem g₃_draw (t : Bool) (u : Seed₃) : g₃ (draw₃ t u) = t := by
  change g (roots (fill₃ (realize t u.1) u.2)) = t
  rw [roots_fill, g_realize]

/-! Integrate costs, starting with fixed outputs at the parent. -/

def r : ℚ := 16 / 5

theorem K_expand (f : Mask → ℚ) :
    K.E f =
      (12 * f (false,false,false) + 5 * f (false,false,true) + 5 * f (false,true,false) +
       f (false,true,true) + 5 * f (true,false,false) + f (true,false,true) +
       f (true,true,false)) / 30 := meanK_expand f

theorem mask_mass (m : Mask) :
    K.E (fun u => if u = m then 1 else 0) = (weight m : ℚ) / 30 := by
  rcases m with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> norm_num [K_expand, weight, Bool.toNat]

open scoped Classical in
theorem gate_mass (t : Bool) (v : Bits) :
    K.E (fun u => if realize t u = v then 1 else 0) =
      if g v = t then (weight (agree v) : ℚ) / 30 else 0 := by
  have hv (u : Mask) : realize t u = v ↔ g v = t ∧ u = agree v := by
    constructor
    · intro h
      subst v
      simp
    · rintro ⟨h, rfl⟩
      rw [← h, realize_agree]
  by_cases h : g v = t <;> simp [hv, h, mask_mass, K.const]

theorem one_mean (t : Bool) : K.E (fun u => one.cost (realize t u)) = r := by
  simp only [one_cost]
  cases t <;> norm_num [K_expand, price, takeD, takeA, realize, row, r]

theorem bill_mean (t : Bool) (z : ℚ) :
    K.E (fun u => bill (realize t u) z z z z) = r * z := by
  cases t <;> norm_num [K_expand, bill, takeD, takeA, realize, row, r] <;> ring

/-- Average the cost of D without assuming that C is independent of the switch. -/
theorem correction_D (m : Seen) (v : Bits) (s : Seen) :
    K.E (fun u => correction m v s (one.cost (realize (v D) u))) =
      correction m v s r := by
  unfold correction extra
  split_ifs <;> simp only [sub_zero, sub_eq_add_neg, K.add, K.const, one_mean]

def shift (m : Seen) (v : Bits) :=
  K.E (fun u => correction m v (tails (realize (v C) u)) r)

theorem two_given (m : Seen) (v : Bits) :
    K.four.E (fun w => (two m).cost (fill₂ v w)) =
      bill v r r r r + shift m v := by
  simp only [two_cost, outputs_fill, slice_fill₂, K.four.add]
  rw [K.avg_bill v (fun u => one.cost (realize (v A) u))
    (fun u => one.cost (realize (v B) u)) (fun u => one.cost (realize (v C) u))
    (fun u => one.cost (realize (v D) u))]
  rw [K.cd (fun c d => correction m v (tails (realize (v C) c)) (one.cost (realize (v D) d)))]
  simp only [one_mean, correction_D, shift]

def headShift (m : Seen) (t : Bool) :=
  K.E (fun u => shift m (realize t u))

theorem two_mean (m : Seen) (t : Bool) :
    law₂.E (fun u => (two m).cost (draw₂ t u)) = r * r + headShift m t := by
  change K.E (fun v => K.four.E (fun w => (two m).cost (fill₂ (realize t v) w))) = _
  simp only [two_given, K.add, bill_mean, headShift]


/-- Probability of the one inspected order !b,!b,b conditional on C = c.
    Keeping a variable reward z lets the same identity price the branch. -/
def lateMass (b c : Bool) : ℚ := (if b = c then 5 else 1) / 30

theorem late_mean (b c : Bool) (z : ℚ) :
    K.E (fun u => if tails (realize c u) = .late (!b) then z else 0) = lateMass b c * z := by
  cases b <;> cases c <;>
    norm_num [K_expand, lateMass, tails, tag, realize, row] <;> ring

theorem shift_formula (m : Seen) (v : Bits) :
    shift m v = if m = .late (v B) then
      lateMass (v B) (v C) * extra (v B) (v C) (v D) r else 0 := by
  by_cases h : m = .late (v B) <;> simp [shift, correction, switch, h, K.const, late_mean]

/-- Signed changes relative to the baseline for the four combinations of
    the trigger t and the required head output y. Some changes are positive. -/
theorem head_late (t y : Bool) :
    headShift (.late t) y = if t = y then 23 / 2250 else -(17 / 2250) := by
  cases t <;> cases y <;>
    norm_num [headShift, K_expand, shift_formula, realize, row, lateMass, extra, r]

theorem head_early (y : Bool) : headShift .early y = 0 := by
  simp [headShift, shift_formula, K.const]

theorem head_same (t y : Bool) : headShift (.same t) y = 0 := by
  simp [headShift, shift_formula, K.const]

theorem three_given (v : Bits) :
    law₂.four.E (fun w => three.cost (fill₃ v w)) =
      bill v (r * r + headShift (tails v) (v A)) (r * r) (r * r) (r * r) := by
  simp only [three_cost, roots_fill, slice_fill₃]
  rw [law₂.avg_bill v (fun u => (two (tails v)).cost (draw₂ (v A) u))
    (fun u => (two .early).cost (draw₂ (v B) u))
    (fun u => (two .early).cost (draw₂ (v C) u))
    (fun u => (two .early).cost (draw₂ (v D) u))]
  simp only [two_mean, head_early, add_zero]

def conditional (t : Bool) (f : Three → ℚ) := law₃.E (fun u => f (draw₃ t u))

def fair (f : Three → ℚ) := (conditional false f + conditional true f) / 2

theorem root_change (v : Bits) (z : ℚ) :
    bill v (z + headShift (tails v) (v A)) z z z =
      bill v z z z z + headShift (tails v) (v A) := by
  by_cases h : v B = v C ∧ v C = v D
  · simp [bill, takeA, tails, tag, h.1, h.2, head_same]
  · simp [bill, takeA, h, add_assoc]

theorem net (t : Bool) :
    K.E (fun u => headShift (tails (realize t u)) (realize t u A)) = -(31 / 33750) := by
  cases t <;>
    norm_num [K_expand, tails, tag, realize, row, head_late, head_early, head_same]

theorem three_conditional (t : Bool) :
    conditional t three.cost = r ^ 3 - 31 / 33750 := by
  change K.E (fun u => law₂.four.E (fun w => three.cost (fill₃ (realize t u) w))) = _
  simp only [three_given, root_change, K.add, bill_mean, net]
  ring

theorem three_mean : fair three.cost = 1105889 / 33750 := by
  norm_num [fair, three_conditional, r]

theorem three_strict : fair three.cost < (16 / 5 : ℚ) ^ 3 := by
  rw [three_mean]
  norm_num

theorem three_distinct : three.distinct = three.cost :=
  funext fun x => three.distinct_eq x (three_clean x)

theorem counterexample :
    ∃ p : Plan (Slot × Slot × Slot) Bool,
      (∀ x, p.out x = g₃ x) ∧ (∀ x, (p.path x).Nodup) ∧
      fair p.distinct = 1105889 / 33750 ∧ fair p.distinct < (16 / 5 : ℚ) ^ 3 := by
  refine ⟨three, three_exact, three_clean, ?_⟩
  rw [three_distinct]
  exact ⟨three_mean, three_strict⟩


theorem leaf_count : Fintype.card (Slot × Slot × Slot) = 64 := by
  rw [Fintype.card_prod, Fintype.card_prod]
  decide

theorem real_strict : (fair three.distinct : ℝ) < (16 / 5 : ℝ) ^ 3 := by
  rw [three_distinct, three_mean]
  norm_num

/-! An independent audit of the conditional table in §2. None of the
    preceding cost theorems use these cell probabilities. -/

theorem late_iff (v : Bits) (t : Bool) :
    tails v = .late t ↔ v B = t ∧ v C = t ∧ v D = !t := by
  unfold tails
  cases t <;> cases v B <;> cases v C <;> cases v D <;> decide

def restrict110 (f : Two → ℚ) (x : Three) :=
  if tails (roots x) = .late true then f (slice x A) else 0

def givenHead (y : Bool) (f : Two → ℚ) := law₂.E (fun u => f (draw₂ y u))

theorem restrict_row (f : Two → ℚ) (v : Bits) :
    law₂.four.E (fun w => restrict110 f (fill₃ v w)) =
      if tails v = .late true then givenHead (v A) f else 0 := by
  by_cases h : tails v = .late true
  · simp only [restrict110, roots_fill, slice_fill₃, if_pos h]
    exact law₂.marginal (fun u => f (draw₂ (v A) u)) A
  · simp only [restrict110, roots_fill, if_neg h, law₂.four.const]

theorem restrict_root (f : Two → ℚ) (t : Bool) :
    conditional t (restrict110 f) =
      K.E (fun u => if tails (realize t u) = .late true then
        givenHead (realize t u A) f else 0) := by
  change K.E (fun u => law₂.four.E (fun w => restrict110 f (fill₃ (realize t u) w))) = _
  simp only [restrict_row]

theorem joint110 (f : Two → ℚ) :
    fair (restrict110 f) = (5 * givenHead false f + givenHead true f) / 60 := by
  norm_num [fair, restrict_root, K_expand, tails, tag, row, realize]
  ring

theorem prob110 : fair (restrict110 (fun _ => 1)) = 1 / 10 := by
  rw [joint110]
  norm_num [givenHead, law₂.const]

def given110 (f : Two → ℚ) := fair (restrict110 f) / fair (restrict110 (fun _ => 1))

theorem posterior110 (f : Two → ℚ) :
    given110 f = (5 * givenHead false f + givenHead true f) / 6 := by
  rw [given110, prob110, joint110]
  ring

def cell (c d : Bool) (x : Two) : ℚ :=
  if outputs x C = c ∧ outputs x D = d then
    if switch (.late true) (outputs x B) (tails (slice x C)) then 1 else 0
  else 0

theorem cell_row (c d : Bool) (v : Bits) :
    K.four.E (fun w => cell c d (fill₂ v w)) =
      if v C = c ∧ v D = d then
        (if true = v B then lateMass (v B) (v C) else 0)
      else 0 := by
  simp only [cell, outputs_fill, slice_fill₂, switch, Seen.late.injEq]
  by_cases h : v C = c ∧ v D = d
  · rw [if_pos h]
    simp only [if_pos h]
    by_cases hb : true = v B
    · simp only [hb, true_and, if_true]
      rw [K.marginal (fun u => if tails (realize (v C) u) = .late (!(v B))
        then (1 : ℚ) else 0) C, late_mean, mul_one]
    · simp [hb, K.four.const]
  · simp only [if_neg h, K.four.const]

theorem cell_head (c d y : Bool) :
    givenHead y (cell c d) =
      K.E (fun u =>
        let v := realize y u
        if v C = c ∧ v D = d then
          (if true = v B then lateMass (v B) (v C) else 0)
        else 0) := by
  change K.E (fun u => K.four.E (fun w => cell c d (fill₂ (realize y u) w))) = _
  simp only [cell_row]

theorem four_cells (c d : Bool) :
    given110 (cell c d) =
      (if c then (if d then 60 else 130) else (if d then 26 else 10)) / (6 * 30 ^ 2) := by
  rw [posterior110, cell_head, cell_head]
  cases c <;> cases d <;> norm_num [K_expand, realize, row, lateMass]

end ThreeGates

#print axioms ThreeGates.Plan.transcript
#print axioms ThreeGates.majority_rule
#print axioms ThreeGates.leaf_count
#print axioms ThreeGates.three_exact
#print axioms ThreeGates.three_clean
#print axioms ThreeGates.three_distinct
#print axioms ThreeGates.gate_mass
#print axioms ThreeGates.g₃_draw
#print axioms ThreeGates.two_cost
#print axioms ThreeGates.head_late
#print axioms ThreeGates.three_conditional
#print axioms ThreeGates.three_mean
#print axioms ThreeGates.three_strict
#print axioms ThreeGates.real_strict
#print axioms ThreeGates.counterexample
#print axioms ThreeGates.prob110
#print axioms ThreeGates.posterior110
#print axioms ThreeGates.four_cells
