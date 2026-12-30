import JointDefs
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# Physical realizations of the two stopped tests

All programs erase to binary trees on physical addresses. A program's
result only chooses a continuation. Every sum below keeps the full paths.
-/

noncomputable section

namespace JointCost.Jail

open M3Paid M3Paid.Ternary
open Topology

variable {Q A B : Type}

/-- A record acts on predicates on individual question/answer pairs. -/
structure Record (Q : Type) where
  test : (Q → Bool → Bool) → Bool
  free : test (fun _ _ => true) = true

namespace Record

def empty : Record Q := ⟨fun _ => true, rfl⟩

def cons (q : Q) (b : Bool) (p : Record Q) : Record Q :=
  ⟨fun f => f q b && p.test f, by simp [p.free]⟩

def seq (p r : Record Q) : Record Q :=
  ⟨fun f => p.test f && r.test f, by simp [p.free, r.free]⟩

theorem ext {p r : Record Q} (h : ∀ f, p.test f = r.test f) : p = r := by
  cases p; cases r; cases funext h; rfl

@[simp] theorem left_id (p : Record Q) : seq empty p = p := by
  apply ext; intro f; simp [seq, empty]

@[simp] theorem right_id (p : Record Q) : seq p empty = p := by
  apply ext; intro f; simp [seq, empty]

theorem assoc (p r s : Record Q) : seq p (seq r s) = seq (seq p r) s := by
  apply ext; intro f; simp [seq, Bool.and_assoc]

def project (i : J) (p : Record (J × Q)) : Record Q :=
  ⟨fun f => p.test (fun q b => if q.1 = i then f q.2 b else true),
    by simpa using p.free⟩

def attach (i : J) (p : Record Q) (r : Record (J × Q)) : Record (J × Q) :=
  ⟨fun f => p.test (fun q => f (i,q)) && r.test f, by simp [p.free, r.free]⟩

theorem project_attach (i j : J) (p : Record Q) (r : Record (J × Q)) :
    project j (attach i p r) =
      if i = j then seq p (project j r) else project j r := by
  split <;> rename_i h <;> apply ext <;> intro f <;>
    simp [project, attach, seq, h, p.free]

end Record

open Record

inductive Prog (Q A : Type) where
  | done (a : A)
  | ask (q : Q) (l r : Prog Q A)

namespace Prog

def tree : Prog Q A → M3Paid.Tree Q
  | done _ => .stop
  | ask q l r => .ask q l.tree r.tree

def tag : (p : Prog Q A) → p.tree.Leaf → A
  | done a, _ => a
  | ask _ l _, Sum.inl t => l.tag t
  | ask _ _ r, Sum.inr t => r.tag t

def fold : Prog Q A → (A → Record Q → ℝ) → ℝ
  | done a, f => f a empty
  | ask q l r, f =>
    l.fold (fun a p => f a (cons q false p)) + r.fold (fun a p => f a (cons q true p))

def path (T : M3Paid.Tree Q) (t : T.Leaf) : Record Q :=
  ⟨fun f => T.accepts f t, by
    induction T with
    | stop => cases t; rfl
    | ask q l r il ir => cases t <;> simp [Tree.accepts, il, ir]⟩

theorem fold_eq (p : Prog Q A) (f : A → Record Q → ℝ) :
    p.fold f = ∑ t : p.tree.Leaf, f (p.tag t) (path p.tree t) := by
  induction p generalizing f with
  | done a =>
    change f a empty = ∑ _ : Unit, f a empty
    simp
  | ask q l r il ir =>
    rw [fold, il, ir]
    exact (Tree.sum_ask q l.tree r.tree
      (fun t => f ((ask q l r).tag t) (path (ask q l r).tree t))).symm

/-- Each internal question becomes one ordinary probe in the indicated child. -/
def atChild (i : J) : Prog Q A → (A → Prog (J × Q) B) → Prog (J × Q) B
  | done a, k => k a
  | ask q l r, k => ask (i,q) (atChild i l k) (atChild i r k)

theorem fold_at (i : J) (p : Prog Q A) (k : A → Prog (J × Q) B)
    (f : B → Record (J × Q) → ℝ) :
    (atChild i p k).fold f = p.fold (fun a u =>
      (k a).fold (fun b v => f b (attach i u v))) := by
  induction p generalizing f with
  | done a => rfl
  | ask q l r il ir =>
    have h (b : Bool) (u : Record Q) (v : Record (J × Q)) :
        cons (i,q) b (attach i u v) = attach i (cons q b u) v := by
      apply Record.ext; intro g; simp [cons, attach, Bool.and_assoc]
    simp only [atChild, fold, il, ir, h]

end Prog

open Prog

abbrev Rec (h : ℕ) := Record (Address h)
abbrev Test (h : ℕ) (A : Type) := Prog (Address h) A
abbrev Trial (h : ℕ) (A : Type) := Prog (J × Address h) A

def Z : Pair := (1,0)
def O : Pair := (0,1)
def I : Pair := (1,1)
def E : Pair := (1/2,1)

def scale (t : ℝ) (x : Pair) : Pair := (t*x.1, t*x.2)

def Hom (f : Pair → ℝ) := ∀ (t : ℝ), 0 ≤ t → ∀ x, NN x → f (scale t x) = t * f x

def row {h : ℕ} (p : Rec h) : Pair :=
  (mass (law h false) (fun x => p.test (fun q b => probe h x q == b)),
   mass (law h true) (fun x => p.test (fun q b => probe h x q == b)))

@[simp] theorem row_empty {h : ℕ} : row (empty : Rec h) = I := by
  simp [row, empty, mass, law_total, I]

theorem row_nn {h : ℕ} (p : Rec h) : NN (row p) := by
  constructor <;> apply Finset.sum_nonneg <;> intro x _ <;>
    exact ite_nonneg (law_nonneg _ _ _) le_rfl

def measure {h : ℕ} (p : Test h A) (f : A → Pair → ℝ) :=
  p.fold (fun a u => f a (row u))

def collect {h : ℕ} (p : Trial h A) (g : A → Pair → Pair → Pair → ℝ)
    (u v w : Rec h) :=
  p.fold (fun a t => g a (row (seq u (project 0 t))) (row (seq v (project 1 t)))
                           (row (seq w (project 2 t))))

variable {h : ℕ}

@[simp] theorem at0 (p : Test h A) (k : A → Trial h B) (g : B → Pair → Pair → Pair → ℝ)
    (u v w : Rec h) :
    collect (atChild 0 p k) g u v w =
      p.fold (fun a t => collect (k a) g (seq u t) v w) := by
  simp [collect, fold_at, project_attach, Record.assoc]

@[simp] theorem at1 (p : Test h A) (k : A → Trial h B) (g : B → Pair → Pair → Pair → ℝ)
    (u v w : Rec h) :
    collect (atChild 1 p k) g u v w =
      p.fold (fun a t => collect (k a) g u (seq v t) w) := by
  simp [collect, fold_at, project_attach, Record.assoc]

@[simp] theorem at2 (p : Test h A) (k : A → Trial h B) (g : B → Pair → Pair → Pair → ℝ)
    (u v w : Rec h) :
    collect (atChild 2 p k) g u v w =
      p.fold (fun a t => collect (k a) g u v (seq w t)) := by
  simp [collect, fold_at, project_attach, Record.assoc]

@[simp] theorem settled (a : A) (g : A → Pair → Pair → Pair → ℝ) (u v w : Rec h) :
    collect (done a) g u v w = g a (row u) (row v) (row w) := by
  have hf (i : J) : project i (empty : Record (J × Address h)) = empty := rfl
  simp [collect, fold, hf]

def gate (x y z : Pair) : Pair := scale (1/3) (JointCost.parent x y z)

theorem gate_eq (l : J → Bool → ℝ) :
    (M false l, M true l) =
      gate (l 0 false,l 0 true) (l 1 false,l 1 true) (l 2 false,l 2 true) := by
  simp [M, mean, Fin.sum_univ_succ, Fin.prod_univ_succ, side,
    gate, scale, JointCost.parent, P]
  constructor <;> ring

theorem measure_gate (p : Trial h A) (f : A → Pair → ℝ) :
    measure (h := h+1) p f =
      collect p (fun a x y z => f a (gate x y z)) empty empty empty := by
  unfold measure collect
  rw [fold_eq, fold_eq]
  refine Finset.sum_congr rfl ?_
  intro t _
  simp only [left_id]
  have step (b : Bool) := terminal_parent (law h) b (probe h) p.tree t
  change f (p.tag t)
    (terminal (M3Paid.Ternary.parent (law h) false) (Tree.answers (probe h)) p.tree t,
     terminal (M3Paid.Ternary.parent (law h) true) (Tree.answers (probe h)) p.tree t) = _
  rw [step, step, gate_eq]
  rfl

/-! ## Resolving a label, including after a partial record -/

def scan [DecidableEq Q] (g : (Q → Bool) → A) : List Q → (Q → Bool) → Prog Q A
  | [], a => done (g a)
  | q :: qs, a => ask q (scan g qs (Function.update a q false))
                         (scan g qs (Function.update a q true))

theorem scan_value [DecidableEq Q] (g : (Q → Bool) → A) (qs : List Q)
    (a x : Q → Bool) (ok : ∀ q, q ∉ qs → a q = x q) :
    (scan g qs a).tag ((scan g qs a).tree.run x) = g x := by
  induction qs generalizing a with
  | nil =>
    have : a = x := funext fun q => ok q (by simp)
    subst a; rfl
  | cons q qs ih =>
    have good : ∀ u, u ∉ qs → Function.update a q (x q) u = x u := by
      intro u hu
      by_cases he : u = q
      · subst u; simp
      · simp [he, ok u (by simp [he, hu])]
    specialize ih (Function.update a q (x q)) good
    cases e : x q <;> rw [e] at ih <;>
      simp only [scan, tree, Tree.run, e, Bool.false_eq_true, ↓reduceIte] <;> exact ih

def finiteAddr : (n : ℕ) → Fintype (Address n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := finiteAddr n
    inferInstanceAs (Fintype (J × Address n))

def resolve (n : ℕ) : Test n Bool := by
  classical
  letI := finiteAddr n
  exact scan (fun x => value n (pack n x)) Finset.univ.toList (fun _ => false)

theorem resolve_value (x : Input h) :
    (resolve h).tag ((resolve h).tree.run (probe h x)) = value h x := by
  classical
  letI := finiteAddr h
  unfold resolve
  rw [scan_value _ _ _ _ (by simp), pack_probe]

theorem path_total (T : M3Paid.Tree (Address h)) (u : Rec h) (b : Bool) :
    (∑ t : T.Leaf, pick b (row (seq u (path T t)))) = pick b (row u) := by
  classical
  suffices step : (∑ t : T.Leaf, mass (law h b) (fun x =>
      (seq u (path T t)).test (fun q v => probe h x q == v))) =
      mass (law h b) (fun x => u.test (fun q v => probe h x q == v)) by
    cases b <;> exact step
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [seq, path, Bool.and_eq_true, Tree.accepts_run]
  by_cases hx : u.test (fun q v => probe h x q == v) = true <;> simp [hx]

theorem wrong_side (u : Rec h) (t : (resolve h).tree.Leaf) (b : Bool)
    (ne : (resolve h).tag t ≠ b) :
    pick b (row (seq u (path (resolve h).tree t))) = 0 := by
  suffices step : mass (law h b) (fun x =>
      (seq u (path (resolve h).tree t)).test (fun q v => probe h x q == v)) = 0 by
    cases b <;> exact step
  apply Finset.sum_eq_zero
  intro x _
  split
  · rename_i hit
    have ht := (Tree.accepts_run (probe h x) (resolve h).tree t).mp
      (Bool.and_eq_true _ _ |>.mp hit).2
    by_contra hn
    exact ne (by rw [← ht, resolve_value, law_support h b x hn])
  · rfl

theorem resolve_sum (u : Rec h) (f : Bool → Pair → ℝ) (hf : ∀ b, Hom (f b)) :
    (resolve h).fold (fun b p => f b (row (seq u p))) =
      (row u).1 * f false Z + (row u).2 * f true O := by
  rw [fold_eq]
  have step (t : (resolve h).tree.Leaf) :
      let x := row (seq u (path (resolve h).tree t))
      f ((resolve h).tag t) x = pick false x * f false Z + pick true x * f true O := by
    intro x
    have hn : NN x := row_nn _
    cases e : (resolve h).tag t with
    | false =>
      have hz : x.2 = 0 := wrong_side u t true (by simp [e])
      have eq : scale x.1 Z = x := Prod.ext (by simp [scale,Z]) (by simp [scale,Z,hz])
      simpa [eq, pick, hz] using hf false x.1 hn.1 Z (by simp [NN,Z])
    | true =>
      have hz : x.1 = 0 := wrong_side u t false (by simp [e])
      have eq : scale x.2 O = x := Prod.ext (by simp [scale,O,hz]) (by simp [scale,O])
      simpa [eq, pick, hz] using hf true x.2 hn.2 O (by simp [NN,O])
  simp only [step, Finset.sum_add_distrib, ← Finset.sum_mul, path_total]
  rfl

theorem resolve_fresh (f : Bool → Pair → ℝ) (hf : ∀ b, Hom (f b)) :
    (resolve h).fold (fun b p => f b (row p)) = f false Z + f true O := by
  simpa [I] using resolve_sum (h := h) empty f hf

/-- Match the two continuations separately. The premise on each one is
pointwise on fine records, before any of their weights have been added. -/
theorem branch (k : Bool → Rec h → ℝ) (f₀ f₁ : Pair → ℝ)
    (h₀ : Hom f₀) (h₁ : Hom f₁)
    (e₀ : ∀ t, k false t = f₀ (row t)) (e₁ : ∀ t, k true t = f₁ (row t)) :
    (resolve h).fold k = f₀ Z + f₁ O := by
  let f := fun b : Bool => if b then f₁ else f₀
  have hf : ∀ b, Hom (f b) := by rintro (_|_); exact h₀; exact h₁
  have eq : k = fun b p => f b (row p) := by
    funext b t
    cases b
    · exact e₀ t
    · exact e₁ t
  rw [eq, resolve_fresh f hf]
  rfl

theorem nnZ : NN Z := by simp [NN,Z]
theorem nnO : NN O := by simp [NN,O]
theorem nnI : NN I := by simp [NN,I]
theorem nnE : NN E := by norm_num [NN,E]

theorem hom_add {f g : Pair → ℝ} (hf : Hom f) (hg : Hom g) :
    Hom (fun x => f x + g x) := by
  intro t ht x hx
  dsimp only
  rw [hf t ht x hx, hg t ht x hx, mul_add]

theorem hom_zero : Hom (fun _ => 0) := by intro t _ x _; rw [mul_zero]

theorem hom_fold (p : Test h A) (f : A → Rec h → Pair → ℝ)
    (hf : ∀ a u, Hom (f a u)) : Hom (fun x => p.fold (fun a u => f a u x)) := by
  intro t ht x hx
  dsimp only
  rw [fold_eq, fold_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => hf _ _ t ht x hx)

def Pay := Pair → Pair → Pair → ℝ

structure Separate (g : Pay) : Prop where
  first : ∀ y z, NN y → NN z → Hom (fun x => g x y z)
  second : ∀ x z, NN x → NN z → Hom (fun y => g x y z)
  third : ∀ x y, NN x → NN y → Hom (fun z => g x y z)

theorem parent_nn {x y z : Pair} (hx : NN x) (hy : NN y) (hz : NN z) : NN (JointCost.parent x y z) := by
  obtain ⟨a,b⟩ := hx
  obtain ⟨c,d⟩ := hy
  obtain ⟨e,g⟩ := hz
  simp only [NN, scale, JointCost.parent, P, Prod.fst_swap, Prod.snd_swap]
  constructor <;> positivity

theorem parent_hom {f : Pair → ℝ} (hf : Hom f) :
    Separate (fun x y z => f (JointCost.parent x y z)) := by
  constructor <;> intro x y hx hy t ht z hz <;> dsimp only
  · rw [show JointCost.parent (scale t z) x y = scale t (JointCost.parent z x y) by
      ext <;> simp [scale, JointCost.parent, P] <;> ring]
    exact hf _ ht _ (parent_nn hz hx hy)
  · rw [show JointCost.parent x (scale t z) y = scale t (JointCost.parent x z y) by
      ext <;> simp [scale, JointCost.parent, P] <;> ring]
    exact hf _ ht _ (parent_nn hx hz hy)
  · rw [show JointCost.parent x y (scale t z) = scale t (JointCost.parent x y z) by
      ext <;> simp [scale, JointCost.parent, P] <;> ring]
    exact hf _ ht _ (parent_nn hx hy hz)

theorem gate_hom {f : Pair → ℝ} (hf : Hom f) :
    Separate (fun x y z => f (gate x y z)) := by
  apply parent_hom (f := fun x => f (scale (1/3) x))
  intro t ht x hx
  dsimp only
  rw [show scale (1/3) (scale t x) = scale t (scale (1/3) x) by
    ext <;> simp [scale] <;> ring]
  exact hf t ht _ ⟨mul_nonneg (by norm_num) hx.1, mul_nonneg (by norm_num) hx.2⟩

/-! ## The split inside a fresh block -/

inductive Event where
  | stay
  | depart
  | residual
  deriving DecidableEq

open Event

def attempt : (n : ℕ) → Test n Event
  | 0 => done residual
  | n+1 => atChild 0 (resolve n) fun b =>
    if b then done depart else atChild 1 (resolve n) fun c =>
      if c then atChild 2 (attempt n) done else done stay

/-- One step, still a sum over actual child transcripts. -/
theorem attempt_step (f : Event → Pair → ℝ) (hf : ∀ a, Hom (f a)) (n : ℕ) :
    measure (attempt (n+1)) f =
      f stay (gate Z Z I) +
      measure (attempt n) (fun a z => f a (gate Z O z)) +
      f depart (gate O I I) := by
  have hs (a) := gate_hom (hf a)
  rw [attempt, measure_gate, at0]
  refine branch _
    (fun x => f stay (gate x Z I) + measure (attempt n) (fun a z => f a (gate x O z)))
    (fun x => f depart (gate x I I)) ?_ ((hs depart).first I I nnI nnI) ?_ ?_
  · apply hom_add ((hs stay).first Z I nnZ nnI)
    exact hom_fold (attempt n) (fun a t x => f a (gate x O (row t)))
      (fun a t => (hs a).first O _ nnO (row_nn t))
  · intro u
    simp only [Bool.false_eq_true, ↓reduceIte, left_id, at1]
    refine branch _ (fun y => f stay (gate (row u) y I))
      (fun y => measure (attempt n) (fun a z => f a (gate (row u) y z)))
      ((hs stay).second _ _ (row_nn u) nnI) ?_ ?_ ?_
    · exact hom_fold (attempt n) (fun a t y => f a (gate (row u) y (row t)))
        (fun a t => (hs a).second _ _ (row_nn u) (row_nn t))
    · intro v; simp
    · intro v; simp [measure]
  · intro u; simp

def tail (n : ℕ) : ℝ := (1/3 : ℝ)^n

def alpha (n : ℕ) : ℝ := 1 - tail n

theorem attempt_formula (f : Event → Pair → ℝ) (hf : ∀ a, Hom (f a)) (n : ℕ) :
    measure (attempt n) f =
      alpha n * (f depart E + f stay Z / 2) + tail n * f residual I := by
  induction n with
  | zero => simp [attempt, measure, fold, alpha, tail]
  | succ n ih =>
    have d : gate O I I = scale (2/3) E := by
      norm_num [gate, scale, JointCost.parent, P, O, I, E]
    have c : gate Z Z I = scale (1/3) Z := by
      norm_num [gate, scale, JointCost.parent, P, Z, I]
    have r (z) : gate Z O z = scale (1/3) z := by
      simp [gate, scale, JointCost.parent, P, Z, O]
    have recStep : measure (attempt n) (fun a z => f a (gate Z O z)) =
        1/3 * measure (attempt n) f := by
      unfold measure
      rw [fold_eq, fold_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      rw [r]
      exact hf _ _ (by norm_num) _ (row_nn _)
    rw [attempt_step f hf, d, c, recStep, ih, hf depart _ (by norm_num) _ nnE,
        hf stay _ (by norm_num) _ nnZ]
    unfold alpha tail
    rw [pow_succ]
    ring

/-- Actual side probabilities of the three tagged sets of paths. -/
def eventMass (n : ℕ) (a : Event) : Pair :=
  let p := attempt n
  let sideMass := fun b => ∑ t : p.tree.Leaf,
    if p.tag t = a then terminal (law n b) (probe n) p.tree t else 0
  (sideMass false, sideMass true)

def inventory (n : ℕ) : Event → Pair
  | stay => scale (alpha n / 2) Z
  | depart => scale (alpha n) E
  | Event.residual => scale (tail n) I

theorem event_inventory (n : ℕ) (a : Event) : eventMass n a = inventory n a := by
  have sideSum (b : Bool) : pick b (eventMass n a) = pick b (inventory n a) := by
    let f := fun e x => if e = a then pick b x else 0
    have hf (e) : Hom (f e) := by
      intro t _ x _
      cases b <;> by_cases he : e = a <;> simp [f, he, pick, scale]
    have eq : pick b (eventMass n a) = measure (attempt n) f := by
      unfold measure
      rw [fold_eq]
      cases b <;> rfl
    rw [eq, attempt_formula f hf]
    cases a <;> cases b <;> simp [f, inventory, pick, scale, Z, E, I]
    ring
  exact Prod.ext (sideSum false) (sideSum true)

def direction : Event → Pair
  | stay => Z
  | depart => E
  | Event.residual => I

/-- Each fine record lies on its own event's ray, even before aggregation.
Use the absolute determinant as a nonnegative homogeneous test. -/
theorem path_ray (n : ℕ) (t : (attempt n).tree.Leaf) :
    let T := (attempt n).tree
    let x := (terminal (law n false) (probe n) T t, terminal (law n true) (probe n) T t)
    ∃ w : ℝ, 0 ≤ w ∧ x = scale w (direction ((attempt n).tag t)) := by
  intro T x
  let defect := fun a (y : Pair) =>
    |y.1 * (direction a).2 - y.2 * (direction a).1|
  have hd (a) : Hom (defect a) := by
    intro u hu y _
    dsimp only [defect, scale]
    rw [mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hu]
  have hs : measure (attempt n) defect = 0 := by
    rw [attempt_formula defect hd]
    norm_num [defect, direction, Z, E, I]
  unfold measure at hs
  rw [fold_eq] at hs
  have hz : defect ((attempt n).tag t) x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hs t (Finset.mem_univ t)
  have hdet := sub_eq_zero.mp (abs_eq_zero.mp hz)
  have nn : NN x := row_nn (path T t)
  cases e : (attempt n).tag t <;> rw [e] at hdet
  · refine ⟨x.1, nn.1, Prod.ext ?_ ?_⟩ <;> simp [direction, scale, Z] at hdet ⊢
    exact hdet.symm
  · refine ⟨x.2, nn.2, Prod.ext ?_ ?_⟩ <;> simp [direction, scale, E] at hdet ⊢
    exact hdet
  · refine ⟨x.1, nn.1, Prod.ext ?_ ?_⟩ <;> simp [direction, scale, I] at hdet ⊢
    exact hdet.symm

/-! ## Two outer trees and their inventories -/

def Pure (x : Pair) := x.1 = 0 ∨ x.2 = 0

def Vanishes (g : Pay) :=
  ∀ x y z, NN x → NN y → NN z → Pure x → Pure y → Pure z → g x y z = 0

def finish (n : ℕ) : Trial n Unit :=
  atChild 0 (resolve n) fun _ =>
  atChild 1 (resolve n) fun _ =>
  atChild 2 (resolve n) fun _ => done ()

theorem resolve_pure (u : Rec h) (t : (resolve h).tree.Leaf) :
    Pure (row (seq u (path (resolve h).tree t))) := by
  cases e : (resolve h).tag t with
  | false => exact Or.inr (wrong_side u t true (by simp [e]))
  | true => exact Or.inl (wrong_side u t false (by simp [e]))

theorem finish_zero {g : Pay} (hz : Vanishes g) (u v w : Rec h) :
    collect (finish h) (fun _ => g) u v w = 0 := by
  simp only [finish, at0, at1, at2, settled, fold_eq]
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro c _
  exact hz _ _ _ (row_nn _) (row_nn _) (row_nn _)
    (resolve_pure u a) (resolve_pure v b) (resolve_pure w c)

def leaveFirst (n : ℕ) : Trial n Unit :=
  atChild 1 (resolve n) fun b =>
  atChild 2 (resolve n) fun c =>
    if b || c then finish n else done ()

def leaveSecond (n : ℕ) : Trial n Unit :=
  atChild 2 (resolve n) fun c => if c then finish n else done ()

def second (n : ℕ) : Trial n Unit :=
  atChild 1 (attempt n) fun
    | stay => done ()
    | depart => leaveSecond n
    | Event.residual => finish n

def first (n : ℕ) (next : Trial n Unit) : Trial n Unit :=
  atChild 0 (attempt n) fun
    | stay => next
    | depart => leaveFirst n
    | Event.residual => finish n

def once (n : ℕ) := first n (done ())
def twice (n : ℕ) := first n (second n)

theorem leave_first_score {g : Pay} (hg : Separate g) (hz : Vanishes g) (u : Rec h) :
    collect (leaveFirst h) (fun _ => g) u empty empty = g (row u) Z Z := by
  rw [leaveFirst, at1]
  have left (v : Rec h) :
      collect (atChild 2 (resolve h) (fun c => if false || c then finish h else done ()))
        (fun _ => g) u v empty = g (row u) (row v) Z := by
    rw [at2, ← add_zero (g _ _ Z)]
    refine branch _ (fun z => g (row u) (row v) z) (fun _ => 0)
      (hg.third _ _ (row_nn _) (row_nn _)) hom_zero ?_ ?_
    · intro t; simp
    · intro t; simp [finish_zero hz]
  rw [← add_zero (g _ Z Z)]
  refine branch _ (fun y => g (row u) y Z) (fun _ => 0)
    (hg.second _ _ (row_nn _) nnZ) hom_zero ?_ ?_
  · intro t; exact (left_id t) ▸ left t
  · intro t; simp only [at2, Bool.true_or, ↓reduceIte, finish_zero hz, fold_eq,
      Finset.sum_const_zero]

theorem leave_second_score {g : Pay} (hg : Separate g) (hz : Vanishes g) (u v : Rec h) :
    collect (leaveSecond h) (fun _ => g) u v empty = g (row u) (row v) Z := by
  rw [leaveSecond, at2, ← add_zero (g _ _ Z)]
  refine branch _ (fun z => g (row u) (row v) z) (fun _ => 0)
    (hg.third _ _ (row_nn _) (row_nn _)) hom_zero ?_ ?_
  · intro t; simp
  · intro t; simp [finish_zero hz]

theorem fold_attempt (k : Event → Rec h → ℝ) (c d : Pair → ℝ)
    (hc : Hom c) (hd : Hom d)
    (ec : ∀ t, k stay t = c (row t)) (ed : ∀ t, k depart t = d (row t))
    (er : ∀ t, k Event.residual t = 0) :
    (attempt h).fold k = alpha h * (d E + c Z / 2) := by
  let f : Event → Pair → ℝ
    | stay => c
    | depart => d
    | Event.residual => fun _ => 0
  have hf (a) : Hom (f a) := by
    cases a
    · exact hc
    · exact hd
    · exact hom_zero
  have eq : k = fun a p => f a (row p) := by
    funext a p
    cases a
    · exact ec p
    · exact ed p
    · exact er p
  rw [eq]
  change measure _ f = _
  rw [attempt_formula _ hf]
  simp [f]

theorem second_score {g : Pay} (hg : Separate g) (hz : Vanishes g) (u : Rec h) :
    collect (second h) (fun _ => g) u empty empty =
      alpha h * (g (row u) E Z + g (row u) Z I / 2) := by
  rw [second, at1]
  refine fold_attempt _ (fun y => g (row u) y I) (fun y => g (row u) y Z)
    (hg.second _ _ (row_nn _) nnI) (hg.second _ _ (row_nn _) nnZ) ?_ ?_ ?_
  · intro t; simp
  · intro t; simp [leave_second_score hg hz]
  · intro t; exact finish_zero hz _ _ _

theorem first_score {g : Pay} (hg : Separate g) (hz : Vanishes g)
    (p : Trial h Unit) (c : Pair → ℝ) (hc : Hom c)
    (hnext : ∀ u, collect p (fun _ => g) u empty empty = c (row u)) :
    collect (first h p) (fun _ => g) empty empty empty =
      alpha h * (g E Z Z + c Z / 2) := by
  rw [first, at0]
  refine fold_attempt _ c (fun x => g x Z Z) hc (hg.first _ _ nnZ nnZ) ?_ ?_ ?_
  · intro t; simp [hnext]
  · intro t; simp [leave_first_score hg hz]
  · intro t; exact finish_zero hz _ _ _

/-! ## Caching repeated probes

Only a literal contradiction on one address is discarded here. Zero
probability under both parent laws would be insufficient for this step.
-/

abbrev Memory (Q : Type) := Q → Option Bool

def blank : Memory Q := fun _ => none

def cache [DecidableEq Q] (m : Memory Q) : M3Paid.Tree Q → M3Paid.Tree Q
  | .stop => .stop
  | .ask q l r =>
    match m q with
    | some false => cache m l
    | some true => cache m r
    | none => .ask q (cache (Function.update m q (some false)) l)
                      (cache (Function.update m q (some true)) r)

def Fresh [DecidableEq Q] (m : Memory Q) : M3Paid.Tree Q → Prop
  | .stop => True
  | .ask q l r => m q = none ∧ Fresh (Function.update m q (some false)) l ∧
      Fresh (Function.update m q (some true)) r

theorem cache_fresh [DecidableEq Q] (m : Memory Q) (T : M3Paid.Tree Q) :
    Fresh m (cache m T) := by
  induction T generalizing m with
  | stop => trivial
  | ask q l r il ir =>
    rw [cache]
    cases e : m q with
    | none => exact ⟨e, il _, ir _⟩
    | some b => cases b; exact il _; exact ir _

def Knows (p : Record Q) (m : Memory Q) :=
  ∀ q b, m q = some b → ∀ f, p.test f = true → f q b = true

def Clash (p : Record Q) :=
  ∃ q, ∀ f, p.test f = true → f q false = true ∧ f q true = true

def push (p : Record Q) (q : Q) (b : Bool) : Record Q := seq p (cons q b empty)

theorem push_known [DecidableEq Q] {m : Memory Q} {p : Record Q} (hp : Knows p m)
    (q : Q) (b : Bool) : Knows (push p q b) (Function.update m q (some b)) := by
  intro a v hv f hf
  simp [push, seq, cons, empty] at hf
  by_cases e : a = q
  · subst a; simp at hv; subst v; exact hf.2
  · exact hp a v (by simpa [e] using hv) f hf.1

def along (s : Record Q → ℝ) (p : Record Q) (T : M3Paid.Tree Q) :=
  ∑ t : T.Leaf, s (seq p (path T t))

theorem along_ask (s : Record Q → ℝ) (p : Record Q) (q : Q) (l r : M3Paid.Tree Q) :
    along s p (.ask q l r) = along s (push p q false) l + along s (push p q true) r := by
  unfold along
  rw [Tree.sum_ask]
  have step (b : Bool) (v : Record Q) : seq (push p q b) v = seq p (cons q b v) := by
    apply Record.ext; intro f; simp [push, seq, empty, cons, Bool.and_assoc]
  simp only [step]
  rfl

theorem cache_sum [DecidableEq Q] (s : Record Q → ℝ) (zero : ∀ p, Clash p → s p = 0)
    (T : M3Paid.Tree Q) {p : Record Q} {m : Memory Q} (hp : Knows p m) :
    along s p (cache m T) = along s p T := by
  induction T generalizing p m with
  | stop => rfl
  | ask q l r il ir =>
    rw [cache, along_ask s p q]
    cases e : m q with
    | none =>
      exact (along_ask _ _ _ _ _).trans (congrArg₂ (· + ·)
        (il (push_known hp q false)) (ir (push_known hp q true)))
    | some b =>
      have same : push p q b = p := by
        apply Record.ext; intro f
        cases ht : p.test f with
        | false => simp [push, seq, ht]
        | true => simp [push, seq, ht, cons, empty, hp _ _ e f ht]
      have bad (U : M3Paid.Tree Q) : along s (push p q (!b)) U = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        apply zero
        refine ⟨q, ?_⟩
        intro f hf
        simp only [seq, push, cons, empty, Bool.and_eq_true] at hf
        have h1 := hp _ _ e f hf.1.1
        have h2 := hf.1.2.1
        cases b
        · exact ⟨h1,h2⟩
        · exact ⟨h2,h1⟩
      cases b <;> simp only [Bool.not_false, Bool.not_true] at bad
      · rw [same, bad r, add_zero]; exact il hp
      · rw [same, bad l, zero_add]; exact ir hp

def grade (g : Pay) (p : Record (J × Address h)) :=
  g (row (project 0 p)) (row (project 1 p)) (row (project 2 p))

theorem clash_zero {g : Pay} (hg : Separate g) (p : Record (J × Address h))
    (hp : Clash p) : grade g p = 0 := by
  obtain ⟨⟨i,q⟩,bad⟩ := hp
  have no (x : Input h) :
      (project i p).test (fun a b => probe h x a == b) ≠ true := by
    intro ht
    obtain ⟨a,b⟩ := bad (Tree.inside i (probe h) x) ht
    cases e : probe h x q <;> simp [Tree.inside, e] at a b
  have hn : row (project i p) = scale 0 I := by simp [row, mass, no, scale]
  have casesJ : ∀ j : J, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  unfold grade
  rcases casesJ i with rfl | rfl | rfl
  · rw [hn]
    exact (hg.first _ _ (row_nn _) (row_nn _) 0 le_rfl I nnI).trans (zero_mul _)
  · rw [hn]
    exact (hg.second _ _ (row_nn _) (row_nn _) 0 le_rfl I nnI).trans (zero_mul _)
  · rw [hn]
    exact (hg.third _ _ (row_nn _) (row_nn _) 0 le_rfl I nnI).trans (zero_mul _)

/-- Equation (9) before specifying the leaf function. The pairs are
exactly Paid.likelihood on the children. No parent probability multiplier. -/
def total (g : Pay) (T : M3Paid.Tree (J × Address h)) :=
  ∑ t : T.Leaf, let l := likelihood (law h) (probe h) T t
    g (l 0 false, l 0 true) (l 1 false, l 1 true) (l 2 false, l 2 true)

open Classical in
def physical (p : Trial h Unit) := cache blank p.tree

open Classical in
theorem physical_fresh (p : Trial h Unit) : Fresh blank (physical p) :=
  cache_fresh blank p.tree

theorem total_physical {g : Pay} (hg : Separate g) (p : Trial h Unit) :
    total g (physical p) = collect p (fun _ => g) empty empty empty := by
  classical
  have eq (T : M3Paid.Tree (J × Address h)) :
      total g T = along (grade g) empty T := by
    simp only [along, left_id]
    rfl
  rw [eq, physical, cache_sum _ (clash_zero hg) _ (by intro q b e; cases e)]
  simp only [collect, fold_eq, along, left_id]
  rfl

theorem once_inventory {g : Pay} (hg : Separate g) (hz : Vanishes g) (n : ℕ) :
    total g (physical (once n)) = alpha n * (g E Z Z + g Z I I / 2) := by
  rw [total_physical hg]
  exact first_score hg hz (done ()) (fun x => g x I I) (hg.first _ _ nnI nnI) (by simp)

theorem twice_inventory {g : Pay} (hg : Separate g) (hz : Vanishes g) (n : ℕ) :
    total g (physical (twice n)) =
      alpha n * g E Z Z + alpha n ^ 2 * (g Z E Z / 2 + g Z Z I / 4) := by
  rw [total_physical hg, twice, first_score hg hz (second n)
    (fun x => alpha n * (g x E Z + g x Z I / 2)) _ (second_score hg hz)]
  · ring
  · intro t ht x hx
    have a := hg.first _ _ nnE nnZ t ht x hx
    have b := hg.first _ _ nnZ nnI t ht x hx
    dsimp only at a b ⊢
    rw [a,b]
    ring

/-! ## Equation (9)

K takes a coefficient pair followed by a mass pair. Only the unit
representatives of the boundary conditions needed below are listed.
-/

structure Boundary (U : Pair → ℝ) (K : Pair → Pair → ℝ) : Prop where
  scaleU : Hom U
  scaleC : ∀ x, NN x → Hom (fun c => K c x)
  scaleX : ∀ c, NN c → Hom (K c)
  axesU : ∀ x, NN x → Pure x → U x = 0
  axesK : ∀ c x, NN c → NN x → Pure x → K c x = 0
  equalMass : ∀ c, NN c → K c I = c.1 + c.2
  otherSide : ∀ x, NN x → K O x = U x.swap

def coeff (y z : Pair) : Pair := (C y z, D y z)

def credit (K : Pair → Pair → ℝ) (x y z : Pair) := K (coeff y z) x

def endpoint (U : Pair → ℝ) (K : Pair → Pair → ℝ) (s : ℝ) (x y z : Pair) :=
  credit K x y z + credit K y z x + credit K z x y - s * U (JointCost.parent x y z)

variable {U : Pair → ℝ} {K : Pair → Pair → ℝ}

theorem coeff_nn {y z : Pair} (hy : NN y) (hz : NN z) : NN (coeff y z) :=
  ⟨add_nonneg (mul_nonneg hy.2 hz.1) (mul_nonneg hy.1 hz.2), mul_nonneg hy.1 hz.1⟩

theorem credit_hom (hb : Boundary U K) : Separate (credit K) := by
  constructor
  · intro y z hy hz; exact hb.scaleX _ (coeff_nn hy hz)
  · intro x z hx hz t ht y hy
    change K (coeff (scale t y) z) x = t * K (coeff y z) x
    rw [show coeff (scale t y) z = scale t (coeff y z) by
      ext <;> simp [coeff, C, D, scale] <;> ring]
    exact hb.scaleC _ hx _ ht _ (coeff_nn hy hz)
  · intro x y hx hy t ht z hz
    change K (coeff y (scale t z)) x = t * K (coeff y z) x
    rw [show coeff y (scale t z) = scale t (coeff y z) by
      ext <;> simp [coeff, C, D, scale] <;> ring]
    exact hb.scaleC _ hx _ ht _ (coeff_nn hy hz)

theorem hom_diff {a b c d : Pair → ℝ} (ha : Hom a) (hb : Hom b) (hc : Hom c)
    (hd : Hom d) (s : ℝ) : Hom (fun x => a x + b x + c x - s * d x) := by
  intro t ht x hx
  dsimp only
  rw [ha _ ht _ hx, hb _ ht _ hx, hc _ ht _ hx, hd _ ht _ hx]
  ring

theorem endpoint_hom (hb : Boundary U K) (s : ℝ) : Separate (endpoint U K s) := by
  have c := credit_hom hb
  have u := parent_hom hb.scaleU
  constructor
  · intro y z hy hz
    exact hom_diff (c.first _ _ hy hz) (c.third _ _ hy hz) (c.second _ _ hz hy)
      (u.first _ _ hy hz) s
  · intro x z hx hz
    exact hom_diff (c.second _ _ hx hz) (c.first _ _ hz hx) (c.third _ _ hz hx)
      (u.second _ _ hx hz) s
  · intro x y hx hy
    exact hom_diff (c.third _ _ hx hy) (c.second _ _ hy hx) (c.first _ _ hx hy)
      (u.third _ _ hx hy) s

theorem pure_parent {x y z : Pair} (px : Pure x) (py : Pure y) (pz : Pure z) :
    Pure (JointCost.parent x y z) := by
  rcases px with px|px <;> rcases py with py|py <;> rcases pz with pz|pz <;>
    simp [Pure, JointCost.parent, P, px, py, pz]

theorem endpoint_zero (hb : Boundary U K) (s : ℝ) : Vanishes (endpoint U K s) := by
  intro x y z hx hy hz px py pz
  unfold endpoint credit
  rw [hb.axesK _ _ (coeff_nn hy hz) hx px, hb.axesK _ _ (coeff_nn hz hx) hy py,
    hb.axesK _ _ (coeff_nn hx hy) hz pz,
    hb.axesU _ (parent_nn hx hy hz) (pure_parent px py pz)]
  ring

def bend (U : Pair → ℝ) := U (1,1/2)

theorem endpoint_rows (hb : Boundary U K) (s : ℝ) :
    endpoint U K s E Z Z = bend U ∧
    endpoint U K s Z E Z = bend U ∧
    endpoint U K s Z I I = 4 - 2 * s * bend U ∧
    endpoint U K s Z Z I = 1 := by
  have zz : Pure Z := Or.inr rfl
  have a (x y) (hx : NN x) (hy : NN y) : credit K Z x y = 0 :=
    hb.axesK _ _ (coeff_nn hx hy) nnZ zz
  have b (x y) (hx : NN x) (hy : NN y) :
      credit K I x y = C x y + D x y := hb.equalMass _ (coeff_nn hx hy)
  have d : credit K E Z Z = bend U := by
    unfold credit
    rw [show coeff Z Z = O by norm_num [coeff, C, D, O, Z], hb.otherSide E nnE]
    rfl
  have u := hb.axesU _ nnZ zz
  have w : U (2,1) = 2 * bend U := by
    simpa [bend, scale] using hb.scaleU 2 (by norm_num) (1,1/2) (by norm_num [NN])
  have p : JointCost.parent E Z Z = Z := by norm_num [JointCost.parent, P, E, Z]
  have q : JointCost.parent Z E Z = Z := by norm_num [JointCost.parent, P, E, Z]
  have r : JointCost.parent Z I I = (2,1) := by norm_num [JointCost.parent, P, I, Z]
  have t : JointCost.parent Z Z I = Z := by norm_num [JointCost.parent, P, I, Z]
  simp only [endpoint, a _ _ nnE nnZ, a _ _ nnZ nnE, a _ _ nnI nnI, a _ _ nnZ nnI,
    a _ _ nnI nnZ, b _ _ nnZ nnZ, b _ _ nnZ nnI, b _ _ nnI nnZ, d, p, q, r, t, u, w]
  norm_num [C, D, I, Z]
  ring

theorem physical_once (hb : Boundary U K) (s : ℝ) (n : ℕ) :
    total (endpoint U K s) (physical (once n)) =
      alpha n * (bend U + (4 - 2 * s * bend U) / 2) := by
  obtain ⟨a,_,c,_⟩ := endpoint_rows hb s
  rw [once_inventory (endpoint_hom hb s) (endpoint_zero hb s), a, c]

theorem physical_twice (hb : Boundary U K) (s : ℝ) (n : ℕ) :
    total (endpoint U K s) (physical (twice n)) =
      alpha n * bend U + alpha n ^ 2 * (bend U / 2 + 1/4) := by
  obtain ⟨a,b,_,d⟩ := endpoint_rows hb s
  rw [twice_inventory (endpoint_hom hb s) (endpoint_zero hb s), a, b, d]

/-! ## Limits and obstruction -/

open Filter

theorem tail_limit : Tendsto tail atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem alpha_limit : Tendsto alpha atTop (𝓝 1) := by
  simpa [alpha] using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub tail_limit

def ideal : Event → Pair
  | stay => (1/2, 0)
  | depart => (1/2, 1)
  | Event.residual => (0, 0)

theorem event_limit (a : Event) :
    Tendsto (fun n => eventMass n a) atTop (𝓝 (ideal a)) := by
  simp_rw [event_inventory]
  cases a
  · simpa [inventory, ideal, scale, Z] using
      (alpha_limit.div_const 2).prod_mk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
  · simpa [inventory, ideal, scale, E] using
      (alpha_limit.mul_const (2 : ℝ)⁻¹).prod_mk_nhds alpha_limit
  · simpa [inventory, ideal, scale, I] using tail_limit.prod_mk_nhds tail_limit

theorem attempt_limit (f : Event → Pair → ℝ) (hf : ∀ a, Hom (f a)) :
    Tendsto (fun n => measure (attempt n) f) atTop (𝓝 (f depart E + f stay Z / 2)) := by
  simp_rw [attempt_formula f hf]
  simpa using (alpha_limit.mul_const (f depart E + f stay Z / 2)).add
    (tail_limit.mul_const (f Event.residual I))

theorem once_limit (hb : Boundary U K) (s : ℝ) :
    Tendsto (fun n => total (endpoint U K s) (physical (once n)))
      atTop (𝓝 (bend U + (4 - 2 * s * bend U) / 2)) := by
  simp_rw [physical_once hb]
  simpa using alpha_limit.mul_const (bend U + (4 - 2 * s * bend U) / 2)

theorem twice_limit (hb : Boundary U K) (s : ℝ) :
    Tendsto (fun n => total (endpoint U K s) (physical (twice n)))
      atTop (𝓝 (bend U + (bend U / 2 + 1/4))) := by
  simp_rw [physical_twice hb]
  simpa using (alpha_limit.mul_const (bend U)).add
    ((alpha_limit.pow 2).mul_const (bend U / 2 + 1/4))

open Classical in
def Compares (U : Pair → ℝ) (K : Pair → Pair → ℝ) (s : ℝ) (n : ℕ) :=
  ∀ T : M3Paid.Tree (J × Address n), Fresh blank T → total (endpoint U K s) T ≤ 9 - 3*s

/-- Even an unbounded subsequence of child heights suffices. -/
theorem physical_tests (hb : Boundary U K) {s : ℝ}
    (h : ∃ᶠ n in atTop, Compares U K s n) :
    bend U + (4 - 2 * s * bend U) / 2 ≤ 9 - 3*s ∧
    bend U + (bend U / 2 + 1/4) ≤ 9 - 3*s := by
  exact ⟨le_of_tendsto_of_frequently (once_limit hb s)
           (h.mono fun n hn => hn _ (physical_fresh (once n))),
         le_of_tendsto_of_frequently (twice_limit hb s)
           (h.mono fun n hn => hn _ (physical_fresh (twice n)))⟩

def ceiling : ℝ := (29 + Real.sqrt 1177) / 24

theorem above_ceiling {s : ℝ} (hs : ceiling < s) (b : ℝ) :
    9 - 3*s < b + (4 - 2 * s * b) / 2 ∨ 9 - 3*s < b + (b / 2 + 1/4) := by
  unfold ceiling at hs
  have hn := Real.sqrt_nonneg (1177 : ℝ)
  have hp : 0 ≤ s-1 := by linarith
  by_contra! bad
  have quad : 12*s^2 - 29*s - 7 ≤ 0 := by
    linarith [bad.1, mul_le_mul_of_nonneg_left bad.2 hp]
  have hd : 0 < (24*s - 29 - Real.sqrt 1177) * (24*s - 29 + Real.sqrt 1177) :=
    mul_pos (by linarith) (by linarith)
  linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1177 by norm_num)]

theorem physical_ceiling (hb : Boundary U K) {s : ℝ}
    (h : ∃ᶠ n in atTop, Compares U K s n) : s ≤ ceiling := by
  obtain ⟨a,b⟩ := physical_tests hb h
  exact le_of_not_gt (fun hs => (above_ceiling hs (bend U)).elim (not_lt_of_ge a) (not_lt_of_ge b))

/-- If the rate is too large, one fixed choice of family works at every
sufficiently large height. No continuity of the discounts is assumed. -/
theorem eventual_failure (hb : Boundary U K) {s : ℝ} (hs : ceiling < s) :
    (∀ᶠ n in atTop, 9 - 3*s < total (endpoint U K s) (physical (once n))) ∨
    (∀ᶠ n in atTop, 9 - 3*s < total (endpoint U K s) (physical (twice n))) := by
  rcases above_ceiling hs (bend U) with a|b
  · exact Or.inl ((once_limit hb s).eventually (lt_mem_nhds a))
  · exact Or.inr ((twice_limit hb s).eventually (lt_mem_nhds b))

/-! ## A finite deterministic event cannot implement the ideal split -/

def denom : ℕ → ℕ
  | 0 => 1
  | n+1 => 3 * denom n ^ 3

theorem denom_odd (n : ℕ) : Odd (denom n) := by
  induction n with
  | zero => exact odd_one
  | succ n ih => exact (show Odd (3 : ℕ) by decide).mul ih.pow

theorem sum_naturals [Fintype A] (f : A → ℝ) (hf : ∀ a, ∃ m : ℕ, f a = m) :
    ∃ m : ℕ, ∑ a, f a = m := by
  choose k hk using hf
  exact ⟨∑ a, k a, by simp [hk]⟩

theorem law_grid (n : ℕ) (b : Bool) (x : Input n) :
    ∃ m : ℕ, (denom n : ℝ) * law n b x = m := by
  induction n generalizing b with
  | zero =>
    by_cases e : x = b
    · exact ⟨1, by simp [denom, law, point, e]⟩
    · exact ⟨0, by simp [denom, law, point, e]⟩
  | succ n ih =>
    let f := fun r => product (given (law n) b r) x
    have eq : (denom (n+1) : ℝ) * law (n+1) b x = ∑ r, (denom n : ℝ)^3 * f r := by
      change (denom (n+1) : ℝ) * (1/3 * ∑ r, f r) = _
      rw [← Finset.mul_sum, denom]
      push_cast
      ring
    rw [eq]
    apply sum_naturals
    intro r
    obtain ⟨u,hu⟩ := ih (side b r 0) (x 0)
    obtain ⟨v,hv⟩ := ih (side b r 1) (x 1)
    obtain ⟨w,hw⟩ := ih (side b r 2) (x 2)
    refine ⟨u*v*w, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, ← hu, ← hv, ← hw]
    simp [f, product, given, Fin.prod_univ_succ]
    ring

theorem event_grid (n : ℕ) (b : Bool) (p : Input n → Bool) :
    ∃ m : ℕ, (denom n : ℝ) * mass (law n b) p = m := by
  unfold mass
  rw [Finset.mul_sum]
  apply sum_naturals
  intro x
  split
  · exact law_grid n b x
  · exact ⟨0, by simp⟩

/-- Includes unions of leaves of any physical deterministic query tree. -/
theorem no_exact_half (n : ℕ) (b : Bool) (p : Input n → Bool) :
    mass (law n b) p ≠ 1/2 := by
  intro eq
  obtain ⟨k,hk⟩ := event_grid n b p
  rw [eq] at hk
  have hr : (denom n : ℝ) = (k : ℝ) + k := by linarith
  have hn : denom n = k + k := by exact_mod_cast hr
  exact (Nat.odd_iff_not_even.mp (denom_odd n)) ⟨k, hn⟩

/-! ## Check the specific discounts of the joint certificate -/

def discount (u : ℝ) (x : Pair) := m x + u * e x

def joint (u : ℝ) (c x : Pair) := F u c.1 c.2 x

theorem m_scale (t : ℝ) (ht : 0 ≤ t) (x : Pair) : m (scale t x) = t * m x :=
  (mul_min_of_nonneg _ _ ht).symm

theorem e_scale (t : ℝ) (ht : 0 ≤ t) (x : Pair) : e (scale t x) = t * e x := by
  simp only [e, scale, mul_min_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht, mul_sub, mul_zero]

theorem pure_discounts {x : Pair} (hx : NN x) (px : Pure x) :
    m x = 0 ∧ e x = 0 ∧ e x.swap = 0 := by
  rcases px with h|h <;>
    simp [m, e, h, hx.1, hx.2, max_eq_left, max_eq_right, min_eq_left, min_eq_right]

theorem joint_boundary (u : ℝ) : Boundary (discount u) (joint u) := by
  constructor
  · intro t ht x _
    simp only [discount, m_scale _ ht, e_scale _ ht]
    ring
  · intro x _ t ht c _
    have fac (a b : ℝ) :
        max (t*a - 2*(t*b)) 0 = t * max (a - 2*b) 0 := by
      rw [mul_max_of_nonneg _ _ ht, mul_zero, mul_sub, mul_left_comm t 2 b]
    simp only [joint, F, scale, fac]
    ring
  · intro c _ t ht x _
    have sw : (scale t x).swap = scale t x.swap := rfl
    simp only [joint, F, sw, m_scale _ ht, e_scale _ ht]
    ring
  · intro x hx px
    obtain ⟨a,b,_⟩ := pure_discounts hx px
    simp [discount, a, b]
  · intro c x _ hx px
    obtain ⟨a,b,d⟩ := pure_discounts hx px
    simp [joint, F, a, b, d]
  · intro c _
    simp [joint, F, m, e, I]
  · intro x _
    norm_num [joint, F, discount, O, m, min_comm]

def slope : ℝ := (35 - Real.sqrt 1177) / 6

theorem joint_bend (u : ℝ) : bend (discount u) = 1/2 + u/2 := by
  norm_num [bend, discount, e, m]
  ring

/-- Both actual sequences approach the budget for the stated certificate.
This is an equality of limits, with no universal upper-bound premise. -/
theorem binding :
    Tendsto (fun n => total (endpoint (discount slope) (joint slope) ceiling)
        (physical (once n))) atTop (𝓝 (9 - 3*ceiling)) ∧
    Tendsto (fun n => total (endpoint (discount slope) (joint slope) ceiling)
        (physical (twice n))) atTop (𝓝 (9 - 3*ceiling)) := by
  have h₁ := once_limit (joint_boundary slope) ceiling
  have h₂ := twice_limit (joint_boundary slope) ceiling
  have e₁ : bend (discount slope) + (4 - 2 * ceiling * bend (discount slope)) / 2 =
      9 - 3*ceiling := by
    rw [joint_bend]
    unfold slope ceiling
    linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1177 by norm_num)]
  have e₂ : bend (discount slope) + (bend (discount slope) / 2 + 1/4) =
      9 - 3*ceiling := by
    rw [joint_bend]
    unfold slope ceiling
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact ⟨h₁,h₂⟩

end JointCost.Jail

#print axioms JointCost.Jail.attempt_formula
#print axioms JointCost.Jail.event_inventory
#print axioms JointCost.Jail.path_ray
#print axioms JointCost.Jail.physical_fresh
#print axioms JointCost.Jail.total_physical
#print axioms JointCost.Jail.once_inventory
#print axioms JointCost.Jail.twice_inventory
#print axioms JointCost.Jail.physical_once
#print axioms JointCost.Jail.physical_twice
#print axioms JointCost.Jail.event_limit
#print axioms JointCost.Jail.attempt_limit
#print axioms JointCost.Jail.once_limit
#print axioms JointCost.Jail.twice_limit
#print axioms JointCost.Jail.physical_tests
#print axioms JointCost.Jail.physical_ceiling
#print axioms JointCost.Jail.eventual_failure
#print axioms JointCost.Jail.no_exact_half
#print axioms JointCost.Jail.joint_boundary
#print axioms JointCost.Jail.binding
