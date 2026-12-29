import Init

/-!
# Integer transport on a finite output tree

Each child has its own output tree. A unit is one tick of a common
denominator. No uniform bound on depth or branching is built into a theorem.
-/

set_option autoImplicit false

namespace TreeFlow

/- Finite sums over the children. -/
def sigma : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sigma (fun j => f j.succ)

section
variable {n : Nat}

theorem sigma_congr {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sigma f = sigma g := congrArg sigma (funext h)

@[simp] theorem sigma_zero (n : Nat) : sigma (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sigma, ih]

theorem sigma_add (f g : Fin n → Nat) :
    sigma (fun i => f i + g i) = sigma f + sigma g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sigma]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sigma_mono {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sigma f ≤ sigma g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

theorem sigma_single (f : Fin n → Nat) (i : Fin n)
    (h : ∀ j, j ≠ i → f j = 0) : sigma f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert h
    refine Fin.cases ?_ (fun k => ?_) i
    · intro h
      have z : (fun j : Fin n => f j.succ) = fun _ => 0 :=
        funext (fun j => h j.succ (Fin.succ_ne_zero j))
      rw [sigma, z, sigma_zero, Nat.add_zero]
    · intro h
      rw [sigma, h 0 (Ne.symm (Fin.succ_ne_zero k)), Nat.zero_add]
      exact ih _ k (fun j hj => h j.succ (fun e => hj (Fin.succ_inj.mp e)))

/-- A prescribed part of a finite sum can be taken integrally. -/
theorem sigma_split (f : Fin n → Nat) (a : Nat) (ha : a ≤ sigma f) :
    ∃ g : Fin n → Nat, sigma g = a ∧ ∀ i, g i ≤ f i := by
  induction n generalizing a with
  | zero =>
    exact ⟨f, Nat.le_antisymm (Nat.zero_le _) ha, fun _ => Nat.le_refl _⟩
  | succ n ih =>
    rw [sigma] at ha
    obtain ⟨g, hg, le⟩ := ih (fun j => f j.succ) (a - f 0) (by omega)
    refine ⟨Fin.cases (min a (f 0)) g, ?_, ?_⟩
    · simp only [sigma, Fin.cases_zero, Fin.cases_succ, hg]
      omega
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact Nat.min_le_right _ _
      · exact le k
end

/-- A leaf is a node of arity zero. -/
inductive Tree where
  | node (n : Nat) (c : Fin n → Tree)

/-- Vertices are paths. Even isomorphic sibling subtrees are disjoint. -/
inductive V : Tree → Type where
  | root {n : Nat} {c : Fin n → Tree} : V (.node n c)
  | down {n : Nat} {c : Fin n → Tree} (i : Fin n) (x : V (c i)) : V (.node n c)

abbrev Mass (t : Tree) := V t → Nat
abbrev Table (t : Tree) := V t → Mass t

variable {t : Tree} {n : Nat} {c : Fin n → Tree}

def top : (t : Tree) → V t
  | .node .. => .root

def branch (f : Mass (.node n c)) (i : Fin n) : Mass (c i) :=
  fun x => f (.down i x)

def total : {t : Tree} → Mass t → Nat
  | .node _ c, f => f .root + sigma (fun i => total (t := c i) (branch f i))

def cone : {t : Tree} → Mass t → Mass t
  | .node .., f, .root => total f
  | .node .., f, .down i x => cone (branch f i) x

def kids : {t : Tree} → Mass t → Mass t
  | .node _ c, f, .root => sigma (fun i => f (.down i (top (c i))))
  | .node .., f, .down i x => kids (branch f i) x

/-- Pointwise order on fields. -/
def Le (f g : Mass t) : Prop := ∀ x, f x ≤ g x

def Valid (s : Mass t) : Prop := Le (kids s) s

def stop (s : Mass t) : Mass t := fun x => s x - kids s x
def edge (b s : Mass t) : Mass t := fun x => s x - b x

def Balance (μ ν q : Mass t) : Prop :=
  ∀ x, μ x + q x = ν x + kids q x


/- Inverting the tree difference and the conservation equation. -/

@[simp] theorem cone_top (f : Mass t) : cone f (top t) = total f := by
  cases t
  rfl

theorem kids_add (f g : Mass t) (x : V t) :
    kids (fun v => f v + g v) x = kids f x + kids g x := by
  induction x with
  | root => exact sigma_add _ _
  | down i _ ih => exact ih (branch f i) (branch g i)

theorem cone_rec (f : Mass t) (x : V t) :
    cone f x = f x + kids (cone f) x := by
  induction x with
  | @root n c =>
    change total f = f .root + sigma (fun i => cone (branch f i) (top (c i)))
    simp only [cone_top]
    rfl
  | down i _ ih => exact ih (branch f i)

theorem cone_valid (f : Mass t) : Valid (cone f) := by
  intro x
  have := cone_rec f x
  omega

theorem stop_cone (f : Mass t) : stop (cone f) = f := by
  funext x
  exact congrArg (fun z => z - kids (cone f) x) (cone_rec f x) |>.trans
    (Nat.add_sub_cancel _ _)

theorem Valid.branch_ok {s : Mass (.node n c)} (h : Valid s) (i : Fin n) :
    Valid (branch s i) := fun v => h (.down i v)

theorem cone_stop {s : Mass t} (h : Valid s) : cone (stop s) = s := by
  induction t with
  | node n c ih =>
    have sub (i : Fin n) : cone (branch (stop s) i) = branch s i :=
      ih i (h.branch_ok i)
    funext x
    cases x with
    | root =>
      rw [cone_rec]
      change s .root - kids s .root +
        sigma (fun i => cone (branch (stop s) i) (top (c i))) = _
      simp only [sub]
      exact Nat.sub_add_cancel (h .root)
    | down i v => exact congrFun (sub i) v

theorem valid_iff (s : Mass t) : Valid s ↔ ∃ f, cone f = s :=
  ⟨fun h => ⟨stop s, cone_stop h⟩,
    fun ⟨f,h⟩ => h ▸ cone_valid f⟩

/-- Conservation determines even the incoming value at the root. -/
theorem Balance.cuts {μ ν q : Mass t} (h : Balance μ ν q) (x : V t) :
    cone μ x + q x = cone ν x := by
  induction t with
  | node n c ih =>
    have sub (i : Fin n) (v : V (c i)) :
        cone (branch μ i) v + branch q i v = cone (branch ν i) v :=
      ih i (fun u => h (.down i u)) v
    cases x with
    | root =>
      have e : kids (fun v => cone μ v + q v) .root = kids (cone ν) .root :=
        sigma_congr (fun i => sub i (top (c i)))
      rw [kids_add] at e
      have := h .root
      rw [cone_rec μ, cone_rec ν]
      omega
    | down i v => exact sub i v

theorem balance_iff (μ ν q : Mass t) :
    Balance μ ν q ↔ ∀ x, cone μ x + q x = cone ν x := by
  refine ⟨Balance.cuts, fun h x => ?_⟩
  have e : (fun v => cone μ v + q v) = cone ν := funext h
  have hk := congrArg (fun f => kids f x) e
  dsimp only at hk
  rw [kids_add] at hk
  have hx := h x
  rw [cone_rec μ, cone_rec ν] at hx
  omega

theorem Balance.unique {μ ν q r : Mass t} (h : Balance μ ν q) (k : Balance μ ν r) :
    q = r := funext (fun x => Nat.add_left_cancel ((h.cuts x).trans (k.cuts x).symm))

theorem two_differences {b s : Mass t} (hb : Valid b) (hs : Valid s) (h : Le b s) :
    Balance (stop b) (stop s) (edge b s) := by
  apply (balance_iff ..).mpr
  rw [cone_stop hb, cone_stop hs]
  exact fun x => Nat.add_sub_of_le (h x)

theorem recover {b s μ ν q : Mass t} (hb : cone μ = b) (hs : cone ν = s)
    (h : Balance μ ν q) :
    Valid b ∧ Valid s ∧ Le b s ∧ stop b = μ ∧ stop s = ν ∧ edge b s = q := by
  subst b s
  refine ⟨cone_valid _, cone_valid _, ?_, stop_cone _, stop_cone _, ?_⟩
  · intro x
    rw [← h.cuts x]
    exact Nat.le_add_right _ _
  · funext x
    simp only [edge, ← h.cuts x, Nat.add_sub_cancel_left]

/- Monotone transport. The two marginal equations use ordinary sums over
   vertices. Support is stated directly in terms of the two paths. -/

inductive Anc : {t : Tree} → V t → V t → Prop where
  | root {n : Nat} {c : Fin n → Tree} (x : V (.node n c)) : Anc .root x
  | down {n : Nat} {c : Fin n → Tree} (i : Fin n) {x y : V (c i)} :
      Anc x y → Anc (.down i x) (.down i y)

def Forward (p : Table t) : Prop := ∀ x y, p x y ≠ 0 → Anc x y

structure Coupling (μ ν : Mass t) (p : Table t) : Prop where
  rows : ∀ x, total (p x) = μ x
  cols : ∀ y, total (fun x => p x y) = ν y
  moves : Forward p

def Transport (μ ν : Mass t) : Prop := ∃ p, Coupling μ ν p

def join (a : Nat) (g : (i : Fin n) → Mass (c i)) : Mass (.node n c)
  | .root => a
  | .down i v => g i v

theorem total_join (a : Nat) (g : (i : Fin n) → Mass (c i)) :
    total (join (c := c) a g) = a + sigma (fun i => total (g i)) := rfl

@[simp] theorem total_zero (t : Tree) : total (t := t) (fun _ => 0) = 0 := by
  induction t with
  | node n c ih =>
    change 0 + sigma (fun i => total (t := c i) (fun _ => 0)) = 0
    simp only [ih, sigma_zero]

theorem total_add (f g : Mass t) :
    total (fun x => f x + g x) = total f + total g := by
  induction t with
  | node n c ih =>
    rw [total, total, total]
    have e : ∀ i, total (branch (fun x => f x + g x) i) =
        total (branch f i) + total (branch g i) :=
      fun i => ih i (branch f i) (branch g i)
    simp only [e, sigma_add]
    omega

/-- Integral row splitting, also for ragged subtrees. -/
theorem take_part (f : Mass t) (a : Nat) (ha : a ≤ total f) :
    ∃ g : Mass t, total g = a ∧ Le g f := by
  induction t generalizing a with
  | node n c ih =>
    rw [total] at ha
    obtain ⟨k,hk,le⟩ := sigma_split (fun i => total (branch f i))
      (a - f .root) (by omega)
    obtain ⟨g,hg⟩ := Classical.skolem.mp (fun i => ih i (branch f i) (k i) (le i))
    refine ⟨join (min a (f .root)) g, ?_, ?_⟩
    · rw [total_join, sigma_congr (fun i => (hg i).1), hk]
      omega
    · intro v
      cases v with
      | root => exact Nat.min_le_right _ _
      | down i x => exact (hg i).2 x

/-- Supply from the parent is added only at the root of this subtree. -/
def inject : {t : Tree} → Mass t → Nat → Mass t
  | .node .., μ, a => join (μ .root + a) (branch μ)

@[simp] theorem total_inject (μ : Mass t) (a : Nat) :
    total (inject μ a) = total μ + a := by
  cases t with
  | node n c =>
    rw [inject, total_join, total]
    omega

theorem inject_le {μ ν : Mass t} (le : Le (cone μ) (cone ν)) :
    Le (cone (inject μ (total ν - total μ))) (cone ν) := by
  cases t with
  | node n c =>
    intro x
    cases x with
    | root =>
      have h := le (top _)
      rw [cone_top, cone_top] at h
      change total _ ≤ total ν
      rw [total_inject, Nat.add_sub_of_le h]
      exact Nat.le_refl _
    | down i v => exact le (.down i v)

/-- Removing the parent supply from a coupled root row gives a distribution
    of the destinations of exactly those units supplied by the parent. -/
theorem unmix {μ ν : Mass t} {a : Nat} {p : Table t}
    (h : Coupling (inject μ a) ν p) :
    ∃ r : Mass t, ∃ d : Table t, total r = a ∧
      (∀ x, total (d x) = μ x) ∧ Forward d ∧
      ∀ y, r y + total (fun x => d x y) = ν y := by
  cases t with
  | node n c =>
    have row : total (p .root) = μ .root + a := h.rows .root
    obtain ⟨r,hr,le⟩ := take_part (p .root) a (by omega)
    let b : Mass (.node n c) := fun y => p .root y - r y
    have split : (fun y => r y + b y) = p .root :=
      funext (fun y => Nat.add_sub_of_le (le y))
    let d : Table (.node n c) := fun x y => join (b y) (fun i v => p (.down i v) y) x
    refine ⟨r,d,hr,?_,?_,?_⟩
    · intro x
      cases x with
      | root =>
        have e := congrArg total split
        rw [total_add, hr, row] at e
        change total b = μ .root
        omega
      | down i v => exact h.rows (.down i v)
    · intro x y hy
      cases x with
      | root => exact .root _
      | down i v => exact h.moves (.down i v) y hy
    · intro y
      rw [← h.cols, total, total]
      change r y + (b y + _) = p .root y + _
      rw [← Nat.add_assoc, congrFun split y]
      rfl

/-- Extend a row by zero outside a single branch. -/
def liftRow (i : Fin n) (g : Mass (c i)) : Mass (.node n c) :=
  join 0 (fun j v => if e : j = i then g (e ▸ v) else 0)

@[simp] theorem lift_same (i : Fin n) (g : Mass (c i)) (x : V (c i)) :
    liftRow (c := c) i g (.down i x) = g x := by simp [liftRow, join]

theorem lift_other {i j : Fin n} (g : Mass (c i)) (x : V (c j)) (h : j ≠ i) :
    liftRow (c := c) i g (.down j x) = 0 := by simp [liftRow, join, h]

theorem total_lift (i : Fin n) (g : Mass (c i)) :
    total (liftRow (c := c) i g) = total g := by
  rw [total, sigma_single _ i]
  · change 0 + total (fun x => liftRow (c := c) i g (.down i x)) = _
    simp only [lift_same, Nat.zero_add]
  · intro j hj
    change total (fun x => liftRow (c := c) i g (.down j x)) = 0
    simp only [lift_other _ _ hj, total_zero]

def glue (ν : Mass (.node n c)) (r : (i : Fin n) → Mass (c i))
    (d : (i : Fin n) → Table (c i)) : Table (.node n c)
  | .root => join (ν .root) r
  | .down i x => liftRow i (d i x)

theorem glue_cols (ν : Mass (.node n c)) (r : (i : Fin n) → Mass (c i))
    (d : (i : Fin n) → Table (c i))
    (col : ∀ i y, r i y + total (fun x => d i x y) = branch ν i y)
    (y : V (.node n c)) : total (fun x => glue ν r d x y) = ν y := by
  rw [total]
  cases y with
  | root =>
    change ν .root + sigma (fun i => total (t := c i) (fun _ => 0)) = _
    simp
  | down j v =>
    rw [sigma_single _ j]
    · change r j v + total (fun x => liftRow (c := c) j (d j x) (.down j v)) = _
      simp only [lift_same]
      exact col j v
    · intro i hi
      change total (fun x => liftRow (c := c) i (d i x) (.down j v)) = 0
      simp only [lift_other _ _ (Ne.symm hi), total_zero]

theorem glue_moves (ν : Mass (.node n c)) (r : (i : Fin n) → Mass (c i))
    (d : (i : Fin n) → Table (c i)) (supp : ∀ i, Forward (d i)) :
    Forward (glue ν r d) := by
  intro x y h
  cases x with
  | root => exact .root _
  | down i x =>
    cases y with
    | root => exact False.elim (h rfl)
    | down j y =>
      by_cases e : j = i
      · subst j
        change liftRow (c := c) i (d i x) (.down i y) ≠ 0 at h
        rw [lift_same] at h
        exact .down i (supp i x y h)
      · exact False.elim (h (lift_other _ _ e))

theorem edge_balance {μ ν : Mass t} (h : Le (cone μ) (cone ν)) :
    Balance μ ν (edge (cone μ) (cone ν)) :=
  (balance_iff ..).mpr (fun x => Nat.add_sub_of_le (h x))

/-- Construct a transport plan from cuts alone. Each child gets its deficit
    as an extra supply at its root. Split that supply out of the child's
    plan, then assemble all the split parts into the parent's own row. -/
theorem transport_of_cuts {μ ν : Mass t}
    (eq : total μ = total ν) (h : Le (cone μ) (cone ν)) : Transport μ ν := by
  induction t with
  | node n c ih =>
    let a := fun i => total (branch ν i) - total (branch μ i)
    have solve (i : Fin n) : Transport (inject (branch μ i) (a i)) (branch ν i) := by
      have le : Le (cone (branch μ i)) (cone (branch ν i)) :=
        fun v => h (.down i v)
      have e := le (top _)
      rw [cone_top, cone_top] at e
      apply ih i _ (inject_le le)
      rw [total_inject]
      exact Nat.add_sub_of_le e
    have split := fun i => Exists.elim (solve i) (fun _ hp => unmix hp)
    obtain ⟨r,hr⟩ := Classical.skolem.mp split
    obtain ⟨d,hd⟩ := Classical.skolem.mp hr
    refine ⟨glue ν r d, ?_, glue_cols ν r d (fun i => (hd i).2.2.2),
      glue_moves ν r d (fun i => (hd i).2.2.1)⟩
    intro x
    cases x with
    | root =>
      change total (join (c := c) (ν .root) r) = _
      rw [total_join, sigma_congr (fun i => (hd i).1)]
      have bal := edge_balance h (top _)
      have e : kids (edge (cone μ) (cone ν)) (top _) = sigma a := by
        change sigma (fun i => cone (branch ν i) (top (c i)) -
          cone (branch μ i) (top (c i))) = _
        simp only [cone_top, a]
      rw [e] at bal
      have z : edge (cone μ) (cone ν) (top _) = 0 := by
        simp only [edge, cone_top, eq, Nat.sub_self]
      rw [z, Nat.add_zero] at bal
      exact bal.symm
    | down i v =>
      change total (liftRow (c := c) i (d i v)) = _
      rw [total_lift]
      exact (hd i).2.1 v

/- Necessity uses only the support and the two marginals. -/

theorem sigma_le (f : Fin n → Nat) (i : Fin n) : f i ≤ sigma f := by
  let g := fun j => if j = i then f j else 0
  have eg : sigma g = f i := by
    rw [sigma_single _ i (fun j hj => if_neg hj)]
    exact if_pos rfl
  have le : ∀ j, g j ≤ f j := by
    intro j
    simp only [g]
    split <;> omega
  rw [← eg]
  exact sigma_mono le

theorem total_congr {f g : Mass t} (h : ∀ x, f x = g x) : total f = total g :=
  congrArg total (funext h)

theorem total_sigma {m : Nat} (f : V t → Fin m → Nat) :
    total (fun x => sigma (f x)) = sigma (fun i => total (fun x => f x i)) := by
  induction m with
  | zero =>
    change total (t := t) (fun _ => 0) = 0
    exact total_zero _
  | succ n ih =>
    simp only [sigma, total_add]
    rw [ih (fun x i => f x i.succ)]

theorem total_comm {u : Tree} (p : V t → Mass u) :
    total (fun x => total (p x)) = total (fun y => total (fun x => p x y)) := by
  induction u with
  | node n c ih =>
    change total (fun x => p x .root + sigma (fun i => total (branch (p x) i))) = _
    rw [total_add, total_sigma, total]
    apply congrArg (_ + ·)
    exact sigma_congr (fun i => ih i (fun x => branch (p x) i))

theorem total_cone {u : Tree} (p : V t → Mass u) (v : V u) :
    total (fun x => cone (p x) v) = cone (fun y => total (fun x => p x y)) v := by
  induction v with
  | root => exact total_comm p
  | down i _ ih => exact ih (fun x => branch (p x) i)

theorem cone_le (f : Mass t) (u : V t) : cone f u ≤ total f := by
  induction u with
  | root => exact Nat.le_refl _
  | down i _ ih =>
    rw [total]
    exact Nat.le_trans (ih (branch f i))
      (Nat.le_trans (sigma_le (fun j => total (branch f j)) i) (Nat.le_add_left _ _))

theorem zero_cone (x : V t) : cone (t := t) (fun _ => 0) x = 0 := by
  have h := cone_le (t := t) (fun _ => 0) x
  rw [total_zero] at h
  exact Nat.le_antisymm h (Nat.zero_le _)

theorem Anc.refl (u : V t) : Anc u u := by
  induction u with
  | root => exact .root _
  | down i _ ih => exact .down i ih

theorem Anc.trans {x y z : V t} (a : Anc x y) (b : Anc y z) : Anc x z := by
  induction a with
  | root => exact .root _
  | down i _ ih =>
    cases b with
    | down _ h => exact .down i (ih h)

theorem cone_ext (f g : Mass t) (u : V t) (e : ∀ y, Anc u y → f y = g y) :
    cone f u = cone g u := by
  induction u with
  | root => exact total_congr (fun y => e y (.root y))
  | down i _ ih =>
    exact ih (branch f i) (branch g i) (fun y h => e (.down i y) (.down i h))

theorem cone_supported (f : Mass t) (u : V t) (h : ∀ y, f y ≠ 0 → Anc u y) :
    cone f u = total f := by
  induction u with
  | root => rfl
  | @down n c i x ih =>
    have z : f .root = 0 := by
      apply Classical.byContradiction
      intro hz
      cases h .root hz
    rw [total, z, Nat.zero_add, sigma_single _ i]
    · apply ih (branch f i)
      intro y hy
      cases h (.down i y) hy with
      | down _ hx => exact hx
    · intro j hj
      have e : branch f j = fun _ => 0 := by
        funext y
        apply Classical.byContradiction
        intro hy
        cases h (.down j y) hy
        exact hj rfl
      rw [e, total_zero]

open Classical

/-- Count pairs entering the subtree rooted at u from strictly outside. -/
noncomputable def crossing (p : Table t) (u : V t) : Nat :=
  total (fun x => if Anc u x then 0 else cone (p x) u)

namespace Coupling
variable {μ ν : Mass t} {p : Table t}

theorem equal_mass (h : Coupling μ ν p) : total μ = total ν := by
  exact (total_congr h.rows).symm.trans ((total_comm p).trans (total_congr h.cols))

theorem cut_count (h : Coupling μ ν p) (u : V t) :
    cone μ u + crossing p u = cone ν u := by
  let kept := fun x => if Anc u x then μ x else 0
  have ek : cone μ u = total kept := by
    rw [cone_ext μ kept u (fun y hy => (if_pos hy).symm)]
    apply cone_supported
    intro y hy
    exact Classical.byContradiction (fun hn => hy (if_neg hn))
  have out : total (fun x => cone (p x) u) = cone ν u := by
    rw [total_cone, funext h.cols]
  rw [ek, ← out, crossing, ← total_add]
  apply total_congr
  intro x
  by_cases hx : Anc u x
  · have e := cone_supported (p x) u (fun y hy => hx.trans (h.moves x y hy))
    simp only [kept, if_pos hx, Nat.add_zero, e, h.rows]
  · simp only [kept, if_neg hx, Nat.zero_add]

theorem cut_order (h : Coupling μ ν p) : Le (cone μ) (cone ν) := by
  intro x
  rw [← h.cut_count x]
  exact Nat.le_add_right _ _

theorem forced_edges (h : Coupling μ ν p) :
    crossing p = edge (cone μ) (cone ν) := by
  funext x
  rw [edge, ← h.cut_count x, Nat.add_sub_cancel_left]

end Coupling

theorem transport_iff (μ ν : Mass t) :
    Transport μ ν ↔ total μ = total ν ∧ Le (cone μ) (cone ν) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨h.equal_mass,h.cut_order⟩
  · exact fun ⟨e,h⟩ => transport_of_cuts e h

/-- The root equality rules out an external source or sink. -/
theorem flow_iff (μ ν : Mass t) :
    Transport μ ν ↔ ∃ q, q (top t) = 0 ∧ Balance μ ν q := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨crossing p, ?_, (balance_iff ..).mpr h.cut_count⟩
    have e := h.cut_count (top t)
    rw [cone_top, cone_top, h.equal_mass] at e
    omega
  · rintro ⟨q,h0,h⟩
    apply transport_of_cuts
    · have e := h.cuts (top t)
      rwa [cone_top, cone_top, h0, Nat.add_zero] at e
    · intro x
      rw [← h.cuts x]
      exact Nat.le_add_right _ _

/-- Realization is defined in terms of a genuine pair table, independently
    of the difference formulas. -/
def Realizes (b s : Mass t) : Prop :=
  ∃ μ ν, cone μ = b ∧ cone ν = s ∧ Transport μ ν

theorem realizes_iff (b s : Mass t) :
    Realizes b s ↔ Valid b ∧ Valid s ∧ b (top t) = s (top t) ∧ Le b s := by
  constructor
  · rintro ⟨μ,ν,rfl,rfl,h⟩
    obtain ⟨e,k⟩ := (transport_iff ..).mp h
    rw [cone_top, cone_top]
    exact ⟨cone_valid _, cone_valid _, e, k⟩
  · rintro ⟨hb,hs,e,h⟩
    refine ⟨stop b,stop s,cone_stop hb,cone_stop hs,transport_of_cuts ?_ ?_⟩
    · rwa [← cone_top, ← cone_top (stop s), cone_stop hb, cone_stop hs]
    · rwa [cone_stop hb, cone_stop hs]

/-- A natural-number subtraction alone does not certify its sign.
    These are exact, untruncated identities for all three differences. -/
theorem exact_differences (b s : Mass t) :
    Realizes b s ↔
      (∀ x, stop b x + kids b x = b x) ∧
      (∀ x, stop s x + kids s x = s x) ∧
      (∀ x, b x + edge b s x = s x) ∧ edge b s (top t) = 0 := by
  rw [realizes_iff]
  constructor
  · rintro ⟨hb,hs,r,h⟩
    exact ⟨fun x => Nat.sub_add_cancel (hb x), fun x => Nat.sub_add_cancel (hs x),
      fun x => Nat.add_sub_of_le (h x), by simp [edge, r]⟩
  · rintro ⟨hb,hs,h,z⟩
    exact ⟨fun x => by have := hb x; omega, fun x => by have := hs x; omega,
      by have := h (top t); omega, fun x => by have := h x; omega⟩

/- Linear operations. A reverse row is an unnormalized vector of
   nonnegative integer weights. No division or rounding is used. -/

def scale (a : Nat) (f : Mass t) : Mass t := fun x => a * f x

def mix {m : Nat} (w : Fin m → Nat) (f : Fin m → Mass t) : Mass t :=
  fun x => sigma (fun i => w i * f i x)

theorem sigma_mul {m : Nat} (a : Nat) (f : Fin m → Nat) :
    sigma (fun i => a * f i) = a * sigma f := by
  induction m with
  | zero => simp [sigma]
  | succ m ih =>
    simp only [sigma, Nat.mul_add, ih (fun j => f j.succ)]

theorem total_scale (a : Nat) (f : Mass t) : total (scale a f) = a * total f := by
  induction t with
  | node n c ih =>
    rw [total, total]
    have e (i : Fin n) : total (branch (scale a f) i) = a * total (branch f i) :=
      ih i (branch f i)
    rw [sigma_congr e, sigma_mul, Nat.mul_add]
    rfl

theorem cone_scale (a : Nat) (f : Mass t) (u : V t) :
    cone (scale a f) u = a * cone f u := by
  induction u with
  | root => exact total_scale _ _
  | down i _ ih => exact ih (branch f i)

theorem cone_add (a b : Mass t) (v : V t) :
    cone (fun x => a x + b x) v = cone a v + cone b v := by
  induction v with
  | root => exact total_add _ _
  | down i _ ih => exact ih (branch a i) (branch b i)

theorem kids_scale (a : Nat) (s : Mass t) (x : V t) :
    kids (scale a s) x = a * kids s x := by
  induction x with
  | root => exact sigma_mul _ _
  | down i _ ih => exact ih (branch s i)

theorem cone_inj {f g : Mass t} (h : cone f = cone g) : f = g := by
  rw [← stop_cone f, ← stop_cone g, h]

theorem cone_mix {m : Nat} (w : Fin m → Nat) (f : Fin m → Mass t) :
    cone (mix w f) = mix w (fun i => cone (f i)) := by
  induction m with
  | zero =>
    exact funext (fun v => zero_cone v)
  | succ m ih =>
    funext v
    let g := mix (fun i => w i.succ) (fun i => f i.succ)
    change cone (fun x => scale (w 0) (f 0) x + g x) v = _
    rw [cone_add, cone_scale]
    exact congrArg (_ + ·) (congrFun (ih (fun i => w i.succ) (fun i => f i.succ)) v)

/-- The incoming point distribution is the same reverse mixture of the
    preceding point distributions, including all completed leaves. -/
theorem reverse_mix {m : Nat} (w : Fin m → Nat) (s : Fin m → Mass t)
    (hs : ∀ i, Valid (s i)) :
    Valid (mix w s) ∧ stop (mix w s) = mix w (fun i => stop (s i)) := by
  have e : cone (mix w (fun i => stop (s i))) = mix w s := by
    rw [cone_mix]
    simp only [fun i => cone_stop (hs i)]
  exact ⟨(valid_iff _).mpr ⟨_,e⟩, by rw [← e, stop_cone]⟩

/-- Agreement by cross multiplication. S/D is the target prefix law.
    Raw counts f have a separate path multiplicity F. -/
def Represents (D F : Nat) (s f : Mass t) : Prop :=
  ∀ x, D * cone f x = F * s x

namespace Represents
variable {D F : Nat} {s f : Mass t}

theorem valid (h : Represents D F s f) (pos : 0 < F) : Valid s := by
  have e : cone (scale D f) = scale F s := by
    funext x
    rw [cone_scale, h]
    rfl
  have v := cone_valid (scale D f)
  rw [e] at v
  intro x
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← kids_scale]
  exact v x

theorem points (h : Represents D F s f) (pos : 0 < F) :
    scale D f = scale F (stop s) := by
  apply cone_inj
  funext x
  rw [cone_scale, cone_scale, cone_stop (h.valid pos), h]

theorem lift_mix {m : Nat} (w : Fin m → Nat) {p g : Fin m → Mass t}
    (h : ∀ i, Represents D F (p i) (g i)) :
    Represents D F (mix w p) (mix w g) := by
  intro x
  rw [cone_mix]
  simp only [mix, ← sigma_mul]
  apply sigma_congr
  intro i
  rw [Nat.mul_left_comm D, h i, Nat.mul_left_comm F]

end Represents

/- A ticket kernel has the same positive row size at every vertex.
   Its pushforward is computed directly as a matrix product. -/

def push (k : Table t) (f : Mass t) : Mass t :=
  fun y => total (fun x => f x * k x y)

structure Kernel (R : Nat) (k : Table t) : Prop where
  pos : 0 < R
  uniform : ∀ x, total (k x) = R
  forward : Forward k

theorem push_scale (k : Table t) (D : Nat) (f : Mass t) :
    push k (scale D f) = scale D (push k f) := by
  funext y
  change total (fun x => D * f x * k x y) = D * total (fun x => f x * k x y)
  simp only [Nat.mul_assoc]
  exact total_scale D _

theorem Kernel.plan {k : Table t} {R : Nat} (h : Kernel R k) (f : Mass t) :
    Coupling (scale R f) (push k f) (fun x => scale (f x) (k x)) := by
  constructor
  · intro x
    rw [total_scale, h.uniform, Nat.mul_comm]
    rfl
  · intro y
    rfl
  · intro x y e
    apply h.forward
    intro z
    exact e (by simp [scale, z])

theorem Kernel.mass {k : Table t} {R : Nat} (h : Kernel R k) (f : Mass t) :
    total (push k f) = R * total f :=
  (h.plan f).equal_mass.symm.trans (total_scale R f)

/-- A uniform positive common multiple of 1 through M. Only existence and
    divisibility matter here. This is no prescription for implementation. -/
def tickets : Nat → Nat
  | 0 => 1
  | m + 1 => (m + 1) * tickets m

theorem tickets_pos (M : Nat) : 0 < tickets M := by
  induction M with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih

theorem tickets_factor {a M : Nat} (h : 0 < a) (le : a ≤ M) :
    ∃ b, tickets M = a * b := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases e : a = m+1
    · exact ⟨tickets m, by rw [e, tickets]⟩
    · obtain ⟨b,hb⟩ := ih (by omega)
      exact ⟨(m+1)*b, by rw [tickets, hb, Nat.mul_left_comm]⟩

theorem single_le (f : Mass t) (x : V t) : f x ≤ total f := by
  have h := cone_le f x
  rw [cone_rec] at h
  omega

/-- One unit concentrated at x. -/
def unitAt : {t : Tree} → V t → Mass t
  | .node .., .root => join 1 (fun _ _ => 0)
  | .node .., .down i x => liftRow i (unitAt x)

@[simp] theorem total_unit (x : V t) : total (unitAt x) = 1 := by
  induction x with
  | root => simp [unitAt, total_join]
  | down i _ ih =>
    change total (liftRow i _) = 1
    rw [total_lift, ih]

theorem unit_support {x y : V t} (h : unitAt x y ≠ 0) : x = y := by
  induction x with
  | root =>
    cases y with
    | root => rfl
    | down i y => exact False.elim (h rfl)
  | @down n c i x ih =>
    cases y with
    | root => exact False.elim (h rfl)
    | down j y =>
      by_cases e : j = i
      · subst j
        change liftRow (c := c) i (unitAt x) (.down i y) ≠ 0 at h
        rw [lift_same] at h
        exact congrArg (V.down i) (ih h)
      · exact False.elim (h (lift_other _ _ e))

/-- A zero input row may stay put. All other rows preserve the original
    pair counts after clearing the single common denominator. -/
theorem Coupling.kernel {μ ν : Mass t} {p : Table t} (h : Coupling μ ν p)
    {M : Nat} (bound : total μ ≤ M) :
    ∃ k, Kernel (tickets M) k ∧ push k μ = scale (tickets M) ν := by
  have rows (x : V t) : ∃ r : Mass t, total r = tickets M ∧
      (∀ y, r y ≠ 0 → Anc x y) ∧ ∀ y, μ x * r y = tickets M * p x y := by
    by_cases z : μ x = 0
    · refine ⟨scale (tickets M) (unitAt x), by simp [total_scale], ?_, ?_⟩
      · intro y hy
        have ne : unitAt x y ≠ 0 := fun e => hy (by simp [scale, e])
        rw [unit_support ne]
        exact Anc.refl _
      · intro y
        have le := single_le (p x) y
        rw [h.rows, z] at le
        have e : p x y = 0 := by omega
        simp [z, e]
    · obtain ⟨a,ha⟩ := tickets_factor (Nat.pos_of_ne_zero z)
        (Nat.le_trans (single_le μ x) bound)
      refine ⟨scale a (p x), ?_, ?_, ?_⟩
      · rw [total_scale, h.rows, Nat.mul_comm, ha]
      · intro y hy
        exact h.moves x y (fun e => hy (by simp [scale, e]))
      · intro y
        rw [ha, Nat.mul_assoc]
        rfl
  obtain ⟨k,hk⟩ := Classical.skolem.mp rows
  refine ⟨k, ⟨tickets_pos M, fun x => (hk x).1, fun x => (hk x).2.1⟩, ?_⟩
  funext y
  change total (fun x => μ x * k x y) = tickets M * ν y
  rw [total_congr (fun x => (hk x).2.2 y), ← h.cols y]
  exact total_scale _ _

/-- At a fixed state the input is a raw count B of total F*W, representing
    the unnormalized mixture b. Exact matching of s needs just two
    inequalities and root normalization. -/
def Allowed (D W : Nat) (b s : Mass t) : Prop :=
  Valid s ∧ s (top t) = D ∧ Le b (scale W s)

section
variable {B b s : Mass t} {D F W R : Nat}

theorem kernel_step (mass : total B = F * W) (start : Represents D F b B)
    (ok : Allowed D W b s) :
    ∃ k, Kernel (tickets (D * (F * W))) k ∧
      Represents D (tickets (D * (F * W)) * (F * W)) s (push k B) := by
  obtain ⟨valid,root,le⟩ := ok
  have eq : total (scale D B) = total (scale (F * W) (stop s)) := by
    rw [total_scale, total_scale, mass, ← cone_top (stop s), cone_stop valid,
      root, Nat.mul_comm]
  have cuts : Le (cone (scale D B)) (cone (scale (F * W) (stop s))) := by
    intro x
    rw [cone_scale, start, cone_scale, cone_stop valid, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (le x)
  obtain ⟨p,hp⟩ := transport_of_cuts eq cuts
  obtain ⟨k,hk,run⟩ := hp.kernel (M := D * (F * W)) (by rw [total_scale, mass]; exact Nat.le_refl _)
  refine ⟨k,hk,?_⟩
  rw [push_scale] at run
  intro x
  rw [← cone_scale, run, cone_scale, cone_scale, cone_stop valid]
  simp only [Nat.mul_assoc]

theorem cuts_necessary {G : Mass t} (start : Represents D F b B)
    (pf : 0 < F) (pw : 0 < W) (pr : 0 < R) (mass : total G = R * (F * W))
    (cuts : ∀ u, R * cone B u ≤ cone G u)
    (out : Represents D (R * (F * W)) s G) : Allowed D W b s := by
  have pos := Nat.mul_pos pr (Nat.mul_pos pf pw)
  refine ⟨out.valid pos, ?_, ?_⟩
  · have e := out (top t)
    rw [cone_top, mass, Nat.mul_comm D] at e
    exact (Nat.eq_of_mul_eq_mul_left pos e).symm
  · intro x
    have le := Nat.mul_le_mul_left D (cuts x)
    rw [out, Nat.mul_left_comm D, start] at le
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pr pf)
    simpa only [scale, Nat.mul_assoc] using le

theorem kernel_necessary {k : Table t} (mass : total B = F * W) (start : Represents D F b B)
    (pf : 0 < F) (pw : 0 < W) (hk : Kernel R k)
    (out : Represents D (R * (F * W)) s (push k B)) : Allowed D W b s := by
  refine cuts_necessary start pf pw hk.pos (by rw [hk.mass, mass]) ?_ out
  intro u
  rw [← cone_scale]
  exact (hk.plan B).cut_order u

end

/- A whole finite experiment, with one program common to all final states.
   The first real layer follows a dummy state whose prefix is empty. -/

structure Reverse (m n : Nat) where
  W : Nat
  pos : 0 < W
  weight : Fin n → Fin m → Nat
  rows : ∀ z, sigma (weight z) = W

inductive Chain (t : Tree) : Nat → Type where
  | seed : Chain t 1
  | step {m n : Nat} (prev : Chain t m) (rev : Reverse m n)
      (s : Fin n → Mass t) : Chain t n

structure Device (t : Tree) (n : Nat) where
  R : Nat
  pos : 0 < R
  k : Fin n → Table t
  ok : ∀ z, Kernel R (k z)

namespace Chain

variable {m l : Nat}

def target (D : Nat) : {m : Nat} → Chain t m → Fin m → Mass t
  | _, .seed => fun _ => cone (scale D (unitAt (top t)))
  | _, .step _ _ s => s

def Feasible (D : Nat) : {m : Nat} → Chain t m → Prop
  | _, .seed => True
  | _, .step a rev s =>
    a.Feasible D ∧ ∀ z, Allowed D rev.W (mix (rev.weight z) (a.target D)) (s z)

/-- Only observations at the current state and the old prefix index a row.
    The type contains no correctness constraint involving the targets. -/
def Program : {m : Nat} → Chain t m → Type
  | _, .seed => Unit
  | l, .step a _ _ => a.Program × Device t l

/-- Number of reverse observation tickets times private tickets, given
    the current state. Every state at this depth has the same volume. -/
def volume : {m : Nat} → (a : Chain t m) → a.Program → Nat
  | _, .seed, _ => 1
  | _, .step a rev _, u => u.2.R * (a.volume u.1 * rev.W)

/-- Unnormalized path counts. Mix over the previous observation, then
    extend the old output along a row of the current ticket kernel. -/
def counts : {m : Nat} → (a : Chain t m) → a.Program → Fin m → Mass t
  | _, .seed, _, _ => unitAt (top t)
  | _, .step a rev _, u, z =>
    push (u.2.k z) (mix (rev.weight z) (a.counts u.1))

def Matches (D : Nat) : {m : Nat} → (a : Chain t m) → a.Program → Prop
  | _, .seed, _ => True
  | _, .step a rev s, u =>
    a.Matches D u.1 ∧ ∀ z, Represents D (u.2.R * (a.volume u.1 * rev.W)) (s z)
      (push (u.2.k z) (mix (rev.weight z) (a.counts u.1)))

theorem current {D : Nat} {a : Chain t m} {p : a.Program} (h : a.Matches D p) (z : Fin m) :
    Represents D (a.volume p) (a.target D z) (a.counts p z) := by
  cases a with
  | seed =>
    intro x
    simp only [volume, target, counts, cone_scale, Nat.one_mul]
  | step a rev s =>
    obtain ⟨p,d⟩ := p
    exact h.2 z

theorem mix_mass (rev : Reverse m l) (z : Fin l) (f : Fin m → Mass t) {F : Nat}
    (h : ∀ i, total (f i) = F) :
    total (mix (rev.weight z) f) = F * rev.W := by
  rw [← cone_top, cone_mix]
  simp only [mix, cone_top, h, Nat.mul_comm _ F, sigma_mul, rev.rows]

theorem count_mass (a : Chain t m) (p : a.Program) (z : Fin m) :
    total (a.counts p z) = a.volume p := by
  induction a with
  | seed => exact total_unit _
  | step a rev s ih =>
    obtain ⟨p,d⟩ := p
    rw [counts, volume, (d.ok z).mass, mix_mass rev z _ (ih p)]

theorem volume_pos (a : Chain t m) (p : a.Program) :
    0 < a.volume p := by
  induction a with
  | seed => exact Nat.zero_lt_one
  | step a rev s ih =>
    obtain ⟨p,d⟩ := p
    exact Nat.mul_pos d.pos (Nat.mul_pos (ih p) rev.pos)

/-- One shared device per layer works simultaneously for every state.
    Necessity here quantifies over the ticket programs defined above. -/
theorem program_iff (D : Nat) (a : Chain t m) :
    a.Feasible D ↔ ∃ p : a.Program, a.Matches D p := by
  induction a with
  | seed => exact ⟨fun _ => ⟨(), True.intro⟩, fun _ => True.intro⟩
  | @step m l a rev s ih =>
    constructor
    · intro h
      obtain ⟨p,hp⟩ := ih.mp h.1
      have start := fun z => Represents.lift_mix (rev.weight z) (current hp)
      have stage := fun z => kernel_step
        (mix_mass rev z _ (a.count_mass p)) (start z) (h.2 z)
      obtain ⟨k,hk⟩ := Classical.skolem.mp stage
      let d : Device t l :=
        ⟨tickets (D * (a.volume p * rev.W)), tickets_pos _, k, fun z => (hk z).1⟩
      exact ⟨(p,d),hp,fun z => (hk z).2⟩
    · rintro ⟨⟨p,d⟩,h⟩
      refine ⟨ih.mpr ⟨p,h.1⟩, ?_⟩
      intro z
      exact kernel_necessary (mix_mass rev z _ (a.count_mass p))
        (Represents.lift_mix (rev.weight z) (current h.1))
        (a.volume_pos p) rev.pos (d.ok z) (h.2 z)

/-- Every stop event at every state has the prescribed integer ratio. -/
theorem exact_stops {D : Nat} {a : Chain t m} {p : a.Program} (h : a.Matches D p)
    (z : Fin m) : scale D (a.counts p z) = scale (a.volume p) (stop (a.target D z)) :=
  (current h z).points (a.volume_pos p)

/-- If the specified last cones are the cones of a target law, then all
    final node masses match that law, including required zero masses. -/
theorem terminal {D : Nat} {a : Chain t m} (h : a.Feasible D)
    (P : Fin m → Mass t) (last : ∀ z, a.target D z = cone (P z)) :
    ∃ p : a.Program, a.Matches D p ∧ ∀ z, scale D (a.counts p z) = scale (a.volume p) (P z) := by
  obtain ⟨p,hp⟩ := (program_iff ..).mp h
  refine ⟨p,hp,fun z => ?_⟩
  rw [exact_stops hp, last, stop_cone]

/- Read out the two differences directly from a complete program. -/

variable {D : Nat} {a : Chain t m} {rev : Reverse m l} {s : Fin l → Mass t}
  {p : a.Program} {d : Device t l}

/-- The input to the next device is the reverse mixture of stops.
    The equality is for raw counts with all denominators cleared. -/
theorem exact_input (h : a.Matches D p) (r : Reverse m l) (z : Fin l) :
    scale D (mix (r.weight z) (a.counts p)) =
      scale (a.volume p) (mix (r.weight z) (fun i => stop (a.target D i))) := by
  have valid := fun i => (current h i).valid (a.volume_pos p)
  rw [← (reverse_mix (r.weight z) (a.target D) valid).2]
  exact (Represents.lift_mix _ (current h)).points (a.volume_pos p)

/-- A transition table counts actual old/new vertex pairs. -/
def pairs (a : Chain t m) (rev : Reverse m l) (p : a.Program)
    (d : Device t l) (z : Fin l) : Table t :=
  fun x => scale (mix (rev.weight z) (a.counts p) x) (d.k z x)

/-- After scaling, measured subtree entries are exactly the first
    difference, for every program matching the same targets. -/
theorem exact_edges (h : (a.step rev s).Matches D (p,d)) (z : Fin l) :
    scale D (crossing (a.pairs rev p d z)) =
      scale (d.R * a.volume p) (edge (mix (rev.weight z) (a.target D))
        (scale rev.W (s z))) := by
  let B := mix (rev.weight z) (a.counts p)
  let b := mix (rev.weight z) (a.target D)
  have first : Represents D (a.volume p) b B := Represents.lift_mix _ (current h.1)
  have last : Represents D (d.R * (a.volume p * rev.W)) (s z) (push (d.k z) B) := h.2 z
  have ok := kernel_necessary (mix_mass rev z _ (a.count_mass p))
    first (a.volume_pos p) rev.pos (d.ok z) last
  funext x
  have e := ((d.ok z).plan B).cut_count x
  have count := congrArg (D * ·) e
  dsimp only at count
  rw [Nat.mul_add, last, cone_scale, Nat.mul_left_comm D, first] at count
  apply Nat.add_left_cancel (n := d.R * a.volume p * b x)
  change d.R * a.volume p * b x + D * crossing (a.pairs rev p d z) x =
    d.R * a.volume p * b x + d.R * a.volume p * (scale rev.W (s z) x - b x)
  rw [← Nat.mul_add, Nat.add_sub_of_le (ok.2.2 x)]
  simpa only [scale, pairs, B, Nat.mul_assoc] using count

end Chain

/- A second execution model. The policy sees its entire observed history
   and one private tape chosen before any observations. No conditional
   output kernel is assumed. -/

theorem unit_order {x y : V t} (h : Anc x y) : Le (cone (unitAt x)) (cone (unitAt y)) := by
  intro u
  by_cases hx : Anc u x
  · have e := cone_supported (unitAt y) u (fun v hv => unit_support hv ▸ hx.trans h)
    rw [e, total_unit, ← total_unit x]
    exact cone_le _ _
  · have z : cone (unitAt x) u = cone (t := t) (fun _ => 0) u := by
      apply cone_ext
      intro v hv
      apply Classical.byContradiction
      intro hn
      exact hx ((unit_support hn).symm ▸ hv)
    rw [z, zero_cone]
    exact Nat.zero_le _

theorem mix_order {m : Nat} (w : Fin m → Nat) (f g : Fin m → Mass t)
    (h : ∀ i, Le (cone (f i)) (cone (g i))) :
    Le (cone (mix w f)) (cone (mix w g)) := by
  rw [cone_mix, cone_mix]
  intro x
  exact sigma_mono (fun i => Nat.mul_le_mul_left _ (h i x))

theorem sigma_const {m : Nat} (k : Nat) : sigma (fun _ : Fin m => k) = m * k := by
  induction m with
  | zero => simp [sigma]
  | succ m ih => rw [sigma, ih, Nat.succ_mul, Nat.add_comm]

namespace Chain

variable {m L D : Nat}

/-- A history contains the initial tape and all observations so far.
    Reverse transition ticket indices themselves are hidden. -/
def History (L : Nat) : {m : Nat} → Chain t m → Type
  | _, .seed => Fin L
  | l, .step a _ _ => a.History L × Fin l

def Policy (L : Nat) : {m : Nat} → Chain t m → Type
  | _, .seed => Unit
  | l, .step a _ _ => a.Policy L × (a.History L × Fin l → V t)

def delivered (L : Nat) : {m : Nat} → (a : Chain t m) → a.Policy L → a.History L → V t
  | _, .seed, _ => fun _ => top t
  | _, .step _ _ _, p => p.2

def Extends (L : Nat) : {m : Nat} → (a : Chain t m) → a.Policy L → Prop
  | _, .seed, _ => True
  | _, .step a _ _, p =>
    a.Extends L p.1 ∧ ∀ h z, Anc (a.delivered L p.1 h) (p.2 (h,z))

def size (L : Nat) : {m : Nat} → Chain t m → Nat
  | _, .seed => L
  | _, .step a rev _ => a.size L * rev.W

/-- Sum an arbitrary history statistic with the product of the reverse
    ticket weights, conditioned on the current observation. -/
def tally (L : Nat) : {m : Nat} → (a : Chain t m) → Fin m → (a.History L → Mass t) → Mass t
  | _, .seed, _, f => mix (fun _ => 1) f
  | _, .step a rev _, z, f =>
    mix (rev.weight z) (fun i => a.tally L i (fun h => f (h,z)))

def histogram (L : Nat) (a : Chain t m) (p : a.Policy L) (z : Fin m) : Mass t :=
  a.tally L z (fun h => unitAt (a.delivered L p h))

def Agrees (L D : Nat) : {m : Nat} → (a : Chain t m) → a.Policy L → Prop
  | _, .seed, _ => True
  | _, .step a rev s, p =>
    a.Agrees L D p.1 ∧ ∀ z, Represents D (a.size L * rev.W) (s z)
      (mix (rev.weight z) (fun i => a.tally L i (fun h => unitAt (p.2 (h,z)))))

theorem size_pos (a : Chain t m) (pos : 0 < L) : 0 < a.size L := by
  induction a with
  | seed => exact pos
  | step a rev _ ih => exact Nat.mul_pos ih rev.pos

theorem tally_mass (a : Chain t m) (z : Fin m) (f : a.History L → Mass t)
    (h : ∀ v, total (f v) = 1) : total (a.tally L z f) = a.size L := by
  induction a with
  | seed =>
    rw [← cone_top, tally, cone_mix, size]
    simp only [mix, cone_top, h, sigma_const, Nat.mul_one, Nat.one_mul]
  | step a rev s ih =>
    rw [tally, size]
    exact mix_mass rev z _ (fun i => ih i _ (fun v => h (v,z)))

theorem tally_order (a : Chain t m) (z : Fin m) (f g : a.History L → Mass t)
    (h : ∀ v, Le (cone (f v)) (cone (g v))) :
    Le (cone (a.tally L z f)) (cone (a.tally L z g)) := by
  induction a with
  | seed => exact mix_order _ _ _ h
  | step a rev s ih =>
    rw [tally, tally]
    exact mix_order _ _ _ (fun i => ih i _ _ (fun v => h (v,z)))

theorem observed {a : Chain t m} {p : a.Policy L} (h : a.Agrees L D p) (z : Fin m) :
    Represents D (a.size L) (a.target D z) (a.histogram L p z) := by
  cases a with
  | seed =>
    intro x
    simp only [histogram, tally, delivered, target, size, cone_mix, mix, Nat.one_mul,
      sigma_const, cone_scale, Nat.mul_left_comm D L]
  | step a rev s => exact h.2 z

/-- Event inclusion is proved path by path, before any conditional
    averaging. The private tape need not be fresh at each layer. -/
theorem history_necessary (pos : 0 < L) {a : Chain t m} {p : a.Policy L}
    (ext : a.Extends L p) (ag : a.Agrees L D p) : a.Feasible D := by
  induction a with
  | seed => exact True.intro
  | step a rev s ih =>
    refine ⟨ih ext.1 ag.1, ?_⟩
    intro z
    have first := Represents.lift_mix (rev.weight z) (observed ag.1)
    have last := observed ag z
    have mass : total ((a.step rev s).histogram L p z) = a.size L * rev.W :=
      tally_mass _ z _ (fun _ => total_unit _)
    refine cuts_necessary (R := 1) first (a.size_pos pos) rev.pos Nat.zero_lt_one
      (by rw [Nat.one_mul]; exact mass) ?_ (by rw [Nat.one_mul]; exact last)
    intro u
    rw [Nat.one_mul]
    exact mix_order (rev.weight z) (a.histogram L p.1)
      (fun i => a.tally L i (fun h => unitAt (p.2 (h,z))))
      (fun i => tally_order a i _ _ (fun h => unit_order (ext.2 h z))) u

/-- Eliminate the history and any correlations in the initial tape while
    retaining all single-layer prefix targets, simultaneously. -/
theorem compress (pos : 0 < L) {a : Chain t m} {p : a.Policy L}
    (ext : a.Extends L p) (ag : a.Agrees L D p) :
    ∃ q : a.Program, a.Matches D q :=
  (program_iff ..).mp (history_necessary pos ext ag)

end Chain

/- Boundary conditions and falsification checks. -/

inductive Child : {t : Tree} → V t → V t → Prop where
  | first {n : Nat} {c : Fin n → Tree} (i : Fin n) :
      Child (t := .node n c) .root (.down i (top (c i)))
  | deeper {n : Nat} {c : Fin n → Tree} (i : Fin n) {u v : V (c i)} :
      Child u v → Child (.down i u) (.down i v)

theorem Child.le {u v : V t} (h : Child u v) (q : Mass t) : q v ≤ kids q u := by
  induction h with
  | @first n c i => exact sigma_le (fun j => q (.down j (top (c j)))) i
  | deeper i _ ih => exact ih (branch q i)

theorem Balance.zero_visit {μ ν q : Mass t} (h : Balance μ ν q) (x : V t)
    (z : μ x + q x = 0) : ν x = 0 ∧ ∀ y, Child x y → q y = 0 := by
  have eq := h x
  refine ⟨by omega, ?_⟩
  intro y hy
  have := hy.le q
  omega

/-- Maximal vertices are the completed outputs. -/
def Leaf (x : V t) : Prop := ∀ y, Anc x y → x = y

theorem Kernel.absorb {R : Nat} {k : Table t} (h : Kernel R k) {x : V t}
    (leaf : Leaf x) (y : V t) (ne : x ≠ y) : k x y = 0 := by
  apply Classical.byContradiction
  intro hy
  exact ne (leaf y (h.forward x y hy))

theorem Chain.terminal_leaves {m D : Nat} {a : Chain t m} (pos : 0 < D)
    (ok : a.Feasible D) (P : Fin m → Mass t) (last : ∀ z, a.target D z = cone (P z))
    (leaves : ∀ z x, P z x ≠ 0 → Leaf x) :
    ∃ p : a.Program, a.Matches D p ∧
      (∀ z, scale D (a.counts p z) = scale (a.volume p) (P z)) ∧
      ∀ z x, a.counts p z x ≠ 0 → Leaf x := by
  obtain ⟨p,hp,e⟩ := Chain.terminal ok P last
  refine ⟨p,hp,e,?_⟩
  intro z x hx
  apply leaves z x
  intro zero
  have h : D * a.counts p z x = a.volume p * P z x := congrFun (e z) x
  rw [zero, Nat.mul_zero] at h
  exact hx ((Nat.mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt pos))

/-- The actual seed is one root atom of mass D. -/
theorem seed_cone (D : Nat) (x : V t) :
    cone (scale D (unitAt (top t))) x = if x = top t then D else 0 := by
  cases t with
  | node n c =>
    rw [cone_scale]
    cases x with
    | root =>
      rw [if_pos (show (V.root : V (.node n c)) = top _ from rfl)]
      change D * total (unitAt (top (.node n c))) = _
      rw [total_unit, Nat.mul_one]
    | down i v =>
      rw [if_neg (by intro h; cases h)]
      change D * cone (t := c i) (fun _ => 0) v = 0
      rw [zero_cone, Nat.mul_zero]

/-- A virtual incoming edge can replace the seed. Combining the two
    conventions violates local conservation as soon as D is positive. -/
theorem virtual_start {s : Mass t} (hs : Valid s) {D : Nat} (pos : 0 < D) :
    Balance (fun _ => 0) (stop s) s ∧
    ¬ Balance (scale D (unitAt (top t))) (stop s) s := by
  constructor
  · apply (balance_iff ..).mpr
    intro x
    rw [zero_cone, Nat.zero_add, cone_stop hs]
  · intro h
    have e := h.cuts (top t)
    rw [cone_top, total_scale, total_unit, Nat.mul_one, cone_stop hs] at e
    omega

namespace Tests

def leaf : Tree := .node 0 Fin.elim0
def fork : Tree := .node 2 (fun _ => leaf)
def flat (a b : Nat) : Mass fork := join a (fun _ _ => b)

theorem at_fork (a b : Nat) : Valid (flat a b) ↔ 2 * b ≤ a := by
  constructor
  · intro h
    have e : b + (b + 0) ≤ a := h .root
    omega
  · intro h x
    cases x with
    | root =>
      change b + (b + 0) ≤ a
      omega
    | down i v =>
      cases v with
      | root => exact Nat.zero_le _
      | down j _ => exact Fin.elim0 j

/-- Testing each child's probability against one is insufficient. -/
theorem sibling_overflow :
    Valid (flat 1 0) ∧ flat 1 0 (top _) = flat 1 1 (top _) ∧
    Le (flat 1 0) (flat 1 1) ∧ (∀ x, flat 1 1 x ≤ 1) ∧
    ¬ Realizes (flat 1 0) (flat 1 1) := by
  refine ⟨(at_fork ..).mpr (by decide), rfl, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | root => exact Nat.le_refl _
    | down _ _ => exact Nat.zero_le _
  · intro x
    cases x <;> exact Nat.le_refl _
  · intro h
    have := (at_fork ..).mp ((realizes_iff ..).mp h).2.1
    omega

/-- Both snapshots separately fit, but retracting a delivered leaf is
    impossible. Even a nonnegative truncated edge array does not help. -/
theorem retraction :
    Valid (flat 2 1) ∧ Valid (flat 2 0) ∧ flat 2 1 (top _) = flat 2 0 (top _) ∧
    ¬ Realizes (flat 2 1) (flat 2 0) := by
  refine ⟨(at_fork ..).mpr (by decide), (at_fork ..).mpr (by decide), rfl, ?_⟩
  intro h
  have le : 1 ≤ 0 := ((realizes_iff ..).mp h).2.2.2 (.down 0 .root)
  omega

/-- A three-vertex chain is enough to separate uniqueness of edge flows
    from uniqueness of the old/new pair law. -/
def line : Tree := .node 1 (fun _ => .node 1 (fun _ => leaf))
def middle : V line := .down 0 .root
def tip : V line := .down 0 (.down 0 .root)

def triple (r m l : Nat) : Mass line :=
  join r (fun _ => join m (fun _ => join l (fun _ _ => 0)))

theorem vertices (x : V line) : x = .root ∨ x = middle ∨ x = tip := by
  cases x with
  | root => exact Or.inl rfl
  | down i x =>
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    cases x with
    | root => exact Or.inr (Or.inl rfl)
    | down j x =>
      have hj : j = 0 := Fin.ext (by omega)
      subst j
      cases x with
      | root => exact Or.inr (Or.inr rfl)
      | down k _ => exact Fin.elim0 k

def send (a b : V line) : Table line :=
  fun x y => triple (unitAt a y) (unitAt b y) 0 x

theorem send_rows (a b x : V line) : total (send a b x) = triple 1 1 0 x := by
  rcases vertices x with rfl | rfl | rfl
  · exact total_unit a
  · exact total_unit b
  · exact total_zero line

theorem send_forward (a b : V line) (h : Anc middle b) : Forward (send a b) := by
  intro x y hy
  rcases vertices x with rfl | rfl | rfl
  · exact .root _
  · exact (unit_support (x := b) (y := y) hy) ▸ h
  · exact False.elim (hy rfl)

theorem nonunique :
    ∃ p q : Table line, Coupling (triple 1 1 0) (triple 0 1 1) p ∧
      Coupling (triple 1 1 0) (triple 0 1 1) q ∧ crossing p = crossing q ∧ p ≠ q := by
  have a : Coupling (triple 1 1 0) (triple 0 1 1) (send middle tip) := by
    refine ⟨send_rows _ _, ?_, send_forward _ _ (.down 0 (.root _))⟩
    intro y
    rcases vertices y with rfl | rfl | rfl <;> rfl
  have b : Coupling (triple 1 1 0) (triple 0 1 1) (send tip middle) := by
    refine ⟨send_rows _ _, ?_, send_forward _ _ (Anc.refl _)⟩
    intro y
    rcases vertices y with rfl | rfl | rfl <;> rfl
  refine ⟨_,_,a,b,a.forced_edges.trans b.forced_edges.symm,?_⟩
  intro h
  have e : 1 = 0 := congrFun (congrFun h .root) middle
  omega

end Tests

end TreeFlow

/- Kernel dependency audit. -/
#print axioms TreeFlow.valid_iff
#print axioms TreeFlow.two_differences
#print axioms TreeFlow.recover
#print axioms TreeFlow.Balance.unique
#print axioms TreeFlow.transport_of_cuts
#print axioms TreeFlow.Coupling.forced_edges
#print axioms TreeFlow.transport_iff
#print axioms TreeFlow.flow_iff
#print axioms TreeFlow.realizes_iff
#print axioms TreeFlow.exact_differences
#print axioms TreeFlow.reverse_mix
#print axioms TreeFlow.Coupling.kernel
#print axioms TreeFlow.Chain.program_iff
#print axioms TreeFlow.Chain.exact_stops
#print axioms TreeFlow.Chain.exact_input
#print axioms TreeFlow.Chain.exact_edges
#print axioms TreeFlow.Chain.terminal_leaves
#print axioms TreeFlow.Chain.history_necessary
#print axioms TreeFlow.Chain.compress
#print axioms TreeFlow.Kernel.absorb
#print axioms TreeFlow.Balance.zero_visit
#print axioms TreeFlow.seed_cone
#print axioms TreeFlow.virtual_start
#print axioms TreeFlow.Tests.sibling_overflow
#print axioms TreeFlow.Tests.retraction
#print axioms TreeFlow.Tests.nonunique
