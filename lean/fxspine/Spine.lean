import Init

/-!
A marked leaf in a read-once AND/OR formula. Every other subtree hanging
directly off its path is a separate physical input. The terminal leaf is
also a coordinate, available to either choice of gate.
-/

set_option autoImplicit false

namespace FxSpine

inductive Gate where
  | conj
  | disj
  deriving DecidableEq

def Gate.run : Gate → Bool → Bool → Bool
  | .conj, a, b => a && b
  | .disj, a, b => a || b

def Gate.unit : Gate → Bool
  | .conj => true
  | .disj => false

theorem Gate.comm (g : Gate) (a b : Bool) : g.run a b = g.run b a := by
  cases g <;> cases a <;> cases b <;> rfl

theorem Gate.pass (g : Gate) (a : Bool) : g.run a g.unit = a := by
  cases g <;> cases a <;> rfl

theorem Gate.test (g : Gate) (a b : Bool) :
    g.run a b = g.unit ↔ a = g.unit ∧ b = g.unit := by
  cases g <;> cases a <;> cases b <;> decide

theorem Gate.need (g : Gate) {a a' b : Bool} (h : g.run a b ≠ g.run a' b) :
    b = g.unit := by
  cases g <;> cases b <;> first
    | rfl
    | exact False.elim (h (by cases a <;> cases a' <;> rfl))

/-- A gate of any positive arity, with the chosen child at an arbitrary
position, can start at that child and visit its siblings one at a time. -/
theorem Gate.nary_path (g : Gate) (before after : List Bool) (a : Bool) :
    (before ++ a :: after).foldl g.run g.unit = (before ++ after).foldl g.run a := by
  have scan (xs : List Bool) (b : Bool) :
      (xs ++ a :: after).foldl g.run b = (xs ++ after).foldl g.run (g.run b a) := by
    induction xs generalizing b with
    | nil => rfl
    | cons c xs ih =>
      have swap : g.run (g.run b c) a = g.run (g.run b a) c := by
        cases g <;> cases a <;> cases b <;> cases c <;> rfl
      change (xs ++ a :: after).foldl g.run (g.run b c) =
        (xs ++ after).foldl g.run (g.run (g.run b a) c)
      rw [ih, swap]
  have h := scan before g.unit
  rw [g.comm g.unit, g.pass] at h
  exact h

/-- Obstruction at two consecutive, unlike gates. If both inner inputs
are pivotal at one word, the outer sibling cannot be pivotal there.
The three inputs can themselves be outputs of arbitrary subtrees. -/
theorem Gate.mixed_obstruction {g k : Gate} (diff : g ≠ k) {a a' b b' c : Bool}
    (ha : k.run (g.run a b) c ≠ k.run (g.run a' b) c)
    (hb : k.run (g.run a b) c ≠ k.run (g.run a b') c) (c' : Bool) :
    k.run (g.run a b) c = k.run (g.run a b) c' := by
  have eb : b = g.unit := g.need (a := a) (a' := a') (fun e =>
    ha (congrArg (fun v => k.run v c) e))
  have ea : a = g.unit := g.need (a := b) (a' := b') (fun e =>
    hb (congrArg (fun v => k.run v c) ((g.comm a b).trans (e.trans (g.comm b' a)))))
  rw [(g.test a b).mpr ⟨ea, eb⟩]
  cases g <;> cases k <;> first | rfl | exact False.elim (diff rfl)

private theorem flip_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

private theorem flip_ne (a : Bool) : (!a) ≠ a := by
  cases a <;> intro h <;> contradiction

/-- The carrier can be the subtype of legal bit strings for this leaf. -/
structure Block where
  Carrier : Type
  label : Carrier → Bool
  onto : ∀ b, ∃ x, label x = b

/-- The nonconstancy witnesses from the leaf promise suffice for Block.onto. -/
theorem Block.labels_of_pair {X : Type} {f : X → Bool} {s t : X} (h : f s ≠ f t) :
    ∀ b, ∃ x, f x = b := by
  intro b
  by_cases he : b = f s
  · exact ⟨s, he.symm⟩
  · exact ⟨t, (flip_of_ne (Ne.symm h)).trans (flip_of_ne he).symm⟩

inductive Tree where
  | leaf (b : Block)
  | node (g : Gate) (l r : Tree)

namespace Tree

def Input : Tree → Type
  | .leaf b => b.Carrier
  | .node _ l r => l.Input × r.Input

def eval : (t : Tree) → t.Input → Bool
  | .leaf b => b.label
  | .node g l r => fun x => g.run (l.eval x.1) (r.eval x.2)

theorem onto (t : Tree) (v : Bool) : ∃ x, t.eval x = v := by
  induction t generalizing v with
  | leaf b => exact b.onto v
  | node g l r hl hr =>
    obtain ⟨x, hx⟩ := hl v
    obtain ⟨y, hy⟩ := hr g.unit
    exact ⟨(x, y), by change g.run (l.eval x) (r.eval y) = v
                      rw [hx, hy, g.pass]⟩

/-- An occurrence, even when two leaves carry the same block description. -/
def Leaf : Tree → Type
  | .leaf _ => Unit
  | .node _ l r => Sum l.Leaf r.Leaf

def blockAt : (t : Tree) → t.Leaf → Block
  | .leaf b, _ => b
  | .node _ l _, Sum.inl i => l.blockAt i
  | .node _ _ r, Sum.inr i => r.blockAt i

end Tree

inductive Side where
  | left
  | right

/-- The inner path leads to the chosen leaf. The sibling is an entire tree. -/
inductive Path where
  | tip (b : Block)
  | up (g : Gate) (d : Side) (p : Path) (s : Tree)

namespace Path

def tree : Path → Tree
  | .tip b => .leaf b
  | .up g .left p s => .node g p.tree s
  | .up g .right p s => .node g s p.tree

def focus : (p : Path) → p.tree.Leaf
  | .tip _ => ()
  | .up _ .left p _ => Sum.inl p.focus
  | .up _ .right p _ => Sum.inr p.focus

/-- Every tree with a specified leaf gives such a path. -/
def mark : (t : Tree) → t.Leaf → Path
  | .leaf b, _ => .tip b
  | .node g l r, Sum.inl i => .up g .left (mark l i) r
  | .node g l r, Sum.inr i => .up g .right (mark r i) l

theorem mark_correct (t : Tree) (i : t.Leaf) :
    (⟨(mark t i).tree, (mark t i).focus⟩ : Sigma Tree.Leaf) = ⟨t, i⟩ := by
  induction t with
  | leaf b => cases i; rfl
  | node g l r hl hr =>
    cases i with
    | inl j =>
      exact congrArg (fun z : Sigma Tree.Leaf =>
        (⟨Tree.node g z.1 r, Sum.inl z.2⟩ : Sigma Tree.Leaf)) (hl j)
    | inr j =>
      exact congrArg (fun z : Sigma Tree.Leaf =>
        (⟨Tree.node g l z.1, Sum.inr z.2⟩ : Sigma Tree.Leaf)) (hr j)

/-- At each step, none names the new sibling and some i an inner slot. -/
def Slot : Path → Type
  | .tip _ => Unit
  | .up _ _ p _ => Option p.Slot

def part : (p : Path) → p.Slot → Tree
  | .tip b, _ => .leaf b
  | .up _ _ _ s, none => s
  | .up _ _ p _, some i => p.part i

/-- Only the tip has no parent in this classification. -/
def parent : (p : Path) → p.Slot → Option Gate
  | .tip _, _ => none
  | .up k _ _ _, none => some k
  | .up _ _ p _, some i => p.parent i

def last : (p : Path) → p.Slot
  | .tip _ => ()
  | .up _ _ p _ => some p.last

theorem last_leaf (q : Path) : q.part q.last = .leaf (q.tree.blockAt q.focus) := by
  induction q with
  | tip b => rfl
  | up _ d _ _ ih => cases d <;> exact ih

theorem parent_none (p : Path) (i : p.Slot) : p.parent i = none ↔ i = p.last := by
  induction p with
  | tip b => cases i; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | up k d p s ih =>
    cases i with
    | none =>
      constructor <;> intro h <;> contradiction
    | some j =>
      exact (ih j).trans ⟨congrArg some, Option.some.inj⟩

abbrev Word (p : Path) := (i : p.Slot) → (p.part i).Input

def value (p : Path) (x : p.Word) (i : p.Slot) : Bool := (p.part i).eval (x i)

variable {k : Gate} {d : Side} {p : Path} {s : Tree}

def inner (x : (up k d p s).Word) : p.Word := fun i => x (some i)

/-- Reassemble physical inputs in the original left-right order. -/
def plug : (p : Path) → p.Word → p.tree.Input
  | .tip _, x => x ()
  | .up _ .left p _, x => (p.plug (inner x), x none)
  | .up _ .right p _, x => (x none, p.plug (inner x))

def cut : (p : Path) → p.tree.Input → p.Word
  | .tip _, y => fun _ => y
  | .up _ .left p _, y => fun
    | none => y.2
    | some i => p.cut y.1 i
  | .up _ .right p _, y => fun
    | none => y.1
    | some i => p.cut y.2 i

theorem cut_plug (q : Path) (x : q.Word) : q.cut (q.plug x) = x := by
  induction q with
  | tip b => funext i; cases i; rfl
  | up g d q s ih =>
    funext i
    cases d <;> cases i with
    | none => rfl
    | some j => exact congrFun (ih (inner x)) j

theorem plug_cut (q : Path) (y : q.tree.Input) : q.plug (q.cut y) = y := by
  induction q with
  | tip b => rfl
  | up g d q s ih =>
    cases d with
    | left => exact congrArg (fun z => (z, y.2)) (ih y.1)
    | right => exact congrArg (fun z => (y.1, z)) (ih y.2)

/-- This is the original formula evaluated on the physical product. -/
def root (q : Path) (x : q.Word) : Bool := q.tree.eval (q.plug x)

theorem root_step (x : (up k d p s).Word) :
    (up k d p s).root x = k.run (p.root (inner x)) (s.eval (x none)) := by
  cases d with
  | left => rfl
  | right => exact k.comm _ _

/-- Surjectivity on *all* slot labelings, with no joint promise. -/
theorem realise (q : Path) (f : q.Slot → Bool) :
    ∃ x : q.Word, ∀ i, q.value x i = f i := by
  induction q with
  | tip b =>
    obtain ⟨y, hy⟩ := b.onto (f ())
    exact ⟨fun _ => y, fun i => by cases i; exact hy⟩
  | up g d q s ih =>
    obtain ⟨x, hx⟩ := ih (fun j => f (some j))
    obtain ⟨y, hy⟩ := s.onto (f none)
    refine ⟨(fun | none => y | some j => x j), ?_⟩
    intro i
    cases i with
    | none => exact hy
    | some j => exact hx j

/-- For experiment g the tip joins class g. Siblings keep their actual parent. -/
def owner (q : Path) (g : Gate) (i : q.Slot) : Gate := (q.parent i).getD g

theorem owner_last (q : Path) (g : Gate) : q.owner g q.last = g := by
  unfold owner
  rw [(q.parent_none q.last).mpr rfl]
  rfl

def Centre (q : Path) (g : Gate) (x : q.Word) : Prop :=
  ∀ i, q.value x i = (q.owner g i).unit

def Quiet (q : Path) (g : Gate) (x : q.Word) : Prop :=
  ∀ i, q.owner g i ≠ g → q.value x i = (q.owner g i).unit

theorem centre_exists (q : Path) (g : Gate) : ∃ x, q.Centre g x :=
  q.realise (fun i => (q.owner g i).unit)

theorem centre_step (g : Gate) (x : (up k d p s).Word) :
    (up k d p s).Centre g x ↔ p.Centre g (inner x) ∧ s.eval (x none) = k.unit := by
  constructor
  · intro h
    exact ⟨fun i => h (some i), h none⟩
  · rintro ⟨h, hs⟩ i
    cases i with
    | none => exact hs
    | some j => exact h j

/-- With every sibling of the other type neutral, the path computes one
homogeneous gate on the selected siblings and the terminal leaf. -/
theorem root_iff_centre (q : Path) (g : Gate) (x : q.Word) (h : q.Quiet g x) :
    q.root x = g.unit ↔ q.Centre g x := by
  induction q with
  | tip b =>
    constructor
    · intro hroot i
      cases i
      exact hroot
    · intro hc
      exact hc ()
  | up k d q s ih =>
    have hq : q.Quiet g (inner x) := fun i => h (some i)
    rw [root_step]
    refine Iff.trans ?_ (centre_step g x).symm
    by_cases hk : k = g
    · subst k
      exact (g.test _ _).trans (and_congr (ih _ hq) Iff.rfl)
    · have hs : s.eval (x none) = k.unit := h none hk
      rw [hs, k.pass]
      exact (ih _ hq).trans ⟨fun hc => ⟨hc, rfl⟩, And.left⟩

theorem root_centre (q : Path) (g : Gate) (x : q.Word) (h : q.Centre g x) :
    q.root x = g.unit :=
  (q.root_iff_centre g x (fun i _ => h i)).mpr h

theorem root_changed (q : Path) (g : Gate) (x : q.Word)
    (h : q.Quiet g x) (i : q.Slot) (hi : q.value x i ≠ (q.owner g i).unit) :
    q.root x = !g.unit := by
  exact flip_of_ne (fun e => hi ((q.root_iff_centre g x h).mp e i))

/-! ## Single physical changes and the boundary between the two classes -/

def slotDecEq : (q : Path) → DecidableEq q.Slot
  | .tip _ => inferInstanceAs (DecidableEq Unit)
  | .up _ _ q _ =>
    letI := q.slotDecEq
    inferInstanceAs (DecidableEq (Option q.Slot))

/-- Any specified slot can be relabeled without moving any other input. -/
theorem relabel (q : Path) (x : q.Word) (i : q.Slot) (b : Bool) :
    ∃ y : q.Word, q.value y i = b ∧ ∀ j, j ≠ i → y j = x j := by
  letI := q.slotDecEq
  obtain ⟨z, hz⟩ := (q.part i).onto b
  refine ⟨fun j => if h : i = j then h ▸ z else x j, ?_, ?_⟩
  · change (q.part i).eval (if h : i = i then h ▸ z else x i) = b
    rw [dif_pos rfl]
    exact hz
  · intro j hj
    exact dif_neg (Ne.symm hj)

/-- Switch experiments without changing any off-path physical input. -/
theorem switch_tip (q : Path) (g k : Gate) (x : q.Word) (hc : q.Centre g x) :
    ∃ y : q.Word, q.Centre k y ∧ q.value y q.last = k.unit ∧
      ∀ j, j ≠ q.last → y j = x j := by
  letI := q.slotDecEq
  obtain ⟨y, hy, same⟩ := q.relabel x q.last k.unit
  refine ⟨y, ?_, hy, same⟩
  intro j
  by_cases h : j = q.last
  · rw [h, q.owner_last]
    exact hy
  have ho : q.owner g j = q.owner k j := by
    unfold owner
    cases he : q.parent j with
    | none => exact False.elim (h ((q.parent_none j).mp he))
    | some _ => rfl
  exact (congrArg (q.part j).eval (same j h)).trans
    ((hc j).trans (congrArg Gate.unit ho))

/-- Changing one label at the common neutral word is pivotal exactly
for the chosen class (including the tip). This also tests the other class. -/
theorem single_flip_iff (q : Path) (g : Gate) (x y : q.Word) (i : q.Slot)
    (hc : q.Centre g x) (hi : q.value y i ≠ q.value x i)
    (same : ∀ j, j ≠ i → y j = x j) :
    q.root y ≠ q.root x ↔ q.owner g i = g := by
  let k := q.owner g i
  have self : q.owner k i = k := by
    dsimp only [k, owner]
    cases q.parent i <;> rfl
  have quiet : q.Quiet k y := by
    intro j hj
    have hji : j ≠ i := by
      intro h
      subst j
      exact hj self
    have ho : q.owner g j = q.owner k j := by
      unfold owner at hj ⊢
      cases h : q.parent j with
      | none => rw [h] at hj; exact False.elim (hj rfl)
      | some _ => rfl
    calc
      q.value y j = q.value x j := congrArg (q.part j).eval (same j hji)
      _ = (q.owner k j).unit := (hc j).trans (congrArg Gate.unit ho)
  rw [hc i] at hi
  have hn : q.value y i ≠ (q.owner k i).unit := by rw [self]; exact hi
  rw [q.root_changed k y quiet i hn, q.root_centre g x hc]
  change (!k.unit) ≠ g.unit ↔ k = g
  cases k <;> cases g <;> decide

/-- One base word works for every member. The new word can differ
physically only inside that member. -/
theorem all_single_flips (q : Path) (g : Gate) :
    ∃ x : q.Word, q.Centre g x ∧ q.root x = g.unit ∧
      ∀ i, q.owner g i = g →
        ∃ y : q.Word, q.value y i = !g.unit ∧
          (∀ j, j ≠ i → y j = x j) ∧ q.root y = !g.unit := by
  obtain ⟨x, hx⟩ := q.centre_exists g
  have hr := q.root_centre g x hx
  refine ⟨x, hx, hr, ?_⟩
  intro i hi
  obtain ⟨y, hy, same⟩ := q.relabel x i (!g.unit)
  have hn : q.value y i ≠ q.value x i := by
    rw [hy, hx i, hi]
    exact flip_ne _
  have h := (q.single_flip_iff g x y i hx hn same).mpr hi
  rw [hr] at h
  exact ⟨y, hy, same, flip_of_ne h⟩

/-! ## Independent groups of physical inputs -/

abbrev Group (q : Path) := q.Slot → Bool

def InClass (q : Path) (g : Gate) (A : q.Group) : Prop :=
  ∀ i, A i = true → q.owner g i = g

def Apart (q : Path) (A D : q.Group) : Prop :=
  ∀ i, A i = true → D i = true → False

/-- A group supplies only its own coordinates. -/
abbrev Data (q : Path) (A : q.Group) :=
  (i : q.Slot) → A i = true → (q.part i).Input

def project (q : Path) (A : q.Group) (x : q.Word) : q.Data A := fun i _ => x i

def join (q : Path) (x : q.Word) (A D : q.Group) (a : q.Data A) (d : q.Data D) :
    q.Word := fun i =>
  if ha : A i = true then a i ha else if hd : D i = true then d i hd else x i

section Groups

variable {q : Path} {g : Gate} {A D : q.Group} {x : q.Word}

theorem join_left (a : q.Data A) (d : q.Data D) (i : q.Slot) (ha : A i = true) :
    q.join x A D a d i = a i ha := by
  exact dif_pos ha

theorem join_right (sep : q.Apart A D) (a : q.Data A) (d : q.Data D)
    (i : q.Slot) (hd : D i = true) : q.join x A D a d i = d i hd := by
  have hn : A i ≠ true := fun ha => sep i ha hd
  exact (dif_neg hn).trans (dif_pos hd)

theorem join_outside (a : q.Data A) (d : q.Data D)
    (i : q.Slot) (ha : A i ≠ true) (hd : D i ≠ true) :
    q.join x A D a d i = x i := by
  exact (dif_neg ha).trans (dif_neg hd)

/-- Joint reassembly preserves both inputs and freezes every other slot. -/
theorem join_spec (sep : q.Apart A D) (x : q.Word) (a : q.Data A) (d : q.Data D) :
    q.project A (q.join x A D a d) = a ∧ q.project D (q.join x A D a d) = d ∧
      ∀ i, A i ≠ true → D i ≠ true → q.join x A D a d i = x i := by
  refine ⟨?_, ?_, fun i => join_outside a d i⟩
  · funext i ha
    exact join_left a d i ha
  · funext i hd
    exact join_right sep a d i hd

/-- This condition sees only local subtree labels. -/
def Clean (g : Gate) (A : q.Group) (a : q.Data A) : Prop :=
  ∀ i h, (q.part i).eval (a i h) = g.unit

theorem clean_project (hc : q.Centre g x) (ha : q.InClass g A) :
    Clean g A (q.project A x) := by
  intro i hi
  exact (hc i).trans (congrArg Gate.unit (ha i hi))

/-- Arbitrary representatives are allowed within each group. Both groups
may contain multiple changed coordinates. -/
theorem root_join_iff (hc : q.Centre g x) (ha : q.InClass g A) (hd : q.InClass g D)
    (sep : q.Apart A D) (a : q.Data A) (d : q.Data D) :
    q.root (q.join x A D a d) = g.unit ↔ Clean g A a ∧ Clean g D d := by
  have ho := join_outside (x := x) a d
  have quiet : q.Quiet g (q.join x A D a d) := by
    intro i hi
    have he := ho i (fun u => hi (ha i u)) (fun v => hi (hd i v))
    exact (congrArg (q.part i).eval he).trans (hc i)
  refine (q.root_iff_centre g _ quiet).trans ?_
  constructor
  · intro h
    constructor
    · intro i u
      rw [← join_left (x := x) a d i u]
      exact (h i).trans (congrArg Gate.unit (ha i u))
    · intro i v
      rw [← join_right (x := x) sep a d i v]
      exact (h i).trans (congrArg Gate.unit (hd i v))
  · rintro ⟨ca, cd⟩ i
    unfold value
    by_cases u : A i = true
    · rw [join_left a d i u, ha i u]
      exact ca i u
    by_cases v : D i = true
    · rw [join_right sep a d i v, hd i v]
      exact cd i v
    rw [ho i u v]
    exact hc i

/-- Local conditions alone determine the four global labels. The double
alternative uses the same representatives as the two single alternatives. -/
theorem four_corners (hc : q.Centre g x) (ha : q.InClass g A) (hd : q.InClass g D)
    (sep : q.Apart A D) (a₀ a₁ : q.Data A) (d₀ d₁ : q.Data D)
    (ca : Clean g A a₀) (na : ¬Clean g A a₁)
    (cd : Clean g D d₀) (nd : ¬Clean g D d₁) :
    q.root (q.join x A D a₀ d₀) = g.unit ∧
    q.root (q.join x A D a₁ d₀) = !g.unit ∧
    q.root (q.join x A D a₀ d₁) = !g.unit ∧
    q.root (q.join x A D a₁ d₁) = !g.unit := by
  have test := root_join_iff hc ha hd sep
  exact ⟨(test a₀ d₀).mpr ⟨ca, cd⟩,
         flip_of_ne (fun e => na ((test a₁ d₀).mp e).1),
         flip_of_ne (fun e => nd ((test a₀ d₁).mp e).2),
         flip_of_ne (fun e => na ((test a₁ d₁).mp e).1)⟩

/-- A single local change, including physical equality of every other slot. -/
def One (A : q.Group) (a a' : q.Data A) (i : q.Slot) (hi : A i = true) : Prop :=
  (q.part i).eval (a' i hi) ≠ (q.part i).eval (a i hi) ∧
  ∀ j (hj : A j = true), j ≠ i → a' j hj = a j hj

theorem one_dirty {a a' : q.Data A} {i : q.Slot} {hi : A i = true}
    (h : Clean g A a) (ho : One A a a' i hi) : ¬Clean g A a' :=
  fun h' => ho.1 ((h' i hi).trans (h i hi).symm)

theorem one_exists (x : q.Word) (i : q.Slot) (hi : A i = true) :
    ∃ a' : q.Data A, One A (q.project A x) a' i hi := by
  obtain ⟨y, hy, same⟩ := q.relabel x i (!(q.value x i))
  exact ⟨q.project A y, fun h => flip_ne _ (hy.symm.trans h), fun j _ => same j⟩

/-- A single fixed exterior and a single pair of centres work for every
choice of a changed member on each side. No corner is a hypothesis. -/
theorem two_groups (ha : q.InClass g A) (hd : q.InClass g D) (sep : q.Apart A D) :
    ∃ (x : q.Word) (a₀ : q.Data A) (d₀ : q.Data D),
      q.Centre g x ∧ Clean g A a₀ ∧ Clean g D d₀ ∧
      ∀ i (hi : A i = true) j (hj : D j = true),
        ∃ (a₁ : q.Data A) (d₁ : q.Data D),
          One A a₀ a₁ i hi ∧ One D d₀ d₁ j hj ∧
          q.root (q.join x A D a₀ d₀) = g.unit ∧
          q.root (q.join x A D a₁ d₀) = !g.unit ∧
          q.root (q.join x A D a₀ d₁) = !g.unit ∧
          q.root (q.join x A D a₁ d₁) = !g.unit := by
  obtain ⟨x, hc⟩ := q.centre_exists g
  have ca := clean_project hc ha
  have cd := clean_project hc hd
  refine ⟨x, q.project A x, q.project D x, hc, ca, cd, ?_⟩
  intro i hi j hj
  obtain ⟨a₁, oa⟩ := one_exists x i hi
  obtain ⟨d₁, od⟩ := one_exists x j hj
  exact ⟨a₁, d₁, oa, od, four_corners hc ha hd sep _ a₁ _ d₁
    ca (one_dirty ca oa) cd (one_dirty cd od)⟩

end Groups

/-! ## The entire selected class against the terminal leaf -/

def off (q : Path) (g : Gate) : q.Group := fun i => decide (q.parent i = some g)
def terminal (q : Path) : q.Group := fun i => decide (q.parent i = none)

theorem off_iff (q : Path) (g : Gate) (i : q.Slot) :
    q.off g i = true ↔ q.parent i = some g := by
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem terminal_iff (q : Path) (i : q.Slot) :
    q.terminal i = true ↔ i = q.last := by
  exact Iff.trans ⟨of_decide_eq_true, decide_eq_true⟩ (q.parent_none i)

/-- Every slot other than the terminal leaf lies in exactly one class. -/
theorem partition (q : Path) (i : q.Slot) :
    i ≠ q.last ↔ q.off .conj i ≠ q.off .disj i := by
  refine (not_congr (q.parent_none i).symm).trans ?_
  unfold off
  cases q.parent i with
  | none => exact ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
  | some k => cases k <;> decide

theorem terminal_mem (q : Path) : q.terminal q.last = true :=
  (q.terminal_iff q.last).mpr rfl

/-- No weight or depth assumption. For each off-path member of the
selected class the other group consists solely of the endpoint. -/
theorem class_with_tip (q : Path) (g : Gate) :
    ∃ (x : q.Word) (a₀ : q.Data (q.off g)) (d₀ : q.Data q.terminal),
      q.Centre g x ∧ Clean g (q.off g) a₀ ∧ Clean g q.terminal d₀ ∧
      ∀ i (hi : q.off g i = true),
        ∃ (a₁ : q.Data (q.off g)) (d₁ : q.Data q.terminal),
          One (q.off g) a₀ a₁ i hi ∧ One q.terminal d₀ d₁ q.last q.terminal_mem ∧
          q.root (q.join x (q.off g) q.terminal a₀ d₀) = g.unit ∧
          q.root (q.join x (q.off g) q.terminal a₁ d₀) = !g.unit ∧
          q.root (q.join x (q.off g) q.terminal a₀ d₁) = !g.unit ∧
          q.root (q.join x (q.off g) q.terminal a₁ d₁) = !g.unit := by
  have ha : q.InClass g (q.off g) := by
    intro i hi
    unfold owner
    rw [(q.off_iff g i).mp hi]
    rfl
  have hd : q.InClass g q.terminal := by
    intro i hi
    rw [(q.terminal_iff i).mp hi]
    exact q.owner_last g
  have sep : q.Apart (q.off g) q.terminal := by
    intro i hi ht
    have h := (q.off_iff g i).mp hi
    rw [(q.parent_none i).mpr ((q.terminal_iff i).mp ht)] at h
    contradiction
  obtain ⟨x, a, d, hc, ca, cd, h⟩ := two_groups ha hd sep
  exact ⟨x, a, d, hc, ca, cd, fun i hi => h i hi q.last q.terminal_mem⟩

end Path
end FxSpine

#print axioms FxSpine.Gate.nary_path
#print axioms FxSpine.Gate.mixed_obstruction
#print axioms FxSpine.Block.labels_of_pair
#print axioms FxSpine.Tree.onto
#print axioms FxSpine.Path.mark_correct
#print axioms FxSpine.Path.last_leaf
#print axioms FxSpine.Path.cut_plug
#print axioms FxSpine.Path.plug_cut
#print axioms FxSpine.Path.realise
#print axioms FxSpine.Path.off_iff
#print axioms FxSpine.Path.terminal_iff
#print axioms FxSpine.Path.partition
#print axioms FxSpine.Path.root_iff_centre
#print axioms FxSpine.Path.relabel
#print axioms FxSpine.Path.switch_tip
#print axioms FxSpine.Path.single_flip_iff
#print axioms FxSpine.Path.all_single_flips
#print axioms FxSpine.Path.join_spec
#print axioms FxSpine.Path.root_join_iff
#print axioms FxSpine.Path.four_corners
#print axioms FxSpine.Path.two_groups
#print axioms FxSpine.Path.class_with_tip
