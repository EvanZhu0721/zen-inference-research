import Mathlib.Data.List.FinRange
import Mathlib.Data.Real.Archimedean

/-!
# Rank routing on a signed binary tree

A leaf of load z owns |z| slots. Positive slots request a partner and negative
slots supply one. The list specification and the rank algorithm are separate.
At a fork, dropping the same prefix length from both lists and concatenating
the tails also covers zero loads, ties and ordinary concatenation.

The only tree summaries used in the routing equations are child balances.
Computing those summaries is a separate problem.
-/

namespace RankRoute

/-- The number of pairs made at the current fork. -/
def cut (a b : Int) : Nat :=
  if (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0) then min a.natAbs b.natAbs else 0

/-- The number of slots kept from the left. -/
def kept (a b : Int) : Nat := a.natAbs - cut a b

theorem cut_bounds (a b : Int) :
    cut a b ≤ a.natAbs ∧ cut a b ≤ b.natAbs := by
  unfold cut
  split <;> omega

theorem cut_positive {a b : Int} (h : 0 < cut a b) :
    (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0) := by
  unfold cut at h
  split at h
  · assumption
  · omega

theorem size_add (a b : Int) :
    (a + b).natAbs = kept a b + (b.natAbs - cut a b) := by
  unfold kept cut
  split <;> omega

theorem kept_left_sign {a b : Int} (h : cut a b < a.natAbs) :
    (a + b).sign = a.sign := by
  unfold cut at h
  by_cases ha : 0 < a
  · rw [Int.sign_eq_one_of_pos ha, Int.sign_eq_one_iff_pos]
    split at h <;> omega
  · have hn : a < 0 := by omega
    rw [Int.sign_eq_neg_one_of_neg hn, Int.sign_eq_neg_one_iff_neg]
    split at h <;> omega

theorem kept_right_sign {a b : Int} (h : cut a b < b.natAbs) :
    (a + b).sign = b.sign := by
  have hc : cut b a = cut a b := by
    unfold cut
    split <;> split <;> omega
  rw [Int.add_comm]
  exact kept_left_sign (hc.symm ▸ h)

inductive Tree where
  | leaf (load : Int)
  | fork (left right : Tree)

namespace Tree

def balance : Tree → Int
  | .leaf z => z
  | .fork l r => l.balance + r.balance

/-- A slot contains its path and a bounded leaf-local index. -/
def Slot : Tree → Type
  | .leaf z => Fin z.natAbs
  | .fork l r => Sum l.Slot r.Slot

abbrev Rank (t : Tree) := Fin t.balance.natAbs

def load : (t : Tree) → t.Slot → Int
  | .leaf z, _ => z
  | .fork l r, x => Sum.elim l.load r.load x

/-- All slots in leaf order, then by increasing local index. -/
def slots : (t : Tree) → List t.Slot
  | .leaf z => List.finRange z.natAbs
  | .fork l r => (l.slots.map Sum.inl) ++ (r.slots.map Sum.inr)

/-- Explicit reference list of unmatched slots. -/
def live : (t : Tree) → List t.Slot
  | .leaf z => List.finRange z.natAbs
  | .fork l r =>
    let c := cut l.balance r.balance
    ((l.live.drop c).map Sum.inl) ++ ((r.live.drop c).map Sum.inr)

theorem live_sublist (t : Tree) : t.live.Sublist t.slots := by
  induction t with
  | leaf z => exact List.Sublist.refl _
  | fork l r hl hr =>
    exact List.Sublist.append
      (((List.drop_sublist _ _).trans hl).map Sum.inl)
      (((List.drop_sublist _ _).trans hr).map Sum.inr)

theorem live_length (t : Tree) : t.live.length = t.balance.natAbs := by
  induction t with
  | leaf z => exact List.length_finRange _
  | fork l r hl hr =>
    simp only [live, balance, List.length_append, List.length_map, List.length_drop, hl, hr]
    exact (size_add _ _).symm

/-! ## Routing by child balances -/

private theorem restore_left {a b : Int} {i : Nat} (h : i < kept a b) :
    cut a b + i < a.natAbs := by
  unfold kept at h
  omega

private theorem restore_right {a b : Int} {i : Nat}
    (hi : i < (a + b).natAbs) (h : ¬ i < kept a b) :
    cut a b + (i - kept a b) < b.natAbs := by
  rw [size_add] at hi
  omega

private theorem raise_left {a b : Int} {i : Nat}
    (hi : i < a.natAbs) (h : ¬ i < cut a b) :
    i - cut a b < (a + b).natAbs := by
  rw [size_add, kept]
  omega

private theorem raise_right {a b : Int} {i : Nat}
    (hi : i < b.natAbs) (h : ¬ i < cut a b) :
    kept a b + (i - cut a b) < (a + b).natAbs := by
  rw [size_add]
  omega

/-- Descend into exactly one child, restoring its cancelled prefix. -/
def down : (t : Tree) → t.Rank → t.Slot
  | .leaf _, i => i
  | .fork l r, i =>
    let c := cut l.balance r.balance
    let d := kept l.balance r.balance
    if h : i.val < d then
      Sum.inl (l.down ⟨c + i.val, restore_left h⟩)
    else
      Sum.inr (r.down ⟨c + (i.val - d), restore_right i.isLt h⟩)

inductive Result (t : Tree) where
  | free (rank : t.Rank)
  | paired (partner : t.Slot)

/-- Extend a left query by one fork. Only a cancelled rank triggers a descent. -/
def fromLeft (l r : Tree) : l.Result → (fork l r).Result
  | .paired y => .paired (Sum.inl y)
  | .free i =>
    if h : i.val < cut l.balance r.balance then
      .paired (Sum.inr (r.down ⟨i.val, Nat.lt_of_lt_of_le h (cut_bounds _ _).2⟩))
    else
      .free ⟨i.val - cut l.balance r.balance, raise_left i.isLt h⟩

def fromRight (l r : Tree) : r.Result → (fork l r).Result
  | .paired y => .paired (Sum.inr y)
  | .free i =>
    if h : i.val < cut l.balance r.balance then
      .paired (Sum.inl (l.down ⟨i.val, Nat.lt_of_lt_of_le h (cut_bounds _ _).1⟩))
    else
      .free ⟨kept l.balance r.balance + (i.val - cut l.balance r.balance),
        raise_right i.isLt h⟩

/-- Return a partner or the slot's rank among the survivors. -/
def route : (t : Tree) → t.Slot → t.Result
  | .leaf _, x => .free x
  | .fork l r, x =>
    Sum.elim (fun y => fromLeft l r (l.route y)) (fun y => fromRight l r (r.route y)) x

theorem route_left (l r : Tree) (x : l.Slot) :
    (fork l r).route (Sum.inl x) = fromLeft l r (l.route x) := rfl

theorem route_right (l r : Tree) (x : r.Slot) :
    (fork l r).route (Sum.inr x) = fromRight l r (r.route x) := rfl

/-! ## The downward query gives the ordered list, including its sign. -/

theorem live_get (t : Tree) (i : t.Rank) :
    t.live[i.val]? = some (t.down i) := by
  induction t with
  | leaf z =>
    change (List.finRange z.natAbs)[i.val]? = some i
    have h : i.val < (List.finRange z.natAbs).length := by
      rw [List.length_finRange]
      exact i.isLt
    rw [List.getElem?_eq_getElem h, List.getElem_finRange]
    rfl
  | fork l r hl hr =>
    have len : ((l.live.drop (cut l.balance r.balance)).map
        (Sum.inl : l.Slot → (fork l r).Slot)).length = kept l.balance r.balance := by
      rw [List.length_map, List.length_drop, live_length]
      rfl
    simp only [live, down]
    split
    next h =>
      rw [List.getElem?_append (len.symm ▸ h), List.getElem?_map, List.getElem?_drop,
        hl ⟨_, restore_left h⟩]
      rfl
    next h =>
      rw [List.getElem?_append_right (len.symm ▸ Nat.le_of_not_lt h), len,
        List.getElem?_map, List.getElem?_drop, hr ⟨_, restore_right i.isLt h⟩]
      rfl

theorem down_sign (t : Tree) (i : t.Rank) :
    (t.load (t.down i)).sign = t.balance.sign := by
  induction t with
  | leaf z => rfl
  | fork l r hl hr =>
    simp only [down]
    split
    next h =>
      have hs := restore_left h
      exact (hl ⟨_, hs⟩).trans (kept_left_sign (by omega)).symm
    next h =>
      have hs := restore_right i.isLt h
      exact (hr ⟨_, hs⟩).trans (kept_right_sign (by omega)).symm

/-- Leaf address with the local slot number erased. False means left. -/
def path : (t : Tree) → t.Slot → List Bool
  | .leaf _, _ => []
  | .fork l r, x => Sum.elim (fun y => false :: l.path y) (fun y => true :: r.path y) x

/-- Traversing one edge of a surviving rank costs one step. Reading a
derivation from the root toward the leaf reverses the rank shifts. -/
inductive Leg : (t : Tree) → t.Slot → t.Rank → Nat → Prop where
  | start {z : Int} (i : Fin z.natAbs) : Leg (leaf z) i i 0
  | left {l r : Tree} {x : l.Slot} {i : l.Rank} {n : Nat}
      (prev : Leg l x i n) (h : ¬ i.val < cut l.balance r.balance) :
      Leg (fork l r) (Sum.inl x)
        ⟨i.val - cut l.balance r.balance, raise_left i.isLt h⟩ (n + 1)
  | right {l r : Tree} {x : r.Slot} {i : r.Rank} {n : Nat}
      (prev : Leg r x i n) (h : ¬ i.val < cut l.balance r.balance) :
      Leg (fork l r) (Sum.inr x)
        ⟨kept l.balance r.balance + (i.val - cut l.balance r.balance),
          raise_right i.isLt h⟩ (n + 1)

theorem Leg.sound {t : Tree} {x : t.Slot} {i : t.Rank} {n : Nat} (h : t.Leg x i n) :
    t.route x = .free i ∧ n = (t.path x).length := by
  induction h with
  | start => exact ⟨rfl, rfl⟩
  | left _ ok ih =>
    refine ⟨?_, congrArg Nat.succ ih.2⟩
    simp only [route_left, ih.1, fromLeft, dif_neg ok]
  | right _ ok ih =>
    refine ⟨?_, congrArg Nat.succ ih.2⟩
    simp only [route_right, ih.1, fromRight, dif_neg ok]

theorem leg_down (t : Tree) (i : t.Rank) : t.Leg (t.down i) i (t.path (t.down i)).length := by
  induction t with
  | leaf z => exact .start i
  | fork l r hl hr =>
    simp only [down]
    split
    next h =>
      let j : l.Rank := ⟨_, restore_left h⟩
      have ok : ¬ j.val < cut l.balance r.balance := Nat.not_lt.mpr (Nat.le_add_right _ _)
      have e : (⟨j.val - cut l.balance r.balance, raise_left j.isLt ok⟩ :
          (fork l r).Rank) = i := Fin.ext (Nat.add_sub_cancel_left _ _)
      have step := Leg.left (r := r) (hl j) ok
      rw [e] at step
      exact step
    next h =>
      let j : r.Rank := ⟨_, restore_right i.isLt h⟩
      have ok : ¬ j.val < cut l.balance r.balance := Nat.not_lt.mpr (Nat.le_add_right _ _)
      have e : (⟨kept l.balance r.balance + (j.val - cut l.balance r.balance),
          raise_right j.isLt ok⟩ : (fork l r).Rank) = i := by
        apply Fin.ext
        simp only [j, Nat.add_sub_cancel_left]
        omega
      have step := Leg.right (l := l) (hr j) ok
      rw [e] at step
      exact step

theorem route_down (t : Tree) (i : t.Rank) :
    t.route (t.down i) = .free i := (leg_down t i).sound.1

/-! ## Upward invariant for every input slot -/

private theorem cut_sign {a b : Int} (h : 0 < cut a b) :
    b.sign = -a.sign ∧ a.sign = -b.sign := by
  rcases cut_positive h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [Int.sign_eq_neg_one_of_neg ha, Int.sign_eq_one_of_pos hb]
    simp
  · rw [Int.sign_eq_one_of_pos ha, Int.sign_eq_neg_one_of_neg hb]
    simp

/-- A surviving rank decodes to the input. A partner routes back and
has opposite sign. These clauses concern the actual rank algorithm. -/
def CorrectAt (t : Tree) (x : t.Slot) : t.Result → Prop
  | .free i => t.down i = x
  | .paired y => t.route y = .paired x ∧ (t.load y).sign = -(t.load x).sign

theorem route_correct (t : Tree) (x : t.Slot) : t.CorrectAt x (t.route x) := by
  induction t with
  | leaf z => rfl
  | fork l r hl hr =>
    change l.Slot ⊕ r.Slot at x
    cases x with
    | inl x =>
      have ih := hl x
      rw [route_left]
      cases e : l.route x with
      | paired y =>
        rw [e] at ih
        simp only [CorrectAt] at ih
        refine ⟨?_, ih.2⟩
        rw [route_left, ih.1]
        rfl
      | free i =>
        rw [e] at ih
        simp only [CorrectAt] at ih
        subst x
        simp only [fromLeft]
        split
        next h =>
          refine ⟨?_, ?_⟩
          · simp only [route_right, route_down, fromRight, dif_pos h]
          · simp only [load, Sum.elim_inl, Sum.elim_inr, down_sign]
            exact (cut_sign (Nat.zero_lt_of_lt h)).1
        next h =>
          have hi : i.val - cut l.balance r.balance < kept l.balance r.balance := by
            have := i.isLt
            unfold kept
            omega
          simp only [CorrectAt, down, dif_pos hi]
          exact congrArg (fun j => Sum.inl (l.down j))
            (Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp h)))
    | inr x =>
      have ih := hr x
      rw [route_right]
      cases e : r.route x with
      | paired y =>
        rw [e] at ih
        simp only [CorrectAt] at ih
        refine ⟨?_, ih.2⟩
        rw [route_right, ih.1]
        rfl
      | free i =>
        rw [e] at ih
        simp only [CorrectAt] at ih
        subst x
        simp only [fromRight]
        split
        next h =>
          refine ⟨?_, ?_⟩
          · simp only [route_left, route_down, fromLeft, dif_pos h]
          · simp only [load, Sum.elim_inl, Sum.elim_inr, down_sign]
            exact (cut_sign (Nat.zero_lt_of_lt h)).2
        next h =>
          have hi : ¬ kept l.balance r.balance + (i.val - cut l.balance r.balance) <
              kept l.balance r.balance := Nat.not_lt.mpr (Nat.le_add_right _ _)
          simp only [CorrectAt, down, dif_neg hi, Nat.add_sub_cancel_left]
          exact congrArg (fun j => Sum.inr (r.down j))
            (Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp h)))

/-! ## Consequences stated in terms of slots and lists -/

theorem load_ne_zero (t : Tree) (x : t.Slot) : t.load x ≠ 0 := by
  induction t with
  | leaf z => exact Int.natAbs_pos.mp (Nat.zero_lt_of_lt x.isLt)
  | fork l r hl hr =>
    change l.Slot ⊕ r.Slot at x
    cases x with
    | inl x => exact hl x
    | inr x => exact hr x

theorem slots_complete (t : Tree) (x : t.Slot) : x ∈ t.slots := by
  induction t with
  | leaf z => exact List.mem_finRange x
  | fork l r hl hr =>
    change l.Slot ⊕ r.Slot at x
    rw [slots, List.mem_append]
    cases x with
    | inl x => exact Or.inl (List.mem_map.mpr ⟨x, hl x, rfl⟩)
    | inr x => exact Or.inr (List.mem_map.mpr ⟨x, hr x, rfl⟩)

theorem slots_nodup (t : Tree) : t.slots.Nodup := by
  induction t with
  | leaf z => exact List.nodup_finRange _
  | fork l r hl hr =>
    rw [slots, List.nodup_append]
    refine ⟨hl.map Sum.inl_injective, hr.map Sum.inr_injective, ?_⟩
    apply List.disjoint_iff_ne.mpr
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    intro e
    cases e

theorem live_nodup (t : Tree) : t.live.Nodup :=
  t.slots_nodup.sublist t.live_sublist

theorem route_free_iff (t : Tree) (x : t.Slot) (i : t.Rank) :
    t.route x = .free i ↔ t.live[i.val]? = some x := by
  rw [live_get, Option.some.injEq]
  constructor
  · intro h
    have hx := route_correct t x
    rw [h] at hx
    exact hx
  · rintro rfl
    exact route_down _ _

theorem mem_live_iff (t : Tree) (x : t.Slot) :
    x ∈ t.live ↔ ∃ i, t.route x = .free i := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨h, _⟩ := List.getElem?_eq_some.mp hk
    rw [live_length] at h
    exact ⟨⟨k, h⟩, (route_free_iff _ _ _).mpr hk⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, (route_free_iff _ _ _).mp hi⟩

theorem live_sign {t : Tree} {x : t.Slot} (hx : x ∈ t.live) :
    (t.load x).sign = t.balance.sign := by
  obtain ⟨i, hi⟩ := (mem_live_iff t x).mp hx
  have h := route_correct t x
  rw [hi, CorrectAt] at h
  rw [← h]
  exact down_sign _ _

theorem paired_inverse {t : Tree} {x y : t.Slot} (h : t.route x = .paired y) :
    t.route y = .paired x ∧ (t.load y).sign = -(t.load x).sign := by
  have hx := route_correct t x
  rw [h] at hx
  exact hx

theorem paired_iff (t : Tree) (x y : t.Slot) :
    t.route x = .paired y ↔ t.route y = .paired x :=
  ⟨fun h => (paired_inverse h).1, fun h => (paired_inverse h).1⟩

theorem paired_injective {t : Tree} {x x' y : t.Slot}
    (h : t.route x = .paired y) (h' : t.route x' = .paired y) : x = x' :=
  Result.paired.inj ((paired_inverse h).1.symm.trans (paired_inverse h').1)

theorem paired_ne {t : Tree} {x y : t.Slot} (h : t.route x = .paired y) : x ≠ y := by
  rintro rfl
  have hs := (paired_inverse h).2
  have hn := (Int.sign_eq_zero_iff_zero (t.load x)).not.mpr (load_ne_zero t x)
  omega

/-- Exactly the two prefixes of length cut are paired across a fork,
in increasing rank order. Read right to left using paired_iff. -/
theorem cross_iff (l r : Tree) (x : l.Slot) (y : r.Slot) :
    (fork l r).route (Sum.inl x) = .paired (Sum.inr y) ↔
      ∃ k : Nat, k < cut l.balance r.balance ∧
        l.live[k]? = some x ∧ r.live[k]? = some y := by
  rw [route_left]
  constructor
  · intro h
    cases e : l.route x with
    | paired z =>
      rw [e] at h
      cases h
    | free i =>
      rw [e] at h
      simp only [fromLeft] at h
      split at h
      next hi =>
        have hy := Sum.inr.inj (Result.paired.inj h)
        exact ⟨i.val, hi, (route_free_iff l x i).mp e,
          (live_get r ⟨_, Nat.lt_of_lt_of_le hi (cut_bounds _ _).2⟩).trans (congrArg some hy)⟩
      next => cases h
  · rintro ⟨k, hk, hx, hy⟩
    have kl := Nat.lt_of_lt_of_le hk (cut_bounds _ _).1
    have kr := Nat.lt_of_lt_of_le hk (cut_bounds _ _).2
    rw [(route_free_iff l x ⟨k, kl⟩).mpr hx]
    have ey := Option.some.inj ((live_get r ⟨k, kr⟩).symm.trans hy)
    simp only [fromLeft, dif_pos hk, ey]

theorem within_left_iff (l r : Tree) (x y : l.Slot) :
    (fork l r).route (Sum.inl x) = .paired (Sum.inl y) ↔ l.route x = .paired y := by
  rw [route_left]
  cases l.route x with
  | paired z => simp [fromLeft, Sum.inl_injective.eq_iff]
  | free i =>
    simp only [fromLeft]
    split <;> simp

theorem within_right_iff (l r : Tree) (x y : r.Slot) :
    (fork l r).route (Sum.inr x) = .paired (Sum.inr y) ↔ r.route x = .paired y := by
  rw [route_right]
  cases r.route x with
  | paired z => simp [fromRight, Sum.inr_injective.eq_iff]
  | free i =>
    simp only [fromRight]
    split <;> simp

/-! ## One ascent, with a single turn exactly for matched slots -/

theorem leg_iff_get (t : Tree) (x : t.Slot) (i : t.Rank) :
    t.Leg x i (t.path x).length ↔ t.live[i.val]? = some x := by
  constructor
  · intro h
    exact (route_free_iff t x i).mp h.sound.1
  · rw [live_get, Option.some.injEq]
    rintro rfl
    exact leg_down t i

/-- At the meeting fork the two surviving ranks coincide. Count the
two edges incident with the fork in addition to the two child legs. -/
def Turn (l r : Tree) (x : l.Slot) (y : r.Slot) (u d : Nat) : Prop :=
  ∃ (k : Nat) (h : k < cut l.balance r.balance) (a b : Nat),
    l.Leg x ⟨k, Nat.lt_of_lt_of_le h (cut_bounds _ _).1⟩ a ∧
    r.Leg y ⟨k, Nat.lt_of_lt_of_le h (cut_bounds _ _).2⟩ b ∧
    u = a + 1 ∧ d = b + 1

theorem turn_iff (l r : Tree) (x : l.Slot) (y : r.Slot) :
    (∃ u d, Turn l r x y u d) ↔ (fork l r).route (Sum.inl x) = .paired (Sum.inr y) := by
  rw [cross_iff]
  constructor
  · rintro ⟨_, _, k, h, _, _, hx, hy, _, _⟩
    exact ⟨k, h, (route_free_iff _ _ _).mp hx.sound.1, (route_free_iff _ _ _).mp hy.sound.1⟩
  · rintro ⟨k, h, hx, hy⟩
    exact ⟨_, _, k, h, _, _, (leg_iff_get _ _ _).mpr hx, (leg_iff_get _ _ _).mpr hy, rfl, rfl⟩

/-- Discard common ancestors until the paths separate. The query travels
up u edges from x and down d edges to y. Only the separating fork can turn. -/
def Trip : (t : Tree) → t.Slot → t.Slot → Nat → Nat → Prop
  | .leaf _, _, _, _, _ => False
  | .fork l r, x, y, u, d =>
    match (x : l.Slot ⊕ r.Slot), (y : l.Slot ⊕ r.Slot) with
    | .inl a, .inl b => l.Trip a b u d
    | .inr a, .inr b => r.Trip a b u d
    | .inl a, .inr b => Turn l r a b u d
    | .inr a, .inl b => Turn l r b a d u

theorem trip_iff (t : Tree) (x y : t.Slot) :
    (∃ u d, t.Trip x y u d) ↔ t.route x = .paired y := by
  induction t with
  | leaf z => simp [Trip, route]
  | fork l r hl hr =>
    change l.Slot ⊕ r.Slot at x y
    cases x <;> cases y
    · rw [within_left_iff]
      exact hl _ _
    · exact turn_iff _ _ _ _
    · rw [paired_iff, exists_comm]
      exact turn_iff _ _ _ _
    · rw [within_right_iff]
      exact hr _ _

theorem Turn.lengths {l r : Tree} {x : l.Slot} {y : r.Slot} {u d : Nat}
    (h : Turn l r x y u d) :
    u = (l.path x).length + 1 ∧ d = (r.path y).length + 1 := by
  obtain ⟨_, _, _, _, hx, hy, rfl, rfl⟩ := h
  rw [hx.sound.2, hy.sound.2]
  exact ⟨rfl, rfl⟩

theorem trip_bounds {t : Tree} {x y : t.Slot} {u d : Nat} (h : t.Trip x y u d) :
    0 < u ∧ u ≤ (t.path x).length ∧ 0 < d ∧ d ≤ (t.path y).length := by
  induction t with
  | leaf z => exact False.elim h
  | fork l r hl hr =>
    change l.Slot ⊕ r.Slot at x y
    cases x <;> cases y <;> simp only [Trip] at h <;>
      simp only [path, Sum.elim_inl, Sum.elim_inr, List.length_cons]
    · have := hl h
      omega
    · have := Turn.lengths h
      omega
    · have := Turn.lengths h
      omega
    · have := hr h
      omega

/-! ## Sharp root criterion and distinct leaf partners -/

theorem unmatched_request_iff (t : Tree) :
    (∃ x ∈ t.live, 0 < t.load x) ↔ 0 < t.balance := by
  constructor
  · rintro ⟨x, hx, hp⟩
    rw [← Int.sign_eq_one_iff_pos, ← live_sign hx]
    exact Int.sign_eq_one_of_pos hp
  · intro hp
    let i : t.Rank := ⟨0, Int.natAbs_pos.mpr (Int.ne_of_gt hp)⟩
    refine ⟨t.down i, (mem_live_iff t _).mpr ⟨i, route_down _ _⟩, ?_⟩
    rw [← Int.sign_eq_one_iff_pos, down_sign, Int.sign_eq_one_iff_pos]
    exact hp

theorem root_requests {t : Tree} (hb : t.balance ≤ 0)
    (x : t.Slot) (hx : 0 < t.load x) :
    ∃! y, t.route x = .paired y ∧ t.route y = .paired x ∧ t.load y < 0 := by
  cases e : t.route x with
  | free i =>
    have hmem := (mem_live_iff t x).mpr ⟨i, e⟩
    have hp := (unmatched_request_iff t).mp ⟨x, hmem, hx⟩
    omega
  | paired y =>
    obtain ⟨hy, hs⟩ := paired_inverse e
    rw [Int.sign_eq_one_of_pos hx] at hs
    refine ⟨y, ⟨rfl, hy, (Int.sign_eq_neg_one_iff_neg _).mp hs⟩, ?_⟩
    exact fun _ h => (Result.paired.inj h.1).symm

theorem unit_path_unique (t : Tree) (x y : t.Slot)
    (hx : t.load x = -1) (he : t.path x = t.path y) : x = y := by
  induction t with
  | leaf z =>
    change z = -1 at hx
    subst z
    apply Fin.ext
    have hi : x.val < 1 := x.isLt
    have hj : y.val < 1 := y.isLt
    omega
  | fork l r hl hr =>
    change l.Slot ⊕ r.Slot at x y
    cases x <;> cases y <;> simp only [path, Sum.elim_inl, Sum.elim_inr, List.cons.injEq] at he
    · exact congrArg Sum.inl (hl _ _ hx he.2)
    · cases he.1
    · cases he.1
    · exact congrArg Sum.inr (hr _ _ hx he.2)

/-- Distinct requests have distinct partner leaves if negative leaves
have only one slot. For unrestricted loads only slot injectivity holds. -/
theorem distinct_credit_paths {t : Tree} (hu : ∀ y : t.Slot, -1 ≤ t.load y)
    {x x' y y' : t.Slot} (hne : x ≠ x') (hx : 0 < t.load x)
    (h : t.route x = .paired y) (h' : t.route x' = .paired y') :
    t.path y ≠ t.path y' := by
  intro he
  have hs := (paired_inverse h).2
  rw [Int.sign_eq_one_of_pos hx, Int.sign_eq_neg_one_iff_neg] at hs
  have hlow := hu y
  have hy := unit_path_unique t y y' (by omega) he
  subst y'
  exact hne (paired_injective h h')

/-- A balanced two-leaf counterexample to removing the unit-credit condition. -/
theorem repeated_leaf :
    let t := fork (leaf 2) (leaf (-2))
    t.balance = 0 ∧ ∃ x x' y y' : t.Slot,
      0 < t.load x ∧ 0 < t.load x' ∧ x ≠ x' ∧ y ≠ y' ∧
      t.route x = .paired y ∧ t.route x' = .paired y' ∧ t.path y = t.path y' := by
  let a : (leaf 2).Slot := ⟨0, Nat.zero_lt_succ _⟩
  let b : (leaf 2).Slot := ⟨1, Nat.lt_succ_self _⟩
  let c : (leaf (-2)).Slot := ⟨0, Nat.zero_lt_succ _⟩
  let d : (leaf (-2)).Slot := ⟨1, Nat.lt_succ_self _⟩
  refine ⟨rfl, Sum.inl a, Sum.inl b, Sum.inr c, Sum.inr d,
    Int.ofNat_pos.mpr (by decide), Int.ofNat_pos.mpr (by decide), ?_, ?_, rfl, rfl, rfl⟩
  · intro he
    exact Nat.zero_ne_one (congrArg Fin.val (Sum.inl.inj he))
  · intro he
    exact Nat.zero_ne_one (congrArg Fin.val (Sum.inr.inj he))

/-- Index inside the owning leaf. -/
def localIndex : (t : Tree) → t.Slot → Nat
  | .leaf _, x => x.val
  | .fork l r, x => Sum.elim l.localIndex r.localIndex x

end Tree

/-! ## From real scores to integer slots

The initial boundary can be any real number. At a fork the right subtree
starts at the exact (unrounded) endpoint of the left subtree.
-/

noncomputable section

theorem floor_step (b v : ℝ) : ⌊v⌋ ≤ ⌊b + v⌋ - ⌊b⌋ := by
  rw [le_sub_iff_add_le, add_comm, ← Int.floor_add_int]
  exact Int.floor_mono (add_le_add_left (Int.floor_le v) b)

inductive Scores where
  | leaf (score : ℝ)
  | fork (left right : Scores)

namespace Scores

def total : Scores → ℝ
  | .leaf f => f
  | .fork l r => l.total + r.total

def count : Scores → Nat
  | .leaf _ => 1
  | .fork l r => l.count + r.count

def mass (s : Scores) (η : ℝ) := s.total / η - s.count

def scoreAt : Scores → List Bool → Option ℝ
  | .leaf f, [] => some f
  | .fork l _, false :: p => l.scoreAt p
  | .fork _ r, true :: p => r.scoreAt p
  | _, _ => none

def Nonnegative (s : Scores) : Prop :=
  ∀ p f, s.scoreAt p = some f → 0 ≤ f

def rounded : Scores → ℝ → ℝ → Tree
  | .leaf f, η, b => .leaf (⌊b + (f / η - 1)⌋ - ⌊b⌋)
  | .fork l r, η, b => .fork (l.rounded η b) (r.rounded η (b + l.mass η))

theorem rounded_balance (s : Scores) (η b : ℝ) :
    (s.rounded η b).balance = ⌊b + s.mass η⌋ - ⌊b⌋ := by
  induction s generalizing b with
  | leaf f => simp [rounded, Tree.balance, mass, total, count]
  | fork l r hl hr =>
    have hadd : (fork l r).mass η = l.mass η + r.mass η := by
      simp only [mass, total, count, Nat.cast_add, add_div]
      abel
    rw [rounded, Tree.balance, hl, hr, hadd, ← add_assoc]
    omega

theorem rounded_nonpos {s : Scores} {η : ℝ} (hη : 0 < η)
    (hmean : s.total ≤ (s.count : ℝ) * η) :
    (s.rounded η 0).balance ≤ 0 := by
  rw [rounded_balance, zero_add, Int.floor_zero, sub_zero]
  exact Int.floor_nonpos (sub_nonpos.mpr ((div_le_iff hη).mpr hmean))

theorem slot_floor (s : Scores) (η b : ℝ) (x : (s.rounded η b).Slot) :
    ∃ f, s.scoreAt ((s.rounded η b).path x) = some f ∧
      ⌊f / η - 1⌋ ≤ (s.rounded η b).load x := by
  induction s generalizing b with
  | leaf f => exact ⟨f, rfl, floor_step _ _⟩
  | fork l r hl hr =>
    change (l.rounded η b).Slot ⊕ (r.rounded η (b + l.mass η)).Slot at x
    cases x with
    | inl x => exact hl b x
    | inr x => exact hr _ x

theorem rounded_credit {s : Scores} {η b : ℝ} (hn : s.Nonnegative) (hη : 0 < η)
    (y : (s.rounded η b).Slot) (hy : (s.rounded η b).load y < 0) :
    (s.rounded η b).load y = -1 ∧
      ∃ f, s.scoreAt ((s.rounded η b).path y) = some f ∧ f < η := by
  obtain ⟨f, hf, hs⟩ := slot_floor s η b y
  have hlo : -1 ≤ ⌊f / η - 1⌋ := by
    rw [Int.le_floor, Int.cast_neg, Int.cast_one]
    linarith only [div_nonneg (hn _ _ hf) hη.le]
  refine ⟨by omega, f, hf, ?_⟩
  by_contra h
  have hz : (0 : ℤ) ≤ ⌊f / η - 1⌋ := by
    rw [Int.le_floor, Int.cast_zero, sub_nonneg, le_div_iff hη, one_mul]
    exact le_of_not_gt h
  omega

/-- Each index below an affordable integer demand is a real slot at
the specified leaf. This also covers a demand of zero. -/
theorem request_prefix {s : Scores} {η b f : ℝ} {p : List Bool} {n : ℕ}
    (hp : s.scoreAt p = some f) (hn : (n : ℝ) ≤ f / η - 1) (i : Fin n) :
    ∃ x : (s.rounded η b).Slot, 0 < (s.rounded η b).load x ∧
      (s.rounded η b).path x = p ∧ (s.rounded η b).localIndex x = i.val := by
  induction s generalizing b p with
  | leaf g =>
    cases p with
    | cons h p => cases hp
    | nil =>
      have he : g = f := Option.some.inj hp
      subst g
      have hm : (n : ℤ) ≤ ⌊b + (f / η - 1)⌋ - ⌊b⌋ := by
        apply le_trans _ (floor_step _ _)
        rw [Int.le_floor, Int.cast_natCast]
        exact hn
      have hi := i.isLt
      refine ⟨⟨i.val, ?_⟩, ?_, rfl, rfl⟩
      · change i.val < (⌊b + (f / η - 1)⌋ - ⌊b⌋).natAbs
        omega
      · change 0 < ⌊b + (f / η - 1)⌋ - ⌊b⌋
        omega
  | fork l r hl hr =>
    cases p with
    | nil => cases hp
    | cons h p =>
      cases h with
      | false =>
        obtain ⟨x, hx, he, hi⟩ := hl (b := b) (p := p) hp
        exact ⟨Sum.inl x, hx, congrArg (false :: ·) he, hi⟩
      | true =>
        obtain ⟨x, hx, he, hi⟩ := hr (b := b + l.mass η) (p := p) hp
        exact ⟨Sum.inr x, hx, congrArg (true :: ·) he, hi⟩

end Scores

/-! ## Affordability after both roundings

Here m denotes w - 1. The exponent is the first one for which the
width suffices, and a is the ceiling of the per-group demand.
-/

def demand (η f : ℝ) := (f - 1) / (1 - η)

def Fits (m : ℕ) (η f : ℝ) (j : ℕ) : Prop :=
  demand η f ≤ (m : ℝ) * 2 ^ j

def Grouping (m : ℕ) (η f : ℝ) (j a : ℕ) : Prop :=
  Fits m η f j ∧ (∀ k, Fits m η f k → j ≤ k) ∧
    a = ⌈demand η f / 2 ^ j⌉₊ ∧ 0 < a ∧ a ≤ m ∧
    demand η f ≤ ((2 ^ j * a : ℕ) : ℝ)

theorem first_exponent {m : ℕ} (hm : 1 ≤ m) (η f : ℝ) :
    ∃ j, Fits m η f j ∧ ∀ k, Fits m η f k → j ≤ k := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (demand η f) (show (1 : ℝ) < 2 by norm_num)
  have hex : ∃ j, Fits m η f j := by
    refine ⟨k, hk.le.trans ?_⟩
    exact le_mul_of_one_le_left (by positivity) hm'
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ => Nat.find_min' hex⟩

theorem affordable_groups {m : ℕ} {η f : ℝ} (hm : 1 ≤ m)
    (hη : 0 < η) (hs : η ≤ 1 / 3) (hf : 1 < f) :
    ∃ j a, Grouping m η f j a ∧ ((2 ^ j * a : ℕ) : ℝ) ≤ f / η - 1 := by
  have hd : 0 < 1 - η := by linarith only [hs]
  have hu : 0 < demand η f := div_pos (sub_pos.mpr hf) hd
  -- One inequality leaves room for both the ceiling and the dyadic step.
  have room : 2 * demand η f + 2 ≤ f / η - 1 := by
    have he : demand η f * (1 - η) = f - 1 := div_mul_cancel₀ _ hd.ne'
    have hb : 2 * η ≤ 1 - η := by linarith only [hs]
    have hh := mul_le_mul_of_nonneg_left hb hu.le
    rw [le_sub_iff_add_le, le_div_iff hη]
    linarith only [he, hh, hs]
  obtain ⟨j, fit, first⟩ := first_exponent hm η f
  have hq : 0 < (2 : ℝ) ^ j := by positivity
  let a := ⌈demand η f / 2 ^ j⌉₊
  have ha : 0 < a := Nat.ceil_pos.mpr (div_pos hu hq)
  have hw : a ≤ m := Nat.ceil_le.mpr ((div_le_iff hq).mpr fit)
  have enough : demand η f ≤ ((2 ^ j * a : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    exact (div_le_iff hq).mp (Nat.le_ceil _)
  refine ⟨j, a, ⟨fit, first, rfl, ha, hw, enough⟩, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  cases j with
  | zero =>
    simp only [a, pow_zero, div_one, one_mul]
    linarith only [hu, room, Nat.ceil_lt_add_one hu.le]
  | succ j =>
    have prev : ¬ Fits m η f j := fun h => Nat.not_succ_le_self _ (first j h)
    have hl : (m : ℝ) * 2 ^ j < demand η f := lt_of_not_ge prev
    have cap := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hw) hq.le
    rw [pow_succ] at cap ⊢
    linarith only [hl, cap, room]

/-- Every feasible worst-case exponent for a score bound T covers j. -/
theorem exponent_le {m j a k : ℕ} {η f T : ℝ} (hs : η ≤ 1 / 3)
    (hg : Grouping m η f j a) (ht : f ≤ T)
    (hk : T - 1 ≤ (m : ℝ) * 2 ^ k * (1 - η)) : j ≤ k := by
  apply hg.2.1 k
  exact (div_le_iff (show 0 < 1 - η by linarith only [hs])).mpr
    ((sub_le_sub_right ht 1).trans hk)

namespace Scores

/-- Every finite prefix paid for by a leaf gets distinct low leaves.
This applies simultaneously to real requests and to dummies. -/
theorem prefix_partners {s : Scores} {η f : ℝ} {p : List Bool} {n : ℕ}
    (hn : s.Nonnegative) (hη : 0 < η) (hmean : s.total ≤ (s.count : ℝ) * η)
    (hp : s.scoreAt p = some f) (hpay : (n : ℝ) ≤ f / η - 1) :
    let t := s.rounded η 0
    ∃ x y : Fin n → t.Slot, Function.Injective (fun i => t.path (y i)) ∧
      ∀ i, t.path (x i) = p ∧ t.localIndex (x i) = i.val ∧ 0 < t.load (x i) ∧
        t.route (x i) = .paired (y i) ∧ t.route (y i) = .paired (x i) ∧
        t.load (y i) = -1 ∧ ∃ g, s.scoreAt (t.path (y i)) = some g ∧ g < η := by
  let t := s.rounded η 0
  have hb : t.balance ≤ 0 := rounded_nonpos hη hmean
  have hu : ∀ y : t.Slot, -1 ≤ t.load y := by
    intro y
    by_cases h : t.load y < 0
    · exact (rounded_credit hn hη y h).1.ge
    · omega
  have ex := request_prefix (b := 0) hp hpay
  let x := fun i => (ex i).choose
  have hx (i : Fin n) : 0 < t.load (x i) ∧ t.path (x i) = p ∧ t.localIndex (x i) = i.val :=
    (ex i).choose_spec
  have ey (i : Fin n) := (Tree.root_requests hb (x i) (hx i).1).exists
  let y := fun i => (ey i).choose
  have hy (i : Fin n) :
      t.route (x i) = .paired (y i) ∧ t.route (y i) = .paired (x i) ∧ t.load (y i) < 0 :=
    (ey i).choose_spec
  refine ⟨x, y, ?_, ?_⟩
  · intro i j he
    by_contra hne
    have neq : x i ≠ x j := by
      intro h
      apply hne
      apply Fin.ext
      rw [← (hx i).2.2, ← (hx j).2.2, h]
    exact Tree.distinct_credit_paths hu neq (hx i).1 (hy i).1 (hy j).1 he
  · intro i
    exact ⟨(hx i).2.1, (hx i).2.2, (hx i).1, (hy i).1, (hy i).2.1,
      rounded_credit hn hη (y i) (hy i).2.2⟩

/-- High-leaf partner theorem, with no rounding, matching or distinctness
hypotheses. The width is m + 1 and all leaves have equal prior weight. -/
theorem high_partners {s : Scores} {m : ℕ} {η f : ℝ} {p : List Bool}
    (hn : s.Nonnegative) (hη : 0 < η) (hs : η ≤ 1 / 3)
    (hmean : s.total ≤ (s.count : ℝ) * η) (hm : 1 ≤ m)
    (hp : s.scoreAt p = some f) (hf : 1 < f) :
    let t := s.rounded η 0
    ∃ j a, Grouping m η f j a ∧
      ∃ x y : Fin (2 ^ j * a) → t.Slot, Function.Injective (fun i => t.path (y i)) ∧
        ∀ i, t.path (x i) = p ∧ t.localIndex (x i) = i.val ∧ 0 < t.load (x i) ∧
          t.route (x i) = .paired (y i) ∧ t.route (y i) = .paired (x i) ∧
          t.load (y i) = -1 ∧ ∃ g, s.scoreAt (t.path (y i)) = some g ∧ g < η := by
  obtain ⟨j, a, hg, hpay⟩ := affordable_groups hm hη hs hf
  exact ⟨j, a, hg, prefix_partners hn hη hmean hp hpay⟩

end Scores
end
end RankRoute

#print axioms RankRoute.Tree.live_sublist
#print axioms RankRoute.Tree.live_length
#print axioms RankRoute.Tree.live_sign
#print axioms RankRoute.Tree.live_nodup
#print axioms RankRoute.Tree.live_get
#print axioms RankRoute.Tree.route_down
#print axioms RankRoute.Tree.route_correct
#print axioms RankRoute.Tree.route_free_iff
#print axioms RankRoute.Tree.cross_iff
#print axioms RankRoute.Tree.within_left_iff
#print axioms RankRoute.Tree.within_right_iff
#print axioms RankRoute.Tree.paired_iff
#print axioms RankRoute.Tree.paired_injective
#print axioms RankRoute.Tree.leg_iff_get
#print axioms RankRoute.Tree.trip_iff
#print axioms RankRoute.Tree.trip_bounds
#print axioms RankRoute.Tree.unmatched_request_iff
#print axioms RankRoute.Tree.root_requests
#print axioms RankRoute.Tree.distinct_credit_paths
#print axioms RankRoute.Tree.repeated_leaf
#print axioms RankRoute.Scores.rounded_balance
#print axioms RankRoute.Scores.rounded_nonpos
#print axioms RankRoute.Scores.rounded_credit
#print axioms RankRoute.affordable_groups
#print axioms RankRoute.exponent_le
#print axioms RankRoute.Scores.prefix_partners
#print axioms RankRoute.Scores.high_partners
