import Init

/-!
# Partial occupancy on a finite checkpoint tree

All masses, indicators and finite sums are natural numbers. A row of mass N
represents a probability distribution after division by N. There are no
floating point operations. Children and input rows are indexed from zero.
The parameter n in Row n and Tree.D t n stands for m - 1.
-/

namespace LeanMark

variable {α β : Type} {n : Nat}

def total (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: ys => f x + total ys f

@[simp] theorem total_nil (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Nat) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_mono (xs : List α) {f g : α → Nat} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem total_congr (xs : List α) {f g : α → Nat} (h : ∀ x, f x = g x) :
    total xs f = total xs g := by rw [funext h]

theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total_cons, ih, total_cons, total_cons]; omega

theorem total_mul (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons, ih, total_cons, Nat.mul_add]

theorem total_append (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem total_map (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs <;> simp_all

theorem total_bind (xs : List α) (g : α → List β) (f : β → Nat) :
    total (xs.bind g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total (g x ++ xs.bind g) f = total (g x) f + _
    rw [total_append, ih]

def indices : (k : Nat) → List (Fin k)
  | 0 => []
  | k+1 => 0 :: (indices k).map Fin.succ

theorem mem_indices (i : Fin n) : i ∈ indices n := by
  induction n with
  | zero => exact i.elim0
  | succ k ih =>
    rw [indices, List.mem_cons]
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ j => exact .inr (List.mem_map.mpr ⟨j, ih j, rfl⟩)

theorem total_single (i : Fin n) (a : Nat) :
    total (indices n) (fun j => if j = i then a else 0) = a := by
  induction n with
  | zero => exact i.elim0
  | succ k ih =>
    rw [indices, total_cons, total_map]
    cases i using Fin.cases with
    | zero => simp [Fin.succ_ne_zero, total_zero]
    | succ j => simp [Ne.symm (Fin.succ_ne_zero j), ih]

/-- Arity one is allowed. Every child index identifies a distinct edge. -/
inductive Tree where
  | leaf
  | node {k : Nat} (c : Fin (k+1) → Tree)

namespace Tree

variable {k : Nat} {t : Tree}

def Leaf : Tree → Type
  | leaf => Unit
  | node c => (i : Fin _) × Leaf (c i)

def leaves : (t : Tree) → List t.Leaf
  | leaf => [()]
  | node (k := k) c =>
    (indices (k+1)).bind fun i => (leaves (c i)).map (Sigma.mk i)

theorem mem_leaves (t : Tree) (x : t.Leaf) : x ∈ t.leaves := by
  induction t with
  | leaf => cases x; exact List.Mem.head _
  | node c ih =>
    obtain ⟨i,y⟩ := x
    rw [leaves]
    exact List.mem_bind.mpr ⟨i, mem_indices i, List.mem_map.mpr ⟨y, ih i y, rfl⟩⟩

def first : (t : Tree) → t.Leaf
  | leaf => ()
  | node c => ⟨0, first (c 0)⟩

def extend (c : Fin (k+1) → Tree) (i : Fin (k+1)) (A : (c i).Leaf → Bool) :
    (node c).Leaf → Bool
  | ⟨j,y⟩ => if h : j = i then A (h ▸ y) else false

/-- Each entry tests membership below one branching vertex. -/
def cuts : (t : Tree) → List (t.Leaf → Bool)
  | leaf => []
  | node (k := k) c =>
    (if k = 0 then [] else [fun _ => true]) ++
      (indices (k+1)).bind fun i => (cuts (c i)).map (extend c i)

end Tree

/- Finite extrema with witnesses. -/

def choose (r : α → α → Prop) [DecidableRel r] (seed : α) : List α → α
  | [] => seed
  | x :: xs =>
    let y := choose r seed xs
    if r x y then y else x

theorem choose_spec (r : α → α → Prop) [DecidableRel r] (seed : α)
    (trans : ∀ a b c, r a b → r b c → r a c) (cmp : ∀ a b, r a b ∨ r b a)
    (xs : List α) : ∀ x ∈ xs, r x (choose r seed xs) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rw [choose]
    dsimp only
    split
    · next h =>
      rcases List.mem_cons.mp hx with e | hx
      · exact e.symm ▸ h
      · exact ih x hx
    · next h =>
      rcases List.mem_cons.mp hx with e | hx
      · subst x; exact (cmp y y).elim id id
      · exact trans _ _ _ (ih x hx) ((cmp _ _).resolve_left h)

/-- Nonempty input family of size m = n + 1. -/
abbrev Row (n : Nat) := Fin (n+1)

def highAt (f : Row n → Nat) : Row n :=
  choose (fun i j => f i ≤ f j) 0 (indices _)

def lowAt (f : Row n → Nat) : Row n :=
  choose (fun i j => f j ≤ f i) 0 (indices _)

def high (f : Row n → Nat) : Nat := f (highAt f)
def low (f : Row n → Nat) : Nat := f (lowAt f)

theorem le_high (f : Row n → Nat) (i : Row n) : f i ≤ high f :=
  choose_spec (fun i j => f i ≤ f j) 0 (fun _ _ _ => Nat.le_trans)
    (fun _ _ => Nat.le_total _ _) _ i (mem_indices i)

theorem low_le (f : Row n → Nat) (i : Row n) : low f ≤ f i :=
  choose_spec (fun i j => f j ≤ f i) 0 (fun _ _ _ h g => Nat.le_trans g h)
    (fun _ _ => Nat.le_total _ _) _ i (mem_indices i)

/-- Ordered tuples with replacement. -/
def tuples (xs : List α) : (m : Nat) → List (Fin m → α)
  | 0 => [Fin.elim0]
  | m+1 => xs.bind fun x => (tuples xs m).map fun y => Fin.cases x y

theorem mem_tuples (xs : List α) (h : ∀ x, x ∈ xs) (m : Nat) (Y : Fin m → α) :
    Y ∈ tuples xs m := by
  induction m with
  | zero =>
    rw [tuples, List.mem_cons]
    exact .inl (funext fun i => i.elim0)
  | succ k ih =>
    rw [tuples]
    refine List.mem_bind.mpr ⟨Y 0, h _, List.mem_map.mpr ⟨fun i => Y i.succ, ih _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

def bit (A : α → Bool) (x : α) : Nat := if A x then 1 else 0

/-- One if the event separates at least two rows, zero otherwise. -/
def splitMark (Y : Row n → α) (A : α → Bool) : Nat :=
  let obs := fun i => bit A (Y i)
  high obs - low obs

theorem splitMark_le_one (Y : Row n → α) (A : α → Bool) : splitMark Y A ≤ 1 := by
  unfold splitMark high bit
  dsimp only
  split <;> omega

theorem splitMark_iff (Y : Row n → α) (A : α → Bool) :
    splitMark Y A = 1 ↔ ∃ i j, A (Y i) = true ∧ A (Y j) = false := by
  let obs := fun i => bit A (Y i)
  change high obs - low obs = 1 ↔ _
  constructor
  · intro h
    refine ⟨highAt obs, lowAt obs, ?_⟩
    change bit A (Y (highAt obs)) - bit A (Y (lowAt obs)) = 1 at h
    unfold bit at h
    cases e : A (Y (highAt obs)) <;> cases d : A (Y (lowAt obs)) <;>
      simp [e,d] at h ⊢
  · rintro ⟨i,j,hi,hj⟩
    have u := le_high obs i
    have v := low_le obs j
    have b : high obs - low obs ≤ 1 := splitMark_le_one Y A
    have ei : obs i = 1 := by simp [obs, bit, hi]
    have ej : obs j = 0 := by simp [obs, bit, hj]
    omega

namespace Tree

variable {t : Tree}

def count (t : Tree) (Y : Row n → t.Leaf) : Nat := total t.cuts (splitMark Y)

/-- Exact search, for specification and small examples. -/
def maximize (t : Tree) (n : Nat) : Row n → t.Leaf :=
  choose (fun Y Z : Row n → t.Leaf => t.count Y ≤ t.count Z)
    (fun _ => t.first) (tuples t.leaves (n+1))

/-- D for m = n + 1 labelled marks. -/
def D (t : Tree) (n : Nat) : Nat := t.count (t.maximize n)

theorem count_le_D (t : Tree) (Y : Row n → t.Leaf) : t.count Y ≤ t.D n :=
  choose_spec (fun Y Z : Row n → t.Leaf => t.count Y ≤ t.count Z)
    (fun _ => t.first) (fun _ _ _ => Nat.le_trans) (fun _ _ => Nat.le_total _ _)
    _ Y (mem_tuples t.leaves (mem_leaves t) _ Y)

theorem D_le_iff (t : Tree) (n b : Nat) :
    t.D n ≤ b ↔ ∀ Y : Row n → t.Leaf, t.count Y ≤ b :=
  ⟨fun h Y => Nat.le_trans (count_le_D t Y) h, fun h => h (t.maximize n)⟩

end Tree

/- A uniform ticket k < q, shared by all rows. The next lemmas also work
   with any other coupling having the stated event marginals. -/

def ticks : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | q+1, f => f 0 + ticks q (fun k => f (k+1))

theorem ticks_mono (q : Nat) {f g : Nat → Nat} (h : ∀ k, f k ≤ g k) :
    ticks q f ≤ ticks q g := by
  induction q generalizing f g with
  | zero => exact Nat.le_refl _
  | succ q ih => exact Nat.add_le_add (h 0) (ih fun k => h (k+1))

theorem ticks_const (q a : Nat) : ticks q (fun _ => a) = q * a := by
  induction q with
  | zero => simp [ticks]
  | succ q ih => rw [ticks, ih, Nat.succ_mul, Nat.add_comm]

theorem ticks_add (q : Nat) (f g : Nat → Nat) :
    ticks q (fun k => f k + g k) = ticks q f + ticks q g := by
  induction q generalizing f g with
  | zero => rfl
  | succ q ih =>
    rw [ticks, ticks, ticks, ih (fun k => f (k+1)) (fun k => g (k+1))]
    omega

theorem ticks_total (q : Nat) (xs : List α) (f : Nat → α → Nat) :
    ticks q (fun k => total xs (f k)) = total xs (fun x => ticks q (fun k => f k x)) := by
  induction xs with
  | nil => simp [ticks_const]
  | cons x xs ih =>
    simp only [total_cons]
    rw [ticks_add q (fun k => f k x) (fun k => total xs (f k)), ih]

/-- A block of `a` tickets for the head, then shift the remaining indices. -/
theorem ticks_block (a b v : Nat) (f : Nat → Nat) :
    ticks (a+b) (fun k => if k < a then v else f (k-a)) = a*v + ticks b f := by
  induction a with
  | zero => simp [Nat.not_lt_zero]
  | succ a ih =>
    rw [Nat.succ_add, ticks, Nat.succ_mul]
    simp only [Nat.zero_lt_succ, if_true, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
    rw [ih]
    omega

/-- The fallback is used only beyond the allocated tickets. -/
def draw (z : α) (p : α → Nat) : List α → Nat → α
  | [], _ => z
  | x :: xs, k => if k < p x then x else draw z p xs (k - p x)

theorem draw_sum (z : α) (p : α → Nat) (xs : List α) (f : α → Nat) :
    ticks (total xs p) (fun k => f (draw z p xs k)) =
      total xs (fun x => p x * f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons, total_cons, ← ih]
    simp only [draw, apply_ite f]
    exact ticks_block (p x) (total xs p) (f x) (fun k => f (draw z p xs k))

def common (P : Row n → α → Nat) (x : α) : Nat := low fun i => P i x
def residual (P : Row n → α → Nat) (i : Row n) (x : α) : Nat := P i x - common P x

theorem restore (P : Row n → α → Nat) (i : Row n) (x : α) :
    residual P i x + common P x = P i x :=
  Nat.sub_add_cancel (low_le (fun j => P j x) i)

def price (xs : List α) (P : Row n → α → Nat) (N : Nat) : Nat := N - total xs (common P)

theorem residual_total (xs : List α) (P : Row n → α → Nat) {N : Nat}
    (norm : ∀ i, total xs (P i) = N) (i : Row n) :
    total xs (residual P i) = price xs P N := by
  have e : total xs (residual P i) + total xs (common P) = N := by
    rw [← total_add, total_congr xs (restore P i), norm]
  unfold price
  omega

def weight (xs : List α) (p : α → Nat) (A : α → Bool) : Nat :=
  total xs fun x => p x * bit A x

def joint (z : α) (xs : List α) (P : Row n → α → Nat) (k : Nat) (i : Row n) : α :=
  draw z (residual P i) xs k

theorem joint_marginal (z : α) (xs : List α) (P : Row n → α → Nat) {N : Nat}
    (norm : ∀ i, total xs (P i) = N) (A : α → Bool) (i : Row n) :
    ticks (price xs P N) (fun k => bit A (joint z xs P k i)) + weight xs (common P) A =
      weight xs (P i) A := by
  rw [← residual_total xs P norm i]
  unfold joint weight
  rw [draw_sum, ← total_add]
  exact total_congr xs fun x => by rw [← Nat.add_mul, restore]

theorem bit_le_split (Y : Row n → α) (A : α → Bool) (i j : Row n) :
    bit A (Y i) ≤ splitMark Y A + bit A (Y j) := by
  let obs := fun r => bit A (Y r)
  change obs i ≤ high obs - low obs + obs j
  have hi := le_high obs i
  have hj := low_le obs j
  omega

/-- A coupling with the right event marginals suffices. The constant R
    is the same for every row, even when it differs from the event minimum. -/
theorem gap_le_split (q : Nat) (Y : Nat → Row n → α) (A : α → Bool)
    (p : Row n → Nat) (R : Nat)
    (marginal : ∀ i, ticks q (fun k => bit A (Y k i)) + R = p i) :
    high p - low p ≤ ticks q (fun k => splitMark (Y k) A) := by
  have bound := ticks_mono q fun k => bit_le_split (Y k) A (highAt p) (lowAt p)
  rw [ticks_add q (fun k => splitMark (Y k) A) (fun k => bit A (Y k (lowAt p)))] at bound
  unfold high low
  rw [← marginal, ← marginal]
  omega

def gap (xs : List α) (P : Row n → α → Nat) (A : α → Bool) : Nat :=
  let p := fun i => weight xs (P i) A
  high p - low p

theorem residual_split (z : α) (xs : List α) (P : Row n → α → Nat) {N : Nat}
    (norm : ∀ i, total xs (P i) = N) (A : α → Bool) :
    gap xs P A ≤ ticks (price xs P N) (fun k => splitMark (joint z xs P k) A) :=
  gap_le_split _ _ A _ _ (joint_marginal z xs P norm A)

/-- The counting argument works for arbitrary finite lists of events.
    No laminarity, independence, or positivity is needed. -/
theorem event_bound (z : α) (xs : List α) (P : Row n → α → Nat) {N : Nat}
    (norm : ∀ i, total xs (P i) = N) (As : List (α → Bool)) (b : Nat)
    (bound : ∀ Y : Row n → α, total As (splitMark Y) ≤ b) :
    total As (gap xs P) ≤ price xs P N * b := by
  apply Nat.le_trans (total_mono As (residual_split z xs P norm))
  rw [← ticks_total (price xs P N) As (fun k => splitMark (joint z xs P k)),
      ← ticks_const]
  exact ticks_mono _ fun k => bound _

namespace Tree

def loss (t : Tree) (P : Row n → t.Leaf → Nat) : Nat := total t.cuts (gap t.leaves P)

theorem loss_le_price_mul_D (t : Tree) (P : Row n → t.Leaf → Nat) {N : Nat}
    (norm : ∀ i, total t.leaves (P i) = N) :
    t.loss P ≤ price t.leaves P N * t.D n :=
  event_bound t.first t.leaves P norm t.cuts (t.D n) (count_le_D t)

end Tree

/- Decompose event gaps over the child subtrees. -/

namespace Tree

variable {k : Nat}

abbrev Laws (t : Tree) (n : Nat) := Row n → t.Leaf → Nat

def masses (t : Tree) (P : t.Laws n) (r : Row n) : Nat := total t.leaves (P r)

def restrictRows (c : Row k → Tree) (P : (node c).Laws n) (i : Row k) : (c i).Laws n :=
  fun r x => P r ⟨i,x⟩

theorem total_node (c : Row k → Tree) (p : (node c).Leaf → Nat) :
    total (node c).leaves p =
      total (indices (k+1)) (fun i => total (c i).leaves (fun x => p ⟨i,x⟩)) := by
  rw [leaves, total_bind]
  exact total_congr _ fun i => total_map _ _ _

theorem masses_node (c : Row k → Tree) (P : (node c).Laws n) (r : Row n) :
    (node c).masses P r =
      total (indices (k+1)) (fun i => (c i).masses (restrictRows c P i) r) :=
  total_node c (P r)

theorem total_extend (c : Row k → Tree) (i : Row k) (A : (c i).Leaf → Bool)
    (p : (node c).Leaf → Nat) :
    weight (node c).leaves p (extend c i A) =
      weight (c i).leaves (fun x => p ⟨i,x⟩) A := by
  unfold weight
  rw [total_node]
  refine Eq.trans ?_ (total_single i (total (c i).leaves (fun x => p ⟨i,x⟩ * bit A x)))
  apply total_congr
  intro j
  by_cases h : j = i
  · subst j
    simp [bit, extend]
  · simp [bit, extend, h, total_zero]

theorem gap_extend (c : Row k → Tree) (P : (node c).Laws n) (i : Row k)
    (A : (c i).Leaf → Bool) :
    gap (node c).leaves P (extend c i A) = gap (c i).leaves (restrictRows c P i) A := by
  unfold gap
  simp only [total_extend]
  rfl

def spread (p : Row n → Nat) : Nat := high p - low p

theorem gap_all (t : Tree) (P : t.Laws n) :
    gap t.leaves P (fun _ => true) = spread (t.masses P) := by
  simp [gap, spread, weight, bit]
  rfl

/-- The branching condition applies at the current vertex only.
    A unary vertex still passes on all the losses of its child. -/
theorem loss_node (c : Row k → Tree) (P : (node c).Laws n) :
    (node c).loss P =
      (if k = 0 then 0 else spread ((node c).masses P)) +
      total (indices (k+1)) (fun i => (c i).loss (restrictRows c P i)) := by
  unfold loss
  rw [cuts, total_append, total_bind]
  congr 1
  · split <;> simp [gap_all]
  · apply total_congr
    intro i
    rw [total_map]
    exact total_congr _ (gap_extend c P i)

theorem loss_leaf (P : leaf.Laws n) : leaf.loss P = 0 := rfl

end Tree

theorem term_le_total {xs : List α} (f : α → Nat) {x : α} (h : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with e | hx
    · subst x; exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hx) (Nat.le_add_left _ _)

theorem total_mul_right (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun x => f x * a) = total xs f * a := by
  simp only [Nat.mul_comm _ a, total_mul]

/-- A deliberately loose common denominator for exact conditional rows. -/
def scale : Nat → Nat
  | 0 => 1
  | m+1 => (m+1) * scale m

theorem scale_pos (N : Nat) : 0 < scale N := by
  induction N with
  | zero => exact Nat.zero_lt_succ _
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem denom_pos (N h : Nat) : 0 < scale N ^ h := by
  induction h with
  | zero => exact Nat.zero_lt_succ _
  | succ h ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih (scale_pos N)

theorem dvd_scale {m N : Nat} (pos : 0 < m) (bound : m ≤ N) : m ∣ scale N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [scale]
    by_cases e : m = N+1
    · subst m; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

namespace Tree

variable {k : Nat}

def height : Tree → Nat
  | leaf => 0
  | node c => (high fun i => height (c i)) + 1

def Bounded (t : Tree) (P : t.Laws n) (N : Nat) : Prop := ∀ r, t.masses P r ≤ N

theorem child_le (c : Row k → Tree) (P : (node c).Laws n) (i : Row k) (r : Row n) :
    (c i).masses (restrictRows c P i) r ≤ (node c).masses P r := by
  rw [masses_node]
  exact term_le_total (fun j => (c j).masses (restrictRows c P j) r) (mem_indices i)

theorem bounded_child (c : Row k → Tree) (P : (node c).Laws n) {N : Nat}
    (h : (node c).Bounded P N) (i : Row k) : (c i).Bounded (restrictRows c P i) N :=
  fun r => Nat.le_trans (child_le c P i r) (h r)

/-- Conditional numerator in units of 1 / scale N. At a null parent
    the conditional distribution is concentrated on child zero. -/
def step (N : Nat) (c : Row k → Tree) (P : (node c).Laws n) (i : Row k) (r : Row n) : Nat :=
  let p := (node c).masses P r
  if p = 0 then (if i = 0 then scale N else 0)
  else (scale N / p) * (c i).masses (restrictRows c P i) r

def edge (N : Nat) (c : Row k → Tree) (P : (node c).Laws n) (i : Row k) : Nat :=
  low (step N c P i)

theorem step_exact (c : Row k → Tree) (P : (node c).Laws n) {N : Nat}
    (h : (node c).Bounded P N) (i : Row k) (r : Row n) :
    (node c).masses P r * step N c P i r =
      scale N * (c i).masses (restrictRows c P i) r := by
  unfold step
  dsimp only
  split
  · next e =>
    have z := Nat.eq_zero_of_le_zero (Nat.le_trans (child_le c P i r) (Nat.le_of_eq e))
    simp [e, z]
  · next ne =>
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' (dvd_scale (Nat.pos_of_ne_zero ne) (h r))]

theorem step_total (c : Row k → Tree) (P : (node c).Laws n) {N : Nat}
    (h : (node c).Bounded P N) (r : Row n) :
    total (indices (k+1)) (fun i => step N c P i r) = scale N := by
  by_cases e : (node c).masses P r = 0
  · simp only [step, e, if_true]
    exact total_single 0 _
  · apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero e)
    rw [← total_mul, total_congr _ (fun i => step_exact c P h i r), total_mul]
    rw [← masses_node, Nat.mul_comm]

theorem edge_total_le (c : Row k → Tree) (P : (node c).Laws n) {N : Nat}
    (h : (node c).Bounded P N) : total (indices (k+1)) (edge N c P) ≤ scale N :=
  Nat.le_trans (total_mono _ (fun i => low_le (step N c P i) 0))
    (Nat.le_of_eq (step_total c P h 0))

theorem edge_lower (c : Row k → Tree) (P : (node c).Laws n) {N : Nat}
    (h : (node c).Bounded P N) (i : Row k) :
    scale N * low ((c i).masses (restrictRows c P i)) ≤
      high ((node c).masses P) * edge N c P i := by
  let r := lowAt (step N c P i)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (low_le _ r))
  rw [← step_exact c P h i r]
  exact Nat.mul_le_mul_right _ (le_high _ r)

theorem unary_edge (c : Row 0 → Tree) (P : (node c).Laws n) {N : Nat}
    (h : (node c).Bounded P N) (i : Row 0) : edge N c P i = scale N := by
  have e := step_total c P h (lowAt (step N c P i))
  have ei : i = 0 := by apply Fin.ext; omega
  subst i
  simpa [indices, edge, low] using e

/-- Recursion (3), with h levels of denominator, padding shorter paths by
    transitions of probability one. Only h ≥ height is used in the theorem. -/
def survive (N : Nat) : (h : Nat) → (t : Tree) → t.Laws n → Nat
  | 0, _, _ => 1
  | h+1, leaf, _ => scale N ^ (h+1)
  | h+1, node (k := k) c, P =>
    total (indices (k+1)) fun i => edge N c P i * survive N h (c i) (restrictRows c P i)

theorem survive_le (N h : Nat) (t : Tree) (P : t.Laws n) (hb : t.Bounded P N) :
    survive N h t P ≤ scale N ^ h := by
  induction h generalizing t with
  | zero => simp [survive]
  | succ h ih =>
    cases t with
    | leaf => exact Nat.le_refl _
    | @node k c =>
      rw [survive, Nat.pow_succ, Nat.mul_comm]
      apply Nat.le_trans (total_mono _ (fun i => Nat.mul_le_mul_left (edge N c P i)
        (ih _ _ (bounded_child c P hb i))))
      rw [total_mul_right]
      exact Nat.mul_le_mul_right _ (edge_total_le c P hb)

end Tree

/- Charge each branching spread at most once. -/

namespace Tree

variable {k : Nat}

def overlap (t : Tree) (P : t.Laws n) : Nat := total t.leaves (common P)

theorem overlap_node (c : Row k → Tree) (P : (node c).Laws n) :
    (node c).overlap P =
      total (indices (k+1)) (fun i => (c i).overlap (restrictRows c P i)) :=
  total_node c (common P)

theorem overlap_le (t : Tree) (P : t.Laws n) (r : Row n) :
    t.overlap P ≤ t.masses P r :=
  total_mono _ (fun x => low_le (fun j => P j x) r)

def charge (c : Row k → Tree) (P : (node c).Laws n) : Nat :=
  if k = 0 then 0 else spread ((node c).masses P)

/-- The same estimate handles all arities once the unary case is separated. -/
theorem charge_edge (c : Row k → Tree) (P : (node c).Laws n) {N : Nat}
    (hb : (node c).Bounded P N) (i : Row k) :
    scale N * low ((c i).masses (restrictRows c P i)) ≤
      (low ((node c).masses P) + charge c P) * edge N c P i := by
  unfold charge
  by_cases e : k = 0
  · subst k
    rw [if_pos rfl, Nat.add_zero, unary_edge c P hb i, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (low_le _ (lowAt ((node c).masses P)))
      (child_le c P i _))
  · have h : low ((node c).masses P) ≤ high ((node c).masses P) := le_high _ (lowAt _)
    rw [if_neg e, spread, Nat.add_sub_of_le h]
    exact edge_lower c P hb i

private theorem lift_child {F B r C w L a f : Nat}
    (child : B * r ≤ C * w + B * L) (edgeBound : F * C ≤ a * f) :
    F * B * r ≤ a * (f * w) + F * B * L := by
  rw [Nat.mul_assoc F B r]
  apply Nat.le_trans (Nat.mul_le_mul_left F child)
  rw [Nat.mul_add, ← Nat.mul_assoc F C, ← Nat.mul_assoc a f, ← Nat.mul_assoc F B]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right w edgeBound) _

private theorem pay_once {B V R C d L : Nat}
    (s : B * R ≤ (C + d) * V + B * L) (h : V ≤ B) :
    B * R ≤ C * V + B * (d + L) := by
  rw [Nat.add_mul, Nat.mul_comm d V] at s
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_right d h
  omega

/-- A direct inductive version of the upper bound, without dividing by a
    parent mass. In probability units this says R(u) ≤ C(u) W(u) + loss(u). -/
theorem overlap_le_survival_add_loss (N h : Nat) (t : Tree) (P : t.Laws n)
    (hb : t.Bounded P N) (ht : t.height ≤ h) :
    scale N ^ h * t.overlap P ≤ low (t.masses P) * survive N h t P +
      scale N ^ h * t.loss P := by
  induction t generalizing h with
  | leaf =>
    have hw : survive N h leaf P = scale N ^ h := by cases h <;> rfl
    rw [hw, loss_leaf, Nat.mul_zero, Nat.add_zero, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (overlap_le leaf P (lowAt _))
  | @node k c ih =>
    rw [height] at ht
    cases h with
    | zero => omega
    | succ h =>
      have hc (i : Row k) : (c i).height ≤ h :=
        Nat.le_trans (le_high (fun j => (c j).height) i) (Nat.le_of_succ_le_succ ht)
      have localBound (i : Row k) := lift_child
        (ih i h _ (bounded_child c P hb i) (hc i)) (charge_edge c P hb i)
      have s := total_mono (indices (k+1)) localBound
      rw [total_mul, total_add, total_mul, total_mul] at s
      have v := survive_le N (h+1) (node c) P hb
      rw [survive, Nat.pow_succ, Nat.mul_comm (scale N ^ h)] at v
      rw [Nat.pow_succ, Nat.mul_comm (scale N ^ h), overlap_node, survive, loss_node]
      exact pay_once s v

theorem price_add_overlap (t : Tree) (P : t.Laws n) {N : Nat}
    (norm : ∀ i, total t.leaves (P i) = N) : price t.leaves P N + t.overlap P = N :=
  Nat.sub_add_cancel (Nat.le_trans (overlap_le t P 0) (Nat.le_of_eq (norm 0)))

/-- Theorem 2, upper inequality in integer units.
    Divide by N * scale N ^ h when N > 0. -/
theorem checkpoint_upper (t : Tree) (P : t.Laws n) {N h : Nat}
    (norm : ∀ i, total t.leaves (P i) = N) (ht : t.height ≤ h) :
    N * (scale N ^ h - survive N h t P) ≤
      scale N ^ h * (price t.leaves P N * (1 + t.D n)) := by
  have hb : t.Bounded P N := fun r => Nat.le_of_eq (norm r)
  have s := overlap_le_survival_add_loss N h t P hb ht
  have m : low (t.masses P) = N := norm _
  rw [m] at s
  have e := congrArg (fun x => scale N ^ h * x) (price_add_overlap t P norm)
  dsimp only at e
  rw [Nat.mul_add] at e
  have u := Nat.mul_le_mul_left (scale N ^ h) (loss_le_price_mul_D t P norm)
  rw [Nat.mul_sub_left_distrib, Nat.sub_le_iff_le_add, Nat.mul_comm N (scale N ^ h), Nat.mul_add (price _ _ _),
    Nat.mul_one, Nat.mul_add]
  omega

end Tree

/- Relate the recursion to paths and prove the reverse comparison. -/

namespace Tree

/-- The conditional minima multiplied along one complete path. -/
def product (N : Nat) : (t : Tree) → t.Laws n → t.Leaf → Nat
  | leaf, _, _ => 1
  | node c, P, ⟨i,y⟩ => edge N c P i * product N (c i) (restrictRows c P i) y

def depth : (t : Tree) → t.Leaf → Nat
  | leaf, _ => 0
  | node c, ⟨i,y⟩ => depth (c i) y + 1

def padded (N h : Nat) (t : Tree) (P : t.Laws n) (x : t.Leaf) : Nat :=
  product N t P x * scale N ^ (h - t.depth x)

theorem padded_node {k : Nat} (N h : Nat) (c : Row k → Tree) (P : (node c).Laws n)
    (i : Row k) (y : (c i).Leaf) :
    padded N (h+1) (node c) P ⟨i,y⟩ = edge N c P i * padded N h (c i) (restrictRows c P i) y := by
  rw [padded, product, depth, Nat.succ_sub_succ_eq_sub, Nat.mul_assoc]
  rfl

/-- Equation (3) as a sum over complete paths, including unequal lengths. -/
theorem survive_paths (N h : Nat) (t : Tree) (P : t.Laws n) (ht : t.height ≤ h) :
    survive N h t P = total t.leaves (padded N h t P) := by
  induction t generalizing h with
  | leaf => cases h <;> simp [survive, leaves, padded, product, depth]
  | @node k c ih =>
    rw [height] at ht
    cases h with
    | zero => omega
    | succ h =>
      rw [survive, total_node]
      apply total_congr
      intro i
      have hi := Nat.le_trans (le_high (fun j => (c j).height) i) (Nat.le_of_succ_le_succ ht)
      rw [ih i h _ hi, ← total_mul]
      exact total_congr _ fun y => (padded_node N h c P i y).symm

theorem path_le_row (N h : Nat) (t : Tree) (P : t.Laws n)
    (hb : t.Bounded P N) (ht : t.height ≤ h) (r : Row n) (x : t.Leaf) :
    t.masses P r * padded N h t P x ≤ scale N ^ h * P r x := by
  induction t generalizing h with
  | leaf =>
    cases x
    simp [masses, leaves, padded, product, depth, Nat.mul_comm]
  | @node k c ih =>
    obtain ⟨i,y⟩ := x
    rw [height] at ht
    cases h with
    | zero => omega
    | succ h =>
      have hi := Nat.le_trans (le_high (fun j => (c j).height) i) (Nat.le_of_succ_le_succ ht)
      have he := Nat.mul_le_mul_left ((node c).masses P r) (low_le (step N c P i) r)
      rw [step_exact c P hb i r] at he
      rw [padded_node, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (scale N ^ h)]
      apply Nat.le_trans (Nat.mul_le_mul_right _ he)
      rw [Nat.mul_assoc, Nat.mul_assoc (scale N)]
      exact Nat.mul_le_mul_left _ (ih i h _ (bounded_child c P hb i) hi y)

theorem checkpoint_lower (t : Tree) (P : t.Laws n) {N h : Nat}
    (norm : ∀ i, total t.leaves (P i) = N) (ht : t.height ≤ h) :
    scale N ^ h * price t.leaves P N ≤ N * (scale N ^ h - survive N h t P) := by
  have hb : t.Bounded P N := fun r => Nat.le_of_eq (norm r)
  have hp (x : t.Leaf) : N * padded N h t P x ≤ scale N ^ h * common P x := by
    let r := lowAt (fun i => P i x)
    have e := path_le_row N h t P hb ht r x
    rw [show t.masses P r = N from norm r] at e
    exact e
  have s := total_mono t.leaves hp
  rw [total_mul, total_mul, ← survive_paths N h t P ht] at s
  rw [price, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm N (scale N ^ h)]
  exact Nat.sub_le_sub_left s _

theorem zero_price (t : Tree) (P : t.Laws n) {N h : Nat} (pos : 0 < N)
    (norm : ∀ i, total t.leaves (P i) = N) (ht : t.height ≤ h)
    (z : price t.leaves P N = 0) : survive N h t P = scale N ^ h := by
  have u := checkpoint_upper t P norm ht
  rw [z, Nat.zero_mul, Nat.mul_zero] at u
  have hz := Nat.eq_of_mul_eq_mul_left pos
    ((Nat.eq_zero_of_le_zero u).trans (Nat.mul_zero N).symm)
  have b := survive_le N h t P (fun r => Nat.le_of_eq (norm r))
  omega

end Tree

/- Sharpness of the discrete counting step. -/

theorem high_shift (f : Row n → Nat) (b : Nat) :
    high (fun i => b + f i) = b + high f := by
  apply Nat.le_antisymm
  · exact Nat.add_le_add_left (le_high f (highAt (fun i => b + f i))) b
  · exact le_high (fun i => b + f i) (highAt f)

theorem low_shift (f : Row n → Nat) (b : Nat) :
    low (fun i => b + f i) = b + low f := by
  apply Nat.le_antisymm
  · exact low_le (fun i => b + f i) (lowAt f)
  · exact Nat.add_le_add_left (low_le f (lowAt (fun i => b + f i))) b

namespace Tree

/-- Equality of paths, evaluated one edge at a time. -/
def single : (t : Tree) → t.Leaf → t.Leaf → Bool
  | leaf, _ => fun _ => true
  | node c, ⟨i,x⟩ => extend c i (single (c i) x)

theorem single_iff (t : Tree) (x y : t.Leaf) : t.single x y = true ↔ y = x := by
  induction t with
  | leaf => cases x; cases y; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | node c ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    by_cases h : j = i
    · subst j
      simp [single, extend, ih]
      constructor
      · intro e; subst y; rfl
      · intro e; cases e; rfl
    · simp [single, extend, h]
      intro e; cases e; exact h rfl

/-- In particular, the enumeration gives every leaf multiplicity one. -/
theorem single_weight (t : Tree) (x : t.Leaf) (p : t.Leaf → Nat) :
    weight t.leaves p (single t x) = p x := by
  induction t with
  | leaf => cases x; simp [leaves, weight, single, bit]
  | node c ih =>
    obtain ⟨i,x⟩ := x
    rw [single, total_extend]
    exact ih i x _

theorem joint_leaf (t : Tree) (P : t.Laws n) {N : Nat}
    (norm : ∀ i, total t.leaves (P i) = N) (x : t.Leaf) (i : Row n) :
    ticks (price t.leaves P N) (fun k => bit (t.single x) (joint t.first t.leaves P k i)) =
      residual P i x := by
  have h := joint_marginal t.first t.leaves P norm (t.single x) i
  rw [single_weight, single_weight] at h
  unfold residual
  omega

theorem eq_common_of_zero_price (t : Tree) (P : t.Laws n) {N : Nat}
    (norm : ∀ i, total t.leaves (P i) = N) (z : price t.leaves P N = 0) (i : Row n) :
    P i = common P := by
  funext x
  have e := joint_leaf t P norm x i
  rw [z, ticks] at e
  exact (restore P i x).symm.trans (by rw [← e, Nat.zero_add])

/-- Add one unit at Y i to an arbitrary shared base B. -/
def marked (t : Tree) (B : t.Leaf → Nat) (Y : Row n → t.Leaf) : t.Laws n :=
  fun i x => B x + bit (t.single (Y i)) x

theorem marked_total (t : Tree) (B : t.Leaf → Nat) (Y : Row n → t.Leaf) (i : Row n) :
    total t.leaves (t.marked B Y i) = total t.leaves B + 1 := by
  have h := single_weight t (Y i) (fun _ => 1)
  simp only [weight, Nat.one_mul] at h
  unfold marked
  rw [total_add, h]

theorem marked_event (t : Tree) (B : t.Leaf → Nat) (Y : Row n → t.Leaf)
    (A : t.Leaf → Bool) (i : Row n) :
    weight t.leaves (t.marked B Y i) A = weight t.leaves B A + bit A (Y i) := by
  have h := single_weight t (Y i) (bit A)
  unfold weight at h ⊢
  unfold marked
  simp only [Nat.add_mul, total_add, Nat.mul_comm (bit (t.single (Y i)) _), h]

theorem gap_marked (t : Tree) (B : t.Leaf → Nat) (Y : Row n → t.Leaf)
    (A : t.Leaf → Bool) :
    gap t.leaves (t.marked B Y) A = splitMark Y A := by
  unfold gap splitMark
  simp only [marked_event, high_shift, low_shift]
  omega

theorem loss_marked (t : Tree) (B : t.Leaf → Nat) (Y : Row n → t.Leaf) :
    t.loss (t.marked B Y) = t.count Y :=
  total_congr _ (gap_marked t B Y)

theorem common_marked (t : Tree) (B : t.Leaf → Nat) (Y : Row n → t.Leaf)
    (diff : ∃ i j, Y i ≠ Y j) : common (t.marked B Y) = B := by
  funext x
  obtain ⟨i,j,ne⟩ := diff
  have miss : ∃ r, x ≠ Y r := by
    by_cases e : t.single (Y i) x = true
    · have same := (single_iff t _ _).mp e
      exact ⟨j, same.symm ▸ ne⟩
    · exact ⟨i, fun h => e ((single_iff t _ _).mpr h)⟩
  obtain ⟨r,hr⟩ := miss
  apply Nat.le_antisymm
  · apply Nat.le_trans (low_le (fun a => t.marked B Y a x) r)
    simp [marked, bit, single_iff, hr]
  · exact Nat.le_add_right _ _

theorem count_constant (t : Tree) (Y : Row n → t.Leaf) (same : ∀ i j, Y i = Y j) :
    t.count Y = 0 := by
  rw [count, ← total_zero t.cuts]
  apply total_congr
  intro A
  have ne : splitMark Y A ≠ 1 := by
    intro h
    obtain ⟨i,j,hi,hj⟩ := (splitMark_iff Y A).mp h
    rw [same i j, hj] at hi
    contradiction
  have := splitMark_le_one Y A
  omega

theorem split_of_positive (t : Tree) (Y : Row n → t.Leaf) (h : 0 < t.count Y) :
    ∃ i j, Y i ≠ Y j := by
  unfold count at h
  generalize t.cuts = As at h
  induction As with
  | nil => simp at h
  | cons A As ih =>
    rw [total_cons] at h
    by_cases e : splitMark Y A = 1
    · obtain ⟨i,j,hi,hj⟩ := (splitMark_iff Y A).mp e
      exact ⟨i,j,fun same => by rw [same, hj] at hi; contradiction⟩
    · have := splitMark_le_one Y A
      exact ih (by omega)

theorem distinct_maximizer (t : Tree) (n : Nat) (x y : t.Leaf) (ne : x ≠ y) :
    ∃ Y : Row (n+1) → t.Leaf, (∃ i j, Y i ≠ Y j) ∧ t.count Y = t.D (n+1) := by
  by_cases h : t.D (n+1) = 0
  · let Y : Row (n+1) → t.Leaf := Fin.cases x (fun _ => y)
    refine ⟨Y, ⟨0, Fin.succ 0, ne⟩, Nat.le_antisymm (count_le_D t Y) ?_⟩
    rw [h]; exact Nat.zero_le _
  · exact ⟨t.maximize (n+1), split_of_positive t _ (Nat.pos_of_ne_zero h), rfl⟩

/-- With at least two rows and two leaves, the counting inequality alone
    attains equality for strictly positive laws, even with a prescribed
    positive integer base. This makes no assertion about a limit of Q/q. -/
theorem counting_sharp (t : Tree) (n : Nat) (x y : t.Leaf) (ne : x ≠ y)
    (B : t.Leaf → Nat) (pos : ∀ z, 0 < B z) :
    ∃ P : t.Laws (n+1), (∀ i z, 0 < P i z) ∧
      (∀ i, total t.leaves (P i) = total t.leaves B + 1) ∧
      price t.leaves P (total t.leaves B + 1) = 1 ∧ t.loss P = t.D (n+1) := by
  obtain ⟨Y,diff,e⟩ := distinct_maximizer t n x y ne
  refine ⟨t.marked B Y, fun i z => Nat.lt_of_lt_of_le (pos z) (Nat.le_add_right _ _),
    marked_total t B Y, ?_, (loss_marked t B Y).trans e⟩
  unfold price
  rw [common_marked t B Y diff]
  omega

end Tree

/- The width bound uses disjointness only within one depth. -/

theorem total_const (xs : List α) (a : Nat) :
    total xs (fun _ => a) = xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem indices_length (m : Nat) : (indices m).length = m := by
  induction m <;> simp_all [indices]

theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_zero]
  | cons x xs ih =>
    simp only [total_cons, ih]
    rw [total_add]

theorem disjoint_count_bound (As : List (α → Bool))
    (disj : ∀ x, total As (fun A => bit A x) ≤ 1) (Y : Row n → α) :
    total As (splitMark Y) ≤ min (n+1) As.length := by
  apply Nat.le_min.mpr
  constructor
  · have h (A : α → Bool) : splitMark Y A ≤ total (indices (n+1)) (fun i => bit A (Y i)) :=
      Nat.le_trans (Nat.sub_le _ _) (term_le_total (fun i => bit A (Y i))
        (mem_indices (highAt (fun i => bit A (Y i)))))
    apply Nat.le_trans (total_mono As h)
    rw [total_swap As (indices (n+1)) (fun A i => bit A (Y i))]
    apply Nat.le_trans (total_mono _ (fun i => disj (Y i)))
    simp [total_const, indices_length]
  · apply Nat.le_trans (total_mono As (splitMark_le_one Y))
    simp [total_const]

namespace Tree

variable {k : Nat}

/-- Branching vertices at depth j. A leaf contributes no test, even
    at its own depth. -/
def layer : Nat → (t : Tree) → List (t.Leaf → Bool)
  | _, leaf => []
  | 0, node (k := k) _ => if k = 0 then [] else [fun _ => true]
  | j+1, node (k := k) c =>
    (indices (k+1)).bind fun i => (layer j (c i)).map (extend c i)

theorem layer_disjoint (j : Nat) (t : Tree) (x : t.Leaf) :
    total (layer j t) (fun A => bit A x) ≤ 1 := by
  induction t generalizing j with
  | leaf => simp [layer]
  | @node k c ih =>
    cases j with
    | zero => rw [layer]; split <;> simp [bit]
    | succ j =>
      obtain ⟨i,y⟩ := x
      rw [layer, total_bind]
      apply Nat.le_trans _ (Nat.le_of_eq (total_single i 1))
      apply total_mono
      intro r
      rw [total_map]
      by_cases e : i = r
      · subst r
        simpa [bit, extend] using ih i j y
      · simp [bit, extend, e, Ne.symm e, total_zero]

theorem layer_zero (t : Tree) (Y : Row n → t.Leaf) :
    total (layer 0 t) (splitMark Y) = 0 := by
  have z : splitMark Y (fun _ => true) = 0 := by
    simp [splitMark, high, low, bit]
  cases t with
  | leaf => rfl
  | node c => rw [layer]; split <;> simp [z]

theorem layers_total (t : Tree) (h : Nat) (ht : t.height ≤ h) (f : (t.Leaf → Bool) → Nat) :
    total t.cuts f = ticks h (fun j => total (layer j t) f) := by
  induction t generalizing h with
  | leaf => simp [cuts, layer, ticks_const]
  | @node k c ih =>
    rw [height] at ht
    cases h with
    | zero => omega
    | succ h =>
      rw [cuts, total_append, total_bind, ticks]
      simp only [layer, total_bind]
      rw [ticks_total h (indices (k+1))
        (fun j i => total ((layer j (c i)).map (extend c i)) f)]
      congr 1
      apply total_congr
      intro i
      have hi := Nat.le_trans (le_high (fun a => (c a).height) i) (Nat.le_of_succ_le_succ ht)
      simp only [total_map]
      exact ih i h hi (fun A => f (extend c i A))

def widthBound (t : Tree) (n : Nat) : Nat :=
  ticks (t.height - 1) fun j => min (n+1) (layer (j+1) t).length

/-- Upper half of (6) on regular trees. For irregular trees the width
    counts only branching vertices and equality need not hold. -/
theorem D_le_widthBound (t : Tree) (n : Nat) : t.D n ≤ t.widthBound n := by
  apply (D_le_iff t n _).mpr
  intro Y
  rw [count, layers_total t t.height (Nat.le_refl _) _, widthBound]
  cases t.height with
  | zero => exact Nat.le_refl _
  | succ h =>
    rw [ticks, layer_zero, Nat.zero_add, Nat.succ_sub_one]
    exact ticks_mono _ fun j => disjoint_count_bound _ (layer_disjoint (j+1) t) Y

end Tree

namespace Examples
open Tree

def pair (a b : Tree) : Tree := node (k := 1) (Fin.cases a (fun _ => b))
def cherry : Tree := node (k := 1) (fun _ => leaf)
def four : Tree := node (k := 1) (fun _ => cherry)
def irregular : Tree := pair (node (k := 1) (fun _ => four)) leaf

def spreadPair : Row 1 → irregular.Leaf := fun i =>
  ⟨0, i, 0, 0, ()⟩

/-- The nine-leaf example with paths 0abc and 1. -/
theorem irregular_max : irregular.D 1 = 4 := by
  apply Nat.le_antisymm
  · apply (irregular.D_le_iff 1 4).mpr
    have h : (tuples irregular.leaves 2).all (fun Y => decide (irregular.count Y ≤ 4)) =
        true := by decide
    intro Y
    exact of_decide_eq_true ((List.all_eq_true.mp h) _ (mem_tuples _ (mem_leaves _) _ Y))
  · have v : irregular.count spreadPair = 4 := by decide
    exact Nat.le_trans (Nat.le_of_eq v.symm) (count_le_D _ _)

/-- Optimizing occupancy one level at a time would give a false equality. -/
theorem irregular_width : irregular.widthBound 1 = 5 := by decide

/-- All residual marks under the left child. This example tests three
    distinct quantities at the same vertex. -/
def small : Tree := pair cherry leaf
def leftMark (r : Row 1) : small.Leaf := ⟨0, r, ()⟩
def twoLaws : small.Laws 1 := small.marked (fun _ => 1) leftMark
def leftSide : small.Leaf → Bool := fun x => decide (x.1 = 0)

theorem two_normalized (i : Row 1) : total small.leaves (twoLaws i) = 4 := by
  rw [twoLaws, marked_total]
  decide

theorem all_inside :
    weight small.leaves (common twoLaws) leftSide = 2 ∧
    low (fun i => weight small.leaves (twoLaws i) leftSide) = 3 ∧
    gap small.leaves twoLaws leftSide = 0 ∧
    splitMark leftMark leftSide = 0 ∧ small.count leftMark = 0 ∧
    small.loss twoLaws = 0 ∧ price small.leaves twoLaws 4 = 1 := by decide

/-- Three rows, three first outcomes and two second outcomes. -/
def six : Tree := node (k := 2) (fun _ => cherry)
def threeLaws : six.Laws 2 := fun r x =>
  if x.2.1 = 0 then 6 else if x.1 = r then 2 else 1

theorem three_positive (r : Row 2) (x : six.Leaf) : 0 < threeLaws r x := by
  unfold threeLaws
  split
  · decide
  · split <;> decide

theorem three_normalized : ∀ i, total six.leaves (threeLaws i) = 22 := by
  intro i
  cases i using Fin.cases with
  | zero => decide
  | succ j =>
    cases j using Fin.cases with
    | zero => decide
    | succ k =>
      cases k using Fin.cases with
      | zero => decide
      | succ l => exact l.elim0

theorem three_counterexample :
    six.height = 2 ∧ price six.leaves threeLaws 22 = 1 ∧
    six.loss threeLaws = 3 ∧
    88 * (scale 22 ^ 2 - survive 22 2 six threeLaws) = 13 * scale 22 ^ 2 ∧
    22 * (scale 22 ^ 2 - survive 22 2 six threeLaws) >
      scale 22 ^ 2 * (3 * price six.leaves threeLaws 22) := by decide

end Examples

/- Kernel dependency audit. -/
#print axioms splitMark_iff
#print axioms Tree.count_le_D
#print axioms Tree.D_le_iff
#print axioms residual_total
#print axioms joint_marginal
#print axioms Tree.joint_leaf
#print axioms gap_le_split
#print axioms residual_split
#print axioms event_bound
#print axioms Tree.loss_le_price_mul_D
#print axioms Tree.loss_node
#print axioms denom_pos
#print axioms Tree.step_exact
#print axioms Tree.step_total
#print axioms Tree.edge_lower
#print axioms Tree.unary_edge
#print axioms Tree.survive_le
#print axioms Tree.survive_paths
#print axioms Tree.overlap_le_survival_add_loss
#print axioms Tree.checkpoint_lower
#print axioms Tree.checkpoint_upper
#print axioms Tree.zero_price
#print axioms Tree.eq_common_of_zero_price
#print axioms Tree.single_weight
#print axioms Tree.loss_marked
#print axioms Tree.distinct_maximizer
#print axioms Tree.counting_sharp
#print axioms Tree.D_le_widthBound
#print axioms Examples.irregular_max
#print axioms Examples.irregular_width
#print axioms Examples.two_normalized
#print axioms Examples.all_inside
#print axioms Examples.three_positive
#print axioms Examples.three_normalized
#print axioms Examples.three_counterexample
end LeanMark
