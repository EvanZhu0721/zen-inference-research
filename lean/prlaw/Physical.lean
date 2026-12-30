import Bellman

/-!
# Physical input laws for two levels of 4-MAJ

A coordinate is a child and a position in that child. The two occurrences
of A in the vote are the same bit. All sums use the original, uncontracted
input space of PRBell. No Bellman table is imported.
-/

open Finset PRBell PRBell.Table
open scoped BigOperators

namespace PRLaw

/-- The tail labels B,C,D are none, some false, some true, respectively. -/
abbrev Tail := Option Bool
/-- The head A is none. Each some j labels one of the three tails. -/
abbrev Slot := Option Tail
abbrev BitPos := Slot × Slot

theorem physical_size : Fintype.card BitPos = 16 := by
  simp [BitPos, Slot, Tail, Fintype.card_prod]

theorem slot_size : Fintype.card Slot = 4 := by simp [Slot, Tail]

/-- The literal majority of A,A,B,C,D. -/
def gate (x : Word Slot) : Bool :=
  decide (3 ≤ 2 * (x none).toNat + ∑ j : Tail, (x (some j)).toNat)

/-- Count agreements with the head, irrespective of the majority. -/
def matchesHead (x : Word Slot) : ℕ :=
  ∑ j : Tail, if x (some j) = x none then 1 else 0

theorem matches_bound (x : Word Slot) : matchesHead x ≤ 3 := by
  calc
    _ ≤ ∑ _ : Tail, (1 : ℕ) := by
      apply sum_le_sum
      intro j _
      split <;> decide
    _ = 3 := by simp [Tail]

abbrev Weights := ℕ → ℕ

def row (w : Weights) (b : Bool) (x : Word Slot) : ℕ :=
  if gate x = b then w (matchesHead x) else 0

def normalizer (w : Weights) : ℕ := w 0 + 3 * w 1 + 3 * w 2 + w 3

def V : Weights
  | 0 => 108
  | 1 => 53
  | 2 => 13
  | _ => 0

def L : Weights
  | 0 => 13
  | 1 => 6
  | 2 => 2
  | _ => 0

theorem normalizer_V : normalizer V = 306 := rfl
theorem normalizer_L : normalizer L = 37 := rfl

theorem gate_flip (x : Word Slot) : gate (flipWord x) = !(gate x) := by
  simp only [gate, Fintype.sum_option, Fintype.sum_bool, flipWord]
  cases x none <;> cases x (some none) <;> cases x (some (some false)) <;>
    cases x (some (some true)) <;> decide

theorem matches_flip (x : Word Slot) : matchesHead (flipWord x) = matchesHead x := by
  apply sum_congr rfl
  intro i _
  have he (a b : Bool) : ((!a) = !b) ↔ a = b := by
    cases a <;> cases b <;> decide
  simp only [flipWord, he]

theorem row_flip (w : Weights) (b : Bool) (x : Word Slot) :
    row w b (flipWord x) = row w (!b) x := by
  rw [row, gate_flip, matches_flip, row]
  cases gate x <;> cases b <;> rfl

/-- The only enumeration in the normalization proof is over one row. -/
private def tuple : (Bool × Bool × Bool × Bool) ≃ Word Slot where
  toFun t
    | none => t.1
    | some none => t.2.1
    | some (some false) => t.2.2.1
    | some (some true) => t.2.2.2
  invFun x := (x none, x (some none), x (some (some false)), x (some (some true)))
  left_inv _ := rfl
  right_inv x := by
    funext i
    rcases i with _ | (_ | (_ | _)) <;> rfl

theorem row_total (w : Weights) (b : Bool) :
    mass (row w b) univ = normalizer w := by
  rw [mass, ← tuple.sum_comp (row w b)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [row, gate, matchesHead, Fintype.sum_option, Fintype.sum_bool]
  cases b <;> simp [tuple, normalizer] <;>
    ring

/-- Four disjoint physical rows. -/
def block {α : Type} (x : BitPos → α) (i : Slot) : Slot → α := fun j => x (i, j)

def outputs (x : Word BitPos) : Word Slot := fun i => gate (block x i)
def rootGate (x : Word BitPos) : Bool := gate (outputs x)

/-- Direct density on the physical cube, before normalization. -/
def weight (u l : Weights) (b : Bool) (x : Word BitPos) : ℕ :=
  row u b (outputs x) * ∏ i, l (matchesHead (block x i))

theorem weight_eq (u l : Weights) (b : Bool) (x : Word BitPos) :
    weight u l b x =
      if rootGate x = b then
        u (matchesHead (outputs x)) * ∏ i, l (matchesHead (block x i))
      else 0 := by
  simp [weight, row, rootGate, ite_mul]

theorem gate_support {u l : Weights} {b : Bool} {x : Word BitPos}
    (hx : weight u l b x ≠ 0) : rootGate x = b := by
  by_contra h
  simp [weight_eq, h] at hx

theorem support_iff (b : Bool) (x : Word BitPos) :
    weight V L b x ≠ 0 ↔ rootGate x = b ∧ matchesHead (outputs x) < 3 ∧
      ∀ i, matchesHead (block x i) < 3 := by
  have hv (j : ℕ) : V j ≠ 0 ↔ j < 3 := by
    rcases j with _ | (_ | (_ | j)) <;> simp [V]
  have hl (j : ℕ) : L j ≠ 0 ↔ j < 3 := by
    rcases j with _ | (_ | (_ | j)) <;> simp [L]
  rw [weight_eq]
  split
  · simp only [*, true_and, ne_eq, mul_eq_zero, not_or, prod_ne_zero_iff,
      mem_univ, forall_const]
  · simp_all

theorem outputs_flip (x : Word BitPos) : outputs (flipWord x) = flipWord (outputs x) :=
  funext fun i => gate_flip (block x i)

theorem rootGate_flip (x : Word BitPos) : rootGate (flipWord x) = !(rootGate x) := by
  rw [rootGate, outputs_flip, gate_flip, rootGate]

theorem weight_flip (u l : Weights) (b : Bool) (x : Word BitPos) :
    weight u l b (flipWord x) = weight u l (!b) x := by
  rw [weight, outputs_flip, row_flip, weight]
  congr 1
  exact prod_congr rfl fun i _ => congrArg l (matches_flip (block x i))

/-- Conditioning on a proposed string y of intermediate gate outputs
forces all four outputs. This is the link to top-down sampling. -/
theorem children_product (l : Weights) (x : Word BitPos) (y : Word Slot) :
    (∏ i, row l (y i) (block x i)) =
      if outputs x = y then ∏ i, l (matchesHead (block x i)) else 0 := by
  by_cases h : outputs x = y
  · rw [if_pos h, ← h]
    exact prod_congr rfl fun i _ => if_pos rfl
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem top_down (u l : Weights) (b : Bool) (x : Word BitPos) :
    weight u l b x = ∑ y : Word Slot, row u b y * ∏ i, row l (y i) (block x i) := by
  simp only [children_product, mul_ite, mul_zero, sum_ite_eq, mem_univ,
    if_true, weight]

/-- Feasibility of a physical word is exactly row-by-row feasibility. -/
theorem words_iff (c : Cube BitPos) (x : Word BitPos) :
    x ∈ words c ↔ ∀ i, block x i ∈ words (block c i) := by
  simp only [words, mem_filter, mem_univ, true_and, block]
  exact ⟨fun h i j => h (i,j), fun h p => h p.1 p.2⟩

/-- A rectangle identity on physical coordinates, for arbitrary local factors. -/
theorem rectangle (c : Cube BitPos) (f : Slot → Word Slot → ℕ) :
    (∑ x ∈ words c, ∏ i, f i (block x i)) =
      ∏ i, ∑ z ∈ words (block c i), f i z := by
  have restrictSum {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (g : α → ℕ) :
      ∑ a ∈ s, g a = ∑ a, if a ∈ s then g a else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [restrictSum (words _)]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.curry Slot Slot Bool)
  intro x
  by_cases h : ∀ i, block x i ∈ words (block c i)
  · rw [if_pos ((words_iff c x).mpr h)]
    exact prod_congr rfl fun i _ => (if_pos (h i)).symm
  · rw [if_neg (mt (words_iff c x).mp h)]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- The exact sibling mass formula, including impossible partial rows. -/
theorem mass_cube (u l : Weights) (b : Bool) (c : Cube BitPos) :
    mass (weight u l b) (words c) =
      ∑ y : Word Slot, row u b y * ∏ i, mass (row l (y i)) (words (block c i)) := by
  unfold mass
  simp_rw [top_down]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum, rectangle c (fun i => row l (y i))]

theorem weight_total (u l : Weights) (b : Bool) :
    mass (weight u l b) univ = normalizer u * normalizer l ^ 4 := by
  rw [← words_root, mass_cube]
  have h (i : Slot) : block (root BitPos) i = root Slot := rfl
  simp_rw [h, words_root, row_total, prod_const, card_univ, slot_size]
  rw [← sum_mul, ← mass, row_total]

/-- The actual pair of laws at height two. -/
def laws : Laws BitPos where
  m₀ := weight V L false
  m₁ := weight V L true
  Z := 306 * 37 ^ 4
  pos := by decide
  total₀ := weight_total V L false
  total₁ := weight_total V L true

theorem exact_total : laws.Z = 573493266 := by decide

theorem reflected : Reflected laws := weight_flip V L false


theorem disjoint (x : Word BitPos) : laws.m₀ x = 0 ∨ laws.m₁ x = 0 := by
  by_cases h : weight V L false x = 0
  · exact Or.inl h
  · exact Or.inr (by
      change weight V L true x = 0
      simp [weight_eq, gate_support h])

/-- Correct output alone does not imply positive probability. -/
theorem zero_example :
    rootGate (fun _ => false) = false ∧ laws.m₀ (fun _ => false) = 0 := by
  decide

noncomputable def rowProb (w : Weights) (b : Bool) (z : Word Slot) : ℝ :=
  row w b z / (normalizer w : ℝ)

theorem rowProb_sum (w : Weights) (hw : 0 < normalizer w) (b : Bool) :
    ∑ z, rowProb w b z = 1 := by
  unfold rowProb
  rw [← sum_div, ← Nat.cast_sum, ← mass, row_total]
  exact div_self (by exact_mod_cast hw.ne')

theorem normalized_top_down (b : Bool) (x : Word BitPos) :
    (weight V L b x : ℝ) / (laws.Z : ℝ) =
      ∑ y, rowProb V b y * ∏ i, rowProb L (y i) (block x i) := by
  have hz : laws.Z = normalizer V * normalizer L ^ 4 := rfl
  rw [top_down, hz, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro y _
  simp only [rowProb, prod_div_distrib, prod_const, card_univ, slot_size, div_mul_div_comm,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]

theorem probability_sum (b : Bool) :
    ∑ x, (weight V L b x : ℝ) / (laws.Z : ℝ) = 1 := by
  rw [← sum_div, ← Nat.cast_sum, ← mass, weight_total]
  have h : normalizer V * normalizer L ^ 4 = laws.Z := rfl
  rw [h]
  exact div_self (by exact_mod_cast laws.pos.ne')

/-! ## Transport of prices and partial states

The permutation e maps old indices to new ones. Thus a relabelled function
reads the old value at the inverse image. These lemmas apply to any finite
set of physical coordinates.
-/

section Transport

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rename {α : Type} (e : Equiv.Perm ι) (f : ι → α) : ι → α := f ∘ e.symm

@[simp] theorem rename_at {α : Type} (e : Equiv.Perm ι) (f : ι → α) (i : ι) :
    rename e f (e i) = f i := by simp [rename]

theorem rename_mate (e : Equiv.Perm ι) (i : ι) (x : Word ι) :
    rename e (mate i x) = mate (e i) (rename e x) := by
  simp [rename, mate, Function.update_comp_equiv]

theorem rename_child (e : Equiv.Perm ι) (c : Cube ι) (i : ι) (b : Bool) :
    rename e (child c i b) = child (rename e c) (e i) b := by
  simp [rename, child, Function.update_comp_equiv]

theorem rename_words (e : Equiv.Perm ι) (c : Cube ι) (x : Word ι) :
    rename e x ∈ words (rename e c) ↔ x ∈ words c := by
  simp only [words, mem_filter, mem_univ, true_and]
  constructor
  · intro h i
    simpa only [rename_at] using h (e i)
  · intro h i
    exact h (e.symm i)

theorem rename_both (e : Equiv.Perm ι) (c : Cube ι) (i : ι) (x : Word ι) :
    both (words (rename e c)) (e i) (rename e x) ↔ both (words c) i x := by
  simp only [both, rename_at, ← rename_mate, rename_words]

theorem rename_mass (e : Equiv.Perm ι) (m : Word ι → ℕ)
    (h : ∀ x, m (rename e x) = m x) (c : Cube ι) :
    mass m (words (rename e c)) = mass m (words c) := by
  symm
  exact sum_equiv (e.arrowCongr (Equiv.refl Bool)) (fun x => (rename_words e c x).symm)
    (fun x _ => (h x).symm)

structure Invariant (P : Laws ι) (e : Equiv.Perm ι) : Prop where
  zero : ∀ x, P.m₀ (rename e x) = P.m₀ x
  one : ∀ x, P.m₁ (rename e x) = P.m₁ x

variable {P : Laws ι} {e : Equiv.Perm ι}

theorem Invariant.stop (h : Invariant P e) (c : Cube ι) :
    common P (words (rename e c)) = common P (words c) := by
  rw [common, rename_mass e _ h.zero, rename_mass e _ h.one, common]

theorem Invariant.mix_eq (h : Invariant P e) (p : ℝ) (x : Word ι) :
    mix P p (rename e x) = mix P p x := by
  simp only [mix, h.zero, h.one]

theorem Invariant.pair (h : Invariant P e) (F : ℝ → ℝ) (p : ℝ) (i : ι) (x : Word ι) :
    J F (mix P p (rename e x)) (mix P p (mate (e i) (rename e x))) =
      J F (mix P p x) (mix P p (mate i x)) := by
  rw [← rename_mate, h.mix_eq, h.mix_eq]

theorem Invariant.edge (h : Invariant P e) (w : ℕ → ℕ → ℕ) (N R t : ℕ)
    (i : ι) (x : Word ι) :
    edgeUnits P w N R t (e i) (rename e x) = edgeUnits P w N R t i x := by
  simp only [edgeUnits, ← rename_mate, counts, h.zero, h.one]

theorem Invariant.toll_eq (h : Invariant P e) (w : ℕ → ℕ → ℕ) (N R t : ℕ)
    (c : Cube ι) (i : ι) :
    toll (edgeUnits P w N R t) (words (rename e c)) (e i) =
      toll (edgeUnits P w N R t) (words c) i := by
  symm
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool))
  intro x
  change _ = if both (words (rename e c)) (e i) (rename e x)
    then edgeUnits P w N R t (e i) (rename e x) else 0
  simp only [h.edge, rename_both]

/-- Relabel every query while retaining both continuations. -/
def reindex (e : Equiv.Perm ι) : PRBell.Tree ι → PRBell.Tree ι
  | .stop => .stop
  | .ask i l r => .ask (e i) (reindex e l) (reindex e r)

theorem reindex_inverse (e : Equiv.Perm ι) (D : PRBell.Tree ι) :
    reindex e (reindex e.symm D) = D := by
  induction D with
  | stop => rfl
  | ask i l r hl hr => simp only [reindex, Equiv.apply_symm_apply, hl, hr]

/-- The comparison includes trees that repeat a known bit. -/
theorem Invariant.objective_eq (h : Invariant P e) (w : ℕ → ℕ → ℕ) (N R t d : ℕ)
    (c : Cube ι) (D : PRBell.Tree ι) :
    objective P (edgeUnits P w N R t) d (rename e c) (reindex e D) =
      objective P (edgeUnits P w N R t) d c D := by
  induction D generalizing c with
  | stop =>
    simp only [objective, reindex, overlap_stop, h.stop, spent, asked, Bool.false_eq_true,
      and_false, if_false, sum_const_zero]
  | ask i l r hl hr =>
    rw [reindex]
    have hi := rename_at e c i
    cases hci : c i with
    | none =>
      rw [objective_free _ _ _ (hi.trans hci), objective_free _ _ _ hci, h.toll_eq,
        ← rename_child, ← rename_child, hl, hr]
    | some a =>
      rw [objective_fixed _ _ _ (hi.trans hci), objective_fixed _ _ _ hci]
      cases a
      · exact hl c
      · exact hr c

/-- Equality of the entire feasible objective sets implies equality of their minima. -/
theorem Invariant.range_eq (h : Invariant P e) (w : ℕ → ℕ → ℕ) (N R t d : ℕ)
    (c : Cube ι) :
    Set.range (objective P (edgeUnits P w N R t) d (rename e c)) =
      Set.range (objective P (edgeUnits P w N R t) d c) := by
  ext n
  constructor
  · rintro ⟨D, rfl⟩
    refine ⟨reindex e.symm D, ?_⟩
    rw [← h.objective_eq w N R t d c (reindex e.symm D), reindex_inverse]
  · rintro ⟨D, rfl⟩
    exact ⟨reindex e D, h.objective_eq w N R t d c D⟩

theorem asked_reindex (e : Equiv.Perm ι) (D : PRBell.Tree ι) (x : Word ι) (i : ι) :
    asked (reindex e D) (rename e x) (e i) = asked D x i := by
  induction D with
  | stop => rfl
  | ask j l r hl hr => simp only [reindex, asked, rename_at, e.injective.eq_iff, hl, hr]

theorem Invariant.cost_eq (h : Invariant P e) (F : ℝ → ℝ) (p : ℝ) (D : PRBell.Tree ι) :
    cost P F p (reindex e D) = cost P F p D := by
  symm
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool))
  intro x
  change _ = if rename e x (e i) = false ∧ asked (reindex e D) (rename e x) (e i) then
    J F (mix P p (rename e x)) (mix P p (mate (e i) (rename e x))) else 0
  simp only [rename_at, asked_reindex, h.pair]

/-- Setting the query scale to zero leaves precisely the overlap. -/
theorem Invariant.tv_eq (h : Invariant P e) (D : PRBell.Tree ι) :
    tv P (reindex e D) = tv P D := by
  have ho := h.objective_eq (fun _ _ => 0) 1 0 0 1 (root ι) D
  have hr : rename e (root ι) = root ι := rfl
  simp only [objective, hr, words_root, spent, edgeUnits, zero_mul, ite_self, sum_const_zero,
    zero_add, one_mul] at ho
  have hz : (P.Z : ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have hv : 1 - tv P (reindex e D) = 1 - tv P D := by
    apply mul_left_cancel₀ hz
    rw [← overlap_tv, ← overlap_tv, ho]
  exact sub_right_injective hv

end Transport

/-! ## The two levels of tail permutations -/

abbrev Shuffle := Equiv.Perm Tail
def fixHead (s : Shuffle) : Equiv.Perm Slot := Equiv.optionCongr s

@[simp] theorem fixHead_head (s : Shuffle) : fixHead s none = none := rfl
@[simp] theorem fixHead_tail (s : Shuffle) (j : Tail) :
    fixHead s (some j) = some (s j) := rfl

theorem gate_shuffle (s : Shuffle) (x : Word Slot) :
    gate (rename (fixHead s) x) = gate x := by
  have hh : rename (fixHead s) x none = x none := rfl
  have ht : ∑ j : Tail, (rename (fixHead s) x (some j)).toNat =
      ∑ j : Tail, (x (some j)).toNat :=
    Equiv.sum_comp s.symm (fun j => (x (some j)).toNat)
  rw [gate, hh, ht, gate]

theorem matches_shuffle (s : Shuffle) (x : Word Slot) :
    matchesHead (rename (fixHead s) x) = matchesHead x :=
  Equiv.sum_comp s.symm (fun j => if x (some j) = x none then (1 : ℕ) else 0)

/-- s permutes the three outer tails. r chooses a separate inner shuffle
in each of the four original rows, including the head row. -/
def move (s : Shuffle) (r : Slot → Shuffle) : Equiv.Perm BitPos where
  toFun p := (fixHead s p.1, fixHead (r p.1) p.2)
  invFun p := ((fixHead s).symm p.1, (fixHead (r ((fixHead s).symm p.1))).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem block_move {α : Type} (s : Shuffle) (r : Slot → Shuffle) (x : BitPos → α)
    (i : Slot) :
    block (rename (move s r) x) (fixHead s i) = rename (fixHead (r i)) (block x i) := by
  funext j
  simp [block, rename, move]

theorem outputs_move (s : Shuffle) (r : Slot → Shuffle) (x : Word BitPos) :
    outputs (rename (move s r) x) = rename (fixHead s) (outputs x) := by
  funext j
  obtain ⟨i, rfl⟩ := (fixHead s).surjective j
  rw [rename_at]
  unfold outputs
  rw [block_move, gate_shuffle]

theorem rootGate_move (s : Shuffle) (r : Slot → Shuffle) (x : Word BitPos) :
    rootGate (rename (move s r) x) = rootGate x := by
  rw [rootGate, outputs_move, gate_shuffle, rootGate]

theorem weight_move (s : Shuffle) (r : Slot → Shuffle) (u l : Weights)
    (b : Bool) (x : Word BitPos) :
    weight u l b (rename (move s r) x) = weight u l b x := by
  rw [weight, outputs_move, row, gate_shuffle, matches_shuffle, weight, row]
  congr 1
  symm
  apply Fintype.prod_equiv (fixHead s)
  intro i
  rw [block_move, matches_shuffle]

theorem invariant (s : Shuffle) (r : Slot → Shuffle) : Invariant laws (move s r) :=
  ⟨weight_move s r V L false, weight_move s r V L true⟩

/-! ## A representation of uncontracted states

A distinguished head and a multiset of tails retain multiplicity. At the
upper level the items are themselves local patterns. The table needs no
choice of numerical identifiers for these patterns in its specification.
-/

def pack {α : Type} (x : Slot → α) : α × Multiset α :=
  (x none, univ.val.map (fun j : Tail => x (some j)))

theorem pack_shuffle {α : Type} (s : Shuffle) (x : Slot → α) :
    pack (rename (fixHead s) x) = pack x := by
  have h := congrArg (fun a : Finset Tail => a.val.map (fun j => x (some j)))
    (univ_map_equiv_to_embedding s.symm)
  simp only [map_val, Multiset.map_map] at h
  exact Prod.ext rfl h

abbrev RowKey := Option Bool × Multiset (Option Bool)
abbrev State := RowKey × Multiset RowKey

def rowKeys (c : Cube BitPos) (i : Slot) : RowKey := pack (block c i)
def state (c : Cube BitPos) : State := pack (rowKeys c)

theorem rowKeys_move (s : Shuffle) (r : Slot → Shuffle) (c : Cube BitPos) :
    rowKeys (rename (move s r) c) = rename (fixHead s) (rowKeys c) := by
  funext j
  obtain ⟨i, rfl⟩ := (fixHead s).surjective j
  rw [rename_at]
  unfold rowKeys
  rw [block_move, pack_shuffle]

theorem state_move (s : Shuffle) (r : Slot → Shuffle) (c : Cube BitPos) :
    state (rename (move s r) c) = state c := by
  rw [state, rowKeys_move, pack_shuffle, state]

theorem next_state (s : Shuffle) (r : Slot → Shuffle) (c : Cube BitPos)
    (i : BitPos) (b : Bool) :
    state (child (rename (move s r) c) (move s r i) b) = state (child c i b) := by
  rw [← rename_child, state_move]

/-- Equal multisets of labels give a permutation, even with repeated labels.
Match the two finite fibers over each label separately. -/
theorem perm_of_multiset {α β : Type} [Fintype α] (x y : α → β)
    (h : univ.val.map x = univ.val.map y) :
    ∃ s : Equiv.Perm α, ∀ i, y (s i) = x i := by
  classical
  have cards (b : β) :
      Fintype.card {i // x i = b} = Fintype.card {i // y i = b} := by
    have hc := congrArg (Multiset.countP (fun a => a = b)) h
    rw [Multiset.countP_map, Multiset.countP_map] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hc
  let f := fun b => Fintype.equivOfCardEq (cards b)
  refine ⟨(Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv y)), ?_⟩
  intro i
  exact (f (x i) ⟨i, rfl⟩).property

theorem pack_complete {α : Type} (x y : Slot → α) (h : pack x = pack y) :
    ∃ s : Shuffle, ∀ i, y (fixHead s i) = x i := by
  obtain ⟨s, hs⟩ := perm_of_multiset (fun j : Tail => x (some j))
    (fun j => y (some j)) (congrArg Prod.snd h)
  refine ⟨s, ?_⟩
  rintro (_ | j)
  · exact (congrArg Prod.fst h).symm
  · exact hs j

private theorem assemble {s : Shuffle} {r : Slot → Shuffle} {c d : Cube BitPos}
    (h : ∀ i j, block d (fixHead s i) (fixHead (r i) j) = block c i j) :
    rename (move s r) c = d := by
  funext p
  obtain ⟨⟨i, j⟩, rfl⟩ := (move s r).surjective p
  rw [rename_at]
  exact (h i j).symm

/-- Two keys coincide exactly on the orbits of the allowed permutations. -/
theorem state_iff (c d : Cube BitPos) :
    state c = state d ↔ ∃ s r, rename (move s r) c = d := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := pack_complete (rowKeys c) (rowKeys d) h
    have rows (i : Slot) := pack_complete (block c i) (block d (fixHead s i)) (hs i).symm
    choose r hr using rows
    exact ⟨s, r, assemble hr⟩
  · rintro ⟨s, r, rfl⟩
    exact (state_move s r c).symm

theorem state_range {c d : Cube BitPos} (h : state c = state d)
    (w : ℕ → ℕ → ℕ) (N R t k : ℕ) :
    Set.range (objective laws (edgeUnits laws w N R t) k c) =
      Set.range (objective laws (edgeUnits laws w N R t) k d) := by
  obtain ⟨s, r, rfl⟩ := (state_iff c d).mp h
  exact ((invariant s r).range_eq w N R t k c).symm

/-- Align a designated item as well. Swapping two equal tail labels is
harmless. Swapping a head and a tail would change the vote. -/
theorem pack_pointed {α : Type} (x y : Slot → α) (h : pack x = pack y)
    (p q : Slot) (hk : p.isNone = q.isNone) (hv : x p = y q) :
    ∃ s : Shuffle, (∀ i, y (fixHead s i) = x i) ∧ fixHead s p = q := by
  obtain ⟨s, hs⟩ := pack_complete x y h
  cases p <;> cases q
  · exact ⟨s, hs, rfl⟩
  · contradiction
  · contradiction
  case some.some p q =>
    have hq : y (some (s p)) = y (some q) := (hs (some p)).trans hv
    refine ⟨s.trans (Equiv.swap (s p) q), ?_, ?_⟩
    · rintro (_ | j)
      · exact hs none
      · rw [← hs (some j), fixHead_tail, fixHead_tail, Equiv.trans_apply,
          Equiv.swap_apply_def]
        split
        · next h => rw [h, hq]
        · split
          · next h => rw [h, hq]
          · rfl
    · simp

/-- Outer role, local pattern, inner role. A free probe needs no further data. -/
abbrev Kind := Bool × RowKey × Bool

def kind (c : Cube BitPos) (p : BitPos) : Kind :=
  (p.1.isNone, rowKeys c p.1, p.2.isNone)

theorem kind_move (s : Shuffle) (r : Slot → Shuffle) (c : Cube BitPos) (p : BitPos) :
    kind (rename (move s r) c) (move s r p) = kind c p := by
  have hr (t : Shuffle) (i : Slot) : (fixHead t i).isNone = i.isNone := by
    cases i <;> rfl
  rw [kind, rowKeys_move, kind]
  simp only [move, Equiv.coe_fn_mk, hr, rename_at]

theorem align_action {c d : Cube BitPos} {p q : BitPos} (hp : c p = none)
    (hq : d q = none) (hsame : state c = state d) (hk : kind c p = kind d q) :
    ∃ s r, rename (move s r) c = d ∧ move s r p = q := by
  simp only [kind, Prod.mk.injEq] at hk
  obtain ⟨s, hs, he⟩ := pack_pointed (rowKeys c) (rowKeys d) hsame p.1 q.1 hk.1 hk.2.1
  have rows (i : Slot) : ∃ t : Shuffle,
      (∀ j, block d (fixHead s i) (fixHead t j) = block c i j) ∧
      (i = p.1 → fixHead t p.2 = q.2) := by
    by_cases hi : i = p.1
    · subst i
      rw [he]
      obtain ⟨t, ht, ht'⟩ := pack_pointed (block c p.1) (block d q.1) hk.2.1
        p.2 q.2 hk.2.2 (hp.trans hq.symm)
      exact ⟨t, ht, fun _ => ht'⟩
    · obtain ⟨t, ht⟩ := pack_complete (block c i) (block d (fixHead s i)) (hs i).symm
      exact ⟨t, ht, fun h => (hi h).elim⟩
  choose r hr using rows
  exact ⟨s, r, assemble (fun i => (hr i).1), Prod.ext he ((hr p.1).2 rfl)⟩

theorem action_eq {c d : Cube BitPos} {p q : BitPos} (hp : c p = none)
    (hq : d q = none) (hsame : state c = state d) (hk : kind c p = kind d q)
    (w : ℕ → ℕ → ℕ) (N R t : ℕ) :
    toll (edgeUnits laws w N R t) (words c) p = toll (edgeUnits laws w N R t) (words d) q ∧
      ∀ b, state (child c p b) = state (child d q b) := by
  obtain ⟨s, r, rfl, rfl⟩ := align_action hp hq hsame hk
  exact ⟨((invariant s r).toll_eq w N R t c p).symm, fun b => (next_state s r c p b).symm⟩

/-! ## Lifting comparisons on sorted representatives -/

def Ordered {α : Type} (rank : α → ℕ) (x : Slot → α) : Prop :=
  rank (x (some none)) ≤ rank (x (some (some false))) ∧
    rank (x (some (some false))) ≤ rank (x (some (some true)))

theorem order_tails {α : Type} (rank : α → ℕ) (x : Slot → α) :
    ∃ s : Shuffle, Ordered rank (rename (fixHead s) x) := by
  let f := fun j : Tail => rank (x (some j))
  obtain ⟨m, _, hm⟩ := exists_min_image univ f univ_nonempty
  let a : Shuffle := Equiv.swap none m
  have ha (j : Tail) : f (a none) ≤ f (a j) := by
    rw [show a none = m from Equiv.swap_apply_left _ _]
    exact hm _ (mem_univ _)
  rcases le_total (f (a (some false))) (f (a (some true))) with h | h
  · exact ⟨a.symm, ha _, h⟩
  · let b : Shuffle := Equiv.swap (some false) (some true)
    refine ⟨(b.trans a).symm, ?_⟩
    change f (a (b none)) ≤ f (a (b (some false))) ∧
      f (a (b (some false))) ≤ f (a (b (some true)))
    simp only [b, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (none : Tail) ≠ some false)
        (by decide : (none : Tail) ≠ some true)]
    exact ⟨ha _, h⟩

/-- The local order is 0, 1, free. Row identifiers may use any ranking. -/
def bitRank : Option Bool → ℕ
  | some false => 0
  | some true => 1
  | none => 2

def Sorted (rank : RowKey → ℕ) (c : Cube BitPos) : Prop :=
  Ordered rank (rowKeys c) ∧ ∀ i, Ordered bitRank (block c i)

theorem sorted_rep (rank : RowKey → ℕ) (c : Cube BitPos) :
    ∃ s r, Sorted rank (rename (move s r) c) := by
  obtain ⟨s, hs⟩ := order_tails rank (rowKeys c)
  choose r hr using fun i => order_tails bitRank (block c i)
  refine ⟨s, r, ?_, ?_⟩
  · rw [rowKeys_move]
    exact hs
  · intro j
    obtain ⟨i, rfl⟩ := (fixHead s).surjective j
    rw [block_move]
    exact hr i

/-- One comparison per available action kind suffices on each sorted cube.
A zero bound needs no query check. No child with a forced output is deleted. -/
structure Reduced (rank : RowKey → ℕ) (w : ℕ → ℕ → ℕ) (N R t d : ℕ)
    (B : State → ℕ) : Prop where
  stop_le : ∀ c, Sorted rank c → B (state c) ≤ d * common laws (words c)
  ask_le : ∀ c, Sorted rank c → B (state c) ≠ 0 → ∀ a : Kind,
    (∃ i, c i = none ∧ kind c i = a) →
      ∃ j, c j = none ∧ kind c j = a ∧
        B (state c) ≤ toll (edgeUnits laws w N R t) (words c) j +
          B (state (child c j false)) + B (state (child c j true))
  initial : d * laws.Z ≤ B (state (root BitPos))

theorem Reduced.lift {rank w N R t d B} (h : Reduced rank w N R t d B) :
    Certificate laws (edgeUnits laws w N R t) d (B ∘ state) := by
  refine ⟨?_, ?_, h.initial⟩
  · intro c
    obtain ⟨s, r, hc⟩ := sorted_rep rank c
    simpa only [Function.comp_apply, state_move, (invariant s r).stop] using h.stop_le _ hc
  · intro c i hi
    simp only [Function.comp_apply]
    by_cases h0 : B (state c) = 0
    · rw [h0]
      exact Nat.zero_le _
    obtain ⟨s, r, hc⟩ := sorted_rep rank c
    have hkey := state_move s r c
    obtain ⟨j, hj, hk, hle⟩ := h.ask_le _ hc (by rwa [hkey]) (kind c i)
      ⟨move s r i, (rename_at _ _ _).trans hi, kind_move s r c i⟩
    obtain ⟨ht, hn⟩ := action_eq hj hi hkey hk w N R t
    rwa [hkey, ht, hn, hn] at hle

/-- The six table comparisons are still required. The law, reflection
and reduction to sorted representatives are all discharged here. -/
theorem recursion_of_reduced (rank : RowKey → ℕ)
    (tables : ∀ t u, (t,u) ∈ knots →
      ∃ B, Reduced rank price 40 10000 t (40 * 102438 * (60 * u)) B)
    (D : PRBell.Tree BitPos) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (10.2438 : ℝ) * interpolation p * tv laws D ≤ cost laws interpolation p D := by
  apply Table.recursion reflected _ D hp hp'
  intro t u h
  obtain ⟨B, hB⟩ := tables t u h
  exact ⟨_, hB.lift⟩

/-! ## Sibling factorization of the paired price

Use the queried row's position as a fixed false placeholder in a string
of sibling outputs. Both endpoints use the same sibling string but may
induce different votes at the queried row and at the root.
-/

namespace Siblings

def strings (i : Slot) : Finset (Word Slot) := univ.filter fun y => y i = false

theorem eight_strings (i : Slot) : (strings i).card = 8 := by
  have he : (strings i).card = (strings i)ᶜ.card := by
    apply card_equiv (flipEquiv Slot)
    intro x
    rw [mem_compl]
    simp only [strings, mem_filter, mem_univ, true_and]
    change x i = false ↔ ¬ (!(x i)) = false
    cases x i <;> decide
  have hc := card_add_card_compl (strings i)
  rw [← he] at hc
  have hw : Fintype.card (Word Slot) = 16 := by
    simp [Word, Slot, Tail, Fintype.card_fun]
  rw [hw] at hc
  omega

def base (i : Slot) (x : Word BitPos) : Word Slot :=
  Function.update (outputs x) i false

theorem base_mem (i : Slot) (x : Word BitPos) : base i x ∈ strings i := by
  simp [strings, base]

/-- This is joint in pair_table, with the sibling likelihood left out. -/
def joint (N t : ℕ) (i : Slot) (y z : Word Slot) : ℕ :=
  let a := Function.update y i (gate z)
  L (matchesHead z) * V (matchesHead a) * (if gate a then t else N - t)

def scale (i : Slot) (x : Word BitPos) : ℕ :=
  ∏ k ∈ univ.erase i, L (matchesHead (block x k))

theorem counts_factor (N t : ℕ) (i : Slot) (x : Word BitPos) :
    counts laws N t x = scale i x * joint N t i (base i x) (block x i) := by
  have h : Function.update (base i x) i (gate (block x i)) = outputs x := by
    change Function.update (Function.update (outputs x) i false) i (outputs x i) = _
    simp
  change (N - t) * weight V L false x + t * weight V L true x = _
  simp only [weight, row, joint, h, scale]
  rw [← mul_prod_erase univ (fun k => L (matchesHead (block x k))) (mem_univ i)]
  cases gate (outputs x) <;> simp <;> ring

theorem mate_block (i j : Slot) (x : Word BitPos) :
    block (mate (i,j) x) i = mate j (block x i) := by
  funext k
  by_cases h : k = j
  · subst k
    simp [block, mate]
  · simp [block, mate, h]

theorem other_block {i k : Slot} (h : k ≠ i) (j : Slot) (x : Word BitPos) :
    block (mate (i,j) x) k = block x k := by
  funext a
  simp [block, mate, h]

theorem base_mate (i j : Slot) (x : Word BitPos) :
    base i (mate (i,j) x) = base i x := by
  funext k
  by_cases h : k = i
  · subst k
    simp [base]
  · simp [base, h, outputs, other_block h]

theorem scale_mate (i j : Slot) (x : Word BitPos) :
    scale i (mate (i,j) x) = scale i x := by
  apply prod_congr rfl
  intro k hk
  rw [other_block (mem_erase.mp hk).1]

theorem price_scale (m a b : ℕ) : price (m * a) (m * b) = m * price a b := by
  apply Nat.cast_injective (R := ℝ)
  rw [price_correct, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, price_correct, J_scale]
  ring

theorem edge_factor (N R t : ℕ) (i j : Slot) (x : Word BitPos) :
    edgeUnits laws price N R t (i,j) x =
      R * price (joint N t i (base i x) (block x i))
        (joint N t i (base i x) (mate j (block x i))) * scale i x := by
  rw [edgeUnits, counts_factor N t i, counts_factor N t i, scale_mate,
    base_mate, mate_block, price_scale]
  ring

/-- The local sum has one orientation for each pair. It is used only
when j is free, so the mate is also a completion. -/
def localPrice (N t : ℕ) (i j : Slot) (y z : Word Slot) : ℕ :=
  if z j = false then price (joint N t i y z) (joint N t i y (mate j z)) else 0

def coefficient (N t : ℕ) (i j : Slot) (y : Word Slot) (a : Cube Slot) : ℕ :=
  ∑ z ∈ words a, localPrice N t i j y z

private def factor (N R t : ℕ) (i j : Slot) (y : Word Slot) (k : Slot) (z : Word Slot) : ℕ :=
  if k = i then R * localPrice N t i j y z else row L (y k) z

/-- Exactly one sibling string is compatible with the physical word. -/
private theorem factor_product (N R t : ℕ) (i j : Slot) {y : Word Slot}
    (hy : y ∈ strings i) (x : Word BitPos) :
    (∏ k, factor N R t i j y k (block x k)) =
      if base i x = y then
        (if x (i,j) = false then edgeUnits laws price N R t (i,j) x else 0)
      else 0 := by
  by_cases h : base i x = y
  · rw [if_pos h, ← h]
    have hs : (∏ k ∈ univ.erase i, factor N R t i j (base i x) k (block x k)) =
        scale i x := by
      apply prod_congr rfl
      intro k hk
      have hki := (mem_erase.mp hk).1
      simp [factor, hki, row, base, outputs]
    rw [← mul_prod_erase _ _ (mem_univ i), hs, factor, if_pos rfl, localPrice, edge_factor]
    change R * (if x (i,j) = false then _ else _) * _ = _
    split <;> simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    have hki : k ≠ i := by
      intro he
      subst k
      exact hk (by simp [base, (mem_filter.mp hy).2])
    apply prod_eq_zero (mem_univ k)
    rw [factor, if_neg hki, row, if_neg]
    simpa [base, hki, outputs] using hk

private theorem factor_sums (N R t : ℕ) (i j : Slot) (y : Word Slot) (c : Cube BitPos) :
    (∏ k, ∑ z ∈ words (block c k), factor N R t i j y k z) =
      R * coefficient N t i j y (block c i) *
        ∏ k ∈ univ.erase i, mass (row L (y k)) (words (block c k)) := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [factor, coefficient, mul_sum]
  · apply prod_congr rfl
    intro k hk
    simp [factor, (mem_erase.mp hk).1, mass]

/-- The uncontracted integer toll is a dot product of local coefficients
and sibling likelihoods. This uses the full-input prior on both endpoints. -/
theorem toll_formula (N R t : ℕ) (i j : Slot) (c : Cube BitPos) (h : c (i,j) = none) :
    toll (edgeUnits laws price N R t) (words c) (i,j) =
      R * ∑ y ∈ strings i, coefficient N t i j y (block c i) *
        ∏ k ∈ univ.erase i, mass (row L (y k)) (words (block c k)) := by
  rw [toll_free _ h, mul_sum]
  have split (x : Word BitPos) :
      (if x (i,j) = false then edgeUnits laws price N R t (i,j) x else 0) =
        ∑ y ∈ strings i, ∏ k, factor N R t i j y k (block x k) := by
    symm
    rw [sum_congr rfl (fun y hy => factor_product N R t i j hy x), sum_ite_eq,
      if_pos (base_mem i x)]
  simp_rw [split]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [rectangle c (factor N R t i j y), factor_sums, mul_assoc]

end Siblings

/-! ## Failure outside the tail symmetry group -/

namespace Counterexample

/-- In ABCD order this row is 1010. -/
def alt : Word Slot
  | none => true
  | some none => false
  | some (some false) => true
  | some (some true) => false

def input : Word BitPos := fun p => if alt p.1 then alt p.2 else !(alt p.2)

def exchange : Equiv.Perm BitPos where
  toFun p := (Equiv.swap none (some none : Slot) p.1, p.2)
  invFun p := (Equiv.swap none (some none : Slot) p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Exchanging the head row and the first tail row reverses the root vote
on a positive-weight input. Both sides have strictly positive on-gate mass. -/
theorem swap_changes_support :
    rootGate input = true ∧ rootGate (rename exchange input) = false ∧
    laws.m₁ input = 53 * 6 ^ 4 ∧ laws.m₁ (rename exchange input) = 0 ∧
    laws.m₀ (rename exchange input) = 53 * 6 ^ 4 := by
  decide

theorem not_invariant : ¬ Invariant laws exchange := by
  intro h
  have hh := h.one input
  obtain ⟨_, _, before, after, _⟩ := swap_changes_support
  rw [before, after] at hh
  contradiction

end Counterexample

end PRLaw

/- Kernel dependency audit. -/
#print axioms PRBell.Table.flip_twice
#print axioms PRLaw.physical_size
#print axioms PRLaw.matches_bound
#print axioms PRLaw.row_total
#print axioms PRLaw.normalizer_V
#print axioms PRLaw.normalizer_L
#print axioms PRLaw.weight_eq
#print axioms PRLaw.gate_support
#print axioms PRLaw.support_iff
#print axioms PRLaw.rootGate_flip
#print axioms PRLaw.weight_flip
#print axioms PRLaw.top_down
#print axioms PRLaw.mass_cube
#print axioms PRLaw.weight_total
#print axioms PRLaw.laws
#print axioms PRLaw.exact_total
#print axioms PRLaw.reflected
#print axioms PRLaw.disjoint
#print axioms PRLaw.zero_example
#print axioms PRLaw.rowProb_sum
#print axioms PRLaw.normalized_top_down
#print axioms PRLaw.probability_sum
#print axioms PRLaw.Invariant.pair
#print axioms PRLaw.Invariant.toll_eq
#print axioms PRLaw.Invariant.range_eq
#print axioms PRLaw.Invariant.cost_eq
#print axioms PRLaw.Invariant.tv_eq
#print axioms PRLaw.rootGate_move
#print axioms PRLaw.invariant
#print axioms PRLaw.state_iff
#print axioms PRLaw.state_range
#print axioms PRLaw.action_eq
#print axioms PRLaw.sorted_rep
#print axioms PRLaw.Reduced.lift
#print axioms PRLaw.recursion_of_reduced
#print axioms PRLaw.Siblings.eight_strings
#print axioms PRLaw.Siblings.edge_factor
#print axioms PRLaw.Siblings.toll_formula
#print axioms PRLaw.Counterexample.swap_changes_support
#print axioms PRLaw.Counterexample.not_invariant
