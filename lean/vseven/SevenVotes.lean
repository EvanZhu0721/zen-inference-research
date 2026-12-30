import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Two classes of voters

A word records the sets of positive signs. The variables of the packing are
indexed by actual destination words, including a fixed zero on the diagonal.
Numbers in the certificates are integers in units of a common denominator.
-/

open Finset
namespace SevenVotes

noncomputable section

abbrev Kind := ℕ × ℕ
abbrev Word (A B : Type) := Finset A × Finset B
abbrev Mass (A B : Type) := Word A B → ℝ

def counts {A B : Type} (x : Word A B) : Kind := (x.1.card, x.2.card)

/-- The two directions are deletion (true) and addition (false). -/
def size (b : Bool) (n k : ℕ) := if b then k else n - k
def gap (b : Bool) (k a : ℕ) := if b then k - a else a - k

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def side (b : Bool) (s : Finset A) := if b then s else sᶜ

def flip (s t : Finset A) (i : A) : ℝ :=
  if i ∈ s then (if i ∈ t then 0 else 1) else (if i ∈ t then 1 else 0)

def Feasible (w : ℝ) (x : Word A B) (u : Mass A B) : Prop :=
  (∀ z, 0 ≤ u z) ∧ u x = 0 ∧
  (∀ i, ∑ z, u z * flip x.1 z.1 i ≤ w) ∧
  (∀ i, ∑ z, u z * flip x.2 z.2 i ≤ w)

theorem card_side (s : Finset A) (b : Bool) :
    (side b s).card = size b (Fintype.card A) s.card := by
  cases b <;> simp [side, size, card_compl]

theorem flip_sum (s t : Finset A) (b : Bool) :
    ∑ i ∈ side b s, flip s t i = (if b then ↑(s \ t).card else ↑(t \ s).card) := by
  cases b
  · have eq : (sᶜ.filter fun i => i ∈ t) = t \ s := by
      ext i
      simp [and_comm]
    calc
      _ = ∑ i ∈ sᶜ, if i ∈ t then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro i hi
        rw [flip, if_neg (mem_compl.mp hi)]
      _ = _ := by rw [sum_boole, eq]; rfl
  · have eq : (s.filter fun i => i ∉ t) = s \ t := by ext i; simp
    calc
      _ = ∑ i ∈ s, if i ∉ t then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro i hi
        change i ∈ s at hi
        by_cases ht : i ∈ t <;> simp [flip, hi, ht]
      _ = _ := by rw [sum_boole, eq]; rfl

/-- Even moves that exchange signs within a class pay for the net change. -/
theorem gap_bound {Z : Type} [Fintype Z] (s : Finset A) (t : Z → Finset A)
    (u : Z → ℝ) {w : ℝ} (hu : ∀ z, 0 ≤ u z)
    (cap : ∀ i, ∑ z, u z * flip s (t z) i ≤ w) (b : Bool) :
    ∑ z, u z * ↑(gap b s.card (t z).card) ≤
      ↑(size b (Fintype.card A) s.card) * w := by
  calc
    _ ≤ ∑ z, u z * ∑ i ∈ side b s, flip s (t z) i := by
      apply sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (hu z)
      rw [flip_sum]
      cases b
      · exact Nat.cast_le.mpr (le_card_sdiff s (t z))
      · exact Nat.cast_le.mpr (le_card_sdiff (t z) s)
    _ = ∑ i ∈ side b s, ∑ z, u z * flip s (t z) i := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _i ∈ side b s, w := sum_le_sum fun i _ => cap i
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_side]

/- To attain a prescribed count use a uniform nested destination in each class. -/

def near (s : Finset A) (a : ℕ) :=
  univ.filter fun t : Finset A => t.card = a ∧ (t ⊆ s ∨ s ⊆ t)

def share (s : Finset A) (a : ℕ) (t : Finset A) : ℝ :=
  if t ∈ near s a then (↑(near s a).card : ℝ)⁻¹ else 0

theorem share_nonneg (s : Finset A) (a : ℕ) (t : Finset A) : 0 ≤ share s a t := by
  unfold share
  split
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

theorem share_total (s : Finset A) {a : ℕ} (ha : a ≤ Fintype.card A) :
    ∑ t, share s a t = 1 := by
  have hn : (near s a).Nonempty := by
    rcases le_total a s.card with h | h
    · obtain ⟨t, ht, he⟩ := exists_subset_card_eq h
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, he, Or.inl ht⟩⟩
    · have hb : Fintype.card A - a ≤ sᶜ.card := by rw [card_compl]; omega
      obtain ⟨t, ht, he⟩ := exists_subset_card_eq hb
      have hs : s ⊆ tᶜ := by
        intro i hi
        exact mem_compl.mpr fun hit => mem_compl.mp (ht hit) hi
      exact ⟨tᶜ, mem_filter.mpr ⟨mem_univ _, by rw [card_compl, he]; omega, Or.inr hs⟩⟩
  have hc : (0 : ℝ) < ↑(near s a).card := Nat.cast_pos.mpr (card_pos.mpr hn)
  unfold share
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    mul_inv_cancel hc.ne']

theorem share_spec {s t : Finset A} {a : ℕ} (h : share s a t ≠ 0) :
    t.card = a ∧ (t ⊆ s ∨ s ⊆ t) := by
  by_cases ht : t ∈ near s a
  · exact (mem_filter.mp ht).2
  · exact (h (if_neg ht)).elim

theorem share_swap (s : Finset A) (a : ℕ) {i j : A} (h : i ∈ s ↔ j ∈ s)
    (t : Finset A) :
    share s a (t.map (Equiv.swap i j).toEmbedding) = share s a t := by
  have hs : s.map (Equiv.swap i j).toEmbedding = s := by
    ext k
    rw [mem_map_equiv, Equiv.symm_swap]
    by_cases hi : k = i
    · simpa [hi] using h.symm
    by_cases hj : k = j
    · simpa [hj] using h
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have ht : t.map (Equiv.swap i j).toEmbedding ∈ near s a ↔ t ∈ near s a := by
    simp only [near, mem_filter, mem_univ, true_and, card_map]
    conv_lhs => rw [← hs, map_subset_map, map_subset_map]
  simp only [share, ht]

theorem equal_load (s : Finset A) (a : ℕ) {i j : A} (h : i ∈ s ↔ j ∈ s) :
    ∑ t, share s a t * flip s t i = ∑ t, share s a t * flip s t j := by
  rw [← (Equiv.swap i j).finsetCongr.sum_comp (fun t => share s a t * flip s t i)]
  apply sum_congr rfl
  intro t _
  change share s a (t.map (Equiv.swap i j).toEmbedding) *
    flip s (t.map (Equiv.swap i j).toEmbedding) i = _
  rw [share_swap s a h]
  simp only [flip, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_left, h]

theorem share_load (s : Finset A) {a : ℕ} (ha : a ≤ Fintype.card A)
    (b : Bool) {i : A} (hi : i ∈ side b s) :
    ↑(size b (Fintype.card A) s.card) * (∑ t, share s a t * flip s t i) =
      ↑(gap b s.card a) := by
  calc
    _ = ∑ j ∈ side b s, ∑ t, share s a t * flip s t j := by
      rw [← card_side, ← nsmul_eq_mul]
      symm
      apply sum_eq_card_nsmul
      intro j hj
      apply equal_load
      cases b <;> simp [side] at hi hj <;> simp [hi, hj]
    _ = ∑ t, share s a t * ↑(gap b s.card a) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [← mul_sum, flip_sum]
      by_cases h : share s a t = 0
      · rw [h, zero_mul, zero_mul]
      obtain ⟨rfl, hsub⟩ := share_spec h
      rcases hsub with hsub | hsub
      · cases b <;> simp [gap, card_sdiff hsub, sdiff_eq_empty_iff_subset.mpr hsub,
          Nat.sub_eq_zero_of_le (card_le_card hsub)]
      · cases b <;> simp [gap, card_sdiff hsub, sdiff_eq_empty_iff_subset.mpr hsub,
          Nat.sub_eq_zero_of_le (card_le_card hsub)]
    _ = _ := by rw [← sum_mul, share_total s ha, one_mul]

/-- An entry specifies a total integer mass and a destination count pair. -/
abbrev Plan := List (ℕ × Kind)

def bill (f : Kind → ℕ) : Plan → ℕ
  | [] => 0
  | (m, z) :: p => m * f z + bill f p

def box (h l : ℕ) (z : Kind) : Prop := z.1 ≤ h ∧ z.2 ≤ l

instance (h l : ℕ) (z : Kind) : Decidable (box h l z) := by unfold box; infer_instance

def legal (h l : ℕ) (r : Kind) (p : Plan) :=
  ∀ e ∈ p, box h l e.2 ∧ e.2 ≠ r

instance (h l : ℕ) (r : Kind) (p : Plan) : Decidable (legal h l r p) := by
  unfold legal
  infer_instance

def atom (x : Word A B) (y : Kind) (z : Word A B) :=
  share x.1 y.1 z.1 * share x.2 y.2 z.2

def realize (x : Word A B) : Plan → Mass A B
  | [] => fun _ => 0
  | (m, y) :: p => fun z => ↑m * atom x y z + realize x p z

theorem atom_counts {x z : Word A B} {y : Kind} (h : atom x y z ≠ 0) :
    counts z = y := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
  exact Prod.ext (share_spec h₁).1 (share_spec h₂).1

theorem atom_total (x : Word A B) {y : Kind}
    (h : box (Fintype.card A) (Fintype.card B) y) :
    ∑ z, atom x y z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [atom, ← mul_sum, share_total _ h.2, mul_one, share_total _ h.1]

theorem realize_nonneg (x : Word A B) (p : Plan) (z : Word A B) : 0 ≤ realize x p z := by
  induction p with
  | nil => exact le_rfl
  | cons e p ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (share_nonneg _ _ _) (share_nonneg _ _ _))) ih

theorem realize_zero (x : Word A B) (p : Plan)
    (hp : legal (Fintype.card A) (Fintype.card B) (counts x) p) :
    realize x p x = 0 := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have hz : atom x e.2 x = 0 := by
      by_contra h
      exact (hp e (List.mem_cons_self ..)).2 (atom_counts h).symm
    simp only [realize, hz, mul_zero, zero_add]
    exact ih fun a ha => hp a (List.mem_cons_of_mem _ ha)

/-- Check a linear functional of the whole packing one atom at a time. -/
theorem moment (x : Word A B) (p : Plan)
    (hp : legal (Fintype.card A) (Fintype.card B) (counts x) p)
    (f : Word A B → ℝ) (g : Kind → ℕ) (c : ℝ)
    (ha : ∀ y, box (Fintype.card A) (Fintype.card B) y →
      c * ∑ z, atom x y z * f z = ↑(g y)) :
    c * ∑ z, realize x p z * f z = ↑(bill g p) := by
  induction p with
  | nil => simp [realize, bill]
  | cons e p ih =>
    specialize ih fun a h => hp a (List.mem_cons_of_mem _ h)
    have he := ha e.2 (hp e (List.mem_cons_self ..)).1
    simp only [realize, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, bill,
      Nat.cast_add, Nat.cast_mul]
    rw [mul_add, mul_left_comm c, he, ih]

theorem realize_bill (x : Word A B) (p : Plan)
    (hp : legal (Fintype.card A) (Fintype.card B) (counts x) p) (g : Kind → ℕ) :
    ∑ z, realize x p z * ↑(g (counts z)) = ↑(bill g p) := by
  rw [← one_mul (∑ z, _)]
  apply moment x p hp
  intro y hy
  rw [one_mul]
  calc
    _ = ∑ z, atom x y z * ↑(g y) := by
      apply sum_congr rfl
      intro z _
      by_cases hz : atom x y z = 0
      · simp [hz]
      rw [atom_counts hz]
    _ = _ := by rw [← sum_mul, atom_total x hy, one_mul]

def changeH (r : Kind) (b : Bool) (z : Kind) := gap b r.1 z.1
def changeL (r : Kind) (b : Bool) (z : Kind) := gap b r.2 z.2

def Fits (h l d : ℕ) (r : Kind) (p : Plan) :=
  legal h l r p ∧ ∀ b : Bool,
    bill (changeH r b) p ≤ size b h r.1 * d ∧
    bill (changeL r b) p ≤ size b l r.2 * d

instance (h l d : ℕ) (r : Kind) (p : Plan) : Decidable (Fits h l d r p) := by
  unfold Fits
  infer_instance

theorem recover_cap {c d : ℕ} {t : ℝ} (hc : 0 < c)
    (h : ↑c * t = (↑(d : ℕ) : ℝ)) {n : ℕ} (hd : d ≤ c * n) : t ≤ ↑n := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hc : (0 : ℝ) < ↑c)
  rw [h, ← Nat.cast_mul]
  exact Nat.cast_le.mpr hd

theorem realize_feasible (x : Word A B) {d : ℕ} {p : Plan}
    (hp : Fits (Fintype.card A) (Fintype.card B) d (counts x) p) :
    Feasible (↑d) x (realize x p) := by
  refine ⟨realize_nonneg x p, realize_zero x p hp.1, ?_, ?_⟩
  · intro i
    let b := decide (i ∈ x.1)
    have hi : i ∈ side b x.1 := by by_cases h : i ∈ x.1 <;> simp [side, b, h]
    have hc := card_pos.mpr (show (side b x.1).Nonempty from ⟨i, hi⟩)
    rw [card_side] at hc
    apply recover_cap hc _ (hp.2 b).1
    apply moment x p hp.1 (fun z => flip x.1 z.1 i) (changeH (counts x) b)
    intro y hy
    rw [Fintype.sum_prod_type]
    simp only [atom, mul_right_comm (share x.1 _ _) (share x.2 _ _), ← mul_sum,
      share_total _ hy.2, mul_one]
    exact share_load x.1 hy.1 b hi
  · intro i
    let b := decide (i ∈ x.2)
    have hi : i ∈ side b x.2 := by by_cases h : i ∈ x.2 <;> simp [side, b, h]
    have hc := card_pos.mpr (show (side b x.2).Nonempty from ⟨i, hi⟩)
    rw [card_side] at hc
    apply recover_cap hc _ (hp.2 b).2
    apply moment x p hp.1 (fun z => flip x.2 z.2 i) (changeL (counts x) b)
    intro y hy
    rw [Fintype.sum_prod_type]
    simp only [atom, mul_assoc, ← mul_sum, ← sum_mul, share_total _ hy.1, one_mul]
    exact share_load x.2 hy.2 b hi

/-- Four prices, in order for heavy deletions, additions, light deletions, additions. -/
structure Prices where
  hd : ℕ
  ha : ℕ
  ld : ℕ
  la : ℕ

def charge (q : Prices) (r z : Kind) :=
  q.hd * changeH r true z + q.ha * changeH r false z +
  q.ld * changeL r true z + q.la * changeL r false z

def cost (h l : ℕ) (q : Prices) (r : Kind) :=
  q.hd * size true h r.1 + q.ha * size false h r.1 +
  q.ld * size true l r.2 + q.la * size false l r.2

/-- A cover indexed just by the count pair still bounds every real packing. -/
theorem cover_bound {w : ℝ} {x : Word A B} {u : Mass A B} (hu : Feasible w x u)
    (q : Prices) (f : Kind → ℕ) (d : ℕ)
    (cover : ∀ z, box (Fintype.card A) (Fintype.card B) z →
      d * f z ≤ charge q (counts x) z) :
    ↑d * (∑ z, u z * ↑(f (counts z))) ≤
      ↑(cost (Fintype.card A) (Fintype.card B) q (counts x)) * w := by
  have h := gap_bound x.1 Prod.fst u hu.1 hu.2.2.1
  have l := gap_bound x.2 Prod.snd u hu.1 hu.2.2.2
  calc
    _ ≤ ∑ z, u z * ↑(charge q (counts x) (counts z)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro z _
      rw [mul_left_comm, ← Nat.cast_mul]
      apply mul_le_mul_of_nonneg_left _ (hu.1 z)
      exact Nat.cast_le.mpr (cover _ ⟨card_le_univ _, card_le_univ _⟩)
    _ ≤ _ := by
      simp only [charge, cost, changeH, changeL, counts, Nat.cast_add, Nat.cast_mul,
        mul_add, sum_add_distrib, mul_left_comm (u _) (↑q.hd : ℝ),
        mul_left_comm (u _) (↑q.ha : ℝ), mul_left_comm (u _) (↑q.ld : ℝ),
        mul_left_comm (u _) (↑q.la : ℝ), ← mul_sum, add_mul, mul_assoc]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (h true) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (h false) (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left (l true) (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left (l false) (Nat.cast_nonneg _))

/- The actual objectives use comparisons of earlier real prices. -/

abbrev Stage := Fin 3

def target (good : Word A B → Bool) (c : Word A B → Stage → ℝ)
    (x : Word A B) (j : Stage) (z : Word A B) : Prop :=
  if j = 0 then good z = false
  else if j = 1 then good z = true ∧ c z 0 < c x 0
  else good z = true ∧ c z 0 = c x 0 ∧ c z 1 < c x 1

open Classical in
def objective (good : Word A B → Bool) (c : Word A B → Stage → ℝ)
    (x : Word A B) (j : Stage) (u : Mass A B) : ℝ :=
  ∑ z, if target good c x j z then u z else 0

/-- The retained face fixes earlier values only. -/
def Face (w : ℝ) (good : Word A B → Bool) (c : Word A B → Stage → ℝ)
    (x : Word A B) (j : Stage) (u : Mass A B) : Prop :=
  Feasible w x u ∧ ∀ i, i < j → objective good c x i u = c x i

def Stops (good : Word A B → Bool) (c : Word A B → Stage → ℝ) (x : Word A B) : Prop :=
  ∀ z, good z = true → c z 0 = c x 0 → c z 1 = c x 1 → c z 2 = c x 2

def Maxima (w : ℝ) (good : Word A B → Bool) (c : Word A B → Stage → ℝ) : Prop :=
  ∀ x, good x = true → ∀ j,
    IsGreatest {v : ℝ | ∃ u, Face w good c x j u ∧ objective good c x j u = v} (c x j)

def Hierarchy (w : ℝ) (good : Word A B → Bool) (c : Word A B → Stage → ℝ) : Prop :=
  Maxima w good c ∧ ∀ x, good x = true → Stops good c x

/-- In these examples the stronger, simultaneous property holds. -/
def Joint (w : ℝ) (good : Word A B → Bool) (c : Word A B → Stage → ℝ) : Prop :=
  ∀ x, good x = true →
    (∃ u, Feasible w x u ∧ ∀ j, objective good c x j u = c x j) ∧
    (∀ u, Feasible w x u → ∀ j, objective good c x j u ≤ c x j) ∧
    Stops good c x

theorem Joint.hierarchy {w : ℝ} {good : Word A B → Bool} {c : Word A B → Stage → ℝ}
    (h : Joint w good c) : Hierarchy w good c := by
  refine ⟨?_, fun x hx => (h x hx).2.2⟩
  intro x hx j
  obtain ⟨⟨u, hu, hv⟩, bound, _⟩ := h x hx
  refine ⟨⟨u, ⟨hu, fun i _ => hv i⟩, hv j⟩, ?_⟩
  rintro _ ⟨v, hface, rfl⟩
  exact bound v hface.1 j

structure Table where
  win : Kind → Bool
  value : Kind → Stage → ℕ
  plan : Kind → Plan
  prices : Kind → Stage → Prices

def mark (t : Table) (r : Kind) (j : Stage) (z : Kind) : ℕ :=
  if j = 0 then (if t.win z = false then 1 else 0)
  else if j = 1 then (if t.win z = true ∧ t.value z 0 < t.value r 0 then 1 else 0)
  else if t.win z = true ∧ t.value z 0 = t.value r 0 ∧
    t.value z 1 < t.value r 1 then 1 else 0

def goodOf (t : Table) (x : Word A B) := t.win (counts x)

def vector (t : Table) (s : ℝ) (x : Word A B) (j : Stage) :=
  s * ↑(t.value (counts x) j)

theorem objective_eq (t : Table) {s : ℝ} (hs : 0 < s) (x : Word A B) (j : Stage)
    (u : Mass A B) :
    objective (goodOf t) (vector t s) x j u =
      ∑ z, u z * ↑(mark t (counts x) j (counts z)) := by
  unfold objective
  apply sum_congr rfl
  intro z _
  simp only [target, vector, goodOf, mul_lt_mul_left hs, mul_right_inj' hs.ne',
    Nat.cast_lt, Nat.cast_inj, mark]
  split_ifs <;> simp_all

def Row (h l d : ℕ) (t : Table) (r : Kind) : Prop :=
  Fits h l d r (t.plan r) ∧
  (∀ j : Stage, bill (mark t r j) (t.plan r) = t.value r j ∧
    cost h l (t.prices r j) r = t.value r j) ∧
  (∀ a : Fin (h+1), ∀ b : Fin (l+1),
    let z : Kind := (a.val, b.val)
    (∀ j : Stage, d * mark t r j z ≤ charge (t.prices r j) r z) ∧
    (t.win z = true → t.value z 0 = t.value r 0 → t.value z 1 = t.value r 1 →
      t.value z 2 = t.value r 2))

instance (h l d : ℕ) (t : Table) (r : Kind) : Decidable (Row h l d t r) := by
  unfold Row
  infer_instance

def Certificate (h l d : ℕ) (t : Table) :=
  ∀ k : Fin (h+1), ∀ m : Fin (l+1),
    t.win (k.val, m.val) = true → Row h l d t (k.val, m.val)

instance (h l d : ℕ) (t : Table) : Decidable (Certificate h l d t) := by
  unfold Certificate
  infer_instance

theorem scale_feasible {w s : ℝ} {x : Word A B} {u : Mass A B}
    (hs : 0 < s) (h : Feasible w x u) :
    Feasible (s * w) x (fun z => s * u z) := by
  refine ⟨fun z => mul_nonneg hs.le (h.1 z), by simp [h.2.1], ?_, ?_⟩
  · intro i
    simp only [mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2.2.1 i) hs.le
  · intro i
    simp only [mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2.2.2 i) hs.le

theorem certified_joint {d : ℕ} (hd : 0 < d) {t : Table}
    (cert : Certificate (Fintype.card A) (Fintype.card B) d t)
    {w : ℝ} (hw : 0 < w) :
    Joint w (goodOf t (A := A) (B := B)) (vector t (w / ↑d)) := by
  intro x hx
  have hd' : (0 : ℝ) < ↑d := Nat.cast_pos.mpr hd
  have hs := div_pos hw hd'
  have row : Row (Fintype.card A) (Fintype.card B) d t (counts x) :=
    cert ⟨_, Nat.lt_succ_of_le (card_le_univ x.1)⟩
      ⟨_, Nat.lt_succ_of_le (card_le_univ x.2)⟩ hx
  refine ⟨⟨fun z => w / ↑d * realize x (t.plan (counts x)) z, ?_, ?_⟩, ?_, ?_⟩
  · have h := scale_feasible hs (realize_feasible x row.1)
    rwa [div_mul_cancel₀ _ hd'.ne'] at h
  · intro j
    rw [objective_eq t hs]
    simp only [mul_assoc, ← mul_sum]
    rw [realize_bill x _ row.1.1 (mark t (counts x) j), (row.2.1 j).1]
    rfl
  · intro u hu j
    rw [objective_eq t hs]
    have h := cover_bound hu (t.prices (counts x) j) (mark t (counts x) j) d
      (fun y hy => (row.2.2 ⟨y.1, Nat.lt_succ_of_le hy.1⟩
        ⟨y.2, Nat.lt_succ_of_le hy.2⟩).1 j)
    rw [(row.2.1 j).2] at h
    apply le_of_mul_le_mul_left _ hd'
    unfold vector
    rw [← mul_assoc, mul_div_cancel₀ _ hd'.ne', mul_comm w]
    exact h
  · intro z hz h₀ h₁
    simp only [vector, mul_right_inj' hs.ne', Nat.cast_inj] at h₀ h₁ ⊢
    exact (row.2.2 ⟨_, Nat.lt_succ_of_le (card_le_univ z.1)⟩
      ⟨_, Nat.lt_succ_of_le (card_le_univ z.2)⟩).2 hz h₀ h₁

/- The common denominator is 12. A row lists one joint packing. Each column
has its own upper certificate, allowed to put price on any of the four groups. -/

def tri {T : Type} (a b c : T) (j : Stage) := if j = 0 then a else if j = 1 then b else c

theorem tri_zero {T : Type} (a b c : T) : tri a b c 0 = a := rfl
theorem tri_one {T : Type} (a b c : T) : tri a b c 1 = b := rfl
theorem tri_two {T : Type} (a b c : T) : tri a b c 2 = c := rfl

def zeroP : Prices := ⟨0,0,0,0⟩

def three : Table where
  win r := decide (2 ≤ r.1)
  value r := match r.1 with
    | 2 => tri 24 12 0
    | 3 => tri 18 0 0
    | _ => tri 0 0 0
  plan r := match r.1 with
    | 2 => [(24,1,0), (12,3,0)]
    | 3 => [(18,1,0)]
    | _ => []
  prices r := match r.1 with
    | 2 => tri ⟨12,0,0,0⟩ ⟨0,12,0,0⟩ zeroP
    | 3 => tri ⟨6,0,0,0⟩ zeroP zeroP
    | _ => tri zeroP zeroP zeroP

theorem three_cert : Certificate 3 0 12 three := by decide

def score (r : Kind) := 3 * r.1 + r.2

def seven : Table where
  win r := decide (8 ≤ score r)
  value r := match r with
    | (2,2) => tri 48 36 0
    | (2,3) => tri 42 24 0
    | (3,0) => tri 36 30 0
    | (3,1) => tri 36 36 12
    | (3,2) => tri 30 24 0
    | (3,3) => tri 27 12 0
    | (4,0) | (4,1) | (4,2) => tri 24 12 0
    | (4,3) => tri 22 0 0
    | _ => tri 0 0 0
  plan r := match r with
    | (2,2) => [(24,1,2), (24,2,1), (24,3,2), (12,2,3)]
    | (2,3) => [(24,1,3), (18,2,1), (24,3,3)]
    | (3,0) => [(36,2,0), (12,4,0), (18,3,2)]
    | (3,1) => [(36,2,1), (12,4,1), (24,3,2), (12,3,0)]
    | (3,2) => [(6,1,2), (24,2,1), (12,4,2), (12,3,3)]
    | (3,3) => [(9,1,3), (18,2,1), (12,4,3)]
    | (4,0) => [(24,2,0), (12,4,3)]
    | (4,1) | (4,2) => [(24,2,1), (12,4,3)]
    | (4,3) => [(4,1,3), (18,2,1)]
    | _ => []
  prices r := match r with
    | (2,2) => tri ⟨12,0,12,0⟩ ⟨0,12,0,12⟩ zeroP
    | (2,3) => tri ⟨12,0,6,0⟩ ⟨0,12,0,0⟩ zeroP
    | (3,0) => tri ⟨12,0,0,0⟩ ⟨0,12,0,6⟩ zeroP
    | (3,1) => tri ⟨12,0,0,0⟩ ⟨0,12,0,12⟩ ⟨0,0,12,0⟩
    | (3,2) => tri ⟨6,0,6,0⟩ ⟨0,12,0,12⟩ zeroP
    | (3,3) => tri ⟨6,0,3,0⟩ ⟨0,12,0,0⟩ zeroP
    | (4,0) => tri ⟨6,0,0,0⟩ ⟨0,0,0,4⟩ zeroP
    | (4,1) => tri ⟨6,0,0,0⟩ ⟨0,0,0,6⟩ zeroP
    | (4,2) => tri ⟨6,0,0,0⟩ ⟨0,0,0,12⟩ zeroP
    | (4,3) => tri ⟨4,0,2,0⟩ zeroP zeroP
    | _ => tri zeroP zeroP zeroP

theorem seven_cert : Certificate 4 3 12 seven := by decide

abbrev ThreeWord := Word (Fin 3) (Fin 0)
abbrev SevenWord := Word (Fin 4) (Fin 3)

theorem three_joint {w : ℝ} (hw : 0 < w) :
    Joint w (goodOf three : ThreeWord → Bool) (vector three (w / 12)) := by
  have h : Certificate (Fintype.card (Fin 3)) (Fintype.card (Fin 0)) 12 three := by
    simpa only [Fintype.card_fin] using three_cert
  simpa only [Nat.cast_ofNat] using certified_joint (by decide : 0 < 12) h hw

theorem seven_joint {w : ℝ} (hw : 0 < w) :
    Joint w (goodOf seven : SevenWord → Bool) (vector seven (w / 12)) := by
  have h : Certificate (Fintype.card (Fin 4)) (Fintype.card (Fin 3)) 12 seven := by
    simpa only [Fintype.card_fin] using seven_cert
  simpa only [Nat.cast_ofNat] using certified_joint (by decide : 0 < 12) h hw

theorem three_hierarchy {w : ℝ} (hw : 0 < w) :
    Hierarchy w (goodOf three : ThreeWord → Bool) (vector three (w / 12)) :=
  (three_joint hw).hierarchy

theorem seven_hierarchy {w : ℝ} (hw : 0 < w) :
    Hierarchy w (goodOf seven : SevenWord → Bool) (vector seven (w / 12)) :=
  (seven_joint hw).hierarchy

/- Connect the support to the two product laws before averaging any prices. -/

def blockLaw (b : ℝ) (s : Finset A) :=
  ∏ i, if i ∈ s then (1 + b) / 2 else (1 - b) / 2

def law (a b : ℝ) (x : Word A B) := blockLaw a x.1 * blockLaw b x.2

def residual (a b : ℝ) (x : Word A B) :=
  law a b x - min (law a b x) (law (-a) (-b) x)

def support (a b : ℝ) (x : Word A B) : Bool := decide (0 < residual a b x)

def bias (a : ℕ) : ℝ := (↑a - 1) / (↑a + 1)

theorem block_fraction (p q : ℕ) (hp : 0 < p + q) (s : Finset A) :
    blockLaw ((↑p - ↑q) / (↑p + ↑q)) s =
      (↑(p ^ s.card * q ^ (Fintype.card A - s.card) : ℕ) : ℝ) /
        ↑((p + q) ^ Fintype.card A : ℕ) := by
  have hn : (↑p : ℝ) + ↑q ≠ 0 := by
    rw [← Nat.cast_add]
    exact (Nat.cast_pos.mpr hp).ne'
  have hp' : (1 + ((↑p : ℝ) - ↑q) / (↑p + ↑q)) / 2 = ↑p / (↑p + ↑q) := by
    rw [← mul_div_cancel₀ (1 : ℝ) hn, ← mul_div_assoc, ← add_div, div_right_comm]
    congr 1
    ring
  have hq' : (1 - ((↑p : ℝ) - ↑q) / (↑p + ↑q)) / 2 = ↑q / (↑p + ↑q) := by
    rw [← mul_div_cancel₀ (1 : ℝ) hn, ← mul_div_assoc, div_sub_div_same, div_right_comm]
    congr 1
    ring
  have he : (univ.filter fun i => i ∉ s) = sᶜ := by ext; simp
  unfold blockLaw
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, he, card_compl,
    hp', hq', div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le (card_le_univ s)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add]

theorem block_plus (p : ℕ) (s : Finset A) :
    blockLaw (bias p) s = ↑(p ^ s.card : ℕ) / ↑((p+1) ^ Fintype.card A : ℕ) := by
  simpa [bias] using block_fraction p 1 (by omega) s

theorem block_minus (p : ℕ) (s : Finset A) :
    blockLaw (-bias p) s =
      ↑(p ^ (Fintype.card A - s.card) : ℕ) / ↑((p+1) ^ Fintype.card A : ℕ) := by
  have he : -bias p = ((↑(1 : ℕ) : ℝ) - ↑p) / (↑(1 : ℕ) + ↑p) := by
    rw [bias, ← neg_div, neg_sub, Nat.cast_one, add_comm (1 : ℝ)]
  rw [he, block_fraction 1 p (by omega), one_pow, one_mul, add_comm 1 p]

def den (h l p q : ℕ) := (p+1)^h * (q+1)^l

/-- Natural subtraction implements precisely the positive part. -/
def excess (h l p q : ℕ) (r : Kind) :=
  p^r.1 * q^r.2 - p^(h-r.1) * q^(l-r.2)

theorem den_pos (h l p q : ℕ) : (0 : ℝ) < ↑(den h l p q) :=
  Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos p)) (Nat.pow_pos (Nat.succ_pos q)))

theorem residual_fraction (p q : ℕ) (x : Word A B) :
    residual (bias p) (bias q) x =
      ↑(excess (Fintype.card A) (Fintype.card B) p q (counts x)) /
      ↑(den (Fintype.card A) (Fintype.card B) p q) := by
  have step (a b : ℕ) {d : ℝ} (hd : 0 < d) :
      ↑a / d - min (↑a / d) (↑b / d) = ↑(a-b : ℕ) / d := by
    rw [min_div_div_right hd.le, div_sub_div_same, ← Nat.cast_min,
      ← Nat.cast_sub (min_le_left a b)]
    congr 2
    omega
  unfold residual law
  rw [block_plus, block_plus, block_minus, block_minus, div_mul_div_comm,
    div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  exact step _ _ (den_pos ..)

theorem support_counts (p q : ℕ) (x : Word A B) :
    support (bias p) (bias q) x =
      decide (0 < excess (Fintype.card A) (Fintype.card B) p q (counts x)) := by
  unfold support
  rw [residual_fraction]
  simp only [lt_div_iff (den_pos ..), zero_mul, Nat.cast_pos]

theorem bias_three : bias 3 = 1/2 := by norm_num [bias]
theorem bias_heavy : bias 8 = 7/9 := by norm_num [bias]
theorem bias_light : bias 2 = 1/3 := by norm_num [bias]

theorem three_support :
    (support (1/2) (1/2) : ThreeWord → Bool) = goodOf three := by
  have h : ∀ k : Fin 4, ∀ m : Fin 1,
      decide (0 < excess 3 0 3 3 (k.val, m.val)) = three.win (k.val, m.val) := by decide
  funext x
  rw [← bias_three, support_counts, Fintype.card_fin, Fintype.card_fin]
  have hk := card_le_univ x.1
  have hm := card_le_univ x.2
  rw [Fintype.card_fin] at hk hm
  exact h ⟨_, Nat.lt_succ_of_le hk⟩ ⟨_, Nat.lt_succ_of_le hm⟩

theorem seven_support :
    (support (7/9) (1/3) : SevenWord → Bool) = goodOf seven := by
  have h : ∀ k : Fin 5, ∀ m : Fin 4,
      decide (0 < excess 4 3 8 2 (k.val, m.val)) = seven.win (k.val, m.val) := by decide
  funext x
  rw [← bias_heavy, ← bias_light, support_counts, Fintype.card_fin, Fintype.card_fin]
  have hk := card_le_univ x.1
  have hm := card_le_univ x.2
  rw [Fintype.card_fin] at hk hm
  exact h ⟨_, Nat.lt_succ_of_le hk⟩ ⟨_, Nat.lt_succ_of_le hm⟩

/- Count words in each cell by a powerset identity, including zero residuals. -/

def total (h l : ℕ) (f : Kind → ℕ) : ℕ :=
  ∑ k ∈ range (h+1), h.choose k *
    ∑ m ∈ range (l+1), l.choose m * f (k,m)

theorem count_block (C : Type) [Fintype C] (f : ℕ → ℕ) :
    ∑ s : Finset C, f s.card =
      ∑ k ∈ range (Fintype.card C + 1), (Fintype.card C).choose k * f k := by
  rw [← powerset_univ, sum_powerset (univ : Finset C) (fun t => f t.card)]
  simp only [sum_powersetCard, card_univ, smul_eq_mul]

theorem count_words (A B : Type) [Fintype A] [Fintype B] (f : Kind → ℕ) :
    ∑ x : Word A B, f (counts x) = total (Fintype.card A) (Fintype.card B) f := by
  rw [Fintype.sum_prod_type]
  simp only [counts]
  rw [count_block A (fun k => ∑ s : Finset B, f (k, s.card))]
  apply sum_congr rfl
  intro k _
  rw [count_block B (fun m => f (k,m))]

def tau (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (a b : ℝ) := ∑ x : Word A B, residual a b x

def coefficient (a b : ℝ) (c : Word A B → Stage → ℝ) (j : Stage) :=
  ∑ x, residual a b x * c x j

theorem tau_eq (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p q : ℕ) :
    tau A B (bias p) (bias q) =
      ↑(total (Fintype.card A) (Fintype.card B)
        (excess (Fintype.card A) (Fintype.card B) p q)) /
      ↑(den (Fintype.card A) (Fintype.card B) p q) := by
  unfold tau
  simp only [residual_fraction, ← sum_div, ← Nat.cast_sum, count_words A B]

def numerator (h l p q : ℕ) (t : Table) (j : Stage) :=
  total h l (fun r => excess h l p q r * t.value r j)

theorem coefficient_eq (p q : ℕ) (t : Table) (s : ℝ) (j : Stage) :
    coefficient (bias p) (bias q) (vector t s (A := A) (B := B)) j =
      ↑(numerator (Fintype.card A) (Fintype.card B) p q t j) /
        ↑(den (Fintype.card A) (Fintype.card B) p q) * s := by
  unfold coefficient numerator
  rw [← count_words A B (fun r => excess _ _ p q r * t.value r j), Nat.cast_sum,
    sum_div, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [residual_fraction, vector, Nat.cast_mul]
  ring

theorem three_tau : tau (Fin 3) (Fin 0) (1/2) (1/2) = 11/16 := by
  have tot : total 3 0 (excess 3 0 3 3) = 44 := by decide
  rw [← bias_three, tau_eq, Fintype.card_fin, Fintype.card_fin, tot]
  norm_num [den]

theorem seven_tau : tau (Fin 4) (Fin 3) (7/9) (1/3) = 56663/59049 := by
  have tot : total 4 3 (excess 4 3 8 2) = 169989 := by decide
  rw [← bias_heavy, ← bias_light, tau_eq, Fintype.card_fin, Fintype.card_fin, tot]
  norm_num [den]

theorem three_coefficients (w : ℝ) :
    coefficient (1/2) (1/2) (vector three (w/12) : ThreeWord → Stage → ℝ) =
      tri (w * (75/64)) (w * (9/32)) 0 := by
  have nums : ∀ j, numerator 3 0 3 3 three j = tri 900 216 0 j := by decide
  funext j
  rw [← bias_three, coefficient_eq, Fintype.card_fin, Fintype.card_fin, nums]
  unfold tri
  split_ifs <;> norm_num [den] <;> ring

theorem seven_coefficients (w : ℝ) :
    coefficient (7/9) (1/3) (vector seven (w/12) : SevenWord → Stage → ℝ) =
      tri (w * (2238797/1062882)) (w * (195398/177147)) (w * (3968/59049)) := by
  have nums : ∀ j, numerator 4 3 8 2 seven j = tri 4477594 2344776 142848 j := by decide
  funext j
  rw [← bias_heavy, ← bias_light, coefficient_eq, Fintype.card_fin, Fintype.card_fin, nums]
  unfold tri
  split_ifs <;> norm_num [den] <;> ring

/- Successive maximization fixes the prices even if the optimizers differ. -/

theorem objective_congr {good : Word A B → Bool} {c e : Word A B → Stage → ℝ}
    {x : Word A B} (hx : good x = true) (j : Stage)
    (h : ∀ i, i < j → ∀ y, good y = true → c y i = e y i) (u : Mass A B) :
    objective good c x j u = objective good e x j u := by
  classical
  unfold objective
  apply sum_congr rfl
  intro z _
  have ht : target good c x j z ↔ target good e x j z := by
    have h0 : ∀ k : Stage, k ≠ 0 → 0 < k := by decide
    have h1 : ∀ k : Stage, k ≠ 0 → k ≠ 1 → 1 < k := by decide
    unfold target
    split_ifs with hj hk
    · rfl
    · by_cases hz : good z = true
      · rw [h 0 (h0 j hj) x hx, h 0 (h0 j hj) z hz]
      · simp [hz]
    · by_cases hz : good z = true
      · rw [h 0 (h0 j hj) x hx, h 0 (h0 j hj) z hz,
          h 1 (h1 j hj hk) x hx, h 1 (h1 j hj hk) z hz]
      · simp [hz]
  exact if_congr ht rfl rfl

theorem Maxima.unique {w : ℝ} {good : Word A B → Bool} {c e : Word A B → Stage → ℝ}
    (hc : Maxima w good c) (he : Maxima w good e) (j : Stage) :
    ∀ x, good x = true → c x j = e x j := by
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    intro x hx
    have face (u : Mass A B) : Face w good c x j u ↔ Face w good e x j u := by
      unfold Face
      apply and_congr_right
      intro _
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      rw [objective_congr hx i (fun k hk => ih k (lt_trans hk hi)), ih i hi x hx]
    apply (hc x hx j).unique
    simp only [face, objective_congr hx j ih]
    exact he x hx j

theorem Maxima.coefficients {a b w : ℝ} {c e : Word A B → Stage → ℝ}
    (hc : Maxima w (support a b) c) (he : Maxima w (support a b) e) :
    coefficient a b c = coefficient a b e := by
  funext j
  unfold coefficient
  apply sum_congr rfl
  intro x _
  by_cases hx : 0 < residual a b x
  · rw [hc.unique he j x (decide_eq_true hx)]
  · have hz : residual a b x = 0 :=
      le_antisymm (not_lt.mp hx) (sub_nonneg.mpr (min_le_left _ _))
    simp [hz]

theorem three_prices {w : ℝ} (hw : 0 < w) :
    Hierarchy w (support (1/2) (1/2) : ThreeWord → Bool) (vector three (w/12)) := by
  rw [three_support]
  exact three_hierarchy hw

theorem seven_prices {w : ℝ} (hw : 0 < w) :
    Hierarchy w (support (7/9) (1/3) : SevenWord → Bool) (vector seven (w/12)) := by
  rw [seven_support]
  exact seven_hierarchy hw

theorem seven_split {w : ℝ} (hw : 0 < w) {c : SevenWord → Stage → ℝ}
    (hc : Maxima w (support (7/9) (1/3)) c) (x : SevenWord) :
    (counts x = (3,0) → c x = tri (3*w) (5*w/2) 0) ∧
    (counts x = (3,1) → c x = tri (3*w) (3*w) w) := by
  have eq (hx : goodOf seven x = true) (j : Stage) :
      c x j = w/12 * ↑(seven.value (counts x) j) :=
    hc.unique (seven_prices hw).1 j x (seven_support.symm ▸ hx)
  constructor
  · intro hx
    funext j
    rw [eq (by rw [goodOf, hx]; rfl), hx]
    simp only [seven, tri]
    split_ifs <;> norm_num <;> ring
  · intro hx
    funext j
    rw [eq (by rw [goodOf, hx]; rfl), hx]
    simp only [seven, tri]
    split_ifs <;> norm_num <;> ring

theorem seven_point {w : ℝ} (hw : 0 < w) {c : SevenWord → Stage → ℝ}
    (hc : Maxima w (support (7/9) (1/3)) c) (x : SevenWord) :
    residual (7/9) (1/3) x * c x 2 =
      if counts x = (3,1) then (992/177147) * w else 0 := by
  split_ifs with hx
  · rw [(seven_split hw hc x).2 hx, ← bias_heavy, ← bias_light, residual_fraction,
      Fintype.card_fin, Fintype.card_fin, hx]
    rw [tri_two]
    norm_num [excess, den]
  · by_cases hz : 0 < residual (7/9) (1/3) x
    · have h : ∀ k : Fin 5, ∀ m : Fin 4, (k.val, m.val) ≠ (3,1) →
          seven.value (k.val, m.val) 2 = 0 := by decide
      have hk := card_le_univ x.1
      have hm := card_le_univ x.2
      rw [Fintype.card_fin] at hk hm
      have hv : seven.value (counts x) 2 = 0 :=
        h ⟨_, Nat.lt_succ_of_le hk⟩ ⟨_, Nat.lt_succ_of_le hm⟩ hx
      rw [hc.unique (seven_prices hw).1 2 x (decide_eq_true hz), vector,
        hv, Nat.cast_zero, mul_zero, mul_zero]
    · have he : residual (7/9) (1/3) x = 0 :=
        le_antisymm (not_lt.mp hz) (sub_nonneg.mpr (min_le_left _ _))
      rw [he, zero_mul]

open Classical in
theorem seven_twelve {w : ℝ} (hw : 0 < w) {c : SevenWord → Stage → ℝ}
    (hc : Maxima w (support (7/9) (1/3)) c) :
    (univ.filter fun x => 0 < residual (7/9) (1/3) x * c x 2).card = 12 := by
  have h : (0 : ℝ) < 992/177147 * w := mul_pos (by norm_num) hw
  have he (x : SevenWord) :
      (if 0 < residual (7/9) (1/3) x * c x 2 then 1 else 0 : ℕ) =
      if counts x = (3,1) then 1 else 0 := by
    rw [seven_point hw hc]
    split_ifs <;> simp_all
  have hn : total 4 3 (fun r => if r = (3,1) then 1 else 0) = 12 := by decide
  rw [card_filter]
  simp only [he]
  rw [count_words (Fin 4) (Fin 3) (fun r => if r = (3,1) then 1 else 0),
    Fintype.card_fin, Fintype.card_fin, hn]

theorem seven_positive {w : ℝ} (hw : 0 < w) {c : SevenWord → Stage → ℝ}
    (hc : Maxima w (support (7/9) (1/3)) c) :
    coefficient (7/9) (1/3) c 2 = w * (3968/59049) ∧ 0 < coefficient (7/9) (1/3) c 2 := by
  rw [hc.coefficients (seven_prices hw).1, seven_coefficients]
  change w * (3968/59049) = w * (3968/59049) ∧ 0 < w * (3968/59049)
  exact ⟨rfl, mul_pos hw (by norm_num)⟩

/-- The algebraic main term of (17), with arbitrary real scale arguments. -/
def weightedPrice (a b : ℝ) (c : Word A B → Stage → ℝ) (L₀ L₁ L₂ : ℝ) :=
  ∑ x, residual a b x * (c x 0 * L₀ + c x 1 * L₁ + c x 2 * L₂)

theorem weighted_eq (a b : ℝ) (c : Word A B → Stage → ℝ) (L₀ L₁ L₂ : ℝ) :
    weightedPrice a b c L₀ L₁ L₂ =
      coefficient a b c 0 * L₀ + coefficient a b c 1 * L₁ + coefficient a b c 2 * L₂ := by
  simp only [weightedPrice, coefficient, mul_add, sum_add_distrib, sum_mul, mul_assoc]

def channel (lam : ℝ) := 1 / (lam * Real.log ((1+lam)/(1-lam)))

theorem channel_half : channel (1/2) = 2 / Real.log 3 := by
  have h : ((1 : ℝ) + 1/2) / (1 - 1/2) = 3 := by norm_num
  rw [channel, h]
  ring

theorem channel_half_pos : 0 < channel (1/2) := by
  rw [channel_half]
  exact div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem three_main (L₀ L₁ L₂ : ℝ) :
    tau (Fin 3) (Fin 0) (1/2) (1/2) = 11/16 ∧
    ∃ c : ThreeWord → Stage → ℝ, Hierarchy (channel (1/2)) (support (1/2) (1/2)) c ∧
      weightedPrice (1/2) (1/2) c L₀ L₁ L₂ =
        (2 / Real.log 3) * (75/64 * L₀ + 9/32 * L₁) := by
  refine ⟨three_tau, _, three_prices channel_half_pos, ?_⟩
  rw [weighted_eq, three_coefficients, channel_half]
  rw [tri_zero, tri_one, tri_two]
  ring

theorem seven_main {w : ℝ} (hw : 0 < w) (L₀ L₁ L₂ : ℝ) :
    tau (Fin 4) (Fin 3) (7/9) (1/3) = 56663/59049 ∧
    ∃ c : SevenWord → Stage → ℝ, Hierarchy w (support (7/9) (1/3)) c ∧
      weightedPrice (7/9) (1/3) c L₀ L₁ L₂ =
        w * (2238797/1062882 * L₀ + 195398/177147 * L₁ + 3968/59049 * L₂) ∧
      0 < coefficient (7/9) (1/3) c 2 := by
  refine ⟨seven_tau, _, seven_prices hw, ?_, (seven_positive hw (seven_prices hw).1).2⟩
  rw [weighted_eq, seven_coefficients]
  rw [tri_zero, tri_one, tri_two]
  ring

/-- The two rows of the three-vote table, including the per-word residual. -/
theorem three_cells {w : ℝ} (hw : 0 < w) {c : ThreeWord → Stage → ℝ}
    (hc : Maxima w (support (1/2) (1/2)) c) (x : ThreeWord) :
    (x.1.card = 2 → residual (1/2) (1/2) x = 6/64 ∧ c x = tri (2*w) w 0) ∧
    (x.1.card = 3 → residual (1/2) (1/2) x = 26/64 ∧ c x = tri (3*w/2) 0 0) := by
  have eq (hx : goodOf three x = true) (j : Stage) :
      c x j = w/12 * ↑(three.value (counts x) j) :=
    hc.unique (three_prices hw).1 j x (three_support.symm ▸ hx)
  have hm := card_le_univ x.2
  rw [Fintype.card_fin] at hm
  have hl : x.2.card = 0 := Nat.eq_zero_of_le_zero hm
  constructor <;> intro hx <;> constructor
  · rw [← bias_three, residual_fraction, Fintype.card_fin, Fintype.card_fin]
    norm_num [counts, hx, hl, excess, den]
  · funext j
    rw [eq (by rw [goodOf, counts, hx, hl]; rfl)]
    simp only [three, counts, hx, tri]
    split_ifs <;> norm_num
    ring
  · rw [← bias_three, residual_fraction, Fintype.card_fin, Fintype.card_fin]
    norm_num [counts, hx, hl, excess, den]
  · funext j
    rw [eq (by rw [goodOf, counts, hx, hl]; rfl)]
    simp only [three, counts, hx, tri]
    split_ifs <;> norm_num
    ring

/-- At (3,1) the last target includes *every* heavy triple with no light.
Only one of those four words preserves the heavy votes of the root. -/
theorem seven_third_target {w : ℝ} (hw : 0 < w) {c : SevenWord → Stage → ℝ}
    (hc : Maxima w (support (7/9) (1/3)) c) {x : SevenWord} (hx : counts x = (3,1))
    (z : SevenWord) : target (support (7/9) (1/3)) c x 2 z ↔ counts z = (3,0) := by
  have hs : 0 < w / 12 := div_pos hw (by norm_num)
  have ht : ∀ k : Fin 5, ∀ m : Fin 4,
      (seven.win (k.val, m.val) = true ∧
       seven.value (k.val, m.val) 0 = seven.value (3,1) 0 ∧
       seven.value (k.val, m.val) 1 < seven.value (3,1) 1) ↔
      (k.val, m.val) = (3,0) := by decide
  have hk := card_le_univ z.1
  have hm := card_le_univ z.2
  rw [Fintype.card_fin] at hk hm
  have hh := ht ⟨_, Nat.lt_succ_of_le hk⟩ ⟨_, Nat.lt_succ_of_le hm⟩
  have gx : support (7/9) (1/3) x = true := by rw [seven_support, goodOf, hx]; rfl
  change (support (7/9) (1/3) z = true ∧ c z 0 = c x 0 ∧ c z 1 < c x 1) ↔ _
  by_cases gz : support (7/9) (1/3) z = true
  · have eq := hc.unique (seven_prices hw).1
    rw [eq 0 z gz, eq 0 x gx, eq 1 z gz, eq 1 x gx, seven_support]
    simp only [vector, hx, mul_right_inj' hs.ne', Nat.cast_inj, mul_lt_mul_left hs,
      Nat.cast_lt]
    exact hh
  · rw [seven_support] at gz
    rw [seven_support]
    exact iff_of_false (fun h => gz h.1) (fun h => gz (hh.mpr h).1)

open Classical in
theorem seven_four_targets {w : ℝ} (hw : 0 < w) {c : SevenWord → Stage → ℝ}
    (hc : Maxima w (support (7/9) (1/3)) c) {x : SevenWord} (hx : counts x = (3,1)) :
    (univ.filter (target (support (7/9) (1/3)) c x 2)).card = 4 := by
  have hn : total 4 3 (fun r => if r = (3,0) then 1 else 0) = 4 := by decide
  have he : (univ.filter (target (support (7/9) (1/3)) c x 2)) =
      (univ.filter fun z : SevenWord => counts z = (3,0)) := by
    ext z
    simp only [mem_filter, seven_third_target hw hc hx]
  rw [he, card_filter, count_words (Fin 4) (Fin 3) (fun r => if r = (3,0) then 1 else 0),
    Fintype.card_fin, Fintype.card_fin, hn]

/-- Equality in the unit cover on the first positive block saturates its
coordinates and excludes good destinations deleting any of them. -/
theorem tight_primary {w : ℝ} {x : Word A B} {u : Mass A B} (hu : Feasible w x u)
    {good : Word A B → Bool} {c : Word A B → Stage → ℝ}
    (wins : ∀ z : Word A B, x.1 ⊆ z.1 → good z = true)
    (opt : objective good c x 0 u = ↑x.1.card * w) :
    (∀ i ∈ x.1, ∑ z, u z * flip x.1 z.1 i = w) ∧
    (∀ z, good z = true → ¬ x.1 ⊆ z.1 → u z = 0) := by
  classical
  let pay (z : Word A B) := if target good c x 0 z then u z else 0
  let debit (z : Word A B) := u z * ↑(x.1 \ z.1).card
  let load (i : A) := ∑ z, u z * flip x.1 z.1 i
  have pos (z : Word A B) (h : ¬ x.1 ⊆ z.1) : (0 : ℝ) < ↑(x.1 \ z.1).card :=
    Nat.cast_pos.mpr (card_pos.mpr (sdiff_nonempty.mpr h))
  have hp (z : Word A B) (_ : z ∈ univ) : pay z ≤ debit z := by
    dsimp only [pay, debit]
    split_ifs with hz
    · have h : ¬ x.1 ⊆ z.1 := by
        intro hs
        have hf : good z = false := hz
        rw [wins z hs] at hf
        contradiction
      have hn := card_pos.mpr (sdiff_nonempty.mpr h)
      exact le_mul_of_one_le_right (hu.1 z) (by exact_mod_cast hn)
    · exact mul_nonneg (hu.1 z) (Nat.cast_nonneg _)
  have bridge : ∑ z, debit z = ∑ i ∈ x.1, load i := by
    dsimp only [load]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [← mul_sum]
    have he : ∑ i ∈ x.1, flip x.1 z.1 i = ↑(x.1 \ z.1).card := flip_sum _ _ true
    rw [he]
  have cap (i : A) (_ : i ∈ x.1) : load i ≤ w := hu.2.2.1 i
  have he : ∑ z, pay z = ∑ _i ∈ x.1, w := by
    rw [sum_const, nsmul_eq_mul]
    exact opt
  have tight : ∑ z, pay z = ∑ z, debit z := by
    apply le_antisymm (sum_le_sum hp)
    rw [bridge, he]
    exact sum_le_sum cap
  constructor
  · apply (sum_eq_sum_iff_of_le cap).mp
    exact bridge.symm.trans (tight.symm.trans he)
  · intro z hz hs
    have h := (sum_eq_sum_iff_of_le hp).mp tight z (mem_univ _)
    have hnot : ¬ target good c x 0 z := by simp [target, hz]
    dsimp only [pay, debit] at h
    rw [if_neg hnot] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (pos z hs).ne'

theorem seven_saturation {w : ℝ} (hw : 0 < w) {c : SevenWord → Stage → ℝ}
    (hc : Maxima w (support (7/9) (1/3)) c) {x : SevenWord} (hx : counts x = (3,1))
    {u : SevenWord → ℝ} (hu : Feasible w x u)
    (opt : objective (support (7/9) (1/3)) c x 0 u = c x 0) :
    (∀ i ∈ x.1, ∑ z, u z * flip x.1 z.1 i = w) ∧
    (∀ z, support (7/9) (1/3) z = true → ¬ x.1 ⊆ z.1 → u z = 0) := by
  have hk : x.1.card = 3 := congrArg Prod.fst hx
  apply tight_primary (c := c) hu
  · intro z hs
    have h := card_le_card hs
    rw [seven_support, goodOf]
    change decide (8 ≤ 3 * z.1.card + z.2.card) = true
    exact decide_eq_true (by omega)
  · rw [opt, (seven_split hw hc x).2 hx, tri_zero, hk]
    norm_num

/-- On the entire retained face, the last objective is a single variable. -/
theorem seven_last_move {w : ℝ} (hw : 0 < w) {c : SevenWord → Stage → ℝ}
    (hc : Maxima w (support (7/9) (1/3)) c) {x : SevenWord} (hx : counts x = (3,1))
    {u : SevenWord → ℝ} (hu : Face w (support (7/9) (1/3)) c x 2 u) :
    objective (support (7/9) (1/3)) c x 2 u = u (x.1, ∅) := by
  classical
  have hz := (seven_saturation hw hc hx hu.1 (hu.2 0 (by decide))).2
  have hk : x.1.card = 3 := congrArg Prod.fst hx
  unfold objective
  rw [sum_eq_single_of_mem (x.1, ∅) (mem_univ _)]
  · exact if_pos ((seven_third_target hw hc hx _).mpr (by simp [counts, hk]))
  · intro z _ hne
    split_ifs with ht
    · have he := (seven_third_target hw hc hx z).mp ht
      have h₁ : z.1.card = 3 := congrArg Prod.fst he
      have h₂ : z.2.card = 0 := congrArg Prod.snd he
      have hg : support (7/9) (1/3) z = true := by rw [seven_support, goodOf, he]; rfl
      apply hz z hg
      intro hs
      exact hne (Prod.ext (eq_of_subset_of_card_le hs (by omega)).symm (card_eq_zero.mp h₂))
    · rfl

/-- For a joint witness, maximizing a weighted sum is exact for *all*
nonnegative scales. No separation of scales is required in this LP. -/
theorem Joint.priced {w : ℝ} {good : Word A B → Bool} {c : Word A B → Stage → ℝ}
    (h : Joint w good c) {x : Word A B} (hx : good x = true)
    (L : Stage → ℝ) (hL : ∀ j, 0 ≤ L j) :
    IsGreatest {v : ℝ | ∃ u, Feasible w x u ∧
      ∑ j, objective good c x j u * L j = v} (∑ j, c x j * L j) := by
  obtain ⟨⟨u, hu, he⟩, hb, _⟩ := h x hx
  refine ⟨⟨u, hu, by simp only [he]⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb v hv j) (hL j)

/- Removing the last nonzero term leaves an unbounded error in the
weighted LP price itself as the slack decreases to zero. -/

open Filter Topology

def firstLog (ε : ℝ) := Real.log (1/ε)

def logPrice (a b : ℝ) (c : Word A B → Stage → ℝ) (ε : ℝ) :=
  weightedPrice a b c (firstLog ε) (Real.log (firstLog ε))
    (Real.log (Real.log (firstLog ε)))

theorem firstLog_limit : Tendsto firstLog (𝓝[>] 0) atTop := by
  unfold firstLog
  simp only [one_div]
  exact Real.tendsto_log_atTop.comp tendsto_inv_zero_atTop

theorem three_omission {c : ThreeWord → Stage → ℝ}
    (hc : Maxima (channel (1/2)) (support (1/2) (1/2)) c) :
    Tendsto (fun ε => logPrice (1/2) (1/2) c ε -
      (2 / Real.log 3) * (75/64 * firstLog ε)) (𝓝[>] 0) atTop := by
  have hp : 0 < channel (1/2) * (9/32) := mul_pos channel_half_pos (by norm_num)
  have ht := (Real.tendsto_log_atTop.comp firstLog_limit).const_mul_atTop hp
  apply ht.congr'
  apply eventually_of_forall
  intro ε
  simp only [Function.comp_apply, logPrice, weighted_eq, hc.coefficients
    (three_prices channel_half_pos).1, three_coefficients, tri_zero, tri_one, tri_two,
    channel_half]
  ring

theorem seven_omission {w : ℝ} (hw : 0 < w) {c : SevenWord → Stage → ℝ}
    (hc : Maxima w (support (7/9) (1/3)) c) :
    Tendsto (fun ε => logPrice (7/9) (1/3) c ε -
      w * (2238797/1062882 * firstLog ε + 195398/177147 * Real.log (firstLog ε)))
      (𝓝[>] 0) atTop := by
  have hp : 0 < w * (3968/59049) := mul_pos hw (by norm_num)
  have ht := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp firstLog_limit)).const_mul_atTop hp
  apply ht.congr'
  apply eventually_of_forall
  intro ε
  simp only [Function.comp_apply, logPrice, weighted_eq, hc.coefficients (seven_prices hw).1,
    seven_coefficients, tri_zero, tri_one, tri_two]
  ring

#print axioms three_omission
#print axioms seven_omission
#print axioms certified_joint
#print axioms Joint.priced
#print axioms Maxima.unique
#print axioms three_main
#print axioms three_cells
#print axioms seven_main
#print axioms seven_split
#print axioms seven_four_targets
#print axioms seven_saturation
#print axioms seven_last_move
#print axioms seven_twelve
#print axioms seven_positive

end
end SevenVotes
