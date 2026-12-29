import Mathlib.Topology.Instances.Real
import Mathlib.Data.Fintype.BigOperators

/-!
# Lifting the height of a support

Local programs of vanishing.md §2 and the block construction of §6.
Start with Cube.lift_prices for the distinguished points, Cube.lift_height
for the entire good set, and Cube.one_bit_lift for a single new coordinate.
All orders, including zero tails, are indexed from zero.
-/

noncomputable section
open scoped Classical BigOperators
open Set
namespace LiftSupport

/-! Finite binary cubes, in arbitrary coordinates. A packing is indexed by
all points. The unused column at the centre is pinned to zero. -/

structure Cube where
  X : Type
  I : Type
  [finX : Fintype X]
  [finI : Fintype I]
  bit : X → I → Bool
  bij : Function.Bijective bit
  w : I → ℝ
  pos : ∀ i, 0 < w i
  good : Set X

attribute [instance] Cube.finX Cube.finI

def mass {X : Type} [Fintype X] (S : Set X) (u : X → ℝ) : ℝ :=
  ∑ z, if z ∈ S then u z else 0

section Sums
variable {X J : Type} [Fintype X] [Fintype J] {u : X → ℝ} {S T : Set X}

theorem continuous_mass (S : Set X) : Continuous (mass S) := by
  unfold mass
  apply continuous_finset_sum
  intro z _
  by_cases hz : z ∈ S
  · simp only [if_pos hz]
    exact continuous_apply z
  · simp only [if_neg hz]
    exact continuous_const

theorem mass_nonneg (hu : ∀ z, 0 ≤ u z) (S : Set X) : 0 ≤ mass S u :=
  Finset.sum_nonneg fun z _ => ite_nonneg (hu z) le_rfl

theorem mass_mono (hu : ∀ z, 0 ≤ u z) (h : S ⊆ T) : mass S u ≤ mass T u := by
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : z ∈ S
  · rw [if_pos hz, if_pos (h hz)]
  · rw [if_neg hz]
    exact ite_nonneg (hu z) le_rfl

theorem mass_insert (hz : z ∉ S) (u : X → ℝ) :
    mass (insert z S) u = u z + mass S u := by
  unfold mass
  conv => rhs; lhs; rw [← Fintype.sum_ite_eq' z u]
  rw [← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro y
  by_cases hy : y = z
  · subst y
    simp [hz]
  · simp [hy]

/-- Each selected column pays at least once, even if several rows hit it. -/
theorem mass_cover (hu : ∀ z, 0 ≤ u z) (R : J → Set X)
    (h : ∀ z ∈ S, ∃ i, z ∈ R i) : mass S u ≤ ∑ i, mass (R i) u := by
  unfold mass
  rw [Finset.sum_comm (s := (Finset.univ : Finset J))]
  apply Finset.sum_le_sum
  intro z _
  have hn : ∀ i ∈ (Finset.univ : Finset J), 0 ≤ if z ∈ R i then u z else 0 :=
    fun _ _ => ite_nonneg (hu z) le_rfl
  by_cases hz : z ∈ S
  · obtain ⟨i, hi⟩ := h z hz
    rw [if_pos hz]
    simpa only [if_pos hi] using Finset.single_le_sum hn (Finset.mem_univ i)
  · rw [if_neg hz]
    exact Finset.sum_nonneg hn

/-- A weighted family of columns. Coincident destinations add their masses. -/
def scatter (f : J → X) (a : J → ℝ) (z : X) : ℝ :=
  ∑ j, if z = f j then a j else 0

theorem scatter_nonneg (f : J → X) {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) (z : X) :
    0 ≤ scatter f a z :=
  Finset.sum_nonneg fun j _ => ite_nonneg (ha j) le_rfl

theorem mass_scatter (f : J → X) (a : J → ℝ) (S : Set X) :
    mass S (scatter f a) = ∑ j, if f j ∈ S then a j else 0 := by
  unfold mass scatter
  have splitSum (z : X) : (if z ∈ S then ∑ j, if z = f j then a j else 0 else 0) =
      ∑ j, if z ∈ S then (if z = f j then a j else 0) else 0 := by
    by_cases hz : z ∈ S <;> simp [hz]
  simp only [splitSum]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro j
  rw [Finset.sum_eq_single_of_mem (f j) (Finset.mem_univ _)]
  · simp
  · intro z _ hz
    simp [hz]

theorem mass_add (S : Set X) (u v : X → ℝ) :
    mass S (u + v) = mass S u + mass S v := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro z
  by_cases hz : z ∈ S <;> simp [hz]

end Sums

namespace Cube
variable (C : Cube)

def opposite : Cube := { C with good := C.goodᶜ }

def total : ℝ := ∑ i, C.w i

def row (x : C.X) (i : C.I) : Set C.X := {z | C.bit z i ≠ C.bit x i}

def feasible (x : C.X) : Set (C.X → ℝ) :=
  {u | (∀ z, 0 ≤ u z) ∧ u x = 0 ∧ ∀ i, mass (C.row x i) u ≤ C.w i}

theorem hit {x z : C.X} (h : z ≠ x) : ∃ i, z ∈ C.row x i := by
  by_contra hn
  exact h (C.bij.injective (funext fun i => by
    by_contra hi
    exact hn ⟨i, hi⟩))

theorem cost_bound {x : C.X} {u : C.X → ℝ} (hu : u ∈ C.feasible x)
    {S : Set C.X} (hx : x ∉ S) : mass S u ≤ C.total := by
  apply (mass_cover hu.1 (C.row x) ?_).trans (Finset.sum_le_sum fun i _ => hu.2.2 i)
  intro z hz
  exact C.hit (fun e => hx (e ▸ hz))

theorem feasible_compact (x : C.X) : IsCompact (C.feasible x) := by
  apply (isCompact_Icc (a := (0 : C.X → ℝ)) (b := fun _ => C.total)).of_isClosed_subset
  · have h₁ : IsClosed {u : C.X → ℝ | ∀ z, 0 ≤ u z} := by
      rw [show {u : C.X → ℝ | ∀ z, 0 ≤ u z} = ⋂ z, {u : C.X → ℝ | 0 ≤ u z} by ext; simp]
      exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)
    have h₂ : IsClosed {u : C.X → ℝ | ∀ i, mass (C.row x i) u ≤ C.w i} := by
      rw [show {u : C.X → ℝ | ∀ i, mass (C.row x i) u ≤ C.w i} =
          ⋂ i, {u : C.X → ℝ | mass (C.row x i) u ≤ C.w i} by ext; simp]
      exact isClosed_iInter fun i => isClosed_le (continuous_mass _) continuous_const
    exact h₁.inter ((isClosed_eq (continuous_apply x) continuous_const).inter h₂)
  · intro u hu
    refine ⟨hu.1, fun z => ?_⟩
    by_cases hz : z = x
    · subst z
      change u x ≤ C.total
      rw [hu.2.1]
      exact Finset.sum_nonneg fun i _ => (C.pos i).le
    · have h := cost_bound (C := C) hu (S := {z}) (by simpa using Ne.symm hz)
      simpa [mass] using h

theorem feasible_nonempty (x : C.X) : (C.feasible x).Nonempty := by
  refine ⟨0, fun _ => le_rfl, rfl, fun i => ?_⟩
  simpa [mass] using (C.pos i).le

/-! At the start of round k, ties and the face record rounds strictly below k.
The next target uses the current optimum at every good point. -/

structure Stage (X : Type) where
  face : X → Set (X → ℝ)
  target : X → Set X
  tied : X → X → Prop

def Stage.value {X : Type} [Fintype X] (s : Stage X) (x : X) : ℝ :=
  sSup (mass (s.target x) '' s.face x)

def advance (s : Stage C.X) : Stage C.X where
  face x := s.face x ∩ {u | mass (s.target x) u = s.value x}
  target x := {z | z ∈ C.good ∧ s.tied x z ∧ s.value z < s.value x}
  tied x z := s.tied x z ∧ s.value z = s.value x

def stage : ℕ → Stage C.X
  | 0 => ⟨C.feasible, fun _ => C.goodᶜ, fun _ _ => True⟩
  | k + 1 => C.advance (stage k)

def price (k : ℕ) (x : C.X) : ℝ := (C.stage k).value x
def face (k : ℕ) (x : C.X) := (C.stage k).face x
def target (k : ℕ) (x : C.X) := (C.stage k).target x
def tied (k : ℕ) (x z : C.X) := (C.stage k).tied x z

theorem face_zero (x : C.X) : C.face 0 x = C.feasible x := rfl
theorem target_zero (x : C.X) : C.target 0 x = C.goodᶜ := rfl
theorem tied_zero (x z : C.X) : C.tied 0 x z := trivial

theorem face_succ (k : ℕ) (x : C.X) (u : C.X → ℝ) :
    u ∈ C.face (k+1) x ↔ u ∈ C.face k x ∧ mass (C.target k x) u = C.price k x :=
  Iff.rfl

theorem target_succ (k : ℕ) (x z : C.X) :
    z ∈ C.target (k+1) x ↔ z ∈ C.good ∧ C.tied k x z ∧ C.price k z < C.price k x :=
  Iff.rfl

theorem tied_succ (k : ℕ) (x z : C.X) :
    C.tied (k+1) x z ↔ C.tied k x z ∧ C.price k z = C.price k x := Iff.rfl

theorem tied_iff (k : ℕ) (x z : C.X) :
    C.tied k x z ↔ ∀ j < k, C.price j z = C.price j x := by
  induction k with
  | zero => exact iff_of_true trivial (by simp)
  | succ k ih => rw [tied_succ, ih, Nat.forall_lt_succ]

theorem face_iff (k : ℕ) (x : C.X) (u : C.X → ℝ) :
    u ∈ C.face k x ↔
      u ∈ C.feasible x ∧ ∀ j < k, mass (C.target j x) u = C.price j x := by
  induction k with
  | zero => simp [face_zero]
  | succ k ih => rw [face_succ, ih, Nat.forall_lt_succ, and_assoc]

theorem face_subset {k l : ℕ} (h : k ≤ l) (x : C.X) : C.face l x ⊆ C.face k x := by
  induction l, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ l _ ih => exact fun u hu => ih (((C.face_succ l x u).mp hu).1)

theorem feasible_of_face {k : ℕ} {x : C.X} {u : C.X → ℝ} (hu : u ∈ C.face k x) :
    u ∈ C.feasible x := C.face_subset (Nat.zero_le k) x hu

theorem face_compact (k : ℕ) (x : C.X) : IsCompact (C.face k x) := by
  induction k with
  | zero => exact C.feasible_compact x
  | succ k ih =>
    exact ih.inter_right (isClosed_eq (continuous_mass (C.target k x)) continuous_const)

private theorem attained_of_nonempty (k : ℕ) (x : C.X) (hn : (C.face k x).Nonempty) :
    IsGreatest (mass (C.target k x) '' C.face k x) (C.price k x) := by
  obtain ⟨u, hu, hm⟩ := (C.face_compact k x).exists_isMaxOn hn
    (continuous_mass (C.target k x)).continuousOn
  have h : IsGreatest (mass (C.target k x) '' C.face k x) (mass (C.target k x) u) :=
    ⟨⟨u, hu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hm hv⟩
  exact (show C.price k x = _ from h.csSup_eq).symm ▸ h

theorem attained (k : ℕ) (x : C.X) :
    IsGreatest (mass (C.target k x) '' C.face k x) (C.price k x) := by
  induction k with
  | zero => exact C.attained_of_nonempty 0 x (C.feasible_nonempty x)
  | succ k ih =>
    obtain ⟨u, hu, he⟩ := ih.1
    exact C.attained_of_nonempty (k+1) x ⟨u, (C.face_succ k x u).mpr ⟨hu, he⟩⟩

theorem optimizer (k : ℕ) (x : C.X) :
    ∃ u ∈ C.face k x, mass (C.target k x) u = C.price k x := (C.attained k x).1

theorem le_price {k : ℕ} {x : C.X} {u : C.X → ℝ} (hu : u ∈ C.face k x) :
    mass (C.target k x) u ≤ C.price k x := (C.attained k x).2 ⟨u, hu, rfl⟩

theorem price_nonneg (k : ℕ) (x : C.X) : 0 ≤ C.price k x := by
  obtain ⟨u, hu, he⟩ := C.optimizer k x
  rw [← he]
  exact mass_nonneg (C.feasible_of_face hu).1 _

theorem primary_le_total {x : C.X} (hx : x ∈ C.good) : C.price 0 x ≤ C.total := by
  obtain ⟨u, hu, he⟩ := C.optimizer 0 x
  rw [← he]
  exact cost_bound (C := C) (C.feasible_of_face hu) (fun h => h hx)

theorem later_zero {x : C.X} {k : ℕ} (h : C.price k x = 0) :
    C.price (k+1) x = 0 := by
  have e : C.target (k+1) x = ∅ := by
    ext z
    rw [C.target_succ, h]
    simp [not_lt_of_ge (C.price_nonneg k z)]
  obtain ⟨u, _, hu⟩ := C.optimizer (k+1) x
  rw [← hu, e]
  simp [mass]

def Depth (x : C.X) (d : ℕ) : Prop := ∀ k, 0 < C.price k x ↔ k < d

end Cube

/-! A block has its own coordinates. The old cube can itself be a lift. -/

structure Block where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  w : J → ℝ
  pos : ∀ j, 0 < w j

attribute [instance] Block.fin Block.ne

namespace Block
variable (B : Block)

abbrev Word := B.J → Bool
def ones : B.Word := fun _ => true
def single (j : B.J) : B.Word := fun k => if j = k then false else true
def total : ℝ := ∑ j, B.w j

theorem total_pos : 0 < B.total := by
  obtain ⟨j⟩ := B.ne
  exact Finset.sum_pos' (fun k _ => (B.pos k).le) ⟨j, Finset.mem_univ _, B.pos j⟩

theorem single_ne (j : B.J) : B.single j ≠ B.ones := by
  intro h
  have := congrFun h j
  simp [single, ones] at this

theorem some_bit {t : B.Word} (ht : t ≠ B.ones) : ∃ j, t j ≠ B.ones j := by
  by_contra h
  exact ht (funext fun j => by by_contra hj; exact h ⟨j, hj⟩)

def top {X : Type} (x : X) : B.Word × X := (B.ones, x)

end Block

namespace Cube
variable (C : Cube) (B : Block)

/-- No quotient of the lifted columns. Both the old and new coordinates are visible. -/
def lift : Cube where
  X := B.Word × C.X
  I := B.J ⊕ C.I
  bit z := Sum.elim z.1 (C.bit z.2)
  bij := by
    constructor
    · intro x y h
      exact Prod.ext (funext fun j => congrFun h (.inl j))
        (C.bij.injective (funext fun i => congrFun h (.inr i)))
    · intro f
      obtain ⟨x, hx⟩ := C.bij.surjective (fun i => f (.inr i))
      refine ⟨(fun j => f (.inl j), x), funext ?_⟩
      rintro (j | i)
      · rfl
      · exact congrFun hx i
  w := Sum.elim B.w C.w
  pos := by rintro (j | i); exact B.pos j; exact C.pos i
  good := {z | z.1 = B.ones ∨ z.2 ∉ C.good}

theorem lift_total : (C.lift B).total = B.total + C.total :=
  Fintype.sum_sum_type (Sum.elim B.w C.w)

theorem lift_size : Fintype.card (C.lift B).I = Fintype.card B.J + Fintype.card C.I :=
  Fintype.card_sum

theorem top_good (x : C.X) : B.top x ∈ (C.lift B).good := Or.inl rfl

theorem bad_iff (t : B.Word) (y : C.X) :
    (t, y) ∈ (C.lift B).goodᶜ ↔ t ≠ B.ones ∧ y ∈ C.good := by
  change ¬(t = B.ones ∨ y ∉ C.good) ↔ _
  simp

/-- The exact strict hypothesis in terms of the opposite support's primary LP. -/
def Heavy : Prop := ∀ y ∉ C.good, C.opposite.price 0 y < B.total

theorem heavy_of_total (h : C.total < B.total) : C.Heavy B := by
  intro y hy
  exact lt_of_le_of_lt (C.opposite.primary_le_total hy) h

end Cube

namespace Block
variable (B : Block) {X : Type} [Fintype X]

def slice (v : B.Word × X → ℝ) (y : X) := v (B.top y)

def extend (x : X) (u : X → ℝ) : B.Word × X → ℝ :=
  scatter (fun j => (B.single j, x)) B.w + scatter B.top u

theorem mass_extend (x : X) (u : X → ℝ) (S : Set (B.Word × X)) :
    mass S (B.extend x u) =
      (∑ j, if (B.single j, x) ∈ S then B.w j else 0) + mass (B.top ⁻¹' S) u := by
  rw [extend, mass_add, mass_scatter, mass_scatter]
  rfl

theorem slice_extend (x : X) (u : X → ℝ) : B.slice (B.extend x u) = u := by
  ext y
  have hn (j : B.J) : B.ones ≠ B.single j := (B.single_ne j).symm
  simp [slice, extend, top, scatter, hn]

theorem slice_le {v : B.Word × X → ℝ} (hv : ∀ z, 0 ≤ v z) (S : Set (B.Word × X)) :
    mass (B.top ⁻¹' S) (B.slice v) ≤ mass S v := by
  unfold mass
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_le_sum
  intro y _
  exact Finset.single_le_sum
    (f := fun t => if (t, y) ∈ S then v (t, y) else 0)
    (fun t _ => ite_nonneg (hv _) le_rfl) (Finset.mem_univ B.ones)

/-- Sum over the new bits, then erase the old centre. -/
def project (x : X) (v : B.Word × X → ℝ) (y : X) :=
  if y = x then 0 else ∑ t, v (t, y)

theorem mass_project (x : X) (v : B.Word × X → ℝ) {S : Set X} (hx : x ∉ S) :
    mass S (B.project x v) = mass (Prod.snd ⁻¹' S) v := by
  unfold mass
  rw [Fintype.sum_prod_type_right]
  apply Fintype.sum_congr
  intro y
  by_cases hy : y ∈ S
  · have hyx : y ≠ x := fun e => hx (e ▸ hy)
    simp [project, hy, hyx]
  · simp [hy]

end Block

namespace Cube
variable (C : Cube) (B : Block)

/-! A connection to fractional covers with unit demand. Weak duality alone
is enough for a user who supplies a strict cover on each old bad point. -/

def Covers (x : C.X) (p : C.I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ z ∉ C.good, 1 ≤ ∑ i, if z ∈ C.row x i then p i else 0

def cost (p : C.I → ℝ) : ℝ := ∑ i, p i * C.w i

theorem cover_bound {x : C.X} {p : C.I → ℝ} (hp : C.Covers x p) :
    C.price 0 x ≤ C.cost p := by
  obtain ⟨u,hu,he⟩ := C.optimizer 0 x
  rw [← he, target_zero]
  calc
    mass C.goodᶜ u ≤ ∑ i, p i * mass (C.row x i) u := by
      unfold mass
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset C.I))]
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : z ∈ C.goodᶜ
      · rw [if_pos hz]
        have hh := mul_le_mul_of_nonneg_right (hp.2 z hz) (hu.1 z)
        simpa only [one_mul, Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero] using hh
      · rw [if_neg hz]
        exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (hp.1 i) (ite_nonneg (hu.1 z) le_rfl)
    _ ≤ C.cost p := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hu.2.2 i) (hp.1 i)

theorem heavy_of_covers (h : ∀ y ∉ C.good, ∃ p,
    C.opposite.Covers y p ∧ C.opposite.cost p < B.total) : C.Heavy B := by
  intro y hy
  obtain ⟨_, hp, hc⟩ := h y hy
  exact lt_of_le_of_lt (C.opposite.cover_bound hp) hc

/-! Two ways of forgetting new coordinates. Taking a slice can only reduce
old loads. Summing the fibres preserves them exactly. -/

theorem slice_feasible {x : C.X} {v : B.Word × C.X → ℝ}
    (hv : v ∈ (C.lift B).feasible (B.top x)) :
    B.slice v ∈ C.feasible x := by
  refine ⟨fun _ => hv.1 _, hv.2.1, fun i => ?_⟩
  exact (B.slice_le hv.1 ((C.lift B).row (B.top x) (.inr i))).trans (hv.2.2 (.inr i))

theorem project_feasible {x : C.X} {t : B.Word} {v : B.Word × C.X → ℝ}
    (hv : v ∈ (C.lift B).feasible (t, x)) :
    B.project x v ∈ C.feasible x := by
  refine ⟨fun y => ?_, by simp [Block.project], fun i => ?_⟩
  · exact ite_nonneg le_rfl (Finset.sum_nonneg fun _ _ => hv.1 _)
  · rw [B.mass_project x v (show x ∉ C.row x i from fun e => e rfl)]
    exact hv.2.2 (.inr i)

theorem extend_feasible {x : C.X} {u : C.X → ℝ} (hu : u ∈ C.feasible x) :
    B.extend x u ∈ (C.lift B).feasible (B.top x) := by
  refine ⟨fun z => add_nonneg (scatter_nonneg _ (fun j => (B.pos j).le) z)
    (scatter_nonneg _ hu.1 z), ?_, ?_⟩
  · exact (congrFun (B.slice_extend x u) x).trans hu.2.1
  rintro (j | i)
  · rw [B.mass_extend]
    have h (k : B.J) : (B.single k, x) ∈ (C.lift B).row (B.top x) (.inl j) ↔ k = j := by
      change B.single k j ≠ B.ones j ↔ _
      simp [Block.single, Block.ones]
    have h' : B.top ⁻¹' (C.lift B).row (B.top x) (.inl j) = (∅ : Set C.X) := by
      ext y
      exact iff_of_false (fun e => e rfl) (fun e => e)
    rw [h']
    simp [h, mass]
    exact le_rfl
  · rw [B.mass_extend]
    have h (k : B.J) : (B.single k, x) ∉ (C.lift B).row (B.top x) (.inr i) :=
      fun e => e rfl
    simp only [h, if_false, Finset.sum_const_zero, zero_add]
    exact hu.2.2 i

theorem extend_primary {x : C.X} (hx : x ∈ C.good) (u : C.X → ℝ) :
    mass (C.lift B).goodᶜ (B.extend x u) = B.total := by
  rw [B.mass_extend]
  have he : B.top ⁻¹' (C.lift B).goodᶜ = (∅ : Set C.X) := by
    ext y
    simp [C.top_good B y]
  simp [he, C.bad_iff, hx, B.single_ne, mass, Block.total]

/-- An upper bound on every objective supported off the all-ones slice. -/
theorem off_bound {x : C.X} {v : B.Word × C.X → ℝ}
    (hv : v ∈ (C.lift B).feasible (B.top x)) {S : Set (B.Word × C.X)}
    (h : ∀ z ∈ S, z.1 ≠ B.ones) :
    mass S v ≤ ∑ j, mass ((C.lift B).row (B.top x) (.inl j)) v := by
  apply mass_cover hv.1
  exact fun z hz => B.some_bit (h z hz)

theorem new_bound {x : C.X} {v : B.Word × C.X → ℝ}
    (hv : v ∈ (C.lift B).feasible (B.top x)) :
    (∑ j, mass ((C.lift B).row (B.top x) (.inl j)) v) ≤ B.total :=
  Finset.sum_le_sum fun j _ => hv.2.2 (.inl j)

theorem primary_top {x : C.X} (hx : x ∈ C.good) :
    (C.lift B).price 0 (B.top x) = B.total := by
  apply le_antisymm
  · obtain ⟨v, hv, he⟩ := (C.lift B).optimizer 0 (B.top x)
    rw [← he, target_zero]
    exact (C.off_bound B hv (fun ⟨t,y⟩ hz => ((C.bad_iff B t y).mp hz).1)).trans
      (C.new_bound B hv)
  · obtain ⟨u, hu⟩ := C.feasible_nonempty x
    rw [← C.extend_primary B hx u]
    exact (C.lift B).le_price (k := 0) (C.extend_feasible B hu)

/-- Equality of the sums forces equality in every new capacity constraint. -/
theorem saturated {x : C.X} (hx : x ∈ C.good) {v : B.Word × C.X → ℝ}
    (hv : v ∈ (C.lift B).face 1 (B.top x)) (j : B.J) :
    mass ((C.lift B).row (B.top x) (.inl j)) v = B.w j := by
  obtain ⟨hf, he⟩ := ((C.lift B).face_succ 0 _ _).mp hv
  rw [target_zero, C.primary_top B hx] at he
  have hb := off_bound (C := C) (B := B) hf (S := (C.lift B).goodᶜ)
    (fun ⟨t,y⟩ hz => ((C.bad_iff B t y).mp hz).1)
  have heq := le_antisymm (C.new_bound B hf) (he.symm.le.trans hb)
  exact (Finset.sum_eq_sum_iff_of_le (fun k _ => hf.2.2 (.inl k))).mp heq j
    (Finset.mem_univ j)

/-- Any additional good column off the slice would overfill the block. -/
theorem off_zero {x : C.X} (hx : x ∈ C.good) {v : B.Word × C.X → ℝ}
    (hv : v ∈ (C.lift B).face 1 (B.top x)) {z : B.Word × C.X}
    (hz : z ∈ (C.lift B).good) (ht : z.1 ≠ B.ones) : v z = 0 := by
  obtain ⟨hf, he⟩ := ((C.lift B).face_succ 0 _ _).mp hv
  rw [target_zero, C.primary_top B hx] at he
  have hb : mass (insert z (C.lift B).goodᶜ) v ≤ B.total := by
    apply le_trans _ (C.new_bound B hf)
    apply C.off_bound B hf
    rintro ⟨t,y⟩ (e | h)
    · exact e.symm ▸ ht
    · exact ((C.bad_iff B t y).mp h).1
  rw [mass_insert (show z ∉ (C.lift B).goodᶜ from fun h => h hz), he] at hb
  exact le_antisymm (le_of_add_le_add_right (hb.trans_eq (zero_add B.total).symm)) (hf.1 z)

/-- Even a centre with all new bits set is cheap when its old part is bad. -/
theorem primary_outside_le {x : C.X} (hx : x ∉ C.good) (t : B.Word) :
    (C.lift B).price 0 (t, x) ≤ C.opposite.price 0 x := by
  obtain ⟨v, hv, he⟩ := (C.lift B).optimizer 0 (t, x)
  have hp : B.project x v ∈ C.opposite.face 0 x := C.project_feasible B hv
  have hm := C.opposite.le_price hp
  have et : C.opposite.target 0 x = C.good := compl_compl C.good
  rw [et, B.mass_project x v hx] at hm
  rw [← he, target_zero]
  exact (mass_mono (T := Prod.snd ⁻¹' C.good) hv.1 (fun ⟨s,y⟩ h => ((C.bad_iff B s y).mp h).2)).trans hm

theorem primary_outside_lt (h : C.Heavy B) {x : C.X} (hx : x ∉ C.good) (t : B.Word) :
    (C.lift B).price 0 (t, x) < B.total :=
  lt_of_le_of_lt (C.primary_outside_le B hx t) (h x hx)

/-! Alignment of the successive programs. The induction invariant describes
sets, never optimal values. The two value inequalities use actual optimizers. -/

theorem first_target (h : C.Heavy B) {x : C.X} (hx : x ∈ C.good)
    (t : B.Word) (y : C.X) :
    (t,y) ∈ (C.lift B).target 1 (B.top x) ↔ y ∉ C.good := by
  rw [(C.lift B).target_succ 0 (B.top x) (t,y), C.primary_top B hx]
  constructor
  · rintro ⟨hg, _, hlt⟩ hy
    have ht : t = B.ones := hg.resolve_right (not_not.mpr hy)
    subst t
    exact (C.primary_top B hy).not_lt hlt
  · intro hy
    exact ⟨Or.inr hy, trivial, C.primary_outside_lt B h hy t⟩

structure Aligned (k : ℕ) : Prop where
  ties : ∀ x ∈ C.good, ∀ z ∈ (C.lift B).good,
    (C.lift B).tied (k+1) (B.top x) z ↔
      z.1 = B.ones ∧ z.2 ∈ C.good ∧ C.tied k x z.2
  trace : ∀ x ∈ C.good, B.top ⁻¹' (C.lift B).target (k+1) (B.top x) = C.target k x
  faces : ∀ x ∈ C.good, ∀ v,
    v ∈ (C.lift B).face (k+1) (B.top x) ↔
    v ∈ (C.lift B).face 1 (B.top x) ∧ B.slice v ∈ C.face k x

theorem aligned_zero (h : C.Heavy B) : C.Aligned B 0 := by
  constructor
  · rintro x hx ⟨t,y⟩ hg
    rw [tied_succ, C.primary_top B hx]
    constructor
    · rintro ⟨_, he⟩
      have hy : y ∈ C.good := by
        by_contra hn
        exact he.not_lt (C.primary_outside_lt B h hn t)
      exact ⟨hg.resolve_right (not_not.mpr hy), hy, trivial⟩
    · rintro ⟨ht, hy, _⟩
      change t = B.ones at ht
      subst t
      exact ⟨trivial, C.primary_top B hy⟩
  · intro x hx
    ext y
    exact C.first_target B h hx B.ones y
  · intro x _ v
    exact ⟨fun hv => ⟨hv, C.slice_feasible B ((C.lift B).feasible_of_face hv)⟩, And.left⟩

theorem extend_first {x : C.X} (hx : x ∈ C.good) {u : C.X → ℝ} (hu : u ∈ C.feasible x) :
    B.extend x u ∈ (C.lift B).face 1 (B.top x) := by
  rw [(C.lift B).face_succ 0 (B.top x) (B.extend x u), target_zero, C.primary_top B hx]
  exact ⟨C.extend_feasible B hu, C.extend_primary B hx u⟩

namespace Aligned
variable {C : Cube} {B : Block} {k : ℕ} (a : C.Aligned B k)

/-- Valid on the entire *first* maximizing face, even if later rounds reject v. -/
theorem objective {x : C.X} (hx : x ∈ C.good) {v : B.Word × C.X → ℝ}
    (hv : v ∈ (C.lift B).face 1 (B.top x)) :
    mass ((C.lift B).target (k+1) (B.top x)) v = mass (C.target k x) (B.slice v) := by
  rw [← a.trace x hx]
  unfold mass
  erw [Fintype.sum_prod_type_right (α₁ := B.Word) (α₂ := C.X)]
  apply Fintype.sum_congr
  intro y
  rw [Finset.sum_eq_single_of_mem B.ones (Finset.mem_univ _)]
  · rfl
  · intro t _ ht
    by_cases hz : (t,y) ∈ (C.lift B).target (k+1) (B.top x)
    · rw [if_pos hz]
      exact C.off_zero B hx hv (((C.lift B).target_succ k _ _).mp hz).1 ht
    · exact if_neg hz

theorem extend {x : C.X} (hx : x ∈ C.good) {u : C.X → ℝ} (hu : u ∈ C.face k x) :
    B.extend x u ∈ (C.lift B).face (k+1) (B.top x) := by
  rw [a.faces x hx, B.slice_extend]
  exact ⟨C.extend_first B hx (C.feasible_of_face hu), hu⟩

theorem price {x : C.X} (hx : x ∈ C.good) :
    (C.lift B).price (k+1) (B.top x) = C.price k x := by
  apply le_antisymm
  · obtain ⟨v, hv, he⟩ := (C.lift B).optimizer (k+1) (B.top x)
    obtain ⟨hf, hs⟩ := (a.faces x hx v).mp hv
    rw [← he, a.objective hx hf]
    exact C.le_price hs
  · obtain ⟨u, hu, he⟩ := C.optimizer k x
    have hle := (C.lift B).le_price (a.extend hx hu)
    rw [a.objective hx (C.extend_first B hx (C.feasible_of_face hu)),
      B.slice_extend, he] at hle
    exact hle

theorem later_target {x : C.X} (hx : x ∈ C.good) (t : B.Word) (y : C.X) :
    (t,y) ∈ (C.lift B).target (k+2) (B.top x) ↔
      t = B.ones ∧ y ∈ C.target (k+1) x := by
  rw [(C.lift B).target_succ (k+1) (B.top x) (t,y), C.target_succ k x y, a.price hx]
  constructor
  · rintro ⟨hg, ht, hl⟩
    obtain ⟨he, hy, ho⟩ := (a.ties x hx _ hg).mp ht
    change t = B.ones at he
    subst t
    exact ⟨rfl, hy, ho, (a.price hy).symm.trans_lt hl⟩
  · rintro ⟨rfl, hy, ht, hl⟩
    have hg := C.top_good B y
    exact ⟨hg, (a.ties x hx _ hg).mpr ⟨rfl, hy, ht⟩, (a.price hy).trans_lt hl⟩

theorem next : C.Aligned B (k+1) := by
  constructor
  · rintro x hx ⟨t,y⟩ hg
    rw [tied_succ, a.ties x hx _ hg, tied_succ, a.price hx]
    constructor
    · rintro ⟨⟨ht, hy, ho⟩, he⟩
      change t = B.ones at ht
      subst t
      exact ⟨rfl, hy, ho, (a.price hy).symm.trans he⟩
    · rintro ⟨ht, hy, ho, he⟩
      change t = B.ones at ht
      subst t
      exact ⟨⟨rfl, hy, ho⟩, (a.price hy).trans he⟩
  · intro x hx
    ext y
    exact (a.later_target hx B.ones y).trans (and_iff_right rfl)
  · intro x hx v
    rw [face_succ, a.faces x hx, face_succ, a.price hx]
    constructor
    · rintro ⟨⟨hf, hs⟩, he⟩
      exact ⟨hf, hs, (a.objective hx hf).symm.trans he⟩
    · rintro ⟨hf, hs, he⟩
      exact ⟨⟨hf, hs⟩, (a.objective hx hf).trans he⟩

end Aligned

theorem aligned (h : C.Heavy B) (k : ℕ) : C.Aligned B k := by
  induction k with
  | zero => exact C.aligned_zero B h
  | succ _ ih => exact ih.next

theorem face_image (h : C.Heavy B) {x : C.X} (hx : x ∈ C.good) (k : ℕ) :
    B.slice '' (C.lift B).face (k+1) (B.top x) = C.face k x := by
  have a := C.aligned B h k
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ((a.faces x hx v).mp hv).2
  · intro hu
    exact ⟨B.extend x u, a.extend hx hu, B.slice_extend x u⟩

theorem lift_prices (h : C.Heavy B) {x : C.X} (hx : x ∈ C.good) :
    (C.lift B).price 0 (B.top x) = B.total ∧
    ∀ k, (C.lift B).price (k+1) (B.top x) = C.price k x :=
  ⟨C.primary_top B hx, fun k => (C.aligned B h k).price hx⟩

theorem lift_depth (h : C.Heavy B) {x : C.X} (hx : x ∈ C.good) (d : ℕ) :
    (C.lift B).Depth (B.top x) (d+1) ↔ C.Depth x d := by
  obtain ⟨hp, hs⟩ := C.lift_prices B h hx
  constructor
  · intro hd k
    rw [← hs k]
    exact (hd (k+1)).trans Nat.succ_lt_succ_iff
  · intro hd k
    cases k with
    | zero => rw [hp]; exact iff_of_true B.total_pos (Nat.succ_pos d)
    | succ k => rw [hs k, hd k]; exact Nat.succ_lt_succ_iff.symm

end Cube

/-- The special case of one new coordinate of price w. -/
def oneBit (w : ℝ) (hw : 0 < w) : Block where
  J := Unit
  w _ := w
  pos _ := hw

theorem oneBit_total (w : ℝ) (hw : 0 < w) : (oneBit w hw).total = w :=
  Fintype.sum_unique (fun _ : Unit => w)

namespace Cube
variable (C : Cube) (B : Block)

theorem one_bit_lift {w : ℝ} (hw : 0 < w)
    (h : ∀ y ∉ C.good, C.opposite.price 0 y < w) {x : C.X} (hx : x ∈ C.good) :
    let b := oneBit w hw
    (C.lift b).price 0 (b.top x) = w ∧
    (∀ k, (C.lift b).price (k+1) (b.top x) = C.price k x) ∧
    (∀ k, b.slice '' (C.lift b).face (k+1) (b.top x) = C.face k x) ∧
    ∀ d, (C.lift b).Depth (b.top x) (d+1) ↔ C.Depth x d := by
  let b := oneBit w hw
  have hh : C.Heavy b := by
    intro y hy
    exact (h y hy).trans_eq (oneBit_total w hw).symm
  obtain ⟨hp, hs⟩ := C.lift_prices b hh hx
  exact ⟨hp.trans (oneBit_total w hw), hs, C.face_image b hh hx, C.lift_depth b hh hx⟩

theorem one_bit_above_sum {w : ℝ} (hw : 0 < w) (h : C.total < w)
    {x : C.X} (hx : x ∈ C.good) :
    let b := oneBit w hw
    (C.lift b).price 0 (b.top x) = w ∧
    ∀ k, (C.lift b).price (k+1) (b.top x) = C.price k x := by
  have hp := C.one_bit_lift hw (fun y hy => lt_of_le_of_lt
    (C.opposite.primary_le_total hy) h) hx
  exact ⟨hp.1, hp.2.1⟩

/-! What happens at the other good points? A column reaching the old good set
from its complement must also land off the slice to score in round zero.
At an all-ones centre, split it among new singletons in proportion to capacity.
At any other centre, keep its new word. Never move a later column. -/

def route (t : B.Word) (j : B.J) (y : C.X) : B.Word × C.X :=
  (if t = B.ones ∧ y ∈ C.good then B.single j else t, y)

def send (t : B.Word) (u : C.X → ℝ) : B.Word × C.X → ℝ :=
  scatter (fun p : B.J × C.X => C.route B t p.1 p.2)
    (fun p => B.w p.1 / B.total * u p.2)

theorem send_nonneg (t : B.Word) {u : C.X → ℝ} (hu : ∀ y, 0 ≤ u y) (z : B.Word × C.X) :
    0 ≤ C.send B t u z :=
  scatter_nonneg (fun p : B.J × C.X => C.route B t p.1 p.2) (fun p => mul_nonneg (div_nonneg (B.pos p.1).le B.total_pos.le)
    (hu p.2)) z

theorem mass_send (t : B.Word) (u : C.X → ℝ) {S : Set (B.Word × C.X)} {T : Set C.X}
    (h : ∀ j y, C.route B t j y ∈ S ↔ y ∈ T) :
    mass S (C.send B t u) = mass T u := by
  rw [send, mass_scatter, Fintype.sum_prod_type]
  calc
    _ = ∑ j, B.w j / B.total * mass T u := by
      apply Fintype.sum_congr
      intro j
      rw [mass, Finset.mul_sum]
      apply Fintype.sum_congr
      intro y
      simp [h, mul_ite]
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
      change B.total / B.total * _ = _
      rw [div_self B.total_pos.ne', one_mul]

theorem send_bad (t : B.Word) (u : C.X → ℝ) :
    mass (C.lift B).goodᶜ (C.send B t u) = mass C.good u := by
  apply C.mass_send B t u
  intro j y
  unfold route
  rw [C.bad_iff]
  by_cases ht : t = B.ones <;> by_cases hy : y ∈ C.good <;>
    simp [ht, hy, B.single_ne j]

theorem send_new_top (x : C.X) (u : C.X → ℝ) (j : B.J) :
    mass ((C.lift B).row (B.top x) (.inl j)) (C.send B B.ones u) =
      B.w j / B.total * mass C.good u := by
  have h (k : B.J) (y : C.X) :
      C.route B B.ones k y ∈ (C.lift B).row (B.top x) (.inl j) ↔
      k = j ∧ y ∈ C.good := by
    change (C.route B B.ones k y).1 j ≠ B.ones j ↔ _
    by_cases hy : y ∈ C.good <;> simp [route, hy, Block.single, Block.ones]
  rw [send, mass_scatter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [mass, Finset.mul_sum]
    apply Fintype.sum_congr
    intro y
    simp [h, mul_ite]
  · intro k _ hk
    simp [h, hk]

theorem send_feasible {x : C.X} {u : C.X → ℝ} (hu : u ∈ C.feasible x)
    (t : B.Word) (hb : t = B.ones → mass C.good u ≤ B.total) :
    C.send B t u ∈ (C.lift B).feasible (t,x) := by
  refine ⟨C.send_nonneg B t hu.1, ?_, ?_⟩
  · apply Finset.sum_eq_zero
    rintro ⟨j,y⟩ _
    by_cases hy : x = y
    · subst y
      simp [hu.2.1]
    · simp [route, hy]
  rintro (j | i)
  · by_cases ht : t = B.ones
    · subst t
      have he := C.send_new_top B x u j
      apply he.le.trans
      exact (mul_le_mul_of_nonneg_left (hb rfl) (div_nonneg (B.pos j).le B.total_pos.le)).trans_eq
        (div_mul_cancel₀ _ B.total_pos.ne')
    · have h (k : B.J) (y : C.X) : C.route B t k y ∉ (C.lift B).row (t,x) (.inl j) := by
        change ¬ (C.route B t k y).1 j ≠ t j
        simp [route, ht]
      rw [send, mass_scatter, Fintype.sum_prod_type]
      simp only [h, if_false, Finset.sum_const_zero]
      exact (B.pos j).le
  · exact (mass_send (C := C) (B := B) t u (S := (C.lift B).row (t,x) (.inr i))
      (T := C.row x i) (fun _ _ => Iff.rfl)).le.trans (hu.2.2 i)

theorem opposite_zero (x : C.X) : C.opposite.target 0 x = C.good := compl_compl C.good

/-- Only the all-ones word requires a capacity check for routing. -/
theorem primary_routed {x : C.X} (hx : x ∉ C.good)
    (t : B.Word) (h : t = B.ones → C.opposite.price 0 x ≤ B.total) :
    (C.lift B).price 0 (t,x) = C.opposite.price 0 x := by
  apply le_antisymm (C.primary_outside_le B hx t)
  obtain ⟨u, hu, he⟩ := C.opposite.optimizer 0 x
  rw [C.opposite_zero] at he
  have hv := send_feasible (C := C) B (x := x) hu t (fun ht => he.le.trans (h ht))
  rw [← he, ← C.send_bad B t u]
  exact (C.lift B).le_price (k := 0) hv

theorem primary_outside {x : C.X} (hx : x ∉ C.good)
    (h : C.opposite.price 0 x ≤ B.total) (t : B.Word) :
    (C.lift B).price 0 (t,x) = C.opposite.price 0 x :=
  C.primary_routed B hx t (fun _ => h)

/-- Sharp for strict separation of the whole outside region. -/
theorem heavy_iff : C.Heavy B ↔
    ∀ y ∉ C.good, ∀ t : B.Word, (C.lift B).price 0 (t,y) < B.total := by
  refine ⟨fun h _ hy t => C.primary_outside_lt B h hy t, ?_⟩
  intro h y hy
  obtain ⟨j⟩ := B.ne
  have he := C.primary_routed B hy (B.single j) (fun ht => False.elim (B.single_ne j ht))
  exact he.symm.trans_lt (h y hy _)

/-- In the outside region, all new words have the same comparison history.
The primary target itself is special, so this invariant starts after round 0. -/
structure Outside (k : ℕ) : Prop where
  ties : ∀ x ∉ C.good, ∀ t, ∀ z ∈ (C.lift B).good,
    (C.lift B).tied (k+1) (t,x) z ↔ z.2 ∉ C.good ∧ C.opposite.tied (k+1) x z.2
  targets : ∀ x ∉ C.good, ∀ t,
    (C.lift B).target (k+1) (t,x) = Prod.snd ⁻¹' C.opposite.target (k+1) x
  down : ∀ x ∉ C.good, ∀ t v,
    v ∈ (C.lift B).face (k+1) (t,x) → B.project x v ∈ C.opposite.face (k+1) x
  up : ∀ x ∉ C.good, ∀ t u,
    u ∈ C.opposite.face (k+1) x → C.send B t u ∈ (C.lift B).face (k+1) (t,x)

theorem outside_zero (h : C.Heavy B) : C.Outside B 0 := by
  constructor
  · rintro x hx t ⟨s,y⟩ hg
    rw [tied_succ, C.primary_outside B hx (h x hx).le, tied_succ]
    by_cases hy : y ∈ C.good
    · have hs : s = B.ones := hg.resolve_right (not_not.mpr hy)
      subst s
      exact iff_of_false
        (fun e => (h x hx).ne (e.2.symm.trans (C.primary_top B hy))) (fun e => e.1 hy)
    · rw [C.primary_outside B hy (h y hy).le]
      exact ⟨fun e => ⟨hy, trivial, e.2⟩, fun e => ⟨trivial, e.2.2⟩⟩
  · intro x hx t
    ext ⟨s,y⟩
    rw [(C.lift B).target_succ 0 (t,x) (s,y), C.primary_outside B hx (h x hx).le,
      mem_preimage, C.opposite.target_succ 0]
    by_cases hy : y ∈ C.good
    · constructor
      · rintro ⟨hg, _, hl⟩
        have hs : s = B.ones := hg.resolve_right (not_not.mpr hy)
        subst s
        exact False.elim ((C.primary_top B hy).not_lt (hl.trans (h x hx)))
      · exact fun e => False.elim (e.1 hy)
    · rw [C.primary_outside B hy (h y hy).le]
      exact ⟨fun e => ⟨hy, trivial, e.2.2⟩, fun e => ⟨Or.inr hy, trivial, e.2.2⟩⟩
  · intro x hx t v hv
    obtain ⟨hf, he⟩ := ((C.lift B).face_succ 0 _ _).mp hv
    have hp : B.project x v ∈ C.opposite.face 0 x := C.project_feasible B hf
    refine (C.opposite.face_succ 0 _ _).mpr ⟨hp, le_antisymm (C.opposite.le_price hp) ?_⟩
    rw [C.opposite_zero, B.mass_project x v hx, ← C.primary_outside B hx (h x hx).le t,
      ← he, target_zero]
    exact mass_mono hf.1 (fun ⟨s,y⟩ hz => ((C.bad_iff B s y).mp hz).2)
  · intro x hx t u hu
    obtain ⟨hf, he⟩ := (C.opposite.face_succ 0 _ _).mp hu
    rw [C.opposite_zero] at he
    refine ((C.lift B).face_succ 0 _ _).mpr ⟨?_, ?_⟩
    · exact C.send_feasible B hf t (fun _ => he.le.trans (h x hx).le)
    · rw [target_zero, C.send_bad, he, C.primary_outside B hx (h x hx).le]

namespace Outside
variable {C : Cube} {B : Block} {k : ℕ} (a : C.Outside B k)

theorem project_mass {x : C.X} (hx : x ∉ C.good) (t : B.Word) (v : B.Word × C.X → ℝ) :
    mass ((C.lift B).target (k+1) (t,x)) v =
    mass (C.opposite.target (k+1) x) (B.project x v) := by
  have hn : x ∉ C.opposite.target (k+1) x := fun e =>
    lt_irrefl _ (((C.opposite.target_succ k x x).mp e).2.2)
  rw [a.targets x hx t]
  exact (B.mass_project x v hn).symm

theorem send_mass {x : C.X} (hx : x ∉ C.good) (t : B.Word) (u : C.X → ℝ) :
    mass ((C.lift B).target (k+1) (t,x)) (C.send B t u) =
    mass (C.opposite.target (k+1) x) u := by
  rw [a.targets x hx t]
  exact C.mass_send B t u (fun _ _ => Iff.rfl)

theorem price {x : C.X} (hx : x ∉ C.good) (t : B.Word) :
    (C.lift B).price (k+1) (t,x) = C.opposite.price (k+1) x := by
  apply le_antisymm
  · obtain ⟨v, hv, he⟩ := (C.lift B).optimizer (k+1) (t,x)
    rw [← he, a.project_mass hx]
    exact C.opposite.le_price (a.down x hx t v hv)
  · obtain ⟨u, hu, he⟩ := C.opposite.optimizer (k+1) x
    rw [← he, ← a.send_mass hx t]
    exact (C.lift B).le_price (a.up x hx t u hu)

theorem next : C.Outside B (k+1) := by
  constructor
  · rintro x hx t ⟨s,y⟩ hg
    rw [tied_succ, a.ties x hx t _ hg, tied_succ, a.price hx]
    constructor
    · rintro ⟨⟨hy, ho⟩, he⟩
      exact ⟨hy, ho, (a.price hy s).symm.trans he⟩
    · rintro ⟨hy, ho, he⟩
      exact ⟨⟨hy, ho⟩, (a.price hy s).trans he⟩
  · intro x hx t
    ext ⟨s,y⟩
    rw [(C.lift B).target_succ (k+1) (t,x) (s,y), mem_preimage, target_succ, a.price hx]
    constructor
    · rintro ⟨hg, ht, hl⟩
      obtain ⟨hy, ho⟩ := (a.ties x hx t _ hg).mp ht
      exact ⟨hy, ho, (a.price hy s).symm.trans_lt hl⟩
    · rintro ⟨hy, ho, hl⟩
      have hg : (s,y) ∈ (C.lift B).good := Or.inr hy
      exact ⟨hg, (a.ties x hx t _ hg).mpr ⟨hy, ho⟩, (a.price hy s).trans_lt hl⟩
  · intro x hx t v hv
    obtain ⟨hf, he⟩ := ((C.lift B).face_succ (k+1) _ _).mp hv
    rw [a.project_mass hx, a.price hx] at he
    exact (C.opposite.face_succ (k+1) _ _).mpr ⟨a.down x hx t v hf, he⟩
  · intro x hx t u hu
    obtain ⟨hf, he⟩ := (C.opposite.face_succ (k+1) _ _).mp hu
    rw [← a.send_mass hx t, ← a.price hx t] at he
    exact ((C.lift B).face_succ (k+1) _ _).mpr ⟨a.up x hx t u hf, he⟩

end Outside

theorem outside (h : C.Heavy B) (k : ℕ) : C.Outside B k := by
  induction k with
  | zero => exact C.outside_zero B h
  | succ _ ih => exact ih.next

theorem outside_prices (h : C.Heavy B) {x : C.X} (hx : x ∉ C.good)
    (t : B.Word) (k : ℕ) : (C.lift B).price k (t,x) = C.opposite.price k x := by
  cases k with
  | zero => exact C.primary_outside B hx (h x hx).le t
  | succ k => exact (C.outside B h k).price hx t

/-- An order survives if some good point has a strictly positive coefficient.
This definition involves no asymptotic or probabilistic claim. -/
def Live (k : ℕ) := ∃ x ∈ C.good, 0 < C.price k x
def Height (d : ℕ) := ∀ k, C.Live k ↔ k < d

theorem live_succ (h : C.Heavy B) (k : ℕ) :
    (C.lift B).Live (k+1) ↔ C.Live k ∨ C.opposite.Live (k+1) := by
  constructor
  · rintro ⟨⟨t,x⟩, hg, hp⟩
    by_cases hx : x ∈ C.good
    · have ht : t = B.ones := hg.resolve_right (not_not.mpr hx)
      subst t
      exact Or.inl ⟨x, hx, hp.trans_eq ((C.lift_prices B h hx).2 k)⟩
    · exact Or.inr ⟨x, hx, hp.trans_eq (C.outside_prices B h hx t _)⟩
  · rintro (⟨x,hx,hp⟩ | ⟨x,hx,hp⟩)
    · exact ⟨B.top x, C.top_good B x, hp.trans_eq ((C.lift_prices B h hx).2 k).symm⟩
    · exact ⟨B.top x, C.top_good B x, hp.trans_eq (C.outside_prices B h hx B.ones _).symm⟩

theorem lift_height (h : C.Heavy B) (hne : C.good.Nonempty) {d e : ℕ}
    (hd : C.Height d) (he : C.opposite.Height e) :
    (C.lift B).Height (max (d+1) e) := by
  intro k
  cases k with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    exact iff_of_true ⟨B.top x, C.top_good B x, B.total_pos.trans_eq (C.primary_top B hx).symm⟩
      (lt_of_lt_of_le (Nat.succ_pos d) (le_max_left _ _))
  | succ k =>
    rw [C.live_succ B h, hd k, he (k+1), lt_max_iff, Nat.succ_lt_succ_iff]

end Cube

/-! A one-bit seed, and a counterexample to replacing the strict comparison by ≤. -/

def seed : Cube where
  X := Bool
  I := Unit
  bit x _ := x
  bij := by
    exact ⟨fun _ _ h => congrFun h (), fun f => ⟨f (), funext (by rintro ⟨⟩; rfl)⟩⟩
  w _ := 1
  pos _ := zero_lt_one
  good := {true}

def unitBit := oneBit 1 zero_lt_one

theorem seed_total : seed.total = 1 := Fintype.sum_unique (fun _ : Unit => (1 : ℝ))

namespace Cube
variable (C : Cube)

theorem price_one {x z : C.X} (hx : x ∈ C.good) (hz : z ∉ C.good)
    (hw : ∀ i, C.w i = 1) (ht : C.total = 1) : C.price 0 x = 1 := by
  apply le_antisymm ((C.primary_le_total hx).trans_eq ht)
  let u (y : C.X) : ℝ := if y = z then 1 else 0
  have aux (S : Set C.X) : mass S u = if z ∈ S then 1 else 0 := by
    unfold mass
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp [u]
    · intro y _ hy
      simp [u, hy]
  have hf : u ∈ C.face 0 x := by
    refine ⟨fun _ => ite_nonneg zero_le_one le_rfl, if_neg (show x ≠ z from fun e => hz (e ▸ hx)), fun i => ?_⟩
    rw [hw, aux]
    by_cases h : z ∈ C.row x i <;> simp [h]
  have h := C.le_price hf
  rw [target_zero, aux, if_pos (show z ∈ C.goodᶜ from hz)] at h
  exact h

theorem flat_depth (h : ∀ x ∈ C.good, C.price 0 x = 1) {x : C.X} (hx : x ∈ C.good) :
    C.Depth x 1 := by
  have he : C.target 1 x = ∅ := by
    ext z
    rw [C.target_succ 0 x z]
    exact iff_of_false (fun e => (h z e.1).not_lt (e.2.2.trans_eq (h x hx))) id
  have hz (n : ℕ) : C.price (n+1) x = 0 := by
    induction n with
    | zero =>
      obtain ⟨u, _, hu⟩ := C.optimizer 1 x
      rw [← hu, he]
      simp [mass]
    | succ n ih => exact C.later_zero ih
  intro k
  cases k with
  | zero => rw [h x hx]; exact iff_of_true zero_lt_one (by decide)
  | succ n => rw [hz]; simp

theorem flat_height (hne : C.good.Nonempty) (h : ∀ x ∈ C.good, C.price 0 x = 1) :
    C.Height 1 := by
  intro k
  constructor
  · rintro ⟨x,hx,hp⟩
    exact (C.flat_depth h hx k).mp hp
  · intro hk
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,(C.flat_depth h hx k).mpr hk⟩

end Cube

theorem seed_primary (x : seed.X) (hx : x ∈ seed.good) : seed.price 0 x = 1 :=
  Cube.price_one (C := seed) hx (z := false) (show false ≠ true by decide) (fun _ => rfl) seed_total

theorem seed_opposite (x : seed.X) (hx : x ∉ seed.good) : seed.opposite.price 0 x = 1 :=
  Cube.price_one (C := seed.opposite) hx (z := true) (fun hn => hn rfl) (fun _ => rfl) seed_total

theorem square_flat (z : (seed.lift unitBit).X) (hz : z ∈ (seed.lift unitBit).good) :
    (seed.lift unitBit).price 0 z = 1 := by
  have ht : unitBit.total = 1 := oneBit_total _ _
  obtain ⟨t,x⟩ := z
  by_cases hx : x ∈ seed.good
  · have he : t = unitBit.ones := hz.resolve_right (not_not.mpr hx)
    subst t
    exact (seed.primary_top unitBit hx).trans ht
  · exact (seed.primary_outside unitBit hx ((seed_opposite x hx).trans ht.symm).le t).trans
      (seed_opposite x hx)

theorem equality_fails :
    (∀ y ∉ seed.good, seed.opposite.price 0 y = unitBit.total) ∧
    seed.Height 1 ∧ (seed.lift unitBit).Height 1 ∧
    (seed.lift unitBit).price 1 (unitBit.top true) = 0 ∧ seed.price 0 true = 1 := by
  have hg := seed.top_good unitBit true
  refine ⟨fun y hy => (seed_opposite y hy).trans (oneBit_total _ _).symm,
    seed.flat_height ⟨true,rfl⟩ seed_primary,
    (seed.lift unitBit).flat_height ⟨_,hg⟩ square_flat, ?_, seed_primary true rfl⟩
  exact le_antisymm (le_of_not_gt (fun h =>
    lt_irrefl 1 (((seed.lift unitBit).flat_depth square_flat hg 1).mp h)))
    ((seed.lift unitBit).price_nonneg _ _)

/-! To iterate the construction we also need the new complement. Its support
is a rectangle, consisting of a non-ones word and an old good point. For a
constant price w within this block, reaching the all-ones slice costs w.
It changes the primary price additively and preserves every later price. -/

namespace Block
variable (B : Block) {X : Type} [Fintype X]

def keep (v : B.Word × X → ℝ) (z : B.Word × X) : ℝ :=
  if z.1 = B.ones then 0 else v z

def lower (x : X) (v : B.Word × X → ℝ) := B.project x (B.keep v)

def raise (t : B.Word) (x : X) (w : ℝ) (u : X → ℝ) : B.Word × X → ℝ :=
  (fun z => if z = B.top x then w else 0) + scatter (fun y => (t,y)) u

theorem mass_lower (x : X) (v : B.Word × X → ℝ) {S : Set X} (hx : x ∉ S) :
    mass S (B.lower x v) = mass {z | z.1 ≠ B.ones ∧ z.2 ∈ S} v := by
  rw [lower, B.mass_project x _ hx]
  unfold mass
  apply Fintype.sum_congr
  rintro ⟨s,y⟩
  by_cases hs : s = B.ones <;> simp [keep, hs]

theorem mass_raise (t : B.Word) (x : X) (w : ℝ) (u : X → ℝ) (S : Set (B.Word × X)) :
    mass S (B.raise t x w u) = (if B.top x ∈ S then w else 0) +
      mass {y | (t,y) ∈ S} u := by
  rw [raise, mass_add, mass_scatter]
  congr 1
  unfold mass
  rw [Finset.sum_eq_single_of_mem (B.top x) (Finset.mem_univ _)]
  · simp
  · intro z _ hz
    simp [hz]

end Block

namespace Cube
variable (C : Cube) (B : Block)

theorem lower_feasible {t : B.Word} {x : C.X} {v : B.Word × C.X → ℝ}
    (hv : v ∈ (C.lift B).feasible (t,x)) : B.lower x v ∈ C.feasible x := by
  apply project_feasible (C := C) (B := B) (t := t)
  refine ⟨fun z => ite_nonneg le_rfl (hv.1 z), by simp [Block.keep, hv.2.1], fun i => ?_⟩
  apply le_trans _ (hv.2.2 i)
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : z ∈ (C.lift B).row (t,x) i
  · rw [if_pos hz, if_pos hz]
    unfold Block.keep
    by_cases he : z.1 = B.ones
    · rw [if_pos he]; exact hv.1 z
    · rw [if_neg he]
  · rw [if_neg hz, if_neg hz]

theorem raise_feasible {w : ℝ} (hw : ∀ j, B.w j = w)
    {t : B.Word} (ht : t ≠ B.ones) {x : C.X} {u : C.X → ℝ} (hu : u ∈ C.feasible x) :
    B.raise t x w u ∈ (C.lift B).feasible (t,x) := by
  obtain ⟨j⟩ := B.ne
  have hp := (B.pos j).le.trans_eq (hw j)
  refine ⟨fun z => add_nonneg (ite_nonneg hp le_rfl) (scatter_nonneg _ hu.1 z), ?_, ?_⟩
  · simp [Block.raise, Block.top, ht, scatter, hu.2.1]
  rintro (k | i)
  · rw [B.mass_raise]
    have he : {y : C.X | (t,y) ∈ (C.lift B).row (t,x) (.inl k)} = ∅ := by
      ext y
      exact iff_of_false (fun e => e rfl) id
    rw [he]
    change _ ≤ B.w k
    rw [hw]
    by_cases h : B.top x ∈ (C.lift B).row (t,x) (.inl k) <;> simp [mass, h, hp]
  · rw [B.mass_raise, if_neg (show B.top x ∉ (C.lift B).row (t,x) (.inr i) from fun e => e rfl),
      zero_add]
    exact hu.2.2 i

theorem rect_bound {w : ℝ} (hw : ∀ j, B.w j = w)
    {t : B.Word} (ht : t ≠ B.ones) {x : C.X} (hx : x ∈ C.good)
    {v : B.Word × C.X → ℝ} (hv : v ∈ (C.lift B).feasible (t,x)) :
    mass (C.lift B).good v ≤ w + mass C.goodᶜ (B.lower x v) := by
  obtain ⟨j, hj⟩ := B.some_bit ht
  have hrow : mass {z : B.Word × C.X | z.1 = B.ones} v ≤ w := by
    apply le_trans _ ((hv.2.2 (.inl j)).trans_eq (hw j))
    apply mass_mono hv.1
    rintro ⟨s,y⟩ hs
    change s = B.ones at hs
    subst s
    exact Ne.symm hj
  rw [B.mass_lower x v (show x ∉ C.goodᶜ from fun hn => hn hx)]
  apply le_trans _ (add_le_add_right hrow _)
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  rintro ⟨s,y⟩ _
  have hh : (s,y) ∈ (C.lift B).good ↔ s = B.ones ∨ y ∉ C.good := Iff.rfl
  simp only [hh]
  by_cases hs : s = B.ones <;> by_cases hy : y ∈ C.good <;> simp [hs, hy]

/-- A packing comparison with additive offset. The lower map need only
bound the new objective. Equality is forced at the optimum. -/
def offset (w : ℝ) (k : ℕ) := if k = 0 then w else 0

structure Rectangle (w : ℝ) (k : ℕ) : Prop where
  ties : ∀ x ∈ C.good, ∀ t ≠ B.ones, ∀ y ∈ C.good, ∀ s ≠ B.ones,
    (C.lift B).opposite.tied k (t,x) (s,y) ↔ C.tied k x y
  down : ∀ x ∈ C.good, ∀ t ≠ B.ones, ∀ v ∈ (C.lift B).opposite.face k (t,x),
    B.lower x v ∈ C.face k x ∧
    mass ((C.lift B).opposite.target k (t,x)) v ≤
      offset w k + mass (C.target k x) (B.lower x v)
  up : ∀ x ∈ C.good, ∀ t ≠ B.ones, ∀ u ∈ C.face k x,
    B.raise t x w u ∈ (C.lift B).opposite.face k (t,x) ∧
    mass ((C.lift B).opposite.target k (t,x)) (B.raise t x w u) =
      offset w k + mass (C.target k x) u

theorem rect_zero {w : ℝ} (hw : ∀ j, B.w j = w) : C.Rectangle B w 0 := by
  constructor
  · intros; exact iff_of_true trivial trivial
  · intro x hx t ht v hv
    rw [opposite_zero]
    exact ⟨C.lower_feasible B hv, C.rect_bound B hw ht hx hv⟩
  · intro x _ t ht u hu
    refine ⟨C.raise_feasible B hw ht hu, ?_⟩
    rw [opposite_zero, B.mass_raise, if_pos (C.top_good B x), target_zero]
    have he : {y : C.X | (t,y) ∈ (C.lift B).good} = C.goodᶜ := by
      ext y
      exact ⟨fun e => e.resolve_left ht, fun e => Or.inr e⟩
    rw [he]
    rfl

namespace Rectangle
variable {C : Cube} {B : Block} {w : ℝ} {k : ℕ} (a : C.Rectangle B w k)

theorem price {x : C.X} (hx : x ∈ C.good) {t : B.Word} (ht : t ≠ B.ones) :
    (C.lift B).opposite.price k (t,x) = offset w k + C.price k x := by
  apply le_antisymm
  · obtain ⟨v,hv,he⟩ := (C.lift B).opposite.optimizer k (t,x)
    obtain ⟨hu,hle⟩ := a.down x hx t ht v hv
    rw [← he]
    exact hle.trans (add_le_add_left (C.le_price hu) _)
  · obtain ⟨u,hu,he⟩ := C.optimizer k x
    obtain ⟨hv,he'⟩ := a.up x hx t ht u hu
    rw [← he, ← he']
    exact (C.lift B).opposite.le_price hv

theorem target {x : C.X} (hx : x ∈ C.good) {t : B.Word} (ht : t ≠ B.ones) :
    (C.lift B).opposite.target (k+1) (t,x) =
      {z : B.Word × C.X | z.1 ≠ B.ones ∧ z.2 ∈ C.target (k+1) x} := by
  ext ⟨s,y⟩
  rw [(C.lift B).opposite.target_succ k (t,x) (s,y)]
  change ((s,y) ∈ (C.lift B).goodᶜ ∧ _) ↔ s ≠ B.ones ∧ y ∈ C.target (k+1) x
  rw [C.bad_iff, target_succ]
  constructor
  · rintro ⟨⟨hs,hy⟩, he, hl⟩
    rw [a.price hy hs, a.price hx ht, add_lt_add_iff_left] at hl
    exact ⟨hs, hy, (a.ties x hx t ht y hy s hs).mp he, hl⟩
  · rintro ⟨hs,hy,he,hl⟩
    refine ⟨⟨hs,hy⟩, (a.ties x hx t ht y hy s hs).mpr he, ?_⟩
    rw [a.price hy hs, a.price hx ht, add_lt_add_iff_left]
    exact hl

theorem next : C.Rectangle B w (k+1) := by
  constructor
  · intro x hx t ht y hy s hs
    rw [tied_succ, a.ties x hx t ht y hy s hs, tied_succ, a.price hy hs,
      a.price hx ht, add_right_inj]
  · intro x hx t ht v hv
    obtain ⟨hf, he⟩ := ((C.lift B).opposite.face_succ k _ _).mp hv
    obtain ⟨hu, hle⟩ := a.down x hx t ht v hf
    rw [he, a.price hx ht, add_le_add_iff_left] at hle
    refine ⟨(C.face_succ k _ _).mpr ⟨hu, (C.le_price hu).antisymm hle⟩, ?_⟩
    have hn : x ∉ C.target (k+1) x := fun e => lt_irrefl _ ((C.target_succ k x x).mp e).2.2
    rw [a.target hx ht, B.mass_lower x v hn]
    simp [offset]
  · intro x hx t ht u hu
    obtain ⟨hf, he⟩ := (C.face_succ k _ _).mp hu
    obtain ⟨hv, he'⟩ := a.up x hx t ht u hf
    rw [he, ← a.price hx ht] at he'
    refine ⟨((C.lift B).opposite.face_succ k _ _).mpr ⟨hv, he'⟩, ?_⟩
    rw [a.target hx ht, B.mass_raise]
    simp [offset, Block.top, ht]

end Rectangle

theorem rectangle {w : ℝ} (hw : ∀ j, B.w j = w) (k : ℕ) : C.Rectangle B w k := by
  induction k with
  | zero => exact C.rect_zero B hw
  | succ _ ih => exact ih.next

theorem opposite_prices {w : ℝ} (hw : ∀ j, B.w j = w)
    {x : C.X} (hx : x ∈ C.good) {t : B.Word} (ht : t ≠ B.ones) :
    (C.lift B).opposite.price 0 (t,x) = w + C.price 0 x ∧
    ∀ k, (C.lift B).opposite.price (k+1) (t,x) = C.price (k+1) x := by
  refine ⟨(C.rectangle B hw 0).price hx ht, fun k => ?_⟩
  rw [(C.rectangle B hw (k+1)).price hx ht]
  simp [offset]

theorem opposite_height {w : ℝ} (hw : ∀ j, B.w j = w) {d : ℕ}
    (hd : C.Height (d+1)) : (C.lift B).opposite.Height (d+1) := by
  obtain ⟨j⟩ := B.ne
  have ht := B.single_ne j
  intro k
  cases k with
  | zero =>
    obtain ⟨x,hx,hp⟩ := (hd 0).mpr (Nat.succ_pos d)
    have hg := (C.bad_iff B (B.single j) x).mpr ⟨ht,hx⟩
    have he := (C.opposite_prices B hw hx ht).1
    exact iff_of_true ⟨_,hg,(add_pos ((B.pos j).trans_eq (hw j)) hp).trans_eq he.symm⟩
      (Nat.succ_pos d)
  | succ k =>
    rw [← hd]
    constructor
    · rintro ⟨⟨t,x⟩, hg, hp⟩
      obtain ⟨hs,hx⟩ := (C.bad_iff B t x).mp hg
      exact ⟨x,hx,hp.trans_eq ((C.opposite_prices B hw hx hs).2 k)⟩
    · rintro ⟨x,hx,hp⟩
      exact ⟨(B.single j,x), (C.bad_iff B _ _).mpr ⟨ht,hx⟩,
        hp.trans_eq ((C.opposite_prices B hw hx ht).2 k).symm⟩

/-! Iterated examples. Height is certified over the whole support, as well
as by the coefficients at the point whose bits are all true. -/

structure Profile (x : C.X) (d : ℕ) : Prop where
  good : x ∈ C.good
  ones : ∀ i, C.bit x i = true
  depth : C.Depth x d
  height : C.Height d
  other : ∃ e ≤ d, C.opposite.Height e

theorem profile_step {x : C.X} {n : ℕ} (p : C.Profile x (n+1))
    {w : ℝ} (hw : ∀ j, B.w j = w) (h : C.Heavy B) :
    (C.lift B).Profile (B.top x) (n+2) := by
  obtain ⟨e, he, ho⟩ := p.other
  refine ⟨C.top_good B x, ?_, (C.lift_depth B h p.good _).mpr p.depth,
    ?_, n+1, Nat.le_succ _, C.opposite_height B hw p.height⟩
  · rintro (j | i)
    · rfl
    · exact p.ones i
  · have hh := C.lift_height B h ⟨x,p.good⟩ p.height ho
    rw [max_eq_left (he.trans (Nat.le_succ _))] at hh
    exact hh

theorem primary_bound (h : C.Heavy B) (z : (C.lift B).X) (hz : z ∈ (C.lift B).good) :
    (C.lift B).price 0 z ≤ B.total := by
  obtain ⟨t,x⟩ := z
  by_cases hx : x ∈ C.good
  · have ht : t = B.ones := hz.resolve_right (not_not.mpr hx)
    subst t
    exact (C.primary_top B hx).le
  · exact (C.primary_outside_lt B h hx t).le

def nextBit : Block :=
  oneBit (C.total + 1) (add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (C.pos i).le) zero_lt_one)

theorem nextBit_heavy : C.Heavy C.nextBit := by
  apply C.heavy_of_total
  unfold nextBit
  rw [oneBit_total]
  exact lt_add_one _

end Cube

theorem seed_profile : seed.Profile true 1 := by
  refine ⟨rfl, fun _ => rfl, seed.flat_depth seed_primary rfl,
    seed.flat_height ⟨true,rfl⟩ seed_primary, 1, le_rfl, ?_⟩
  exact seed.opposite.flat_height ⟨false,show false ≠ true by decide⟩ seed_opposite

/-- Index n denotes n lifts from the one-bit seed, hence n+1 bits. -/
def weighted : ℕ → Cube
  | 0 => seed
  | n+1 => (weighted n).lift (weighted n).nextBit

theorem weighted_height (n : ℕ) :
    Fintype.card (weighted n).I = n+1 ∧
    ∃ x, (weighted n).Profile x (n+1) := by
  induction n with
  | zero => exact ⟨Fintype.card_unit, true, seed_profile⟩
  | succ n ih =>
    obtain ⟨hs, x, p⟩ := ih
    rw [weighted]
    refine ⟨?_, _, (weighted n).profile_step (weighted n).nextBit p
      (w := (weighted n).total + 1) (fun _ => rfl) (weighted n).nextBit_heavy⟩
    rw [Cube.lift_size, hs]
    change Fintype.card Unit + _ = _
    rw [Fintype.card_unit, Nat.add_comm]

def onesBlock (n : ℕ) : Block where
  J := Fin (n+1)
  w _ := 1
  pos _ := zero_lt_one

theorem ones_total (n : ℕ) : (onesBlock n).total = ((n+1 : ℕ) : ℝ) := by
  change (∑ _ : Fin (n+1), (1 : ℝ)) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]

def triangular : ℕ → Cube
  | 0 => seed
  | n+1 => (triangular n).lift (onesBlock (n+1))

structure EqualExample (C : Cube) (d : ℕ) : Prop where
  size : 2 * Fintype.card C.I = d * (d+1)
  unit : ∀ i, C.w i = 1
  bound : ∀ x ∈ C.good, C.price 0 x ≤ d
  other : ∀ x ∉ C.good, C.opposite.price 0 x ≤ d
  witness : ∃ x, C.Profile x d ∧ ∀ k, C.price k x = ((d-k : ℕ) : ℝ)

theorem triangle_heavy {C : Cube} {d : ℕ} (p : EqualExample C d) : C.Heavy (onesBlock d) := by
  intro x hx
  rw [ones_total, Nat.cast_succ]
  exact lt_of_le_of_lt (p.other x hx) (lt_add_one _)

theorem triangle_step {C : Cube} {n : ℕ} (p : EqualExample C (n+1)) :
    EqualExample (C.lift (onesBlock (n+1))) (n+2) := by
  let b := onesBlock (n+1)
  have h : C.Heavy b := triangle_heavy p
  have hw : ∀ j, b.w j = 1 := fun _ => rfl
  have ht : b.total = ((n+2 : ℕ) : ℝ) := ones_total _
  constructor
  · rw [Cube.lift_size]
    have hc : Fintype.card (onesBlock (n+1)).J = n+2 := Fintype.card_fin _
    rw [hc, Nat.mul_add, p.size, ← Nat.add_mul, Nat.mul_comm (n+2)]
    rw [Nat.add_comm 2 (n+1)]
  · rintro (j | i)
    · rfl
    · exact p.unit i
  · exact fun z hz => (C.primary_bound b h z hz).trans_eq ht
  · rintro ⟨t,x⟩ hz
    obtain ⟨ht',hx⟩ := (C.bad_iff b t x).mp hz
    have he := (C.opposite_prices b hw hx ht').1
    rw [he, Nat.cast_succ (n+1), add_comm (1 : ℝ)]
    exact add_le_add_right (p.bound x hx) _
  · obtain ⟨x,hx,hp⟩ := p.witness
    refine ⟨b.top x, C.profile_step b hx hw h, fun k => ?_⟩
    obtain ⟨h₀,hs⟩ := C.lift_prices b h hx.good
    cases k with
    | zero => exact h₀.trans ht
    | succ k => exact (hs k).trans ((hp k).trans (by rw [Nat.add_sub_add_right (n+1) 1 k]))

theorem triangular_height (n : ℕ) : EqualExample (triangular n) (n+1) := by
  induction n with
  | zero =>
    rw [triangular]
    refine ⟨?_, fun _ => rfl, fun x hx => (seed_primary x hx).le.trans_eq ?_,
      fun x hx => (seed_opposite x hx).le.trans_eq ?_, true, seed_profile, ?_⟩
    · change 2 * Fintype.card Unit = _
      rw [Fintype.card_unit]
    · simp
    · simp
    · intro k
      cases k with
      | zero => simpa using seed_primary true rfl
      | succ k =>
        have hn := (seed_profile.depth (k+1)).not.mpr (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le k)))
        have he := (le_of_not_gt hn).antisymm (seed.price_nonneg _ _)
        simpa using he
  | succ n ih => exact triangle_step ih

theorem triangular_size (n : ℕ) :
    Fintype.card (triangular n).I = (n+1) * (n+2) / 2 := by
  rw [← (triangular_height n).size, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end LiftSupport

#print axioms LiftSupport.Cube.face_iff
#print axioms LiftSupport.Cube.tied_iff
#print axioms LiftSupport.Cube.attained
#print axioms LiftSupport.Cube.heavy_of_covers
#print axioms LiftSupport.Cube.heavy_iff
#print axioms LiftSupport.Cube.primary_top
#print axioms LiftSupport.Cube.saturated
#print axioms LiftSupport.Cube.off_zero
#print axioms LiftSupport.Cube.primary_outside_lt
#print axioms LiftSupport.Cube.first_target
#print axioms LiftSupport.Cube.aligned
#print axioms LiftSupport.Cube.Aligned.objective
#print axioms LiftSupport.Cube.Aligned.later_target
#print axioms LiftSupport.Cube.face_image
#print axioms LiftSupport.Cube.lift_prices
#print axioms LiftSupport.Cube.lift_depth
#print axioms LiftSupport.Cube.one_bit_lift
#print axioms LiftSupport.Cube.one_bit_above_sum
#print axioms LiftSupport.Cube.outside_prices
#print axioms LiftSupport.Cube.live_succ
#print axioms LiftSupport.Cube.lift_height
#print axioms LiftSupport.equality_fails
#print axioms LiftSupport.Cube.opposite_prices
#print axioms LiftSupport.Cube.opposite_height
#print axioms LiftSupport.weighted_height
#print axioms LiftSupport.triangular_height
#print axioms LiftSupport.triangular_size
