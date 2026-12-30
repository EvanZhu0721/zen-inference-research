import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
For each letter one row realizes its common mass. Pinning just one of
these rows controls the loss on inputs outside a union of small witnesses.
All sums are finite. Probabilities and losses take values in the reals.
-/

open Finset
noncomputable section
namespace Zen.CommonScale

variable {I Y J : Type*}

/-- A minimum with a total value on the empty domain. We use the mass
of an input class only with a proof that the class is nonempty. -/
def least (s : Finset I) (f : I → ℝ) : ℝ :=
  if h : s.Nonempty then s.inf' h f else 0

lemma least_le {s : Finset I} (f : I → ℝ) {i : I} (hi : i ∈ s) :
    least s f ≤ f i := by
  rw [least, dif_pos (show s.Nonempty from ⟨i, hi⟩)]
  exact inf'_le f hi

lemma attained {s : Finset I} (hs : s.Nonempty) (f : I → ℝ) :
    ∃ i ∈ s, least s f = f i := by
  rw [least, dif_pos hs]
  exact exists_mem_eq_inf' hs f

/-- One question. No strict positivity assumption on any letter. -/
structure Law (I Y : Type*) [Fintype Y] where
  p : I → Y → ℝ
  nonneg : ∀ i y, 0 ≤ p i y
  row : ∀ i, ∑ y, p i y = 1

def NonnegLoss (l : I → Y → ℝ) : Prop := ∀ i y, 0 ≤ l i y

def cost (l : I → Y → ℝ) (S : Finset I) (y : Y) : ℝ := ∑ i ∈ S, l i y

section One
variable [Fintype Y] {S U V : Finset I} {l : I → Y → ℝ}

def g (l : I → Y → ℝ) (S : Finset I) : ℝ := least univ (cost l S)

def m (P : Law I Y) (S : Finset I) (y : Y) : ℝ := least S (fun i => P.p i y)

def mass (P : Law I Y) (S : Finset I) : ℝ := ∑ y, m P S y

def t [Fintype I] (P : Law I Y) (l : I → Y → ℝ) : ℝ :=
  ∑ i, ∑ y, P.p i y * l i y

variable (P : Law I Y)

lemma m_le {i : I} (hi : i ∈ S) (y : Y) : m P S y ≤ P.p i y :=
  least_le _ hi

lemma m_nonneg (hS : S.Nonempty) (y : Y) : 0 ≤ m P S y := by
  obtain ⟨i, _, he⟩ := attained hS (fun i => P.p i y)
  exact (P.nonneg i y).trans_eq he.symm

lemma mass_nonneg (hS : S.Nonempty) : 0 ≤ mass P S :=
  sum_nonneg (fun y _ => m_nonneg P hS y)

lemma mass_le_one (hS : S.Nonempty) : mass P S ≤ 1 := by
  obtain ⟨i, hi⟩ := hS
  exact (sum_le_sum (fun y _ => m_le P hi y)).trans_eq (P.row i)

lemma mass_singleton (i : I) : mass P {i} = 1 := by
  refine Eq.trans (sum_congr rfl ?_) (P.row i)
  intro y _
  obtain ⟨b, hb, he⟩ := attained (singleton_nonempty i) (fun a => P.p a y)
  simpa only [mem_singleton.mp hb] using he

lemma mass_anti (hU : U.Nonempty) (hUS : U ⊆ S) : mass P S ≤ mass P U := by
  apply sum_le_sum
  intro y _
  obtain ⟨i, hi, he⟩ := attained hU (fun i => P.p i y)
  exact (m_le P (hUS hi) y).trans_eq he.symm

lemma g_le (l : I → Y → ℝ) (S : Finset I) (y : Y) : g l S ≤ cost l S y :=
  least_le _ (mem_univ y)

variable [Nonempty Y]

lemma best (l : I → Y → ℝ) (S : Finset I) : ∃ y, g l S = cost l S y := by
  obtain ⟨y, _, he⟩ := attained univ_nonempty (cost l S)
  exact ⟨y, he⟩

@[simp] lemma g_empty (l : I → Y → ℝ) : g l ∅ = 0 := by
  obtain ⟨y, he⟩ := best l ∅
  simp [he, cost]

lemma g_nonneg (hl : NonnegLoss l) (S : Finset I) : 0 ≤ g l S := by
  obtain ⟨y, he⟩ := best l S
  rw [he]
  exact sum_nonneg (fun i _ => hl i y)

lemma g_mono (hl : NonnegLoss l) (hUS : U ⊆ S) : g l U ≤ g l S := by
  obtain ⟨y, he⟩ := best l S
  rw [he]
  exact (g_le l U y).trans (sum_le_sum_of_subset_of_nonneg hUS (fun i _ _ => hl i y))

/-- The selector is a function of the letter, with no injectivity requirement. -/
lemma minimizers (hS : S.Nonempty) :
    ∃ a : Y → I, ∀ y, a y ∈ S ∧ m P S y = P.p (a y) y := by
  have h : ∀ y, ∃ i ∈ S, m P S y = P.p i y :=
    fun y => attained hS (fun i => P.p i y)
  exact ⟨fun y => (h y).choose, fun y => (h y).choose_spec⟩

variable [DecidableEq I]

/-- Form the actual set of rows, collapsing any repeated choices. -/
lemma selector_bound (a : Y → I) (ha : ∀ y, a y ∈ S) :
    ∃ U ⊆ S, U.Nonempty ∧ U.card ≤ Fintype.card Y ∧
      (∀ y, a y ∈ U) ∧ mass P U ≤ ∑ y, P.p (a y) y := by
  have hmem : ∀ y, a y ∈ univ.image a := fun y => mem_image_of_mem a (mem_univ y)
  refine ⟨univ.image a, ?_, univ_nonempty.image a, card_image_le, hmem,
    sum_le_sum (fun y _ => m_le P (hmem y) y)⟩
  intro i hi
  obtain ⟨y, _, rfl⟩ := mem_image.mp hi
  exact ha y

theorem small_witness (hS : S.Nonempty) :
    ∃ U ⊆ S, U.Nonempty ∧ U.card ≤ Fintype.card Y ∧ mass P U = mass P S := by
  obtain ⟨a, ha⟩ := minimizers P hS
  obtain ⟨U, hUS, hU, hc, _, hu⟩ := selector_bound P a (fun y => (ha y).1)
  refine ⟨U, hUS, hU, hc, le_antisymm ?_ (mass_anti P hU hUS)⟩
  exact hu.trans_eq (sum_congr rfl (fun y _ => (ha y).2.symm))

/-- Pin the row for y to i. The other letters still see minimizing rows. -/
theorem pinned_witness {i : I} (hi : i ∈ S) (y : Y) :
    ∃ U ⊆ S, i ∈ U ∧ U.card ≤ Fintype.card Y ∧
      mass P U ≤ mass P S + (P.p i y - m P S y) := by
  classical
  obtain ⟨a, ha⟩ := minimizers P ⟨i, hi⟩
  let b := fun z => if z = y then i else a z
  have hb : ∀ z, b z ∈ S := by
    intro z
    by_cases h : z = y
    · simpa [b, h] using hi
    · simpa [b, h] using (ha z).1
  obtain ⟨U, hUS, _, hc, hm, hu⟩ := selector_bound P b hb
  refine ⟨U, hUS, by simpa [b] using hm y, hc, hu.trans_eq ?_⟩
  calc
    ∑ z, P.p (b z) z = ∑ z, (m P S z + if z = y then P.p i y - m P S y else 0) := by
      apply sum_congr rfl
      intro z _
      by_cases h : z = y
      · subst z
        simp [b]
      · simp [b, h, (ha z).2]
    _ = _ := by rw [sum_add_distrib, Fintype.sum_ite_eq']; rfl


/-- V must contain all the small witnesses, including ties at the threshold. -/
def Covers (r : Finset I → ℝ) (k : ℕ) (x : ℝ) (S V : Finset I) : Prop :=
  ∀ U ⊆ S, 2 ≤ U.card → U.card ≤ k → r U ≤ x → U ⊆ V

/-- A singleton can have mass exactly x when x = 1. Only a weak
inequality survives in this case. -/
theorem outside {x : ℝ} (hx : x ≤ 1)
    (hc : Covers (mass P) (Fintype.card Y) x S V)
    {i : I} (hi : i ∈ S \ V) (y : Y) :
    x - mass P S ≤ P.p i y - m P S y := by
  obtain ⟨his, hiv⟩ := mem_sdiff.mp hi
  obtain ⟨U, hUS, hiU, hu, hm⟩ := pinned_witness P his y
  have hxU : x ≤ mass P U := by
    by_cases h2 : 2 ≤ U.card
    · exact le_of_lt (lt_of_not_ge (fun h => hiv (hc U hUS h2 hu h hiU)))
    · have hp := card_pos.mpr (show U.Nonempty from ⟨i, hiU⟩)
      obtain ⟨a, rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
      rw [mass_singleton]
      exact hx
  exact sub_le_iff_le_add'.mpr (hxU.trans hm)

/-- A best action on V bounds the loss increment even if V extends beyond S. -/
lemma gap_le (hl : NonnegLoss l) {y : Y} (hy : g l V = cost l V y) (S : Finset I) :
    g l S - g l V ≤ cost l (S \ V) y := by
  have hsub : S ⊆ S \ V ∪ V := by
    intro i hi
    by_cases h : i ∈ V
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi, h⟩)
  have hd : Disjoint (S \ V) V := disjoint_left.mpr (fun _ hi => (mem_sdiff.mp hi).2)
  rw [hy, sub_le_iff_le_add]
  refine (g_le l S y).trans ?_
  unfold cost
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hl i y)

variable [Fintype I]

/-- Split each entry into common and residual mass. Keep the common
part on every letter and the residual part on just one letter outside V. -/
theorem charge (hl : NonnegLoss l) (hS : S.Nonempty) (V : Finset I) (y : Y) :
    mass P S * g l S + ∑ i ∈ S \ V, (P.p i y - m P S y) * l i y ≤ t P l := by
  have hr : ∀ i ∈ S, ∀ z, 0 ≤ (P.p i z - m P S z) * l i z :=
    fun i hi z => mul_nonneg (sub_nonneg.mpr (m_le P hi z)) (hl i z)
  calc
    _ ≤ (∑ z, m P S z * cost l S z) +
        ∑ i ∈ S, ∑ z, (P.p i z - m P S z) * l i z := by
      apply add_le_add
      · rw [mass, sum_mul]
        exact sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (g_le l S z) (m_nonneg P hS z))
      · refine le_trans (sum_le_sum_of_subset_of_nonneg
          (sdiff_subset : S \ V ⊆ S) (fun i hi _ => hr i hi y)) ?_
        exact sum_le_sum (fun i hi => single_le_sum (fun z _ => hr i hi z) (mem_univ y))
    _ = ∑ i ∈ S, ∑ z, P.p i z * l i z := by
      simp only [cost, mul_sum]
      rw [sum_comm (s := univ) (t := S), ← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun z _ => by ring)
    _ ≤ t P l := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => sum_nonneg (fun z _ => mul_nonneg (P.nonneg i z) (hl i z)))

theorem common_charge (hl : NonnegLoss l) (hS : S.Nonempty) :
    mass P S * g l S ≤ t P l := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  simpa using charge P hl hS S y

/-- Equation (4), with any cover, for one question. The proof needs
neither a positive entry in every column nor a zero loss in every row. -/
theorem loss_bound (hl : NonnegLoss l) (hS : S.Nonempty) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hc : Covers (mass P) (Fintype.card Y) x S V) :
    x * (g l S - g l V) ≤ t P l := by
  rcases le_total x (mass P S) with hx | hx
  · calc
      _ ≤ x * g l S := mul_le_mul_of_nonneg_left (sub_le_self _ (g_nonneg hl V)) hx0
      _ ≤ mass P S * g l S := mul_le_mul_of_nonneg_right hx (g_nonneg hl S)
      _ ≤ _ := common_charge P hl hS
  obtain ⟨y, hy⟩ := best l V
  calc
    _ = mass P S * (g l S - g l V) + (x - mass P S) * (g l S - g l V) := by ring
    _ ≤ mass P S * g l S + (x - mass P S) * cost l (S \ V) y := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (sub_le_self _ (g_nonneg hl V)) (mass_nonneg P hS))
        (mul_le_mul_of_nonneg_left (gap_le hl hy S) (sub_nonneg.mpr hx))
    _ ≤ mass P S * g l S + ∑ i ∈ S \ V, (P.p i y - m P S y) * l i y := by
      rw [cost, mul_sum]
      exact add_le_add_left (sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_right (outside P hx1 hc hi y) (hl i y))) _
    _ ≤ _ := charge P hl hS V y

end One


section Sets
variable {S U V : Finset I} {k : ℕ} {x : ℝ} {r : Finset I → ℝ}

def small (S : Finset I) (k : ℕ) : Finset (Finset I) :=
  S.powerset.filter fun U => 2 ≤ U.card ∧ U.card ≤ k

lemma mem_small : U ∈ small S k ↔ U ⊆ S ∧ 2 ≤ U.card ∧ U.card ≤ k := by
  simp only [small, mem_filter, mem_powerset]

lemma small_nonempty (hu : U ∈ small S k) : U.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_small.mp hu).2.1)

variable [DecidableEq I]

/-- The union in scales.md. The predicate is closed at x. -/
def view (r : Finset I → ℝ) (k : ℕ) (x : ℝ) (S : Finset I) : Finset I :=
  ((small S k).filter fun U => r U ≤ x).biUnion id

lemma mem_view {i : I} :
    i ∈ view r k x S ↔ ∃ U ∈ small S k, r U ≤ x ∧ i ∈ U := by
  simp only [view, mem_biUnion, mem_filter, id, and_assoc]

lemma view_sub : view r k x S ⊆ S := by
  intro i hi
  obtain ⟨U, hu, _, hiU⟩ := mem_view.mp hi
  exact (mem_small.mp hu).1 hiU

lemma view_mono {z : ℝ} (hx : x ≤ z) : view r k x S ⊆ view r k z S := by
  intro i hi
  obtain ⟨U, hu, hr, hiU⟩ := mem_view.mp hi
  exact mem_view.mpr ⟨U, hu, hr.trans hx, hiU⟩

theorem view_subset_iff : view r k x S ⊆ V ↔ Covers r k x S V := by
  constructor
  · intro h U hUS h₂ hk hr i hi
    exact h (mem_view.mpr ⟨U, mem_small.mpr ⟨hUS, h₂, hk⟩, hr, hi⟩)
  · intro h i hi
    obtain ⟨U, hu, hr, hiU⟩ := mem_view.mp hi
    obtain ⟨hUS, h₂, hk⟩ := mem_small.mp hu
    exact h U hUS h₂ hk hr hiU

end Sets

section Menu
variable [Fintype J] [Nonempty J] {A : J → Type*}
  [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
  (P : ∀ j, Law I (A j)) {S U V : Finset I} {k : ℕ} {x : ℝ}

/-- The minimum is over the whole menu. Alphabets may differ by question. -/
def r (S : Finset I) : ℝ := least univ (fun j => mass (P j) S)

lemma r_le (S : Finset I) (j : J) : r P S ≤ mass (P j) S := least_le _ (mem_univ j)

lemma minimizing_question (S : Finset I) : ∃ j, r P S = mass (P j) S := by
  obtain ⟨j, _, he⟩ := attained univ_nonempty (fun j => mass (P j) S)
  exact ⟨j, he⟩

lemma r_nonneg (hS : S.Nonempty) : 0 ≤ r P S := by
  obtain ⟨j, hj⟩ := minimizing_question P S
  exact (mass_nonneg (P j) hS).trans_eq hj.symm

lemma r_le_one (hS : S.Nonempty) : r P S ≤ 1 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact (r_le P S j).trans (mass_le_one (P j) hS)

lemma r_anti (hu : U.Nonempty) (hus : U ⊆ S) : r P S ≤ r P U := by
  obtain ⟨j, hj⟩ := minimizing_question P U
  exact ((r_le P S j).trans (mass_anti (P j) hu hus)).trans_eq hj.symm

variable [DecidableEq I]

/-- The same question minimizes on S and on the padded witness. -/
theorem menu_witness (hk : ∀ j, Fintype.card (A j) ≤ k) (hS : S.Nonempty) :
    ∃ U ⊆ S, U.card = min k S.card ∧ r P U = r P S ∧
      ∃ j, mass (P j) U = r P S ∧ mass (P j) S = r P S := by
  obtain ⟨j, hj⟩ := minimizing_question P S
  obtain ⟨T, hts, ht, htc, he⟩ := small_witness (P j) hS
  obtain ⟨U, htu, hus, hu⟩ := exists_subsuperset_card_eq hts
    (le_min (htc.trans (hk j)) (card_le_card hts)) (min_le_right k S.card)
  have h₁ := r_anti P (ht.mono htu) hus
  have h₂ := r_le P U j
  have h₃ : mass (P j) U ≤ r P S :=
    (mass_anti (P j) ht htu).trans_eq (he.trans hj.symm)
  exact ⟨U, hus, hu, le_antisymm (h₂.trans h₃) h₁, j, le_antisymm h₃ (h₁.trans h₂), hj.symm⟩

lemma view_one (hk : 2 ≤ k) (hS : 2 ≤ S.card) : view (r P) k 1 S = S := by
  refine Subset.antisymm view_sub ?_
  intro i hi
  obtain ⟨U, hiu, hus, hu⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hi)
    (show ({i} : Finset I).card ≤ 2 by simp) hS
  have him := singleton_subset_iff.mp hiu
  exact mem_view.mpr ⟨U, mem_small.mpr ⟨hus, hu.ge, hu.le.trans hk⟩,
    r_le_one P ⟨i, him⟩, him⟩

lemma view_empty (hx : x < r P S) : view (r P) k x S = ∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨U, hu, hr, _⟩ := mem_view.mp hi
  exact not_le_of_gt hx ((r_anti P (small_nonempty hu) (mem_small.mp hu).1).trans hr)

variable [Fintype I]

/-- A single cover for the menu suffices simultaneously for every question. -/
theorem menu_loss_bound (hk : ∀ j, Fintype.card (A j) ≤ k) (hS : S.Nonempty)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv : view (r P) k x S ⊆ V)
    (j : J) {l : I → A j → ℝ} (hl : NonnegLoss l) :
    x * (g l S - g l V) ≤ t (P j) l := by
  refine loss_bound (P j) hl hS hx0 hx1 ?_
  intro U hus h₂ hu hmass
  exact view_subset_iff.mp hv U hus h₂ (hu.trans (hk j)) ((r_le P U j).trans hmass)

/-- Equation (4) with V defined literally as the union in the text. -/
theorem equation_four (hk : ∀ j, Fintype.card (A j) ≤ k) (hS : S.Nonempty)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (j : J) {l : I → A j → ℝ} (hl : NonnegLoss l) :
    x * (g l S - g l (view (r P) k x S)) ≤ t (P j) l :=
  menu_loss_bound P hk hS hx0 hx1 (Subset.refl _) j hl

theorem menu_common_charge (hS : S.Nonempty) (j : J) {l : I → A j → ℝ}
    (hl : NonnegLoss l) : r P S * g l S ≤ t (P j) l :=
  (mul_le_mul_of_nonneg_right (r_le P S j) (g_nonneg hl S)).trans
    (common_charge (P j) hl hS)

theorem zero_loss (hr : 0 < r P S) (hS : S.Nonempty) (j : J)
    {l : I → A j → ℝ} (hl : NonnegLoss l) (ht : t (P j) l = 0) : g l S = 0 := by
  refine le_antisymm ?_ (g_nonneg hl S)
  by_contra! hg
  exact not_le_of_gt (mul_pos hr hg) ((menu_common_charge P hS j hl).trans_eq ht)

end Menu


/-! Counting the possible witnesses, with and without multiplicity. -/

def D (n k : ℕ) : ℕ := ∑ a ∈ Icc 2 k, n.choose a
def H (n k : ℕ) : ℕ := ∑ a ∈ Icc 2 k, a * n.choose a

lemma sum_by_size (X : Finset I) (k : ℕ) (w : ℕ → ℕ) :
    ∑ U ∈ small X k, w U.card = ∑ a ∈ Icc 2 k, w a * X.card.choose a := by
  have h : ∀ U ∈ small X k, U.card ∈ Icc 2 k :=
    fun _ hu => mem_Icc.mpr (mem_small.mp hu).2
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) h]
  refine sum_congr rfl ?_
  intro a ha
  have hf : (small X k).filter (fun U => U.card = a) = powersetCard a X := by
    ext U
    rw [mem_filter, mem_small, mem_powersetCard]
    exact ⟨fun hU => ⟨hU.1.1, hU.2⟩, fun hU => ⟨⟨hU.1, hU.2.symm ▸ mem_Icc.mp ha⟩, hU.2⟩⟩
  rw [hf, sum_const_nat (m := w a) (fun U hu => congrArg w (mem_powersetCard.mp hu).2),
    card_powersetCard, mul_comm]

lemma small_count (X : Finset I) (k : ℕ) : (small X k).card = D X.card k := by
  simpa [D] using sum_by_size X k (fun _ => 1)

lemma small_weight (X : Finset I) (k : ℕ) : ∑ U ∈ small X k, U.card = H X.card k :=
  sum_by_size X k id

section Allocation
variable [DecidableEq I] {C : Finset (Finset I)} {q : Finset I → ℝ}
  {X U S : Finset I} {k : ℕ}

/-- Total weight of classes containing U. -/
def load (C : Finset (Finset I)) (q : Finset I → ℝ) (U : Finset I) : ℝ :=
  ∑ S ∈ C.filter (fun S => U ⊆ S), q S

/-- Joint mass of each class and letter. The marginal inequality permits
restricting C to a subcollection of the classes of a lottery. -/
def Admits [Fintype Y] (P : Law I Y) (C : Finset (Finset I)) (q : Finset I → ℝ) : Prop :=
  ∃ d : Finset I → Y → ℝ,
    (∀ S ∈ C, ∀ y, 0 ≤ d S y) ∧
    (∀ S ∈ C, ∑ y, d S y = q S) ∧
    ∀ i y, ∑ S ∈ C.filter (fun S => i ∈ S), d S y ≤ P.p i y

theorem load_le_mass [Fintype Y] {P : Law I Y} (hd : Admits P C q) (hu : U.Nonempty) :
    load C q U ≤ mass P U := by
  obtain ⟨d, hn, hq, hp⟩ := hd
  unfold load
  rw [sum_congr rfl (g := fun S => ∑ y, d S y)
    (fun S hs => (hq S (mem_filter.mp hs).1).symm), sum_comm]
  apply sum_le_sum
  intro y _
  obtain ⟨i, hi, he⟩ := attained hu (fun i => P.p i y)
  refine le_trans ?_ ((hp i y).trans_eq he.symm)
  apply sum_le_sum_of_subset_of_nonneg
  · intro S hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2 hi⟩
  · exact fun S hs _ => hn S (mem_filter.mp hs).1 y

def Controlled (r : Finset I → ℝ) (X : Finset I) (k : ℕ)
    (C : Finset (Finset I)) (q : Finset I → ℝ) : Prop :=
  ∀ U ∈ small X k, load C q U ≤ r U

/-- Select the base before seeing any class weights or allocations. -/
theorem base_exists [Fintype J] [Nonempty J] {A : J → Type*} [∀ j, Fintype (A j)]
    (P : ∀ j, Law I (A j)) (X : Finset I) (k : ℕ) :
    ∃ B : Finset J, B.card ≤ D X.card k ∧
      ∀ C q, (∀ j ∈ B, Admits (P j) C q) → Controlled (r P) X k C q := by
  classical
  let b := fun U => (minimizing_question P U).choose
  refine ⟨(small X k).image b, card_image_le.trans_eq (small_count X k), ?_⟩
  intro C q hd U hu
  have h := hd (b U) (mem_image_of_mem b hu)
  exact (load_le_mass h (small_nonempty hu)).trans_eq (minimizing_question P U).choose_spec.symm

/-- Exchange the order of charging a class and charging a small subset. -/
theorem incidence_sum (hX : ∀ S ∈ C, S ⊆ X) (k : ℕ) (q w : Finset I → ℝ) :
    ∑ S ∈ C, q S * ∑ U ∈ small S k, w U =
      ∑ U ∈ small X k, load C q U * w U := by
  have hf : ∀ S ∈ C, small S k = (small X k).filter (fun U => U ⊆ S) := by
    intro S hs
    ext U
    rw [mem_filter, mem_small, mem_small]
    exact ⟨fun h => ⟨⟨h.1.trans (hX S hs), h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  calc
    _ = ∑ S ∈ C, ∑ U ∈ small X k, if U ⊆ S then q S * w U else 0 := by
      apply sum_congr rfl
      intro S hs
      rw [hf S hs, mul_sum, sum_filter]
    _ = _ := by
      rw [sum_comm]
      simp only [load, sum_mul, sum_filter, ite_mul, zero_mul]

/-- A common charging argument for D and H. The zero-denominator branch
is explicit. No positive class will be assigned to a zero-mass subset. -/
theorem weighted_control {r : Finset I → ℝ} (hX : ∀ S ∈ C, S ⊆ X)
    (hc : Controlled r X k C q) (hr : ∀ U ∈ small X k, 0 ≤ r U)
    (w : Finset I → ℝ) (hw : ∀ U ∈ small X k, 0 ≤ w U) :
    ∑ S ∈ C, q S * ∑ U ∈ small S k, w U / r U ≤ ∑ U ∈ small X k, w U := by
  rw [incidence_sum hX k q (fun U => w U / r U)]
  refine sum_le_sum ?_
  intro U hu
  rcases (hr U hu).eq_or_lt with hz | hp
  · simpa [← hz] using hw U hu
  · rw [← mul_div_assoc, div_le_iff hp, mul_comm (w U)]
    exact mul_le_mul_of_nonneg_right (hc U hu) (hw U hu)

end Allocation


section Sparsity
variable [DecidableEq I] [Fintype J] [Nonempty J] {A : J → Type*}
  [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
  (P : ∀ j, Law I (A j)) {C : Finset (Finset I)} {q : Finset I → ℝ}
  {X S : Finset I} {k : ℕ}

lemma small_equal_mass (hk : ∀ j, Fintype.card (A j) ≤ k) (hk₂ : 2 ≤ k)
    (hs : 2 ≤ S.card) : ∃ U ∈ small S k, r P U = r P S := by
  obtain ⟨U, hus, hu, he, _⟩ := menu_witness P hk
    (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hs))
  exact ⟨U, mem_small.mpr ⟨hus, hu.ge.trans' (le_min hk₂ hs), hu.le.trans (min_le_left _ _)⟩, he⟩

/-- Small-set control implies the load bound for every nontrivial class. -/
theorem load_le_r (hk : ∀ j, Fintype.card (A j) ≤ k) (hk₂ : 2 ≤ k)
    (hc : Controlled (r P) X k C q) (hq : ∀ T ∈ C, 0 ≤ q T)
    (hsx : S ⊆ X) (hs : 2 ≤ S.card) : load C q S ≤ r P S := by
  obtain ⟨U, hu, he⟩ := small_equal_mass P hk hk₂ hs
  obtain ⟨hus, hcard⟩ := mem_small.mp hu
  refine le_trans ?_ ((hc U (mem_small.mpr ⟨hus.trans hsx, hcard⟩)).trans_eq he)
  apply sum_le_sum_of_subset_of_nonneg
  · intro T ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, hus.trans (mem_filter.mp ht).2⟩
  · exact fun T ht _ => hq T (mem_filter.mp ht).1

theorem zero_class (hk : ∀ j, Fintype.card (A j) ≤ k) (hk₂ : 2 ≤ k)
    (hc : Controlled (r P) X k C q) (hq : ∀ T ∈ C, 0 ≤ q T)
    (hsx : S ⊆ X) (hs : 2 ≤ S.card) (hS : S ∈ C) (hr : r P S = 0) : q S = 0 := by
  refine le_antisymm (le_trans ?_ ((load_le_r P hk hk₂ hc hq hsx hs).trans_eq hr)) (hq S hS)
  exact single_le_sum (fun T ht => hq T (mem_filter.mp ht).1)
    (mem_filter.mpr ⟨hS, Subset.refl S⟩)

/-- Equation (1), summing only over classes of size at least two and
positive common mass. C itself may also contain singleton classes. -/
theorem sparsity_one (hk : ∀ j, Fintype.card (A j) ≤ k) (hk₂ : 2 ≤ k)
    (hc : Controlled (r P) X k C q) (hq : ∀ T ∈ C, 0 ≤ q T) (hX : ∀ S ∈ C, S ⊆ X) :
    ∑ S ∈ C.filter (fun S => 2 ≤ S.card ∧ 0 < r P S), q S / r P S ≤ (D X.card k : ℝ) := by
  calc
    _ ≤ ∑ S ∈ C, q S * ∑ U ∈ small S k, 1 / r P U := by
      rw [sum_filter]
      apply sum_le_sum
      intro S hs
      have hn : ∀ U ∈ small S k, 0 ≤ 1 / r P U :=
        fun _ hu => div_nonneg zero_le_one (r_nonneg P (small_nonempty hu))
      split
      · next h =>
          obtain ⟨U, hu, he⟩ := small_equal_mass P hk hk₂ h.1
          have hb := mul_le_mul_of_nonneg_left (single_le_sum hn hu) (hq S hs)
          simpa only [he, ← mul_div_assoc, mul_one] using hb
      · exact mul_nonneg (hq S hs) (sum_nonneg hn)
    _ ≤ ∑ _U ∈ small X k, (1 : ℝ) :=
      weighted_control hX hc (fun _ hu => r_nonneg P (small_nonempty hu))
        (fun _ => 1) (fun _ _ => zero_le_one)
    _ = _ := by simp [small_count]

end Sparsity


/-! Dyadic scales. A prefix of any length is allowed. For positive mass,
sufficiently long prefixes contain every nonzero term. -/

def scale (a : ℕ) : ℝ := 1 / 2 ^ a
def weight (a : ℕ) : ℝ := 2 * 2 ^ a

lemma scale_pos (a : ℕ) : 0 < scale a :=
  div_pos zero_lt_one (pow_pos (by norm_num) _)

@[simp] lemma scale_zero : scale 0 = 1 := by simp [scale]

lemma scale_succ (a : ℕ) : scale (a + 1) = scale a / 2 := by
  rw [scale, scale, pow_succ, div_div]

lemma scale_anti : Antitone scale := by
  apply antitone_nat_of_succ_le
  intro a
  rw [scale_succ]
  linarith only [scale_pos a]

lemma weight_eq (a : ℕ) : weight a = 2 / scale a := by
  rw [scale, div_div_eq_mul_div, div_one, weight]

lemma weight_pos (a : ℕ) : 0 < weight a := by
  rw [weight_eq]
  exact div_pos (by norm_num) (scale_pos a)

lemma below {u : ℝ} (hu : 0 < u) : ∃ a, scale a < u := by
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hu (show (2 : ℝ)⁻¹ < 1 by norm_num)
  exact ⟨a, by simpa only [scale, one_div, inv_pow] using ha⟩

lemma full_weight (n : ℕ) : ∑ a ∈ range n, weight a = 2 * (2 ^ n - 1 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, weight, pow_succ]
    ring

/-- At the last retained index the entire geometric prefix costs at
most 4/u. There is no logarithmic factor for the number of scales. -/
theorem geometric {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ∑ a ∈ range n, (if u ≤ scale a then weight a else 0) ≤ 4 / u := by
  induction n with
  | zero => simpa using div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu.le
  | succ n ih =>
    by_cases h : u ≤ scale n
    · calc
        _ ≤ ∑ a ∈ range (n + 1), weight a := by
          refine sum_le_sum (fun a _ => ?_)
          split
          · exact le_rfl
          · exact (weight_pos a).le
        _ ≤ 4 / u := by
          rw [full_weight, pow_succ, le_div_iff hu]
          have h' := (le_div_iff (pow_pos (by norm_num : (0 : ℝ) < 2) n)).mp h
          linarith only [h', hu]
    · simpa only [sum_range_succ, if_neg h, add_zero] using ih

section Scales
variable [DecidableEq I] {S X : Finset I} {k : ℕ} {R : Finset I → ℝ}

/-- The union bound counts an input once for each witness containing it. -/
theorem view_card_le (R : Finset I → ℝ) (k : ℕ) (x : ℝ) (S : Finset I) :
    ((view R k x S).card : ℝ) ≤
      ∑ U ∈ small S k, if R U ≤ x then (U.card : ℝ) else 0 := by
  rw [← sum_filter]
  let F := (small S k).filter fun U => R U ≤ x
  have hb : (view R k x S).card ≤ ∑ U ∈ F, U.card := card_biUnion_le (t := id)
  simpa only [Nat.cast_sum] using (Nat.cast_le.mpr hb :
    ((view R k x S).card : ℝ) ≤ ((∑ U ∈ F, U.card : ℕ) : ℝ))

def penalty (R : Finset I → ℝ) (k : ℕ) (S : Finset I) (n : ℕ) : ℝ :=
  ∑ a ∈ range n, weight a * ((view R k (scale a) S).card : ℝ)

/-- The scale sum in scales.md, lines 70–72, for every finite prefix. -/
theorem penalty_le (hr : ∀ U ∈ small S k, 0 < R U) (n : ℕ) :
    penalty R k S n ≤ 4 * ∑ U ∈ small S k, (U.card : ℝ) / R U := by
  calc
    _ ≤ ∑ a ∈ range n, weight a *
          ∑ U ∈ small S k, if R U ≤ scale a then (U.card : ℝ) else 0 :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (view_card_le R k (scale a) S) (weight_pos a).le)
    _ = ∑ U ∈ small S k,
          (∑ a ∈ range n, if R U ≤ scale a then weight a else 0) * U.card := by
      simp only [mul_sum, sum_mul, mul_ite, ite_mul, zero_mul, mul_zero]
      rw [sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum (fun U hu => ?_)
      rw [← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (geometric (hr U hu) n) (Nat.cast_nonneg _)

variable [Fintype J] [Nonempty J] {A : J → Type*}
  [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] (P : ∀ j, Law I (A j))

/-- Positive mass supplies a finite stopping index, without assuming a
single uniform positive lower bound on all the probabilities. -/
theorem stabilizes (k : ℕ) (hr : 0 < r P S) :
    ∃ n, ∀ b ≥ n, view (r P) k (scale b) S = ∅ ∧
      penalty (r P) k S b = penalty (r P) k S n := by
  obtain ⟨n, hn⟩ := below hr
  have hem : ∀ a ≥ n, view (r P) k (scale a) S = ∅ :=
    fun _ ha => view_empty P (lt_of_le_of_lt (scale_anti ha) hn)
  refine ⟨n, fun b hb => ⟨hem b hb, Eq.symm (sum_subset (range_mono hb) ?_)⟩⟩
  intro a _ ha
  simp [hem a (le_of_not_gt (fun h => ha (mem_range.mpr h)))]

/-- Any statistic vanishing on the empty class can be recovered by
summing the increments, with one stopping index for all such statistics. -/
theorem recover (hk : 2 ≤ k) (hs : 2 ≤ S.card) (hr : 0 < r P S) :
    ∃ n, ∀ b ≥ n, ∀ f : Finset I → ℝ, f ∅ = 0 →
      ∑ a ∈ range b, (f (view (r P) k (scale a) S) -
        f (view (r P) k (scale (a + 1)) S)) = f S := by
  obtain ⟨n, hn⟩ := stabilizes P k hr
  refine ⟨n, fun b hb f hf => ?_⟩
  rw [sum_range_sub' (fun a => f (view (r P) k (scale a) S)),
    scale_zero, view_one P hk hs, (hn b hb).1, hf, sub_zero]

/-- Bound each increment before dividing by t. This is meaningful even
for a question of zero loss. -/
theorem dyadic_step [Fintype I] (hk : ∀ j, Fintype.card (A j) ≤ k) (hS : S.Nonempty)
    (j : J) {l : I → A j → ℝ} (hl : NonnegLoss l) (a : ℕ) :
    let d := g l (view (r P) k (scale a) S) - g l (view (r P) k (scale (a + 1)) S)
    0 ≤ d ∧ d ≤ weight a * t (P j) l := by
  have ha := scale_anti (Nat.le_succ a)
  have hb : scale (a + 1) ≤ 1 := (scale_anti (Nat.zero_le _)).trans_eq scale_zero
  have he := equation_four P hk hS (scale_pos _).le hb j hl
  refine ⟨sub_nonneg.mpr (g_mono hl (view_mono ha)), ?_⟩
  refine le_trans (sub_le_sub_right (g_mono hl (view_sub (S := S))) _) ?_
  have hw : weight a = 1 / scale (a + 1) := by
    rw [weight_eq, scale_succ, div_div_eq_mul_div, one_mul]
  rw [hw, ← mul_div_right_comm, one_mul]
  exact (le_div_iff' (scale_pos _)).mpr he

variable {C : Finset (Finset I)} {q : Finset I → ℝ}

/-- Sum over all classes, including those of mass zero. Their weights
vanish by the base constraints. The prefix length may vary by class. -/
theorem four_H (hk : ∀ j, Fintype.card (A j) ≤ k) (hk₂ : 2 ≤ k)
    (hc : Controlled (r P) X k C q) (hq : ∀ S ∈ C, 0 ≤ q S)
    (hX : ∀ S ∈ C, S ⊆ X) (hsize : ∀ S ∈ C, 2 ≤ S.card) (N : Finset I → ℕ) :
    ∑ S ∈ C, q S * penalty (r P) k S (N S) ≤ 4 * (H X.card k : ℝ) := by
  calc
    _ ≤ 4 * ∑ S ∈ C, q S * ∑ U ∈ small S k, (U.card : ℝ) / r P U := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro S hs
      have hs' := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hsize S hs))
      rcases (r_nonneg P hs').eq_or_lt with hz | hp
      · rw [zero_class P hk hk₂ hc hq (hX S hs) (hsize S hs) hs hz.symm]
        simp
      · rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (hq S hs)
        apply penalty_le
        exact fun _ hu => lt_of_lt_of_le hp (r_anti P (small_nonempty hu) (mem_small.mp hu).1)
    _ ≤ 4 * ∑ U ∈ small X k, (U.card : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact weighted_control hX hc (fun _ hu => r_nonneg P (small_nonempty hu))
        (fun U => U.card) (fun _ _ => Nat.cast_nonneg _)
    _ = _ := by rw [← Nat.cast_sum, small_weight]

end Scales


/-! A stress test for the cardinality cutoff. Give weight 1 to the
diagonal and 3n to every other entry, then normalize each row. With
diagonal loss, every proper nonempty subset misses a letter that costs
more common mass by itself than the entire threshold. -/

section Sharpness
variable [Fintype I] [DecidableEq I] [Nonempty I]

lemma missing_letter {U : Finset I} (h : U.card < Fintype.card I) : ∃ y, y ∉ U := by
  by_contra! ha
  have he := eq_univ_of_forall ha
  rw [he, card_univ] at h
  exact lt_irrefl _ h

/-- No smaller universal witness arity works for (4), even with all
probabilities strictly positive and a zero in each loss row. -/
theorem cutoff_sharp (hn : 2 ≤ Fintype.card I) :
    ∃ (P : Law I I) (l : I → I → ℝ) (x : ℝ),
      (∀ i y, 0 < P.p i y) ∧ NonnegLoss l ∧ (∀ i, ∃ y, l i y = 0) ∧
      0 < x ∧ x ≤ 1 ∧ x = 2 * t P l ∧ 0 < mass P univ ∧ mass P univ = t P l ∧
      ∀ b < Fintype.card I, view (mass P) b x univ = ∅ ∧
        t P l < x * (g l univ - g l (view (mass P) b x univ)) := by
  let n : ℝ := Fintype.card I
  let Z : ℝ := 1 + (n - 1) * (3 * n)
  have hn' : 2 ≤ n := by
    change 2 ≤ (Fintype.card I : ℝ)
    exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hZ : 3 * n ≤ Z := by
    dsimp only [Z]
    linarith only [mul_nonneg (show 0 ≤ n - 2 by linarith) hn0.le]
  have hz : 0 < Z := by linarith
  let w := fun i y : I => if i = y then (1 : ℝ) else 3 * n
  have hw : ∀ i y, 1 ≤ w i y := by
    intro i y
    dsimp only [w]
    split <;> linarith
  have row : ∀ i, ∑ y, w i y / Z = 1 := by
    intro i
    rw [← sum_div, div_eq_iff hz.ne', one_mul]
    calc
      _ = ∑ y : I, (3 * n - if i = y then 3 * n - 1 else 0) := by
        refine sum_congr rfl (fun y _ => ?_)
        by_cases h : i = y <;> simp [w, h]
      _ = Z := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.sum_ite_eq]
        change n * (3 * n) - (3 * n - 1) = 1 + (n - 1) * (3 * n)
        ring
  have hp : ∀ i y, 0 < w i y / Z :=
    fun i y => div_pos (lt_of_lt_of_le zero_lt_one (hw i y)) hz
  let P : Law I I := ⟨fun i y => w i y / Z, fun i y => (hp i y).le, row⟩
  let l := fun i y : I => if i = y then (1 : ℝ) else 0
  have hl : NonnegLoss l := by
    intro i y
    dsimp only [l]
    split <;> norm_num
  have hg : g l univ = 1 := by
    obtain ⟨y, hy⟩ := best l univ
    rw [hy]
    simp [cost, l]
  have ht : t P l = n / Z := by
    unfold t
    simp only [l, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]
    simp [P, w, n, div_eq_mul_inv]
  have hm : mass P univ = t P l := by
    apply le_antisymm
    · simpa only [hg, mul_one] using common_charge P hl univ_nonempty
    · rw [ht, show n / Z = ∑ _i : I, 1 / Z by simp [n, div_eq_mul_inv]]
      apply sum_le_sum
      intro y _
      obtain ⟨i, _, he⟩ := attained univ_nonempty (fun i => P.p i y)
      exact ((div_le_div_right hz).mpr (hw i y)).trans_eq he.symm
  let x := 2 * n / Z
  have hx : 0 < x := div_pos (by linarith) hz
  have hx1 : x ≤ 1 := (div_le_one hz).mpr (by linarith)
  refine ⟨P, l, x, hp, hl, ?_, hx, hx1, ?_, ?_, hm, ?_⟩
  · intro i
    obtain ⟨y, hy⟩ := missing_letter (U := {i}) (by rw [card_singleton]; exact hn)
    exact ⟨y, if_neg (fun h => hy (mem_singleton.mpr h.symm))⟩
  · rw [ht, ← mul_div_assoc]
  · rw [hm, ht]
    exact div_pos hn0 hz
  · intro b hb
    have he : view (mass P) b x univ = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨U, hu, hmass, _⟩ := mem_view.mp hi
      obtain ⟨y, hy⟩ := missing_letter (lt_of_le_of_lt (mem_small.mp hu).2.2 hb)
      have hu' := small_nonempty hu
      obtain ⟨a, ha, he⟩ := attained hu' (fun i => P.p i y)
      have hne : a ≠ y := fun h => hy (h ▸ ha)
      have hm' : m P U y = 3 * n / Z := by simpa [P, w, hne] using he
      have hlt : x < m P U y := hm'.symm ▸ div_lt_div_of_pos_right (by linarith) hz
      have hle : m P U y ≤ mass P U :=
        single_le_sum (fun z _ => m_nonneg P hu' z) (mem_univ y)
      exact not_le_of_gt hlt (hle.trans hmass)
    refine ⟨he, ?_⟩
    rw [he, g_empty, hg, sub_zero, mul_one, ht]
    exact div_lt_div_of_pos_right (by linarith) hz

end Sharpness

/- Dependency audit for the main statements and intermediate bounds. -/
#print axioms small_witness
#print axioms pinned_witness
#print axioms outside
#print axioms charge
#print axioms loss_bound
#print axioms menu_witness
#print axioms view_subset_iff
#print axioms menu_loss_bound
#print axioms equation_four
#print axioms menu_common_charge
#print axioms zero_loss
#print axioms load_le_mass
#print axioms base_exists
#print axioms weighted_control
#print axioms load_le_r
#print axioms zero_class
#print axioms sparsity_one
#print axioms geometric
#print axioms view_card_le
#print axioms penalty_le
#print axioms stabilizes
#print axioms recover
#print axioms dyadic_step
#print axioms four_H
#print axioms cutoff_sharp

end Zen.CommonScale
end
