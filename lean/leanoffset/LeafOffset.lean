import Bridge
import Rounding

/-!
# One marking for the whole prefix tree

We tile each cell by its children. The child selected by the preferred
suffix starts at the parent's left endpoint. A single shifted grid then
routes every mark, including at ties and through repeated cells.
-/

noncomputable section
open Finset MeasureTheory
open Zen.Rounding.Side

namespace Switch.Global.Offset

/-! ## Packing finitely many children without ordering the alphabet -/

variable {α : Type}

/-- Coordinates are relative to the parent. Empty bands are allowed. -/
structure Packing (s : Finset α) (w d : α → ℝ) : Prop where
  bounds : ∀ z ∈ s, 0 ≤ d z ∧ d z + w z ≤ ∑ v ∈ s, w v
  cover : ∀ x ∈ Set.Ioc (0 : ℝ) (∑ v ∈ s, w v),
    ∃! z, z ∈ s ∧ x ∈ Set.Ioc (d z) (d z + w z)

/-- Start with the distinguished child and append the others on the right. -/
theorem pack_first (s : Finset α) (w : α → ℝ) (hw : ∀ z, 0 ≤ w z) (p : α) (hp : p ∈ s) :
    ∃ d, Packing s w d ∧ d p = 0 := by
  classical
  suffices aux : ∀ r : Finset α, p ∉ r → ∃ d, Packing (insert p r) w d ∧ d p = 0 by
    simpa only [insert_erase hp] using aux (s.erase p) (not_mem_erase p s)
  intro r
  induction r using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.insert_empty]
    refine ⟨fun _ => 0, ⟨?_, ?_⟩, rfl⟩
    · simp
    · intro x hx
      rw [sum_singleton] at hx
      exact ⟨p, ⟨mem_singleton_self _, by simpa only [zero_add] using hx⟩,
        fun _ h => mem_singleton.mp h.1⟩
  | @insert z r hz ih =>
    intro hp'
    obtain ⟨hpz, hpr⟩ := not_or.mp (mt mem_insert.mpr hp')
    obtain ⟨d, h, hd⟩ := ih hpr
    rw [show insert p (insert z r) = insert z (insert p r) by
      ext v
      simp only [mem_insert, or_left_comm]]
    let S := insert p r
    have hzS : z ∉ S := by simp [S, Ne.symm hpz, hz]
    let b := ∑ v ∈ S, w v
    let f := fun v => if v = z then b else d v
    have fz : f z = b := if_pos rfl
    have old (v) (hv : v ∈ S) : f v = d v := if_neg (by rintro rfl; contradiction)
    have ends (v) (hv : v ∈ S) : f v + w v ≤ b := by
      rw [old v hv]
      exact (h.bounds v hv).2
    have total : 0 ≤ b := sum_nonneg fun v _ => hw v
    refine ⟨f, ⟨?_, ?_⟩, (old p (mem_insert_self _ _)).trans hd⟩
    · intro v hv
      rw [sum_insert hzS, add_comm (w z)]
      rcases mem_insert.mp hv with rfl | hv
      · rw [fz]
        exact ⟨total, le_rfl⟩
      · refine ⟨(old v hv).symm ▸ (h.bounds v hv).1, (ends v hv).trans ?_⟩
        exact le_add_of_nonneg_right (hw z)
    · intro x hx
      rw [sum_insert hzS, add_comm (w z)] at hx
      by_cases hxb : x ≤ b
      · obtain ⟨v, ⟨hv, hxv⟩, only⟩ := h.cover x ⟨hx.1, hxb⟩
        refine ⟨v, ⟨mem_insert_of_mem hv, by rwa [old v hv]⟩, ?_⟩
        rintro u ⟨hu, hxu⟩
        rcases mem_insert.mp hu with rfl | hu
        · rw [fz] at hxu
          exact ((not_lt.mpr hxb) hxu.1).elim
        · exact only u ⟨hu, by rwa [old u hu] at hxu⟩
      · refine ⟨z, ⟨mem_insert_self _ _, ?_⟩, ?_⟩
        · rw [fz]
          exact ⟨lt_of_not_ge hxb, hx.2⟩
        · rintro u ⟨hu, hxu⟩
          exact (mem_insert.mp hu).resolve_right fun hv =>
            hxb (hxu.2.trans (ends u hv))

open Switch.Join

variable {I Y Z : Type} [Fintype I] [Fintype Y] [DecidableEq Y] [Fintype Z]
variable (r : Residual I Y) (T : Tree Y) (a : Y → ℕ)

/-- Total residual mass in the cell, summed over the inputs. -/
def width (v : Node Y) : ℝ := Zen.Rounding.mass (fun i => mass (r.E i) v.2)

theorem width_nonneg (v : Node Y) : 0 ≤ width r v :=
  sum_nonneg fun i _ => sum_nonneg fun x _ => r.nn i x

theorem width_root (y : Y) : width r (node T y 0) = Fintype.card I := by
  simp [width, Zen.Rounding.mass, node, T.root, mass, r.total]

theorem width_children (y : Y) (k : ℕ) :
    ∑ v ∈ children T (node T y k), width r v = width r (node T y k) := by
  unfold width Zen.Rounding.mass
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact sum_children T y k (fun v => mass (r.E i) v.2) (r.E i) (fun _ _ => rfl)

/-- The parent node, including its depth, determines all sibling offsets. -/
structure Layout where
  gap : Node Y → Node Y → ℝ
  packed : ∀ y k, Packing (children T (node T y k)) (width r) (gap (node T y k))
  first : ∀ y k, a y < k → gap (node T y k) (node T y (k+1)) = 0

variable {r T a}

/-- The root has no preferred suffix. At every positive depth, validity
identifies a unique descendant and hence the child that must come first. -/
theorem layout_exists (r : Residual I Y) (ha : Valid T a) : Nonempty (Layout r T a) := by
  classical
  have local_pack (v : Node Y) : ∃ d, ∀ y k, node T y k = v →
      Packing (children T v) (width r) d ∧ (a y < k → d (node T y (k+1)) = 0) := by
    by_cases real : ∃ y k, node T y k = v
    · obtain ⟨y, k, rfl⟩ := real
      have pick : ∃ p ∈ children T (node T y k),
          ∀ z j, node T z j = node T y k → a z < j → node T z (j+1) = p := by
        cases k with
        | zero =>
          refine ⟨_, child_mem T y 0, fun z j eq hj => ?_⟩
          have : j = 0 := congrArg Prod.fst eq
          omega
        | succ k =>
          obtain ⟨x, ⟨hx, _⟩, only⟩ := ha.2 y k
          refine ⟨node T x (k+2), mem_image_of_mem _ hx, fun z j eq hj => ?_⟩
          have dep : j = k+1 := congrArg Prod.fst eq
          subst j
          have cell : T.cell z (k+1) = T.cell y (k+1) := congrArg Prod.snd eq
          have hz := only z ⟨cell ▸ T.own z (k+1), Nat.le_of_lt_succ hj⟩
          rw [hz]
      obtain ⟨p, hp, hpref⟩ := pick
      obtain ⟨d, hd, hzero⟩ := pack_first _ _ (width_nonneg r) p hp
      refine ⟨d, fun z j eq => ⟨hd, fun hj => ?_⟩⟩
      rw [hpref z j eq hj, hzero]
    · exact ⟨fun _ => 0, fun y k eq => (real ⟨y, k, eq⟩).elim⟩
  choose d hd using local_pack
  exact ⟨⟨d, fun y k => (hd _ y k rfl).1, fun y k => (hd _ y k rfl).2⟩⟩

namespace Layout

variable (L : Layout r T a)

/-- Absolute left endpoint of a depth-k cell along y. -/
def start (y : Y) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, L.gap (node T y j) (node T y (j+1))

theorem start_succ (y : Y) (k : ℕ) :
    L.start y (k+1) = L.start y k + L.gap (node T y k) (node T y (k+1)) :=
  sum_range_succ _ _

theorem shared (y : Y) (k : ℕ) {z : Y} (hz : z ∈ T.cell y k) :
    L.start z k = L.start y k := by
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  simp only [node, T.agree y j z (T.shrink y lt.le hz),
    T.agree y (j+1) z (T.shrink y lt hz)]

theorem suffix_start (y : Y) {j k : ℕ} (hj : a y ≤ j) (hjk : j ≤ k) :
    L.start y (k+1) = L.start y (j+1) := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [L.start_succ y (k+1), L.first y (k+1) (Nat.lt_succ_of_le (hj.trans hk)), add_zero, ih]

/-- Half-open on the left, closed on the right, as in the threshold test. -/
def interval (y : Y) (k : ℕ) := right.band (L.start y k) (width r (node T y k))

theorem interval_root (y : Y) : L.interval y 0 = right.band 0 (Fintype.card I) := by
  simp [interval, start, width_root]

theorem interval_eq (y : Y) (k : ℕ) {z : Y} (hz : z ∈ T.cell y k) :
    L.interval z k = L.interval y k := by
  rw [interval, interval, L.shared y k hz, show node T z k = node T y k from
    Prod.ext rfl (T.agree y k z hz)]

theorem step_bounds (y : Y) (k : ℕ) :
    L.start y k ≤ L.start y (k+1) ∧
    L.start y (k+1) + width r (node T y (k+1)) ≤ L.start y k + width r (node T y k) := by
  obtain ⟨lo, hi⟩ := (L.packed y k).bounds _ (child_mem T y k)
  rw [width_children] at hi
  rw [L.start_succ, add_assoc]
  exact ⟨le_add_of_nonneg_right lo, add_le_add_left hi _⟩

theorem bounds (y : Y) (k : ℕ) :
    0 ≤ L.start y k ∧ L.start y k + width r (node T y k) ≤ Fintype.card I := by
  induction k with
  | zero => simp [start, width_root]
  | succ k ih =>
    exact ⟨ih.1.trans (L.step_bounds y k).1, (L.step_bounds y k).2.trans ih.2⟩

theorem nested (y : Y) (k : ℕ) : L.interval y (k+1) ⊆ L.interval y k :=
  right.band_subset (L.step_bounds y k).1 (L.step_bounds y k).2

/-- Given a point in a parent, we can follow a child. Any other descendant
whose child interval contains the point must name that very child. -/
theorem descend (y : Y) (k : ℕ) {x : ℝ} (hx : x ∈ L.interval y k) :
    ∃ z ∈ T.cell y k, x ∈ L.interval z (k+1) ∧
      ∀ w ∈ T.cell y k, x ∈ L.interval w (k+1) → z ∈ T.cell w (k+1) := by
  let d := L.gap (node T y k)
  have rel (w) (hw : w ∈ T.cell y k) :
      x ∈ L.interval w (k+1) ↔ x - L.start y k ∈
        Set.Ioc (d (node T w (k+1))) (d (node T w (k+1)) + width r (node T w (k+1))) := by
    have he : node T w k = node T y k := Prod.ext rfl (T.agree y k w hw)
    rw [interval, right_band, L.start_succ, L.shared y k hw, he]
    simp only [Set.mem_Ioc, d, lt_sub_iff_add_lt, sub_le_iff_le_add, add_comm, add_left_comm,
      add_assoc]
  have loc : x - L.start y k ∈ Set.Ioc (0 : ℝ)
      (∑ v ∈ children T (node T y k), width r v) := by
    rw [width_children]
    rw [interval, right_band] at hx
    exact ⟨sub_pos.mpr hx.1, sub_le_iff_le_add'.mpr hx.2⟩
  obtain ⟨v, ⟨hv, hloc⟩, only⟩ := (L.packed y k).cover _ loc
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
  refine ⟨z, hz, (rel z hz).mpr hloc, fun w hw hw' => ?_⟩
  have eq := only (node T w (k+1)) ⟨mem_image_of_mem _ hw, (rel w hw).mp hw'⟩
  rw [show T.cell w (k+1) = T.cell z (k+1) from congrArg Prod.snd eq]
  exact T.own _ _

/-- All decisions up to depth D can be witnessed by one leaf. -/
theorem route_to [Nonempty Y] {x : ℝ} (hx : x ∈ right.band 0 (Fintype.card I)) (D : ℕ) :
    ∃ z, ∀ k ≤ D, ∀ w, z ∈ T.cell w k ↔ x ∈ L.interval w k := by
  induction D with
  | zero =>
    obtain ⟨z⟩ := ‹Nonempty Y›
    refine ⟨z, fun k hk w => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk, T.root, L.interval_root]
    exact iff_of_true (mem_univ _) hx
  | succ D ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz, hxz, only⟩ := L.descend y D ((hy D le_rfl y).mp (T.own y D))
    refine ⟨z, fun k hk w => ?_⟩
    rcases Nat.lt_or_eq_of_le hk with lt | rfl
    · have same : T.cell z k = T.cell y k := T.agree y k z (T.shrink y (Nat.le_of_lt_succ lt) hz)
      rw [← hy k (Nat.le_of_lt_succ lt) w]
      constructor
      · intro hw
        rw [← T.agree w k z hw, same]
        exact T.own _ _
      · intro hw
        rw [← T.agree w k y hw, ← same]
        exact T.own _ _
    · constructor
      · intro hw
        rwa [← L.interval_eq w (D+1) hw]
      · intro hw
        have hyw := (hy D le_rfl w).mpr (L.nested w D hw)
        apply only w _ hw
        rw [T.agree w D y hyw]
        exact T.own _ _

end Layout

/-- A bijection labels the marks. No distributional property of this
labelling, or of any individual mark's destination, is needed. -/
def point (u : ℝ) (i : I) : ℝ := u + ((Fintype.equivFin I i).val : ℝ)

theorem grid_iff_point {u x : ℝ} :
    x ∈ grid (Fintype.card I) u ↔ ∃ i : I, point u i = x := by
  rw [grid_mem]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨(Fintype.equivFin I).symm k, by simp [point]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fintype.equivFin I i, rfl⟩

namespace Layout

variable (L : Layout r T a) {u : ℝ} {m : I → Y}

/-- Exact membership, including the terminal cell and the root. -/
def Placed (u : ℝ) (m : I → Y) : Prop :=
  ∀ i y k, k ≤ T.n y + 1 → (m i ∈ T.cell y k ↔ point u i ∈ L.interval y k)

theorem place (hu : u ∈ right.band 0 1) : ∃! m, L.Placed u m := by
  haveI : Nonempty Y := by
    by_contra hempty
    haveI : IsEmpty Y := not_nonempty_iff.mp hempty
    have bad := r.B.total
    simp at bad
  have route (i : I) := L.route_to
    (right.grid_in_root hu (grid_iff_point.mpr ⟨i, rfl⟩)) (height T + 1)
  choose m hm using route
  have ok : L.Placed u m := fun i y k hk =>
    hm i k (hk.trans (Nat.succ_le_succ (height_le T y))) y
  refine ⟨m, ok, fun n hn => funext fun i => ?_⟩
  have mem := (hn i (m i) _ le_rfl).mpr ((ok i (m i) _ le_rfl).mp (T.own _ _))
  rwa [T.leaf, mem_singleton] at mem

variable {L}

/-- On a leaf, one input has residual zero. Even if all the other entries
equal one, the open left endpoint prevents all grid points from fitting. -/
theorem Placed.spread (h : L.Placed u m) : Spread m := by
  intro y
  obtain ⟨i, hi⟩ := r.hit y
  have small (j : I) : r.E j y ≤ 1 :=
    (single_le_sum (s := univ) (f := r.E j) (fun z _ => r.nn j z) (mem_univ y)).trans_eq
      (r.total j)
  have cap : width r (node T y (T.n y + 1)) ≤ (Fintype.card I : ℝ) - 1 := by
    have hb := Zen.Rounding.mass_le (p := fun j => r.E j y) small i
    simpa [width, node, T.leaf, mass, hi] using hb
  by_contra bad
  have all (k : Fin (Fintype.card I)) :
      u + (k.val : ℝ) ∈ Set.Ioc (L.start y (T.n y+1))
        (L.start y (T.n y+1) + width r (node T y (T.n y+1))) := by
    have hg : u + (k.val : ℝ) ∈ grid (Fintype.card I) u := grid_mem.mpr ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := grid_iff_point.mp hg
    rw [← hj, ← right_band]
    apply (h j y _ le_rfl).mp
    rw [T.leaf, mem_singleton]
    exact not_not.mp fun hne => bad ⟨j, hne⟩
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have lo := (all ⟨0, pos⟩).1
  have hi' := (all ⟨Fintype.card I - 1, by omega⟩).2
  simp only [Nat.cast_zero, add_zero, Nat.cast_sub pos, Nat.cast_one] at lo hi'
  linarith

/-- Geometric splitting produces actual indices inside and outside the cell. -/
theorem Placed.split (h : L.Placed u m) (y : Y) (k : ℕ) (hk : k ≤ T.n y + 1)
    (hs : right.split (Fintype.card I) u (L.start y k) (width r (node T y k))) :
    (∃ i, m i ∈ T.cell y k) ∧ ∃ i, m i ∉ T.cell y k := by
  obtain ⟨x, hx⟩ := card_pos.mp hs.1
  obtain ⟨hg, hb⟩ := right.mem_hits.mp hx
  obtain ⟨i, rfl⟩ := grid_iff_point.mp hg
  refine ⟨⟨i, (h i y k hk).mpr hb⟩, ?_⟩
  by_contra no
  have sub : grid (Fintype.card I) u ⊆
      right.hits (Fintype.card I) u (L.start y k) (width r (node T y k)) := by
    intro x hx
    refine right.mem_hits.mpr ⟨hx, ?_⟩
    obtain ⟨j, rfl⟩ := grid_iff_point.mp hx
    exact (h j y k hk).mp (not_not.mp fun hn => no ⟨j, hn⟩)
  have hc := card_le_card sub
  rw [grid_card] at hc
  exact (not_le.mpr hs.2) hc

/-- The start of the terminal cell works for every report in the suffix. -/
def cut (L : Layout r T a) (y : Y) := L.start y (T.n y + 1)

theorem Placed.covers (h : L.Placed u m) (hu : u ∈ right.band 0 1) (y : Y) :
    active r T a y (right.phase (L.cut y) u) ⊆ splits T m a y := by
  intro j hj
  simp only [active, mem_filter] at hj
  obtain ⟨hr, ha, hactive⟩ := hj
  have hjn := mem_range.mp hr
  have he : L.cut y = L.start y (j+1) := L.suffix_start y ha hjn.le
  rw [he] at hactive
  have nn (i) : 0 ≤ e r T y j i := sum_nonneg fun z _ => r.nn i z
  have small (i) : e r T y j i ≤ 1 := by
    rw [← r.total i]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => r.nn i z)
  obtain ⟨lo, hi⟩ := L.bounds y (j+1)
  have hs := Zen.Rounding.active_split (p := e r T y j) right hu lo hi nn small hactive
    (Or.inl rfl)
  simp only [splits, mem_filter]
  exact ⟨hr, ha, h.split y (j+1) (Nat.succ_le_succ hjn.le) hs⟩

end Layout

/-! ## Exact chain score and the integral over one common offset -/

/-- Adding candidates increases the pointwise maximum. When the smaller
chain is empty, normalization of one actual switch law gives the bound. -/
theorem chain_mono (W : Laws T Z) (y : Y) {A B : Finset ℕ}
    (hab : A ⊆ B) (hb : B ⊆ range (T.n y)) : chain W y A ≤ chain W y B := by
  unfold chain
  split
  next ha =>
    rw [dif_pos (ha.mono hab)]
    exact sub_le_sub_right (sum_le_sum fun z _ => sup'_mono _ hab ha) _
  next =>
    split
    next h =>
      obtain ⟨j, hj⟩ := h
      apply sub_nonneg.mpr
      rw [← W.total y j (mem_range.mp (hb hj)).le]
      exact sum_le_sum fun z _ =>
        (le_max_left _ _).trans (le_sup' (fun k => max (W.L y k z) (W.L y (k+1) z)) hj)
    next => exact le_rfl

theorem Layout.Placed.score_le {L : Layout r T a} {u : ℝ} {m : I → Y}
    (h : L.Placed u m) (hu : u ∈ right.band 0 1) (W : Laws T Z) :
    (∑ y, chain W y (active r T a y (right.phase (L.cut y) u))) ≤ score W m a := by
  refine sum_le_sum fun y _ => chain_mono W y (h.covers hu y) ?_
  intro j hj
  simp only [splits, mem_filter] at hj
  exact hj.1

/-- A finite mask gives an integrable function even for a completely
arbitrary real-valued score. Reindex by Fin and recover the original set
of report indices exactly. -/
theorem active_integrable (r : Residual I Y) (T : Tree Y) (a : Y → ℕ) (y : Y)
    (g : Finset ℕ → ℝ) : Integrable (fun t => g (active r T a y t)) uniform := by
  classical
  let mask : ℝ → Set (Fin (T.n y)) := fun t => {j | j.val ∈ active r T a y t}
  have hm (j : Fin (T.n y)) : MeasurableSet {t | j ∈ mask t} := by
    by_cases h : a y ≤ j.val
    · simp only [mask, Set.mem_setOf_eq, active, mem_filter, mem_range, j.isLt, h, true_and]
      exact Zen.Rounding.Tree.measurable_active (e r T y j.val)
    · simp [mask, active, h]
  let unpack := fun s : Set (Fin (T.n y)) => s.toFinset.image Fin.val
  have he (t : ℝ) : unpack (mask t) = active r T a y t := by
    ext j
    simp only [unpack, mem_image, Set.mem_toFinset, mask, Set.mem_setOf_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hj
      have hj' := hj
      simp only [active, mem_filter, mem_range] at hj'
      exact ⟨⟨j, hj'.1⟩, hj, rfl⟩
  simpa only [he] using
    Zen.Rounding.Tree.finite_score_integrable mask hm (fun s => g (unpack s))

local instance : IsProbabilityMeasure uniform := ⟨uniform_total⟩

/-- Expectation uses the marginal law of each translated phase. No joint
independence is necessary, and the offset realizing the bound is common. -/
theorem common_shift (b : Y → ℝ) (f : Y → ℝ → ℝ) (hf : ∀ y, Integrable (f y) uniform) :
    ∃ u ∈ right.band 0 1,
      (∑ y, ∫ t, f y t ∂uniform) ≤ ∑ y, f y (right.phase (b y) u) := by
  have shifted (y : Y) : Integrable (fun u => f y (right.phase (b y) u)) uniform :=
    ((right.phase_uniform (b y)).integrable_comp (hf y).aestronglyMeasurable).mpr (hf y)
  have eq : (∫ u, ∑ y, f y (right.phase (b y) u) ∂uniform) =
      ∑ y, ∫ t, f y t ∂uniform := by
    rw [integral_finset_sum _ (fun y _ => shifted y)]
    refine sum_congr rfl fun y _ => ?_
    have hp := right.phase_uniform (b y)
    have hm : AEStronglyMeasurable (f y) (Measure.map (right.phase (b y)) uniform) :=
      hp.map_eq.symm ▸ (hf y).aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]
  have hint := integrable_finset_sum univ (fun y _ => shifted y)
  obtain ⟨u, hu, hle⟩ := exists_not_mem_null_integral_le hint (ae_iff.mp right.unit_ae)
  rw [← eq]
  exact ⟨u, not_not.mp hu, hle⟩

/-- The witness is obtained by a single grid on this very layout. -/
theorem Layout.one_offset (L : Layout r T a) (W : Laws T Z) :
    ∃ u ∈ right.band 0 1, ∃ m : I → Y, L.Placed u m ∧ Spread m ∧
      (∑ y, ∫ t, chain W y (active r T a y t) ∂uniform) ≤ score W m a := by
  obtain ⟨u, hu, hle⟩ := common_shift L.cut
    (fun y t => chain W y (active r T a y t))
    (fun y => active_integrable r T a y (chain W y))
  obtain ⟨m, hm, _⟩ := L.place hu
  exact ⟨u, hu, m, hm, hm.spread, hle.trans (hm.score_le hu W)⟩

/-- Chapter 3, from the integrated preferred suffixes to the finite score
of a single legal marking. Repeated cells and zero entries are allowed. -/
theorem exists_marking (r : Residual I Y) (W : Laws T Z) (a : Y → ℕ) (ha : Valid T a) :
    ∃ m : I → Y, Spread m ∧
      (∑ y, ∫ t, chain W y (active r T a y t) ∂uniform) ≤ score W m a := by
  obtain ⟨L⟩ := layout_exists r ha
  obtain ⟨_, _, m, _, hspread, hle⟩ := L.one_offset W
  exact ⟨m, hspread, hle⟩

/-! ## Why the raw threshold cannot be used on every branch

Two inputs, four binary forks and one perfect report per path suffice.
The first bit of a fork determines which residual puts half a unit there.
All four forks are active for an entire interval of raw thresholds.
-/

namespace RawThreshold

abbrev Leaf := (Bool × Bool) × Bool

def cell (y : Leaf) : ℕ → Finset Leaf
  | 0 => univ
  | 1 => {(y.1, true), (y.1, false)}
  | _ + 2 => {y}

theorem fork_mem (x y : Leaf) : x ∈ cell y 1 ↔ x.1 = y.1 := by
  rcases x with ⟨p, _ | _⟩ <;> simp [cell]

def tree : Tree Leaf where
  n _ := 1
  cell := cell
  root _ := rfl
  own y k := by
    match k with
    | 0 => exact mem_univ _
    | 1 => exact (fork_mem y y).mpr rfl
    | _ + 2 => exact mem_singleton_self _
  shrink y := by
    intro j k h
    match j, k with
    | 0, _ => exact subset_univ _
    | 1, 1 => exact Subset.rfl
    | 1, _ + 2 => exact singleton_subset_iff.mpr ((fork_mem y y).mpr rfl)
    | _ + 2, _ + 2 => exact Subset.rfl
    | _ + 1, 0 | _ + 2, 1 => omega
  agree y k x h := by
    match k with
    | 0 => rfl
    | 1 => simp only [cell, (fork_mem x y).mp h]
    | _ + 2 => rw [show x = y from mem_singleton.mp h]
  leaf _ := rfl

def pref (y : Leaf) := if y.2 then 0 else 1

theorem valid : Valid tree pref := by
  refine ⟨fun y => ?_, fun y k => ?_⟩
  · change pref y ≤ 1
    unfold pref
    split <;> omega
  · cases k with
    | zero =>
      refine ⟨(y.1, true), ⟨(fork_mem _ _).mpr rfl, by simp [pref]⟩, ?_⟩
      rintro ⟨p, _ | _⟩ ⟨h, hle⟩
      · simp [pref] at hle
      · exact Prod.ext ((fork_mem _ _).mp h) rfl
    | succ k =>
      refine ⟨y, ⟨mem_singleton_self _, ?_⟩, fun _ hx => mem_singleton.mp hx.1⟩
      unfold pref
      split <;> omega

theorem reduced : Reduced tree := by
  intro y j hj
  change j < 1 at hj
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)]
  refine ⟨(y.1, !y.2), (fork_mem _ _).mpr rfl, ?_⟩
  change (y.1, !y.2) ∉ ({y} : Finset Leaf)
  rcases y with ⟨p, _ | _⟩ <;> simp

def residual : Residual Bool Leaf where
  B := {
    p := fun _ => 1 / 8
    pos := fun _ => by norm_num
    total := by norm_num [Leaf, Fintype.sum_prod_type, Fintype.sum_bool] }
  q := 1 / 2
  pos := by norm_num
  small := by norm_num
  E i y := if y.1.1 = i ∧ y.2 = true then 1 / 2 else 0
  nn _ _ := by
    dsimp only
    split <;> norm_num
  total i := by cases i <;> norm_num [Leaf, Fintype.sum_prod_type, Fintype.sum_bool]
  hit y := by
    refine ⟨!y.1.1, ?_⟩
    dsimp only
    cases y.1.1 <;> simp

/-- A deterministic signal distinguishes the two adjacent switch laws. -/
def perfect : Laws tree Bool where
  L _ k z := if decide (k = 0) = z then 1 else 0
  pos _ _ _ _ := by
    dsimp only
    split <;> norm_num
  total _ _ _ := by simp

theorem mem_active {t : ℝ} (ht : 0 < t) (hle : t ≤ 1 / 2) (y : Leaf) (j : ℕ) :
    j ∈ active residual tree pref y t ↔ j < 1 ∧ pref y ≤ j := by
  simp only [active, mem_filter, mem_range]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_⟩
  rintro ⟨hj, hp⟩
  have he (i : Bool) : e residual tree y 0 i = if y.1.1 = i then 1 / 2 else 0 := by
    simp [e, mass, residual, tree, cell]
  refine ⟨hj, hp, ?_⟩
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)]
  refine ⟨⟨!y.1.1, ?_⟩, y.1.1, ?_⟩
  · rw [he, if_neg (by cases y.1.1 <;> simp)]
    exact ht
  · rwa [he, if_pos rfl]

/-- Even without requiring spread, no marking reaches the raw score.
The fork with the opposite first bit to mark false and the opposite
second bit to mark true is certainly missed. -/
theorem raw_fails {t : ℝ} (ht : 0 < t) (hle : t ≤ 1 / 2) (m : Bool → Leaf) :
    score perfect m pref < ∑ y, chain perfect y (active residual tree pref y t) := by
  let y : Leaf := ((! (m false).1.1, ! (m true).1.2), true)
  have missed (i : Bool) : m i ∉ tree.cell y 1 := by
    intro h
    have eq := (fork_mem (m i) y).mp h
    cases i with
    | false =>
      have bad : (m false).1.1 = ! (m false).1.1 := congrArg Prod.fst eq
      cases h : (m false).1.1 <;> simp [h] at bad
    | true =>
      have bad : (m true).1.2 = ! (m true).1.2 := congrArg Prod.snd eq
      cases h : (m true).1.2 <;> simp [h] at bad
  have empty : splits tree m pref y = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro j hj
    simp only [splits, mem_filter, mem_range] at hj
    obtain ⟨hj, _, ⟨i, hi⟩, _⟩ := hj
    change j < 1 at hj
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)] at hi
    exact missed i hi
  have full : active residual tree pref y t = {0} := by
    ext j
    rw [mem_active ht hle, mem_singleton]
    change j < 1 ∧ 0 ≤ j ↔ j = 0
    omega
  refine sum_lt_sum (fun z _ => chain_mono perfect z ?_ ?_) ⟨y, mem_univ _, ?_⟩
  · intro j hj
    simp only [splits, mem_filter, mem_range] at hj
    exact (mem_active ht hle z j).mpr ⟨hj.1, hj.2.1⟩
  · intro j hj
    exact mem_range.mpr ((mem_active ht hle z j).mp hj).1
  · rw [empty, full]
    norm_num [chain, perfect, Fintype.sum_bool]

end RawThreshold

#print axioms Layout.one_offset
#print axioms exists_marking
#print axioms RawThreshold.valid
#print axioms RawThreshold.reduced
#print axioms RawThreshold.raw_fails

end Switch.Global.Offset
