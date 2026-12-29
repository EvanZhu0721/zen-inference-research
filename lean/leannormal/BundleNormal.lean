import BundleBad
import Mathlib.Data.Real.Archimedean

/-!
# From full report tables to the strict two-report separation

All raw masses below are joint masses, including the probabilities of the
reports already observed. Only the normalized problem uses likelihood ratios.
The order of the updates matters: the second flag may differ from the first.
-/

noncomputable section

namespace BundleNormal

open Finset
open BundleBad (Device Row)

/-- The two full rows are the laws of the report before and after reading. -/
structure Table (I : Type) [Fintype I] where
  a : I → ℝ
  b : I → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ i, 0 ≤ b i
  sum_a : ∑ i, a i = 1
  sum_b : ∑ i, b i = 1

variable {I J : Type} [Fintype I] [Fintype J]

namespace Table

variable (E : Table I)

/-- Keep all symbols with positive unread probability, even when b vanishes. -/
abbrev Support := {i : I // 0 < E.a i}

theorem sum_support (f : I → ℝ) (h : ∀ i, E.a i = 0 → f i = 0) :
    ∑ i : E.Support, f i.val = ∑ i, f i := by
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ _ (fun _ => rfl)
  intro i hi
  apply h i
  exact le_antisymm (le_of_not_gt fun hp => hi ⟨⟨i, hp⟩, rfl⟩) (E.ha i)

/-- Read mass on the unread support. Mass on read-only symbols is excluded. -/
def overlapRead := ∑ i, if 0 < E.a i then E.b i else 0

/-- Unread mass on the read support. -/
def overlapUnread := ∑ i, if 0 < E.b i then E.a i else 0

theorem read_sum :
    ∑ i : E.Support, E.a i * (E.b i / E.a i) = E.overlapRead := by
  unfold overlapRead
  rw [← E.sum_support _ (by intro i hi; simp [hi])]
  exact sum_congr rfl fun i _ => by rw [mul_div_cancel₀ _ i.property.ne', if_pos i.property]

theorem overlapRead_le : E.overlapRead ≤ 1 := by
  calc
    _ ≤ ∑ i, E.b i := sum_le_sum fun i _ => by
      split
      · exact le_rfl
      · exact E.hb i
    _ = 1 := E.sum_b

/-- The exact interface used by BundleBad. -/
def device : Device E.Support where
  a i := E.a i
  r i := E.b i / E.a i
  pos i := i.property
  nn i := div_nonneg (E.hb i) i.property.le
  total := (E.sum_support E.a fun _ h => h).trans E.sum_a
  mean_le := E.read_sum.le.trans E.overlapRead_le

theorem mean_eq : E.device.mean = E.overlapRead := E.read_sum

/-- The exact deficit if any read-only reports are present. -/
theorem missing_read :
    1 - E.device.mean = ∑ i, if E.a i = 0 then E.b i else 0 := by
  rw [E.mean_eq, overlapRead, ← E.sum_b, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases (E.ha i).eq_or_lt with h | h
  · simp [← h]
  · rw [if_pos h, if_neg h.ne', sub_self]

theorem mul_ratio (i : E.Support) : E.a i * E.device.r i = E.b i :=
  mul_div_cancel₀ _ i.property.ne'

theorem ratio_pos (i : E.Support) : 0 < E.device.r i ↔ 0 < E.b i := by
  rw [← E.mul_ratio i, mul_pos_iff_of_pos_left i.property]

theorem rho_eq : E.device.rho = E.overlapUnread := by
  unfold overlapUnread
  rw [← E.sum_support _ (by intro i hi; simp [hi])]
  apply sum_congr rfl
  intro i _
  change E.a i * (if 0 < E.device.r i then 1 else 0) = _
  by_cases hb : 0 < E.b i
  · rw [if_pos ((E.ratio_pos i).mpr hb), if_pos hb, mul_one]
  · rw [if_neg (mt (E.ratio_pos i).mp hb), if_neg hb, mul_zero]

/-- A single *value* on the common support. Multiple symbols may realize it. -/
def oneSlope : Prop :=
  ∃ l : ℝ, 0 < l ∧ (∃ i, 0 < E.a i ∧ 0 < E.b i) ∧
    ∀ i, 0 < E.a i → 0 < E.b i → E.b i = E.a i * l

theorem one_iff : E.device.onePositive ↔ E.oneSlope := by
  constructor
  · rintro ⟨i, hi, same⟩
    refine ⟨E.device.r i, hi, ⟨i, i.property, (E.ratio_pos i).mp hi⟩, ?_⟩
    intro j hj hk
    have he := same ⟨j, hj⟩ ((E.ratio_pos ⟨j, hj⟩).mpr hk)
    exact (E.mul_ratio ⟨j, hj⟩).symm.trans (congrArg (E.a j * ·) he)
  · rintro ⟨l, _, ⟨i, hi, hk⟩, same⟩
    have he (j : E.Support) (hj : 0 < E.device.r j) : E.device.r j = l :=
      mul_left_cancel₀ j.property.ne' ((E.mul_ratio j).trans
        (same j j.property ((E.ratio_pos j).mp hj)))
    have hp := (E.ratio_pos ⟨i, hi⟩).mpr hk
    exact ⟨⟨i, hi⟩, hp, fun j hj => (he j hj).trans (he _ hp).symm⟩

/-- A supporting slope attained at a symbol of positive unread mass. -/
def Peak (R : ℝ) : Prop :=
  (∀ i, 0 < E.a i → E.b i ≤ E.a i * R) ∧
  ∃ i, 0 < E.a i ∧ E.b i = E.a i * R

theorem peak_iff (R : ℝ) :
    E.Peak R ↔ (∀ i, E.device.r i ≤ R) ∧ ∃ i, E.device.r i = R := by
  constructor
  · rintro ⟨upper, i, hi, eq⟩
    refine ⟨fun j => ?_, ⟨⟨i, hi⟩, ?_⟩⟩
    · exact (mul_le_mul_left j.property).mp ((E.mul_ratio j).le.trans (upper j j.property))
    · exact mul_left_cancel₀ hi.ne' ((E.mul_ratio ⟨i, hi⟩).trans eq)
  · rintro ⟨upper, i, rfl⟩
    exact ⟨fun j hj => (E.mul_ratio ⟨j, hj⟩).symm.le.trans
      (mul_le_mul_of_nonneg_left (upper ⟨j, hj⟩) hj.le), i, i.property, (E.mul_ratio i).symm⟩

theorem maximum : ∃ z, ∀ j, E.device.r j ≤ E.device.r z := by
  have h : (univ : Finset E.Support).Nonempty := by
    by_contra hn
    have ht := E.device.total
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨z, _, hz⟩ := exists_max_image univ E.device.r h
  exact ⟨z, fun j => hz j (mem_univ _)⟩

end Table

variable (E : Table I) (W : Table J)

/-- Theorem 1 of the bundling derivation, stated using the full table entries. -/
def Pass : Prop :=
  ∃ R, W.Peak R ∧ (R ≤ 1 ∨ E.overlapUnread = 0 ∨
    (1 < R ∧ E.oneSlope ∧
      (R-1)*(1-E.overlapRead) ≤ (E.overlapRead-E.overlapUnread)*(1-W.overlapRead)))

theorem pass_iff (z : W.Support) (hz : ∀ j, W.device.r j ≤ W.device.r z) :
    Pass E W ↔ BundleBad.casesOfTheorem E.device W.device (W.device.r z) := by
  unfold BundleBad.casesOfTheorem
  rw [E.rho_eq, E.mean_eq, W.mean_eq, E.one_iff]
  constructor
  · rintro ⟨R, peak, good⟩
    obtain ⟨hu, j, rfl⟩ := (W.peak_iff R).mp peak
    rw [le_antisymm (hz j) (hu z)] at good
    rcases good with h | h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro good
    refine ⟨W.device.r z, (W.peak_iff _).mpr ⟨hz, z, rfl⟩, ?_⟩
    rcases le_or_lt (W.device.r z) 1 with h | h
    · exact Or.inl h
    · exact Or.inr ((good.resolve_left h.not_le).imp_right (fun k => ⟨h, k⟩))

namespace Table

/-- Chapter 3, (2), before multiplying by the next conditional text law. -/
def after (i : I) (p u : ℝ) := E.b i * p + (E.a i - E.b i) * u

theorem after_sum (p u : ℝ) : ∑ i, E.after i p u = p := by
  simp only [after, sum_add_distrib, ← sum_mul, sum_sub_distrib, E.sum_b, E.sum_a]
  ring

theorem supply_le (i : I) {p u : ℝ} (hp : u ≤ p) : E.a i * u ≤ E.after i p u := by
  unfold after
  linarith only [mul_le_mul_of_nonneg_left hp (E.hb i)]

theorem after_eq (i : E.Support) (p u : ℝ) :
    E.after i p u = E.a i * (u + E.device.r i * (p-u)) := by
  unfold after
  rw [mul_add, ← mul_assoc, E.mul_ratio]
  ring

/-- Raw joint mass remaining unread after the opportunity to read between reports. -/
def Keeps (u : ℝ) (h : I → ℝ) : Prop := ∀ i, 0 ≤ h i ∧ h i ≤ E.a i * u

/-- The same decision expressed per unit of first unread-report probability. -/
def norm (h : I → ℝ) (i : E.Support) := h i / E.a i

def liftKeep (w : E.Support → ℝ) (i : I) :=
  if hi : 0 < E.a i then E.a i * w ⟨i, hi⟩ else 0

def idle (u : ℝ) (i : I) := E.a i * u

variable {u : ℝ} {h : I → ℝ} {w : E.Support → ℝ}

theorem zero_keep (hk : E.Keeps u h) {i : I} (hi : E.a i = 0) : h i = 0 :=
  le_antisymm (by simpa only [hi, zero_mul] using (hk i).2) (hk i).1

theorem norm_keeps (hk : E.Keeps u h) :
    ∀ i, 0 ≤ E.norm h i ∧ E.norm h i ≤ u := by
  intro i
  exact ⟨div_nonneg (hk i).1 i.property.le, (div_le_iff i.property).mpr
    (by rw [mul_comm]; exact (hk i).2)⟩

theorem lift_keeps (hu : 0 ≤ u) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ u) :
    E.Keeps u (E.liftKeep w) := by
  intro i
  unfold liftKeep
  split
  next hi => exact ⟨mul_nonneg hi.le (hw ⟨i, hi⟩).1,
    mul_le_mul_of_nonneg_left (hw ⟨i, hi⟩).2 hi.le⟩
  next => exact ⟨le_rfl, mul_nonneg (E.ha i) hu⟩

theorem norm_lift (w : E.Support → ℝ) : E.norm (E.liftKeep w) = w := by
  funext i
  unfold norm liftKeep
  rw [dif_pos i.property, mul_div_cancel_left₀ _ i.property.ne']

theorem lift_norm (hk : E.Keeps u h) : E.liftKeep (E.norm h) = h := by
  funext i
  unfold liftKeep norm
  split
  next hi => exact mul_div_cancel₀ _ hi.ne'
  next hi => exact (E.zero_keep hk (le_antisymm (le_of_not_gt hi) (E.ha i))).symm

/-- An actual additional read of mass d leaves h = a u - d. The same
subtraction recovers d from h. Both are measured before normalization. -/
theorem spend_iff (u : ℝ) (d : I → ℝ) :
    E.Keeps u (fun i => E.idle u i - d i) ↔ E.Keeps u d := by
  unfold Keeps idle
  simp only [sub_nonneg, sub_le_self_iff, and_comm]

theorem idle_keeps (hu : 0 ≤ u) : E.Keeps u (E.idle u) :=
  fun i => ⟨mul_nonneg (E.ha i) hu, le_rfl⟩

theorem norm_idle (u : ℝ) : E.norm (E.idle u) = fun _ => u :=
  funext fun i => mul_div_cancel_left₀ _ i.property.ne'

end Table

/-- At a fixed first block p and q are the two joint masses. The forced
intermediate edge has conditional probability one. -/
def Legal (p q u : ℝ) (h : I → ℝ) : Prop := 0 ≤ u ∧ u ≤ p ∧ u ≤ q ∧ E.Keeps u h

theorem intermediate_fits {p q u : ℝ} {h : I → ℝ} (hl : Legal E p q u h) (i : I) :
    BundleBad.fits (E.after i p u) (E.after i q u) (h i) :=
  ⟨(hl.2.2.2 i).1, (hl.2.2.2 i).2.trans (E.supply_le i hl.2.1),
    (hl.2.2.2 i).2.trans (E.supply_le i hl.2.2.1)⟩

/-- The second device sees h, not the earlier flag mass a_i u. -/
def arrival (p u : ℝ) (h : I → ℝ) (i : I) (j : J) :=
  W.after j (E.after i p u) (h i)

def supply (h : I → ℝ) (i : I) (j : J) := W.a j * h i

theorem arrival_sum (p u : ℝ) (h : I → ℝ) :
    ∑ i, ∑ j, arrival E W p u h i j = p := by
  simp only [arrival, W.after_sum, E.after_sum]

theorem supply_bounds {p u : ℝ} {h : I → ℝ} (hp : u ≤ p) (hk : E.Keeps u h)
    (i : I) (j : J) :
    0 ≤ supply W h i j ∧ supply W h i j ≤ arrival E W p u h i j :=
  ⟨mul_nonneg (W.ha j) (hk i).1, W.supply_le j ((hk i).2.trans (E.supply_le i hp))⟩

/-- The bundled law has product rows, even at reports outside the unread support. -/
theorem idle_arrival (p u : ℝ) (i : I) (j : J) :
    arrival E W p u (E.idle u) i j =
      (E.b i * W.b j) * p + (E.a i * W.a j - E.b i * W.b j) * u := by
  unfold arrival Table.idle Table.after
  ring

theorem idle_supply (u : ℝ) (i : I) (j : J) :
    supply W (E.idle u) i j = E.a i * W.a j * u := by
  unfold supply Table.idle
  ring

theorem supply_eq (h : I → ℝ) (i : E.Support) (j : W.Support) :
    supply W h i j = E.a i * W.a j * E.norm h i := by
  rw [mul_comm (E.a i), mul_assoc, Table.norm, mul_div_cancel₀ _ i.property.ne']
  rfl

theorem arrival_eq (p u : ℝ) (h : I → ℝ) (i : E.Support) (j : W.Support) :
    arrival E W p u h i j = E.a i * W.a j *
      BundleBad.mass p (E.device.r i) (W.device.r j) u (E.norm h i) := by
  rw [arrival, W.after_eq, E.after_eq]
  have hh : h i = E.a i * E.norm h i := (mul_div_cancel₀ _ i.property.ne').symm
  rw [hh, BundleBad.mass]
  ring

theorem zero_supply {u : ℝ} {h : I → ℝ} (hk : E.Keeps u h) {i : I} {j : J}
    (hz : E.a i = 0 ∨ W.a j = 0) : supply W h i j = 0 := by
  rcases hz with hi | hj
  · rw [supply, E.zero_keep hk hi, mul_zero]
  · rw [supply, hj, zero_mul]

/-- A raw final decision reserves a common nonnegative mass in each of
three text columns. Each reservation fits both demands. Their sum fits
the unread supply for this particular record. -/
def Allowed (p q : ℝ) (s t : Row) (u : ℝ) (h : I → ℝ) (i : I) (j : J) (v : ℝ) :=
  BundleBad.canKeep s t (supply W h i j) (arrival E W p u h i j)
    (arrival E W q u h i j) v

def outcomes (p q : ℝ) (s t : Row) (u : ℝ) (h : I → ℝ) : Set ℝ :=
  {x | ∃ k : I → J → ℝ, (∀ i j, Allowed E W p q s t u h i j (k i j)) ∧
    (∑ i, ∑ j, k i j) = x}

/-- Raw formula (1), with the two actual input masses after the first report. -/
def room (p q : ℝ) (s t : Row) (u : ℝ) (h : I → ℝ) (i : I) (j : J) :=
  BundleBad.cell s t (supply W h i j) (arrival E W p u h i j) (arrival E W q u h i j)

def score (p q : ℝ) (s t : Row) (u : ℝ) (h : I → ℝ) :=
  ∑ i, ∑ j, room E W p q s t u h i j

/-- Summing raw masses discards only terms proved to vanish. The two
unread weights then give precisely the product expectation. -/
theorem sum_eq_joint (k : I → J → ℝ) (g : E.Support → W.Support → ℝ)
    (zero : ∀ i j, E.a i = 0 ∨ W.a j = 0 → k i j = 0)
    (scale : ∀ (i : E.Support) (j : W.Support), k i j = E.a i * W.a j * g i j) :
    ∑ i, ∑ j, k i j = BundleBad.joint E.device W.device g := by
  rw [← E.sum_support _ (fun i hi => sum_eq_zero fun j _ => zero i j (Or.inl hi))]
  apply sum_congr rfl
  intro i _
  rw [← W.sum_support _ (fun j hj => zero i j (Or.inr hj))]
  change _ = E.a i * ∑ j : W.Support, W.a j * g i j
  rw [mul_sum]
  exact sum_congr rfl fun j _ => (scale i j).trans (mul_assoc _ _ _)

section Fixed

variable {p q u : ℝ} {h : I → ℝ} (s t : Row)

theorem allowed_iff (hl : Legal E p q u h) (i : I) (j : J) (v : ℝ) :
    Allowed E W p q s t u h i j v ↔ 0 ≤ v ∧ v ≤ room E W p q s t u h i j := by
  have hn (x : ℝ) (hx : u ≤ x) : 0 ≤ arrival E W x u h i j := by
    obtain ⟨a, b⟩ := supply_bounds E W hx hl.2.2.2 i j
    exact a.trans b
  exact BundleBad.cell_exact s t (hn p hl.2.1) (hn q hl.2.2.1) _ _

theorem room_bounds (hl : Legal E p q u h) (i : I) (j : J) :
    0 ≤ room E W p q s t u h i j ∧ room E W p q s t u h i j ≤ supply W h i j := by
  obtain ⟨hw, ha⟩ := supply_bounds E W hl.2.1 hl.2.2.2 i j
  have hb := (supply_bounds E W hl.2.2.1 hl.2.2.2 i j).2
  have hn (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :=
    le_min (mul_nonneg hx.le (hw.trans ha)) (mul_nonneg hy.le (hw.trans hb))
  exact ⟨le_min hw (add_nonneg (add_nonneg (hn _ _ s.xpos t.xpos) (hn _ _ s.ypos t.ypos))
    (hn _ _ s.zpos t.zpos)), min_le_left _ _⟩

theorem final_read_nonneg (hl : Legal E p q u h) (i : I) (j : J) {v : ℝ}
    (hv : Allowed E W p q s t u h i j v) : 0 ≤ supply W h i j - v :=
  sub_nonneg.mpr (((allowed_iff E W s t hl i j v).mp hv).2.trans
    (room_bounds E W s t hl i j).2)

theorem off_support (hl : Legal E p q u h) (i : I) (j : J)
    (hz : E.a i = 0 ∨ W.a j = 0) : room E W p q s t u h i j = 0 := by
  obtain ⟨lo, hi⟩ := room_bounds E W s t hl i j
  exact le_antisymm (hi.trans_eq (zero_supply E W hl.2.2.2 hz)) lo

theorem room_eq (p q u : ℝ) (h : I → ℝ) (i : E.Support) (j : W.Support) :
    room E W p q s t u h i j = E.a i * W.a j *
      BundleBad.cell s t (E.norm h i)
        (BundleBad.mass p (E.device.r i) (W.device.r j) u (E.norm h i))
        (BundleBad.mass q (E.device.r i) (W.device.r j) u (E.norm h i)) := by
  rw [room, supply_eq E W h i j, arrival_eq E W p u h i j, arrival_eq E W q u h i j]
  exact BundleBad.cell_scale s t (mul_nonneg i.property.le j.property.le) _ _ _

theorem score_eq (hl : Legal E p q u h) :
    score E W p q s t u h = BundleBad.score E.device W.device p q s t u (E.norm h) :=
  sum_eq_joint E W _ _ (off_support E W s t hl) (room_eq E W s t p q u h)

theorem score_lift (hu : 0 ≤ u) (hp : u ≤ p) (hq : u ≤ q)
    {w : E.Support → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ u) :
    Legal E p q u (E.liftKeep w) ∧
    score E W p q s t u (E.liftKeep w) = BundleBad.score E.device W.device p q s t u w := by
  have hl : Legal E p q u (E.liftKeep w) := ⟨hu, hp, hq, E.lift_keeps hu hw⟩
  exact ⟨hl, by rw [score_eq E W s t hl, E.norm_lift]⟩

theorem allowed_scale (hl : Legal E p q u h) (i : E.Support) (j : W.Support) (v : ℝ) :
    Allowed E W p q s t u h i j (E.a i * W.a j * v) ↔
      BundleBad.canKeep s t (E.norm h i)
        (BundleBad.mass p (E.device.r i) (W.device.r j) u (E.norm h i))
        (BundleBad.mass q (E.device.r i) (W.device.r j) u (E.norm h i)) v := by
  have hc := mul_pos i.property j.property
  obtain ⟨hw, hw'⟩ := E.norm_keeps hl.2.2.2 i
  have hn (x : ℝ) (hx : u ≤ x) := hw.trans
    (BundleBad.mass_ge (E.device.nn i) (W.device.nn j) hx hw')
  rw [allowed_iff E W s t hl, room_eq E W s t p q u h i j,
      BundleBad.cell_exact s t (hn p hl.2.1) (hn q hl.2.2.1),
      mul_le_mul_left hc, mul_nonneg_iff_of_pos_left hc]

/-- Exact transport of *all* feasible survival totals, not just the optimizer.
The discarded records are filled with zero unread flow in the reverse map. -/
theorem outcomes_eq (hl : Legal E p q u h) :
    outcomes E W p q s t u h =
      BundleBad.outcomes E.device W.device p q s t u (E.norm h) := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    let g (i : E.Support) (j : W.Support) := k i j / (E.a i * W.a j)
    have scale (i : E.Support) (j : W.Support) : k i j = E.a i * W.a j * g i j :=
      (mul_div_cancel₀ _ (mul_pos i.property j.property).ne').symm
    refine ⟨g, fun i j => (allowed_scale E W s t hl i j _).mp ?_,
      (sum_eq_joint E W k g ?_ scale).symm⟩
    · rw [← scale]
      exact hk i j
    · intro i j hz
      obtain ⟨lo, hi⟩ := (allowed_iff E W s t hl i j _).mp (hk i j)
      exact le_antisymm (hi.trans_eq (off_support E W s t hl i j hz)) lo
  · rintro ⟨g, hg, rfl⟩
    let k (i : I) (j : J) :=
      if hi : 0 < E.a i then
        if hj : 0 < W.a j then E.a i * W.a j * g ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else 0
    have scale (i : E.Support) (j : W.Support) : k i j = E.a i * W.a j * g i j := by
      dsimp only [k]
      rw [dif_pos i.property, dif_pos j.property]
    have zero (i j) (hz : E.a i = 0 ∨ W.a j = 0) : k i j = 0 := by
      dsimp only [k]
      rcases hz with hi | hj
      · rw [dif_neg (by simp [hi])]
      · split
        · rw [dif_neg (by simp [hj])]
        · rfl
    refine ⟨k, ?_, sum_eq_joint E W k g zero scale⟩
    intro i j
    by_cases hz : E.a i = 0 ∨ W.a j = 0
    · rw [zero i j hz, allowed_iff E W s t hl, off_support E W s t hl i j hz]
      exact ⟨le_rfl, le_rfl⟩
    · have hi := lt_of_le_of_ne (E.ha i) (fun he => hz (.inl he.symm))
      have hj := lt_of_le_of_ne (W.ha j) (fun he => hz (.inr he.symm))
      exact (scale ⟨i, hi⟩ ⟨j, hj⟩) ▸
        (allowed_scale E W s t hl ⟨i, hi⟩ ⟨j, hj⟩ _).mpr (hg _ _)

theorem outcomes_lift (hu : 0 ≤ u) (hp : u ≤ p) (hq : u ≤ q)
    {w : E.Support → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ u) :
    outcomes E W p q s t u (E.liftKeep w) =
      BundleBad.outcomes E.device W.device p q s t u w := by
  rw [outcomes_eq E W s t ⟨hu, hp, hq, E.lift_keeps hu hw⟩, E.norm_lift]

theorem score_exact (hl : Legal E p q u h) :
    IsGreatest (outcomes E W p q s t u h) (score E W p q s t u h) := by
  rw [score_eq E W s t hl, outcomes_eq E W s t hl]
  exact BundleBad.score_exact E.device W.device s t hl.2.1 hl.2.2.1 (E.norm_keeps hl.2.2.2)

theorem survival_bounds (hl : Legal E p q u h) {x : ℝ}
    (hx : x ∈ outcomes E W p q s t u h) : 0 ≤ x ∧ x ≤ u := by
  obtain ⟨k, hk, rfl⟩ := hx
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      ((allowed_iff E W s t hl i j _).mp (hk i j)).1
  · calc
      _ ≤ ∑ i, ∑ j, supply W h i j := sum_le_sum fun i _ => sum_le_sum fun j _ =>
        ((allowed_iff E W s t hl i j _).mp (hk i j)).2.trans (room_bounds E W s t hl i j).2
      _ = ∑ i, h i := by simp only [supply, ← sum_mul, W.sum_a, one_mul]
      _ ≤ ∑ i, E.a i * u := sum_le_sum fun i _ => (hl.2.2.2 i).2
      _ = u := by rw [← sum_mul, E.sum_a, one_mul]

end Fixed

/-- Sum of the two later payments on a first block. Here f gives the
unread mass sent to the final text columns at each report pair. -/
def laterRead (u : ℝ) (h : I → ℝ) (f : I → J → ℝ) :=
  ∑ i, ((E.a i * u - h i) + ∑ j, (supply W h i j - f i j))

theorem laterRead_eq (u : ℝ) (h : I → ℝ) (f : I → J → ℝ) :
    laterRead E W u h f = u - ∑ i, ∑ j, f i j := by
  have hi (i : I) : ∑ j, supply W h i j = h i := by
    simp only [supply, ← sum_mul, W.sum_a, one_mul]
  simp only [laterRead, sum_sub_distrib, hi, sum_add_distrib, ← sum_mul, E.sum_a]
  ring

/-- Charging at the root, between devices and after the second device
gives exactly the complement used in Task.costs. -/
theorem cost_identity (u v : ℝ) (h k : I → ℝ) (f g : I → J → ℝ) :
    (1 - (u+v)) + laterRead E W u h f + laterRead E W v k g =
      1 - ((∑ i, ∑ j, f i j) + (∑ i, ∑ j, g i j)) := by
  rw [laterRead_eq, laterRead_eq]
  ring

/-- The final column's marginal is its requested conditional probability
times the original first-block mass, including all read-only records. -/
theorem column_total (p u r : ℝ) (h : I → ℝ) :
    ∑ i, ∑ j, r * arrival E W p u h i j = r * p := by
  simp only [← mul_sum, arrival_sum]

/-- A six-leaf target, with conditional rows s and c. -/
def PositiveLaw (p : ℝ) (s c : Row) : Prop :=
  0 < s.x * p ∧ 0 < s.y * p ∧ 0 < s.z * p ∧
  0 < c.x * (1-p) ∧ 0 < c.y * (1-p) ∧ 0 < c.z * (1-p) ∧
  (s.x * p + s.y * p + s.z * p) + (c.x * (1-p) + c.y * (1-p) + c.z * (1-p)) = 1

theorem positive_law {p : ℝ} (hp : 0 < p) (hp' : p < 1) (s c : Row) :
    PositiveLaw p s c := by
  have hc := sub_pos.mpr hp'
  refine ⟨mul_pos s.xpos hp, mul_pos s.ypos hp, mul_pos s.zpos hp,
    mul_pos c.xpos hc, mul_pos c.ypos hc, mul_pos c.zpos hc, ?_⟩
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, s.total, c.total]
  ring

/-- The first text block has two possible values. For the second value
the two inputs share the same continuation. -/
structure Task where
  p : ℝ
  q : ℝ
  s : Row
  t : Row
  c : Row
  hp : 0 < p
  hpq : p < q
  hq : q < 1

namespace Task

variable (T : Task)

theorem laws : PositiveLaw T.p T.s T.c ∧ PositiveLaw T.q T.t T.c :=
  ⟨positive_law T.hp (T.hpq.trans T.hq) _ _, positive_law (T.hp.trans T.hpq) T.hq _ _⟩

/-- A complete raw plan: reserve u and v before the first reports, keep
h and k between reports, then allocate common final flows. In bundled mode
both intermediate choices are forced, but u and v are still independent. -/
def survival (bundled : Bool) : Set ℝ :=
  {r | ∃ (u v : ℝ) (h k : I → ℝ) (x y : ℝ),
    Legal E T.p T.q u h ∧ Legal E (1-T.p) (1-T.q) v k ∧ u+v ≤ 1 ∧
    (bundled = true → h = E.idle u ∧ k = E.idle v) ∧
    x ∈ outcomes E W T.p T.q T.s T.t u h ∧
    y ∈ outcomes E W (1-T.p) (1-T.q) T.c T.c v k ∧ x+y = r}

def costs (bundled : Bool) : Set ℝ :=
  (fun r : ℝ => 1-r) '' T.survival E W bundled

theorem costs_nonempty (mode : Bool) : (T.costs E W mode).Nonempty := by
  have h : Legal E T.p T.q 0 (E.idle 0) :=
    ⟨le_rfl, T.hp.le, (T.hp.trans T.hpq).le, E.idle_keeps le_rfl⟩
  have k : Legal E (1-T.p) (1-T.q) 0 (E.idle 0) :=
    ⟨le_rfl, sub_nonneg.mpr (T.hpq.trans T.hq).le, sub_nonneg.mpr T.hq.le, E.idle_keeps le_rfl⟩
  exact ⟨_, _, ⟨0, 0, _, _, _, _, h, k, by norm_num, fun _ => ⟨rfl, rfl⟩,
    (score_exact E W T.s T.t h).1, (score_exact E W T.c T.c k).1, rfl⟩, rfl⟩

theorem costs_bounds (mode : Bool) {r : ℝ} (hr : r ∈ T.costs E W mode) :
    0 ≤ r ∧ r ≤ 1 := by
  obtain ⟨_, ⟨u, v, h, k, x, y, hh, hk, huv, _, hx, hy, rfl⟩, rfl⟩ := hr
  obtain ⟨hx0, hxu⟩ := survival_bounds E W T.s T.t hh hx
  obtain ⟨hy0, hyv⟩ := survival_bounds E W T.c T.c hk hy
  exact ⟨sub_nonneg.mpr ((add_le_add hxu hyv).trans huv), sub_le_self _ (add_nonneg hx0 hy0)⟩

end Task

/-- Raw score at a bundled decision, using the actual two successive reports. -/
theorem idle_score {p q u : ℝ} (s t : Row) (hu : 0 ≤ u) (hp : u ≤ p) (hq : u ≤ q) :
    score E W p q s t u (E.idle u) =
      BundleBad.score E.device W.device p q s t u (fun _ => u) := by
  rw [score_eq E W s t ⟨hu, hp, hq, E.idle_keeps hu⟩, E.norm_idle]

/-- One feasible intervening strategy strictly exceeds a single upper
bound for *all* bundled strategies, including suboptimal terminal flows. -/
def StrictGap : Prop :=
  ∃ (T : Task) (b r : ℝ), PositiveLaw T.p T.s T.c ∧ PositiveLaw T.q T.t T.c ∧
    r ∈ T.survival E W false ∧ (∀ x ∈ T.survival E W true, x ≤ b) ∧ b < r

/-- Necessity, from failure of the entrywise test on the two original tables. -/
theorem necessity (bad : ¬ Pass E W) : StrictGap E W := by
  obtain ⟨z, hz⟩ := W.maximum
  obtain ⟨p, q, s, t, c, U, w, b, hp, hpq, hq, hU, hUp, hsum, hw, hub, hgap⟩ :=
    BundleBad.necessity E.device W.device z hz (mt (pass_iff E W z hz).mpr bad)
  let T : Task := ⟨p, q, s, t, c, hp, hpq, hq⟩
  have hv := (sub_pos.mpr hq).le
  have hvp : 1-q ≤ 1-p := sub_le_sub_left hpq.le 1
  obtain ⟨hh, he⟩ := score_lift E W s t hU.le hUp (hUp.trans hpq.le) hw
  have hk : Legal E (1-p) (1-q) (1-q) (E.idle (1-q)) :=
    ⟨hv, hvp, le_rfl, E.idle_keeps hv⟩
  refine ⟨T, b, score E W p q s t U (E.liftKeep w) +
    score E W (1-p) (1-q) c c (1-q) (E.idle (1-q)), T.laws.1, T.laws.2,
    ⟨U, 1-q, _, _, _, _, hh, hk, hsum, by simp,
      (score_exact E W s t hh).1, (score_exact E W c c hk).1, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨u, v, h, k, x, y, hu, hv', _, forced, hx, hy, rfl⟩
    obtain ⟨rfl, rfl⟩ := forced rfl
    have hl := (score_exact E W s t hu).2 hx
    have hr := (score_exact E W c c hv').2 hy
    rw [idle_score E W s t hu.1 hu.2.1 hu.2.2.1] at hl
    rw [idle_score E W c c hv'.1 hv'.2.1 hv'.2.2.1] at hr
    exact (add_le_add hl hr).trans (hub u v hu.1 hu.2.1 hv'.1 hv'.2.2.1)
  · rw [he, idle_score E W c c hv hvp le_rfl]
    exact hgap

/-- The corresponding probability of ever reading has a strictly lower
infimum with an intervening decision. No optimizer-existence assumption. -/
theorem read_gap (bad : ¬ Pass E W) :
    ∃ T : Task, PositiveLaw T.p T.s T.c ∧ PositiveLaw T.q T.t T.c ∧
      sInf (T.costs E W false) < sInf (T.costs E W true) := by
  obtain ⟨T, b, r, hp, hq, hr, hub, hbr⟩ := necessity E W bad
  have hb : BddBelow (T.costs E W false) :=
    ⟨0, fun _ hx => (T.costs_bounds E W false hx).1⟩
  have hi : sInf (T.costs E W false) ≤ 1-r := csInf_le hb ⟨r, hr, rfl⟩
  have lo : 1-b ≤ sInf (T.costs E W true) := by
    apply le_csInf (T.costs_nonempty E W true)
    rintro _ ⟨x, hx, rfl⟩
    exact sub_le_sub_left (hub x hx) 1
  exact ⟨T, hp, hq, lt_of_le_of_lt hi ((sub_lt_sub_left hbr 1).trans_le lo)⟩

#print axioms Table.device
#print axioms Table.missing_read
#print axioms pass_iff
#print axioms Table.spend_iff
#print axioms Table.norm_lift
#print axioms Table.lift_norm
#print axioms idle_arrival
#print axioms arrival_eq
#print axioms score_eq
#print axioms score_lift
#print axioms outcomes_eq
#print axioms outcomes_lift
#print axioms score_exact
#print axioms cost_identity
#print axioms BundleBad.necessity
#print axioms necessity
#print axioms read_gap

end BundleNormal
