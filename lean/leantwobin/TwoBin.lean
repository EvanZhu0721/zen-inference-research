import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Waiting through a finite chain of reports

All masses are joint masses at a fixed first block and report prefix.
The two hidden inputs have different total masses but share the unread mass.
A report sees the flag just before the report. Only the final allocation may
split unread mass between two different continuations.
-/

open scoped BigOperators
noncomputable section
namespace TwoBin


/-- The first continuation has probability `a` on input 0 and `b` on input 1.
The other probabilities are their complements. No ordering is required. -/
structure Rows where
  a : ℝ
  b : ℝ
  a0 : 0 ≤ a
  a1 : a ≤ 1
  b0 : 0 ≤ b
  b1 : b ≤ 1

structure Device where
  Z : Type
  [finiteZ : Fintype Z]
  α : Z → ℝ
  β : Z → ℝ
  α0 : ∀ z, 0 ≤ α z
  β0 : ∀ z, 0 ≤ β z
  αsum : ∑ z, α z = 1
  βsum : ∑ z, β z = 1

attribute [instance] Device.finiteZ

structure State where
  x : ℝ
  y : ℝ
  u : ℝ

structure State.Valid (s : State) : Prop where
  nonneg : 0 ≤ s.u
  left : s.u ≤ s.x
  right : s.u ≤ s.y

/-- Pay for exactly `s.u - w` additional runs on each input. -/
def State.keep (s : State) (w : ℝ) : State := ⟨s.x, s.y, w⟩

/-- Fresh rows for the current flag, with no division by event probabilities. -/
def State.see (s : State) (D : Device) (z : D.Z) : State :=
  ⟨D.α z * s.u + D.β z * (s.x - s.u),
   D.α z * s.u + D.β z * (s.y - s.u),
   D.α z * s.u⟩

variable {s : State} {w : ℝ}

theorem State.Valid.keep (hs : s.Valid) (h0 : 0 ≤ w) (hw : w ≤ s.u) :
    (s.keep w).Valid :=
  ⟨h0, hw.trans hs.left, hw.trans hs.right⟩

theorem State.Valid.see (hs : s.Valid) (D : Device) (z : D.Z) :
    (s.see D z).Valid :=
  ⟨mul_nonneg (D.α0 z) hs.nonneg,
   le_add_of_nonneg_right (mul_nonneg (D.β0 z) (sub_nonneg.mpr hs.left)),
   le_add_of_nonneg_right (mul_nonneg (D.β0 z) (sub_nonneg.mpr hs.right))⟩

/-- Mass choices and ordinary retention probabilities agree, even when
the unread branch has zero mass. -/
theorem keep_iff_coin (hs : s.Valid) :
    0 ≤ w ∧ w ≤ s.u ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ w = p * s.u := by
  constructor
  · rintro ⟨h0, hw⟩
    rcases hs.nonneg.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; exact le_antisymm (hw.trans_eq h.symm) h0⟩
    · exact ⟨w / s.u, div_nonneg h0 hs.nonneg, (div_le_one h).mpr hw,
        (div_mul_cancel₀ w h.ne').symm⟩
  · rintro ⟨p, h0, h1, rfl⟩
    exact ⟨mul_nonneg h0 hs.nonneg, mul_le_of_le_one_left hs.nonneg h1⟩

/-! ## Last output

`Fits` checks two actual unread reservations against all four demands.
The residuals can go to the paid runs, including any newly paid at this leaf.
-/

structure Fits (q : Rows) (s : State) (r t : ℝ) : Prop where
  r0 : 0 ≤ r
  t0 : 0 ≤ t
  supply : r + t ≤ s.u
  rleft : r ≤ s.x * q.a
  rright : r ≤ s.y * q.b
  tleft : t ≤ s.x * (1 - q.a)
  tright : t ≤ s.y * (1 - q.b)

theorem Fits.paid {q : Rows} {r t : ℝ} (h : Fits q s r t) :
    0 ≤ s.u - (r + t) ∧
    (0 ≤ s.x * q.a - r ∧ 0 ≤ s.x * (1 - q.a) - t ∧
     (s.x * q.a - r) + (s.x * (1 - q.a) - t) = (s.x - s.u) + (s.u - (r + t))) ∧
    (0 ≤ s.y * q.b - r ∧ 0 ≤ s.y * (1 - q.b) - t ∧
     (s.y * q.b - r) + (s.y * (1 - q.b) - t) = (s.y - s.u) + (s.u - (r + t))) :=
  ⟨sub_nonneg.mpr h.supply,
   ⟨sub_nonneg.mpr h.rleft, sub_nonneg.mpr h.tleft, by ring⟩,
   ⟨sub_nonneg.mpr h.rright, sub_nonneg.mpr h.tright, by ring⟩⟩

def terminal (q : Rows) (s : State) : ℝ :=
  min s.u (min (s.x * q.a) (s.y * q.b) +
           min (s.x * (1 - q.a)) (s.y * (1 - q.b)))

theorem Fits.bound {q : Rows} {r t : ℝ} (h : Fits q s r t) :
    r + t ≤ terminal q s :=
  le_min h.supply (add_le_add (le_min h.rleft h.rright) (le_min h.tleft h.tright))

theorem fill (q : Rows) (hs : s.Valid) :
    ∃ r t, Fits q s r t ∧ r + t = terminal q s := by
  let A := min (s.x * q.a) (s.y * q.b)
  let B := min (s.x * (1 - q.a)) (s.y * (1 - q.b))
  have hx := hs.nonneg.trans hs.left
  have hy := hs.nonneg.trans hs.right
  have ha : 0 ≤ A := le_min (mul_nonneg hx q.a0) (mul_nonneg hy q.b0)
  have hb : 0 ≤ B := le_min (mul_nonneg hx (sub_nonneg.mpr q.a1))
    (mul_nonneg hy (sub_nonneg.mpr q.b1))
  let v := terminal q s
  have hv : 0 ≤ v := le_min hs.nonneg (add_nonneg ha hb)
  let r := min v A
  have hr : r ≤ A := min_le_right _ _
  have ht : v - r ≤ B := by
    have h : v ≤ A + B := min_le_right _ _
    rw [sub_le_comm]
    exact le_min (sub_le_self _ hb) (sub_le_iff_le_add.mpr h)
  refine ⟨r, v - r, ?_, add_sub_cancel _ _⟩
  exact ⟨le_min hv ha, sub_nonneg.mpr (min_le_left _ _),
    by rw [add_sub_cancel]; exact min_le_left _ _,
    hr.trans (min_le_left _ _), hr.trans (min_le_right _ _),
    ht.trans (min_le_left _ _), ht.trans (min_le_right _ _)⟩

/-! ## The single cross term that can bind

The four ways of choosing an input in each column include both total
masses and two cross terms. One cross term dominates the supply, whichever
input has the smaller total mass. Only the order of `a` and `b` matters.
-/

def cross (q : Rows) (x y : ℝ) : ℝ :=
  if q.a ≤ q.b then x * q.a + y * (1 - q.b)
  else y * q.b + x * (1 - q.a)

def overlap (q : Rows) : ℝ := cross q 1 1

theorem overlap_range (q : Rows) : 0 ≤ overlap q ∧ overlap q ≤ 1 := by
  unfold overlap cross
  split
  · constructor <;> linarith [q.a0, q.b1]
  · constructor <;> linarith [q.b0, q.a1]

private theorem reduce_ordered {x y u a b : ℝ}
    (hu : 0 ≤ u) (hx : u ≤ x) (hy : u ≤ y)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    min u (min (x * a) (y * b) + min (x * (1 - a)) (y * (1 - b))) =
      min u (x * a + y * (1 - b)) := by
  have hother : u ≤ y * b + x * (1 - a) := by
    calc
      u = u * a + u * (1 - a) := by ring
      _ ≤ _ := add_le_add (mul_le_mul hy hab ha (hu.trans hy))
        (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (hab.trans hb)))
  apply le_antisymm
  · exact le_min (min_le_left _ _) ((min_le_right _ _).trans
      (add_le_add (min_le_left _ _) (min_le_right _ _)))
  · apply le_min (min_le_left _ _)
    rw [← min_add_add_right, ← min_add_add_left, ← min_add_add_left]
    have hu' := min_le_left u (x * a + y * (1 - b))
    exact le_min (le_min (hu'.trans (by linarith only [hx])) (min_le_right _ _))
      (le_min (hu'.trans hother) (hu'.trans (by linarith only [hy])))

theorem terminal_reduce (q : Rows) (hs : s.Valid) :
    terminal q s = min s.u (cross q s.x s.y) := by
  unfold terminal cross
  split
  · exact reduce_ordered hs.nonneg hs.left hs.right q.a0 (by assumption) q.b1
  · rw [min_comm (s.x * q.a), min_comm (s.x * (1 - q.a))]
    exact reduce_ordered hs.nonneg hs.right hs.left q.b0 (le_of_not_le (by assumption)) q.a1

/-- The value when a single device remains, with entry mass already fixed. -/
def single (q : Rows) (D : Device) (s : State) : ℝ :=
  ∑ z, terminal q (s.see D z)

/-- Coefficient of retained mass after removing the signed linear term. -/
def slope (q : Rows) (D : Device) (z : D.Z) : ℝ :=
  (1 - overlap q) * D.α z + overlap q * D.β z

theorem slope_nonneg (q : Rows) (D : Device) (z : D.Z) :
    0 ≤ slope q D z :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (overlap_range q).2) (D.α0 z))
    (mul_nonneg (overlap_range q).1 (D.β0 z))

theorem slope_sum (q : Rows) (D : Device) : ∑ z, slope q D z = 1 := by
  simp only [slope, Finset.sum_add_distrib, ← Finset.mul_sum, D.αsum, D.βsum]
  ring

theorem split_symbol (q : Rows) (D : Device) (z : D.Z) (hs : s.Valid) :
    terminal q (s.see D z) =
      (D.α z - D.β z) * overlap q * s.u +
      min (slope q D z * s.u) (D.β z * cross q s.x s.y) := by
  rw [terminal_reduce q (hs.see D z), ← min_add_add_left]
  congr 1
  · unfold State.see slope
    dsimp
    ring
  · unfold State.see overlap cross
    dsimp
    split <;> ring

theorem single_reduced (q : Rows) (D : Device) (hs : s.Valid) :
    single q D s = ∑ z, min (slope q D z * s.u) (D.β z * cross q s.x s.y) := by
  unfold single
  simp only [split_symbol q D _ hs, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, D.αsum, D.βsum, sub_self, zero_mul, zero_add]

/-- Keeping extra unread supply improves the *sum* by between zero and
the increment. No monotonicity of the individual report values is assumed. -/
theorem single_bounds (q : Rows) (D : Device) (hs : s.Valid)
    (h0 : 0 ≤ w) (hw : w ≤ s.u) :
    single q D (s.keep w) ≤ single q D s ∧
    single q D s ≤ single q D (s.keep w) + (s.u - w) := by
  rw [single_reduced q D (hs.keep h0 hw), single_reduced q D hs]
  constructor
  · exact Finset.sum_le_sum fun z _ =>
      min_le_min (mul_le_mul_of_nonneg_left hw (slope_nonneg q D z)) le_rfl
  · have hsum : s.u - w = ∑ z, slope q D z * (s.u - w) := by
      rw [← Finset.sum_mul, slope_sum, one_mul]
    rw [hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    rw [← min_add_add_right]
    exact min_le_min (by simp only [State.keep, mul_sub, add_sub_cancel]; exact le_rfl)
      (le_add_of_nonneg_right (mul_nonneg (slope_nonneg q D z) (sub_nonneg.mpr hw)))

private theorem min_as_loss (a b : ℝ) : min a b = a - max (a - b) 0 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]

/-- Chapter 1, equation (3), with the inputs and columns named as there.
Here `d` is the excess first-block mass and `q.b - q.a` is the rise. -/
theorem chapter_one (q : Rows) (D : Device) {m d : ℝ}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hab : q.a ≤ q.b) :
    single q D ⟨m, m + d, m⟩ =
      m - ∑ z, max (m * (q.b - q.a) * D.α z - d * (1 - q.b) * D.β z) 0 := by
  have hs : State.Valid ⟨m, m + d, m⟩ := ⟨hm, le_rfl, le_add_of_nonneg_right hd⟩
  rw [single_reduced q D hs]
  simp only [min_as_loss, Finset.sum_sub_distrib, ← Finset.sum_mul, slope_sum, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  unfold slope overlap cross
  simp only [if_pos hab]
  congr 1
  ring

/-! ## Independent reports

The bundled device has a genuine product alphabet and normalized product
rows. It matches sequential observation only when no read intervenes.
-/

private theorem product_sum {I J : Type} [Fintype I] [Fintype J]
    {a : I → ℝ} {b : J → ℝ} (ha : ∑ i, a i = 1) (hb : ∑ j, b j = 1) :
    ∑ z : I × J, a z.1 * b z.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hb, mul_one, ha]

def Device.prod (E W : Device) : Device where
  Z := E.Z × W.Z
  α z := E.α z.1 * W.α z.2
  β z := E.β z.1 * W.β z.2
  α0 z := mul_nonneg (E.α0 z.1) (W.α0 z.2)
  β0 z := mul_nonneg (E.β0 z.1) (W.β0 z.2)
  αsum := product_sum E.αsum W.αsum
  βsum := product_sum E.βsum W.βsum

def silent : Device where
  Z := Unit
  α _ := 1
  β _ := 1
  α0 _ := zero_le_one
  β0 _ := zero_le_one
  αsum := Fintype.sum_unique _
  βsum := Fintype.sum_unique _

def bundle : List Device → Device
  | [] => silent
  | E :: ds => E.prod (bundle ds)

theorem see_prod (s : State) (E W : Device) (z : E.Z) (v : W.Z) :
    s.see (E.prod W) (z, v) = (s.see E z).see W v := by
  simp only [State.see, Device.prod]
  congr 1 <;> ring

theorem single_prod (q : Rows) (E W : Device) (s : State) :
    single q (E.prod W) s = ∑ z, single q W (s.see E z) := by
  unfold single
  change (∑ t : E.Z × W.Z, terminal q (s.see (E.prod W) t)) = _
  rw [Fintype.sum_prod_type]
  simp only [see_prod]

theorem single_silent (q : Rows) (s : State) : single q silent s = terminal q s := by
  unfold single
  change (∑ z : Unit, terminal q (s.see silent z)) = _
  rw [Fintype.sum_unique]
  simp only [State.see, silent, one_mul, add_sub_cancel]

/-- Eliminate a report-dependent read between E and W at *fixed* entry mass.
The optimal terminal reservations may depend on both symbols. -/
theorem pair_eliminate (q : Rows) (E W : Device) (hs : s.Valid)
    (k : E.Z → ℝ) (hk : ∀ z, 0 ≤ k z ∧ k z ≤ (s.see E z).u) :
    (∑ z, single q W ((s.see E z).keep (k z))) ≤ single q (E.prod W) s := by
  rw [single_prod]
  exact Finset.sum_le_sum fun z _ =>
    (single_bounds q W (hs.see E z) (hk z).1 (hk z).2).1

/-! ## Feedback policies at fixed entry

A step observes first. The function `k` chooses how much unread mass to
keep separately on each observed branch. Its subflows can differ at every
history. With `adaptive = false` all that mass must reach the next step.
In either mode `finish` can read whatever the final reservations do not use.
Choosing `k` even at the last report just permits paying some of that
residual immediately before `finish`.
-/

inductive Flow (q : Rows) (adaptive : Bool) : List Device → State → ℝ → Prop
  | finish {s : State} {r t : ℝ} (fit : Fits q s r t) :
      Flow q adaptive [] s (r + t)
  | step {E : Device} {ds : List Device} {s : State} {k f : E.Z → ℝ}
      (bounds : ∀ z, 0 ≤ k z ∧ k z ≤ (s.see E z).u)
      (rule : adaptive = true ∨ ∀ z, k z = (s.see E z).u)
      (next : ∀ z, Flow q adaptive ds ((s.see E z).keep (k z)) (f z)) :
      Flow q adaptive (E :: ds) s (∑ z, f z)

/-- Every feasible flow returns a submass of the original unread runs. -/
theorem Flow.within_supply {q : Rows} {adaptive : Bool} {ds : List Device} {v : ℝ}
    (h : Flow q adaptive ds s v) : 0 ≤ v ∧ v ≤ s.u := by
  induction h with
  | finish h => exact ⟨add_nonneg h.r0 h.t0, h.supply⟩
  | @step E _ s k f hk _ _ ih =>
    refine ⟨Finset.sum_nonneg fun z _ => (ih z).1, ?_⟩
    calc
      ∑ z, f z ≤ ∑ z, E.α z * s.u :=
        Finset.sum_le_sum fun z _ => (ih z).2.trans (hk z).2
      _ = s.u := by rw [← Finset.sum_mul, E.αsum, one_mul]

/-- Backward elimination for every finite chain. Both policy classes
attain the same bundled value, even if the initial supply was fixed. -/
theorem chain_greatest (q : Rows) (adaptive : Bool) (ds : List Device)
    (hs : s.Valid) :
    IsGreatest {v | Flow q adaptive ds s v} (single q (bundle ds) s) := by
  induction ds generalizing s with
  | nil =>
    rw [bundle, single_silent]
    constructor
    · obtain ⟨r, t, h, he⟩ := fill q hs
      rw [← he]
      exact Flow.finish h
    · intro v hv
      change Flow q adaptive [] s v at hv
      cases hv with
      | finish h => exact h.bound
  | cons E ds ih =>
    rw [bundle]
    constructor
    · rw [single_prod]
      exact Flow.step (k := fun z => (s.see E z).u)
        (fun z => ⟨(hs.see E z).nonneg, le_rfl⟩) (Or.inr fun _ => rfl)
        (fun z => (ih (hs.see E z)).1)
    · intro v hv
      change Flow q adaptive (E :: ds) s v at hv
      cases hv with
      | @step _ _ _ k f hk _ sub =>
        refine le_trans ?_ (pair_eliminate q E (bundle ds) hs k hk)
        exact Finset.sum_le_sum fun z _ =>
          (ih ((hs.see E z).keep (hk z).1 (hk z).2)).2 (sub z)

/-- For exactly two reports the same optimum uses their direct product. -/
theorem pair_greatest (q : Rows) (adaptive : Bool) (E W : Device) (hs : s.Valid) :
    IsGreatest {v | Flow q adaptive [E, W] s v} (single q (E.prod W) s) := by
  have h (p : State) : single q (W.prod silent) p = single q W p := by
    rw [single_prod]
    simp only [single_silent]
    rfl
  simpa only [bundle, single_prod q E, h] using chain_greatest q adaptive [E, W] hs

theorem wait_dominates {q : Rows} {ds : List Device} {v : ℝ}
    (hs : s.Valid) (h : Flow q true ds s v) :
    ∃ v', Flow q false ds s v' ∧ v ≤ v' :=
  ⟨single q (bundle ds) s, (chain_greatest q false ds hs).1,
    (chain_greatest q true ds hs).2 h⟩

/-- Optimize the first commitment as well. The chosen mass is common
to both inputs and precedes every report. -/
def Branch (q : Rows) (adaptive : Bool) (ds : List Device) (x y v : ℝ) : Prop :=
  ∃ u, 0 ≤ u ∧ u ≤ min x y ∧ Flow q adaptive ds ⟨x, y, u⟩ v

theorem branch_greatest (q : Rows) (adaptive : Bool) (ds : List Device)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsGreatest {v | Branch q adaptive ds x y v}
      (single q (bundle ds) ⟨x, y, min x y⟩) := by
  have hs : State.Valid ⟨x, y, min x y⟩ :=
    ⟨le_min hx hy, min_le_left _ _, min_le_right _ _⟩
  constructor
  · exact ⟨min x y, hs.nonneg, le_rfl, (chain_greatest q adaptive ds hs).1⟩
  · rintro v ⟨u, hu, hm, h⟩
    exact ((chain_greatest q adaptive ds (hs.keep hu hm)).2 h).trans
      (single_bounds q (bundle ds) hs hu hm).1

theorem chapter_one_chain (q : Rows) (adaptive : Bool) (ds : List Device)
    {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hab : q.a ≤ q.b) :
    IsGreatest {v | Branch q adaptive ds m (m + d) v}
      (m - ∑ z, max (m * (q.b - q.a) * (bundle ds).α z -
                     d * (1 - q.b) * (bundle ds).β z) 0) := by
  have h := branch_greatest q adaptive ds hm (add_nonneg hm hd)
  rw [min_eq_left (le_add_of_nonneg_right hd), chapter_one q _ hm hd hab] at h
  exact h

/-! ## From joint survival to probability of ever reading

The first block may have any finite alphabet. Its value fixes the two
continuation rows and the list of devices before the first report.
-/

structure Game (Y : Type) [Fintype Y] where
  p₀ : Y → ℝ
  p₁ : Y → ℝ
  left0 : ∀ i, 0 ≤ p₀ i
  right0 : ∀ i, 0 ≤ p₁ i
  leftSum : ∑ i, p₀ i = 1
  rightSum : ∑ i, p₁ i = 1
  rows : Y → Rows
  reports : Y → List Device

namespace Game
variable {Y : Type} [Fintype Y] (G : Game Y)

def common (i : Y) : ℝ := min (G.p₀ i) (G.p₁ i)

def survival (i : Y) : ℝ :=
  single (G.rows i) (bundle (G.reports i)) ⟨G.p₀ i, G.p₁ i, G.common i⟩

/-- The initial common draw has a single budget. The remaining mass,
paid before the first output, must fill the residual row on either input. -/
def CanStart (u : Y → ℝ) : Prop :=
  (∀ i, 0 ≤ u i ∧ u i ≤ G.common i) ∧
  (∑ i, u i) ≤ 1 ∧
  (∑ i, (G.p₀ i - u i)) = 1 - ∑ i, u i ∧
  (∑ i, (G.p₁ i - u i)) = 1 - ∑ i, u i

theorem canStart_iff (u : Y → ℝ) :
    G.CanStart u ↔ ∀ i, 0 ≤ u i ∧ u i ≤ G.common i := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_, ?_⟩⟩
  · exact (Finset.sum_le_sum fun i _ =>
      (h i).2.trans (min_le_left _ _)).trans_eq G.leftSum
  · rw [Finset.sum_sub_distrib, G.leftSum]
  · rw [Finset.sum_sub_distrib, G.rightSum]

def costSet (adaptive : Bool) : Set ℝ :=
  {c | ∃ u v : Y → ℝ, G.CanStart u ∧
    (∀ i, Flow (G.rows i) adaptive (G.reports i) ⟨G.p₀ i, G.p₁ i, u i⟩ (v i)) ∧
    c = 1 - ∑ i, v i}

theorem cost_probability {adaptive : Bool} {c : ℝ} (hc : c ∈ G.costSet adaptive) :
    0 ≤ c ∧ c ≤ 1 := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hc
  have hsum : ∑ i, v i ≤ ∑ i, u i :=
    Finset.sum_le_sum fun i _ => (hv i).within_supply.2
  exact ⟨sub_nonneg.mpr (hsum.trans hu.2.1),
    sub_le_self _ (Finset.sum_nonneg fun i _ => (hv i).within_supply.1)⟩

/-- Identical minimum *read* probability in both policy classes. -/
theorem minimum_cost (adaptive : Bool) :
    IsLeast (G.costSet adaptive) (1 - ∑ i, G.survival i) := by
  have valid (i : Y) : State.Valid ⟨G.p₀ i, G.p₁ i, G.common i⟩ :=
    ⟨le_min (G.left0 i) (G.right0 i), min_le_left _ _, min_le_right _ _⟩
  constructor
  · exact ⟨G.common, G.survival,
      (G.canStart_iff _).2 (fun i => ⟨(valid i).nonneg, le_rfl⟩),
      fun i => (chain_greatest _ _ _ (valid i)).1, rfl⟩
  · rintro c ⟨u, v, hu, hv, rfl⟩
    apply sub_le_sub_left
    exact Finset.sum_le_sum fun i _ =>
      (branch_greatest (G.rows i) adaptive (G.reports i) (G.left0 i) (G.right0 i)).2
        ⟨u i, (hu.1 i).1, (hu.1 i).2, hv i⟩

end Game

/-- Even strictly positive rows can give a decreasing symbol contribution
and a tie in the sum. Neither pointwise monotonicity nor strict improvement
is a valid replacement for `single_bounds`. -/
theorem symbol_can_fall :
    ∃ (q : Rows) (D : Device) (z : D.Z) (s : State) (w : ℝ),
      0 < q.a ∧ q.a < q.b ∧ q.b < 1 ∧ (∀ t, 0 < D.α t ∧ 0 < D.β t) ∧
      s.Valid ∧ 0 ≤ w ∧ w < s.u ∧
      terminal q (s.see D z) < terminal q ((s.keep w).see D z) ∧
      single q D (s.keep w) = single q D s := by
  let q : Rows := ⟨1/4, 3/4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let D : Device := {
    Z := Bool
    α := fun z => if z then 1/4 else 3/4
    β := fun z => if z then 3/4 else 1/4
    α0 := by intro z; cases z <;> norm_num
    β0 := by intro z; cases z <;> norm_num
    αsum := by norm_num [Fintype.sum_bool]
    βsum := by norm_num [Fintype.sum_bool] }
  have both (p : State) : single q D p =
      terminal q (p.see D true) + terminal q (p.see D false) :=
    Fintype.sum_bool (fun z => terminal q (p.see D z))
  refine ⟨q, D, true, ⟨1, 1, 1⟩, 3/4, by norm_num [q], by norm_num [q],
    by norm_num [q], ?_, ⟨zero_le_one, le_rfl, le_rfl⟩, ?_⟩
  · intro t
    cases t <;> norm_num [D]
  · rw [both, both]
    norm_num [q, D, terminal, State.see, State.keep, min_def]

#print axioms keep_iff_coin
#print axioms Fits.paid
#print axioms fill
#print axioms terminal_reduce
#print axioms single_bounds
#print axioms chapter_one
#print axioms pair_eliminate
#print axioms Flow.within_supply
#print axioms chain_greatest
#print axioms pair_greatest
#print axioms wait_dominates
#print axioms branch_greatest
#print axioms chapter_one_chain
#print axioms Game.cost_probability
#print axioms Game.minimum_cost
#print axioms symbol_can_fall

end TwoBin
