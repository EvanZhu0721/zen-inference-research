import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rectangular interpolation and the ternary certificate

Only consecutive secants are tested. Their lengths need not agree.
All functions are total, but interpolation claims are restricted to closed boxes.
-/

noncomputable section

namespace M3Interp

open Set

/-- A finite partition with at least one interval. Only indices 0 through n are used. -/
structure Grid where
  n : ℕ
  pos : 0 < n
  k : ℕ → ℝ
  step : ∀ i, i < n → k i < k (i + 1)

namespace Grid

variable (g : Grid)

def domain := Icc (g.k 0) (g.k g.n)
def nodes : Set ℝ := {x | ∃ i, i ≤ g.n ∧ g.k i = x}
def cell (i : ℕ) := Icc (g.k i) (g.k (i + 1))
def gap (i : ℕ) := g.k (i + 1) - g.k i

theorem gap_pos {i : ℕ} (hi : i < g.n) : 0 < g.gap i := sub_pos.mpr (g.step i hi)

theorem increasing {i j : ℕ} (h : i ≤ j) (hj : j ≤ g.n) : g.k i ≤ g.k j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (g.step j hj).le

theorem node_mem {i : ℕ} (hi : i ≤ g.n) : g.k i ∈ g.nodes := ⟨i, hi, rfl⟩

theorem nodes_sub : g.nodes ⊆ g.domain := by
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨g.increasing (Nat.zero_le _) hi, g.increasing hi le_rfl⟩

theorem cell_sub {i : ℕ} (hi : i < g.n) : g.cell i ⊆ g.domain :=
  Icc_subset_Icc (g.increasing (Nat.zero_le _) (Nat.le_of_lt hi)) (g.increasing hi le_rfl)

/-- Coverage includes both extreme knots. -/
theorem cover {x : ℝ} (hx : x ∈ g.domain) : ∃ i, i < g.n ∧ x ∈ g.cell i := by
  suffices ∀ j : ℕ, 0 < j → x ≤ g.k j → ∃ i, i < j ∧ x ∈ g.cell i from
    this g.n g.pos hx.2
  intro j
  induction j with
  | zero => intro h; exact (lt_irrefl _ h).elim
  | succ j ih =>
    intro _ hj
    rcases le_or_gt (g.k j) x with h | h
    · exact ⟨j, Nat.lt_succ_self _, h, hj⟩
    · have hpos : 0 < j := by
        by_contra! he
        have hj0 : j = 0 := by omega
        exact h.not_le (hj0.symm ▸ hx.1)
      obtain ⟨i, hi, hm⟩ := ih hpos h.le
      exact ⟨i, by omega, hm⟩

/-- The right endpoint weight. -/
def t (i : ℕ) (x : ℝ) := (x - g.k i) / g.gap i

theorem weights {i : ℕ} {x : ℝ} (hi : i < g.n) (hx : x ∈ g.cell i) :
    0 ≤ 1 - g.t i x ∧ 0 ≤ g.t i x := by
  refine ⟨sub_nonneg.mpr ((div_le_one (g.gap_pos hi)).mpr ?_),
    div_nonneg (sub_nonneg.mpr hx.1) (g.gap_pos hi).le⟩
  exact sub_le_sub_right hx.2 _

theorem barycenter {i : ℕ} (hi : i < g.n) (x : ℝ) :
    (1 - g.t i x) * g.k i + g.t i x * g.k (i + 1) = x := by
  calc
    _ = g.k i + g.t i x * g.gap i := by unfold gap; ring
    _ = x := by rw [t, div_mul_cancel₀ _ (g.gap_pos hi).ne']; ring

/-- The whole affine line extending one secant. -/
def line (f : ℝ → ℝ) (i : ℕ) (x : ℝ) :=
  (1 - g.t i x) * f (g.k i) + g.t i x * f (g.k (i + 1))

theorem line_left (f : ℝ → ℝ) (i : ℕ) : g.line f i (g.k i) = f (g.k i) := by
  simp [line, t]

theorem line_right (f : ℝ → ℝ) {i : ℕ} (hi : i < g.n) :
    g.line f i (g.k (i + 1)) = f (g.k (i + 1)) := by
  have ht : g.t i (g.k (i + 1)) = 1 := div_self (g.gap_pos hi).ne'
  simp [line, ht]

private theorem agree_ordered (f : ℝ → ℝ) {i j : ℕ} {x : ℝ}
    (hi : i < g.n) (hj : j < g.n) (h : i ≤ j) (hx : x ∈ g.cell i) (hy : x ∈ g.cell j) :
    g.line f i x = g.line f j x := by
  rcases h.eq_or_lt with rfl | hlt
  · rfl
  have hr := le_antisymm hx.2 ((g.increasing hlt hj.le).trans hy.1)
  have hl := le_antisymm (hx.2.trans (g.increasing hlt hj.le)) hy.1
  exact (hr.symm ▸ g.line_right f hi : g.line f i x = f x).trans
    (hl.symm ▸ g.line_left f j : g.line f j x = f x).symm

/-- Use any cell containing x. The next theorem removes the choice, even at a tie. -/
def interp (f : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : x ∈ g.domain then g.line f (g.cover h).choose x else 0

theorem interp_cell (f : ℝ → ℝ) {i : ℕ} {x : ℝ} (hi : i < g.n) (hx : x ∈ g.cell i) :
    g.interp f x = g.line f i x := by
  have hm := g.cell_sub hi hx
  rw [interp, dif_pos hm]
  obtain ⟨hj, hy⟩ := (g.cover hm).choose_spec
  rcases le_total (g.cover hm).choose i with h | h
  · exact g.agree_ordered f hj hi h hy hx
  · exact (g.agree_ordered f hi hj h hx hy).symm

theorem interp_node (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ g.nodes) : g.interp f x = f x := by
  obtain ⟨i, hi, rfl⟩ := hx
  cases i with
  | zero =>
    rw [g.interp_cell f g.pos ⟨le_rfl, (g.step _ g.pos).le⟩, line_left]
  | succ i =>
    rw [g.interp_cell f (i := i) hi ⟨(g.step _ hi).le, le_rfl⟩, line_right _ _ hi]

/-- A target only needs convexity on the individual closed cells. -/
def CellConvex (f : ℝ → ℝ) : Prop := ∀ i, i < g.n → ConvexOn ℝ (g.cell i) f

theorem le_interp {f v : ℝ → ℝ} (hf : g.CellConvex f)
    (hv : ∀ x ∈ g.nodes, f x ≤ v x) {x : ℝ} (hx : x ∈ g.domain) :
    f x ≤ g.interp v x := by
  obtain ⟨i, hi, hm⟩ := g.cover hx
  obtain ⟨ha, hb⟩ := g.weights hi hm
  have hs := (g.step i hi).le
  have h := (hf i hi).2 (show g.k i ∈ g.cell i from ⟨le_rfl, hs⟩)
    (show g.k (i + 1) ∈ g.cell i from ⟨hs, le_rfl⟩) ha hb (sub_add_cancel _ _)
  simp only [smul_eq_mul, g.barycenter hi] at h
  rw [g.interp_cell v hi hm]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (hv _ (g.node_mem hi.le)) ha)
    (mul_le_mul_of_nonneg_left (hv _ (g.node_mem hi)) hb))


/-- This is the checker's division-free test. The left value gets the right gap. -/
def Chords (f : ℝ → ℝ) : Prop :=
  ∀ i, i + 1 < g.n →
    g.gap (i + 1) * f (g.k i) + g.gap i * f (g.k (i + 2)) ≤
      (g.gap (i + 1) + g.gap i) * f (g.k (i + 1))

def slope (f : ℝ → ℝ) (i : ℕ) := (f (g.k (i + 1)) - f (g.k i)) / g.gap i

theorem slopes {f : ℝ → ℝ} (hf : g.Chords f) {i : ℕ} (hi : i + 1 < g.n) :
    g.slope f (i + 1) ≤ g.slope f i := by
  apply (div_le_div_iff (g.gap_pos hi) (g.gap_pos (i := i) (by omega))).mpr
  linarith only [hf i hi]

theorem line_from (f : ℝ → ℝ) (i : ℕ) (x u : ℝ) :
    g.line f i x = g.line f i u + g.slope f i * (x - u) := by
  unfold line slope t
  ring

theorem line_mix (f : ℝ → ℝ) (i : ℕ) (x y : ℝ) {a b : ℝ} (hab : a + b = 1) :
    g.line f i (a * x + b * y) = a * g.line f i x + b * g.line f i y := by
  rw [g.line_from f i (a * x + b * y) x, g.line_from f i y x,
    show a = 1 - b by linarith only [hab]]
  ring

private theorem next_diff (f : ℝ → ℝ) {i : ℕ} (hi : i < g.n) (x : ℝ) :
    g.line f i x - g.line f (i + 1) x =
      (g.slope f i - g.slope f (i + 1)) * (x - g.k (i + 1)) := by
  rw [g.line_from f i x (g.k (i + 1)), g.line_from f (i + 1) x (g.k (i + 1)),
    g.line_right f hi, g.line_left]
  ring

/-- At x the active secant is the lowest of all extended secants.
Moving away from its cell in either direction can only raise the line. -/
theorem support {f : ℝ → ℝ} (hf : g.Chords f) {x : ℝ} (hx : x ∈ g.domain)
    {j : ℕ} (hj : j < g.n) : g.interp f x ≤ g.line f j x := by
  obtain ⟨i, hi, hm⟩ := g.cover hx
  rw [g.interp_cell f hi hm]
  rcases le_total i j with h | h
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      have hj' : j < g.n := by omega
      have hright := hm.2.trans (g.increasing (Nat.succ_le_succ hij) hj')
      refine (ih hj').trans (sub_nonpos.mp ?_)
      rw [g.next_diff f hj']
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (g.slopes hf hj))
        (sub_nonpos.mpr hright)
  · refine Nat.decreasingInduction
      (motive := fun k _ => g.line f i x ≤ g.line f k x) ?_ le_rfl h
    intro k hki ih
    have hleft := (g.increasing hki hi.le).trans hm.1
    have hk : k + 1 < g.n := by omega
    refine ih.trans (sub_nonneg.mp ?_)
    rw [g.next_diff f (i := k) (by omega)]
    exact mul_nonneg (sub_nonneg.mpr (g.slopes hf hk)) (sub_nonneg.mpr hleft)

/-- The proof handles arbitrary real mixing weights across cell boundaries. -/
theorem concave {f : ℝ → ℝ} (hf : g.Chords f) :
    ConcaveOn ℝ g.domain (g.interp f) := by
  have hd : Convex ℝ g.domain := convex_Icc _ _
  refine ⟨hd, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨i, hi, hm⟩ := g.cover (hd hx hy ha hb hab)
  rw [g.interp_cell _ hi hm]
  simp only [smul_eq_mul, g.line_mix f i x y hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (g.support hf hx hi) ha)
    (mul_le_mul_of_nonneg_left (g.support hf hy hi) hb)

/-- Necessity is useful for auditing the direction and placement of both weights. -/
theorem chords_of_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ g.domain f) : g.Chords f := by
  intro i hi
  have hp := g.gap_pos (i := i) (by omega)
  have hq := g.gap_pos hi
  let d := g.gap (i + 1) + g.gap i
  have hd : 0 < d := add_pos hq hp
  have hs : g.gap (i + 1) / d + g.gap i / d = 1 := by
    rw [← add_div, div_self hd.ne']
  have hm : g.gap (i + 1) / d * g.k i + g.gap i / d * g.k (i + 2) = g.k (i + 1) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    dsimp only [d, gap]
    ring
  have h := hf.2 (g.nodes_sub (g.node_mem (i := i) (by omega)))
    (g.nodes_sub (g.node_mem (i := i + 2) hi))
    (div_nonneg hq.le hd.le) (div_nonneg hp.le hd.le) hs
  simp only [smul_eq_mul, hm] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff hd, mul_comm (f _)] at h
  exact h

theorem concave_iff (f : ℝ → ℝ) : ConcaveOn ℝ g.domain (g.interp f) ↔ g.Chords f := by
  refine ⟨fun h i hi => ?_, g.concave⟩
  have hc := g.chords_of_concave h i hi
  rw [g.interp_node f (g.node_mem (i := i) (by omega)),
      g.interp_node f (g.node_mem (i := i + 2) hi),
      g.interp_node f (g.node_mem (i := i + 1) hi.le)] at hc
  exact hc


/-- Exact interpolation of affine restrictions, expressed as preservation of means. -/
def KeepsMeans (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a * x + b * y) = a * f x + b * f y

def CellAffine (f : ℝ → ℝ) : Prop := ∀ i, i < g.n → KeepsMeans (g.cell i) f

theorem interp_affine (f : ℝ → ℝ) : g.CellAffine (g.interp f) := by
  intro i hi x hx y hy a b ha hb hab
  have hc : Convex ℝ (g.cell i) := convex_Icc _ _
  have hm : a * x + b * y ∈ g.cell i := hc hx hy ha hb hab
  rw [g.interp_cell f hi hm, g.interp_cell f hi hx, g.interp_cell f hi hy]
  exact g.line_mix f i x y hab

/-- A property of functions that survives fixed convex combinations. -/
def MixClosed (P : (ℝ → ℝ) → Prop) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ {f h : ℝ → ℝ}, P f → P h →
    P (fun x => a * f x + b * h x)

theorem affine_closed : MixClosed g.CellAffine := by
  intro a b _ _ _ f h hf hh i hi x hx y hy c d hc hd hcd
  dsimp only
  rw [hf i hi x hx y hy c d hc hd hcd, hh i hi x hx y hy c d hc hd hcd]
  ring

theorem concave_closed : MixClosed (ConcaveOn ℝ g.domain) := by
  intro a b ha hb _ f h hf hh
  exact (hf.smul ha).add (hh.smul hb)

/-- Interpolation in a parameter preserves a property of the remaining variable. -/
theorem lift {P : (ℝ → ℝ) → Prop} (hp : MixClosed P)
    (F : ℝ → ℝ → ℝ) (hf : ∀ u ∈ g.nodes, P (F u)) {x : ℝ} (hx : x ∈ g.domain) :
    P (fun y => g.interp (fun u => F u y) x) := by
  obtain ⟨i, hi, hm⟩ := g.cover hx
  obtain ⟨ha, hb⟩ := g.weights hi hm
  simp only [g.interp_cell _ hi hm]
  exact hp ha hb (sub_add_cancel _ _) (hf _ (g.node_mem hi.le)) (hf _ (g.node_mem hi))

theorem linear (f h : ℝ → ℝ) (a b x : ℝ) :
    g.interp (fun u => a * f u + b * h u) x = a * g.interp f x + b * g.interp h x := by
  by_cases hx : x ∈ g.domain
  · simp only [interp, dif_pos hx, line]
    ring
  · simp [interp, hx]

theorem swap (d : Grid) (F : ℝ → ℝ → ℝ) (x : ℝ) {y : ℝ} (hy : y ∈ d.domain) :
    g.interp (fun u => d.interp (F u) y) x =
      d.interp (fun v => g.interp (fun u => F u v) x) y := by
  obtain ⟨i, hi, hm⟩ := d.cover hy
  simp only [d.interp_cell _ hi hm, line]
  exact g.linear (fun u => F u (d.k i)) (fun u => F u (d.k (i + 1))) _ _ _

/-- Closed-cell pasting with an arbitrary continuous parameter. The values at knots
may themselves vary with that parameter. -/
theorem continuous_interp {A : Type*} [TopologicalSpace A] {D : Set A} (hd : IsClosed D)
    (p : A → ℝ) (hp : Continuous p) (hr : ∀ u ∈ D, p u ∈ g.domain)
    (F : ℝ → A → ℝ) (hf : ∀ x ∈ g.nodes, ContinuousOn (F x) D) :
    ContinuousOn (fun u => g.interp (fun x => F x u) (p u)) D := by
  let E : Fin g.n → Set A := fun i => D ∩ p ⁻¹' (g.cell i.val)
  have he : ∀ i, IsClosed (E i) := fun _ => hd.inter (isClosed_Icc.preimage hp)
  have hs : D ⊆ ⋃ i, E i := by
    intro u hu
    obtain ⟨i, hi, hm⟩ := g.cover (hr u hu)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hu, hm⟩
  refine ContinuousOn.mono ((locallyFinite_of_finite E).continuousOn_iUnion he ?_) hs
  intro i
  have ht : Continuous (fun u => g.t i.val (p u)) :=
    (hp.sub continuous_const).div_const _
  have hc : ContinuousOn (fun u => g.line (fun x => F x u) i.val (p u)) D :=
    (((continuous_const.sub ht).continuousOn).mul (hf _ (g.node_mem i.isLt.le))).add
      (ht.continuousOn.mul (hf _ (g.node_mem i.isLt)))
  exact (hc.mono inter_subset_left).congr (fun u hu => g.interp_cell _ i.isLt hu.2)

end Grid

open Grid

abbrev Field3 := ℝ → ℝ → ℝ → ℝ

/-- Three independent grids. A vertex table can be extended arbitrarily off the knots. -/
def tri (X Y Z : Grid) (v : Field3) (x y z : ℝ) :=
  X.interp (fun u => Y.interp (fun w => Z.interp (v u w) z) y) x

/-- Fix the two other coordinates in the sets selected by D, then test P along the axis. -/
def Lines (D : Grid → Set ℝ) (P : Grid → (ℝ → ℝ) → Prop)
    (X Y Z : Grid) (f : Field3) : Prop :=
  (∀ y ∈ D Y, ∀ z ∈ D Z, P X (fun x => f x y z)) ∧
  (∀ x ∈ D X, ∀ z ∈ D Z, P Y (fun y => f x y z)) ∧
  (∀ x ∈ D X, ∀ y ∈ D Y, P Z (f x y))

abbrev GridTests := Lines nodes Chords
abbrev SeparatelyConcave := Lines domain (fun g => ConcaveOn ℝ g.domain)
abbrev CellwiseConvex := Lines domain CellConvex
abbrev CellwiseAffine := Lines domain CellAffine

variable {X Y Z : Grid} {v f : Field3} {x y z : ℝ}

theorem tri_node (v : Field3) (hx : x ∈ X.nodes) (hy : y ∈ Y.nodes) (hz : z ∈ Z.nodes) :
    tri X Y Z v x y z = v x y z := by
  simp only [tri, X.interp_node _ hx, Y.interp_node _ hy, Z.interp_node _ hz]

/-- This works for any line property stable under fixed averaging. Reorder the
interpolations to apply the one-dimensional result to entire parallel lines. -/
theorem lift_lines {P Q : Grid → (ℝ → ℝ) → Prop}
    (closed : ∀ g, MixClosed (Q g)) (base : ∀ g h, P g h → Q g (g.interp h))
    (hv : Lines nodes P X Y Z v) : Lines domain Q X Y Z (tri X Y Z v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy z hz
    have he : (fun x => tri X Y Z v x y z) =
        (fun x => Y.interp (fun w =>
          Z.interp (fun r => X.interp (fun u => v u w r) x) z) y) := by
      funext x
      unfold tri
      rw [X.swap Y (fun u w => Z.interp (v u w) z) x hy]
      exact congrArg (fun h => Y.interp h y)
        (funext fun w => X.swap Z (fun u => v u w) x hz)
    rw [he]
    refine Y.lift (closed X) (fun w x =>
      Z.interp (fun r => X.interp (fun u => v u w r) x) z) ?_ hy
    intro w hw
    exact Z.lift (closed X) (fun r => X.interp (fun u => v u w r))
      (fun r hr => base X _ (hv.1 w hw r hr)) hz
  · intro x hx z hz
    refine X.lift (closed Y) (fun u y => Y.interp (fun w => Z.interp (v u w) z) y) ?_ hx
    intro u hu
    simp only [Y.swap Z (v u) _ hz]
    exact Z.lift (closed Y) (fun r => Y.interp (fun w => v u w r))
      (fun r hr => base Y _ (hv.2.1 u hu r hr)) hz
  · intro x hx y hy
    refine X.lift (closed Z) (fun u z => Y.interp (fun w => Z.interp (v u w) z) y) ?_ hx
    intro u hu
    exact Y.lift (closed Z) (fun w => Z.interp (v u w))
      (fun w hw => base Z _ (hv.2.2 u hu w hw)) hy


theorem tri_affine (X Y Z : Grid) (v : Field3) : CellwiseAffine X Y Z (tri X Y Z v) :=
  lift_lines (P := fun _ _ => True) affine_closed (fun g h _ => g.interp_affine h)
    ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

theorem tri_concave (hv : GridTests X Y Z v) : SeparatelyConcave X Y Z (tri X Y Z v) :=
  lift_lines concave_closed (fun g _ => g.concave) hv

/-- Restrict any separately concave function to the knots, without assuming it is trilinear. -/
theorem restrict_chords (hv : SeparatelyConcave X Y Z v) : GridTests X Y Z v :=
  ⟨fun y hy z hz => X.chords_of_concave (hv.1 y (Y.nodes_sub hy) z (Z.nodes_sub hz)),
   fun x hx z hz => Y.chords_of_concave (hv.2.1 x (X.nodes_sub hx) z (Z.nodes_sub hz)),
   fun x hx y hy => Z.chords_of_concave (hv.2.2 x (X.nodes_sub hx) y (Y.nodes_sub hy))⟩

theorem tri_concave_iff : SeparatelyConcave X Y Z (tri X Y Z v) ↔ GridTests X Y Z v := by
  refine ⟨fun h => ?_, tri_concave⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y hy z hz
    have hd := h.1 y (Y.nodes_sub hy) z (Z.nodes_sub hz)
    simp only [tri, Y.interp_node _ hy, Z.interp_node _ hz] at hd
    exact (X.concave_iff _).mp hd
  · intro x hx z hz
    have hd := h.2.1 x (X.nodes_sub hx) z (Z.nodes_sub hz)
    simp only [tri, X.interp_node _ hx, Z.interp_node _ hz] at hd
    exact (Y.concave_iff _).mp hd
  · intro x hx y hy
    have hd := h.2.2 x (X.nodes_sub hx) y (Y.nodes_sub hy)
    change ConcaveOn ℝ Z.domain (fun z => tri X Y Z v x y z) at hd
    simp only [tri, X.interp_node _ hx, Y.interp_node _ hy] at hd
    exact (Z.concave_iff _).mp hd

def box (X Y Z : Grid) : Set (ℝ × ℝ × ℝ) :=
  X.domain ×ˢ (Y.domain ×ˢ Z.domain)

/-- Joint continuity on the closed box holds for every table. -/
theorem tri_continuous (X Y Z : Grid) (v : Field3) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => tri X Y Z v p.1 p.2.1 p.2.2) (box X Y Z) := by
  have hd : IsClosed (box X Y Z) := isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
  refine X.continuous_interp hd Prod.fst continuous_fst (fun _ hu => hu.1)
    (fun x p => Y.interp (fun y => Z.interp (v x y) p.2.2) p.2.1) ?_
  intro x _
  refine Y.continuous_interp hd (fun p => p.2.1) (continuous_fst.comp continuous_snd)
    (fun _ hu => hu.2.1) (fun y p => Z.interp (v x y) p.2.2) ?_
  intro y _
  exact Z.continuous_interp hd (fun p => p.2.2) (continuous_snd.comp continuous_snd)
    (fun _ hu => hu.2.2) (fun z _ => v x y z) (fun _ _ => continuousOn_const)

def Below (D : Grid → Set ℝ) (X Y Z : Grid) (f v : Field3) : Prop :=
  ∀ x ∈ D X, ∀ y ∈ D Y, ∀ z ∈ D Z, f x y z ≤ v x y z

/-- Three chord inequalities. No slope test on v is needed for domination. -/
theorem tri_majorizes (hf : CellwiseConvex X Y Z f) (hv : Below nodes X Y Z f v) :
    Below domain X Y Z f (tri X Y Z v) := by
  intro x hx y hy z hz
  refine X.le_interp (hf.1 y hy z hz) ?_ hx
  intro u hu
  refine Y.le_interp (hf.2.1 u (X.nodes_sub hu) z hz) ?_ hy
  intro w hw
  exact Z.le_interp (hf.2.2 u (X.nodes_sub hu) w (Y.nodes_sub hw)) (hv u hu w hw) hz

theorem tri_majorizes_iff (hf : CellwiseConvex X Y Z f) :
    Below domain X Y Z f (tri X Y Z v) ↔ Below nodes X Y Z f v := by
  refine ⟨?_, tri_majorizes hf⟩
  intro h x hx y hy z hz
  rw [← tri_node v hx hy hz]
  exact h x (X.nodes_sub hx) y (Y.nodes_sub hy) z (Z.nodes_sub hz)

/-- A separate concave bound above the nodal data lies above its interpolant.
Thus the interpolant is the least such bound whenever it passes the slope checks. -/
theorem tri_le {u : Field3} (hu : SeparatelyConcave X Y Z u) (hv : Below nodes X Y Z v u) :
    Below domain X Y Z (tri X Y Z v) u := by
  have step : ∀ (g : Grid) (a b : ℝ → ℝ), ConcaveOn ℝ g.domain b →
      (∀ r ∈ g.nodes, a r ≤ b r) → ∀ r ∈ g.domain, g.interp a r ≤ b r := by
    intro g a b hb ha r hr
    obtain ⟨i, hi, hm⟩ := g.cover hr
    obtain ⟨hp, hq⟩ := g.weights hi hm
    have hl := g.node_mem hi.le
    have hh := g.node_mem hi
    have h := hb.2 (g.nodes_sub hl) (g.nodes_sub hh) hp hq (sub_add_cancel _ _)
    simp only [smul_eq_mul, g.barycenter hi] at h
    rw [g.interp_cell a hi hm]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ha _ hl) hp)
      (mul_le_mul_of_nonneg_left (ha _ hh) hq)).trans h
  intro x hx y hy z hz
  unfold tri
  refine step X _ _ (hu.1 y hy z hz) ?_ x hx
  intro r hr
  refine step Y _ _ (hu.2.1 r (X.nodes_sub hr) z hz) ?_ y hy
  intro s hs
  exact step Z _ _ (hu.2.2 r (X.nodes_sub hr) s (Y.nodes_sub hs)) (hv r hr s hs) z hz

theorem Grid.recover (g : Grid) {p q : ℝ → ℝ} (hp : g.CellAffine p)
    (hq : ∀ u ∈ g.nodes, p u = q u) {x : ℝ} (hx : x ∈ g.domain) :
    p x = g.interp q x := by
  obtain ⟨i, hi, hm⟩ := g.cover hx
  obtain ⟨ha, hb⟩ := g.weights hi hm
  have hs := (g.step i hi).le
  have h := hp i hi _ ⟨le_rfl, hs⟩ _ ⟨hs, le_rfl⟩ _ _ ha hb (sub_add_cancel _ _)
  rw [g.barycenter hi, hq _ (g.node_mem hi.le), hq _ (g.node_mem hi)] at h
  rw [g.interp_cell q hi hm]
  exact h

/-- Uniqueness on the closed box, even for a candidate given by unrelated code. -/
theorem tri_unique {u : Field3} (hu : CellwiseAffine X Y Z u)
    (hv : ∀ a ∈ X.nodes, ∀ b ∈ Y.nodes, ∀ c ∈ Z.nodes, u a b c = v a b c)
    (hx : x ∈ X.domain) (hy : y ∈ Y.domain) (hz : z ∈ Z.domain) :
    u x y z = tri X Y Z v x y z := by
  unfold tri
  refine X.recover (hu.1 y hy z hz) ?_ hx
  intro a ha
  refine Y.recover (hu.2.1 a (X.nodes_sub ha) z hz) ?_ hy
  intro b hb
  exact Z.recover (hu.2.2 a (X.nodes_sub ha) b (Y.nodes_sub hb)) (hv a ha b hb) hz

/-- A criterion stated entirely in terms of an arbitrary piecewise trilinear u
and a target f. The statement does not mention a particular evaluator. -/
theorem criterion {u : Field3} (hu : CellwiseAffine X Y Z u) (hf : CellwiseConvex X Y Z f) :
    (SeparatelyConcave X Y Z u ∧ Below domain X Y Z f u) ↔
    (GridTests X Y Z u ∧ Below nodes X Y Z f u) := by
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨restrict_chords hc, fun a ha b hb c hc' =>
      hd a (X.nodes_sub ha) b (Y.nodes_sub hb) c (Z.nodes_sub hc')⟩
  rintro ⟨ht, hv⟩
  have he {a b c : ℝ} (ha : a ∈ X.domain) (hb : b ∈ Y.domain) (hc : c ∈ Z.domain) :
      tri X Y Z u a b c = u a b c :=
    (tri_unique hu (fun _ _ _ _ _ _ => rfl) ha hb hc).symm
  have hc := tri_concave ht
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun b hb c h => (hc.1 b hb c h).congr (fun _ ha => he ha hb h)
  · exact fun a ha c h => (hc.2.1 a ha c h).congr (fun _ hb => he ha hb h)
  · exact fun a ha b hb => (hc.2.2 a ha b hb).congr (fun _ h => he ha hb h)
  · exact fun a ha b hb c h => (tri_majorizes hf hv a ha b hb c h).trans_eq (he ha hb h)

#print axioms tri_unique
#print axioms criterion
#print axioms tri_concave_iff
#print axioms tri_majorizes_iff
#print axioms tri_affine
#print axioms tri_continuous
#print axioms tri_le


/-! ## Affine expressions on a mesh -/

namespace Grid

variable {g : Grid} {p q : ℝ → ℝ}

theorem CellAffine.const (g : Grid) (c : ℝ) : g.CellAffine (fun _ => c) := by
  intro _ _ _ _ _ _ a b _ _ hab
  exact (Convex.combo_self hab c).symm

theorem CellAffine.id (g : Grid) : g.CellAffine (fun x => x) := by
  intro _ _ _ _ _ _ _ _ _ _ _
  rfl

theorem CellAffine.add (hp : g.CellAffine p) (hq : g.CellAffine q) :
    g.CellAffine (fun x => p x + q x) := by
  intro i hi x hx y hy a b ha hb hab
  dsimp only
  rw [hp i hi x hx y hy a b ha hb hab, hq i hi x hx y hy a b ha hb hab]
  ring

theorem CellAffine.sub (hp : g.CellAffine p) (hq : g.CellAffine q) :
    g.CellAffine (fun x => p x - q x) := by
  intro i hi x hx y hy a b ha hb hab
  dsimp only
  rw [hp i hi x hx y hy a b ha hb hab, hq i hi x hx y hy a b ha hb hab]
  ring

theorem CellAffine.left (hp : g.CellAffine p) (c : ℝ) :
    g.CellAffine (fun x => c * p x) := by
  intro i hi x hx y hy a b ha hb hab
  dsimp only
  rw [hp i hi x hx y hy a b ha hb hab]
  ring

theorem CellAffine.right (hp : g.CellAffine p) (c : ℝ) :
    g.CellAffine (fun x => p x * c) := by
  simpa only [mul_comm c] using hp.left c

theorem CellAffine.convex (hp : g.CellAffine p) : g.CellConvex p := by
  intro i hi
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (hp i hi x hx y hy a b ha hb hab).le

theorem CellAffine.concave (hp : g.CellAffine p) (i : ℕ) (hi : i < g.n) :
    ConcaveOn ℝ (g.cell i) p := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  exact (hp i hi x hx y hy a b ha hb hab).ge

/-- A hinge is affine on each closed interval when its breakpoint is a knot.
The sign of the multiplier can be either positive or negative. -/
theorem hinge {r : ℝ} (hr : r ∈ g.nodes) (c : ℝ) :
    g.CellAffine (fun x => max (c * (x - r)) 0) := by
  intro i hi
  have hs : g.k (i + 1) ≤ r ∨ r ≤ g.k i := by
    obtain ⟨j, hj, rfl⟩ := hr
    rcases le_or_gt j i with h | h
    · exact Or.inr (g.increasing h hi.le)
    · exact Or.inl (g.increasing h hj)
  have hsign : (∀ w ∈ g.cell i, c * (w - r) ≤ 0) ∨
      (∀ w ∈ g.cell i, 0 ≤ c * (w - r)) := by
    rcases hs with h | h <;> rcases le_total 0 c with hc | hc
    · exact Or.inl fun w hw => mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (hw.2.trans h))
    · exact Or.inr fun w hw => mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr (hw.2.trans h))
    · exact Or.inr fun w hw => mul_nonneg hc (sub_nonneg.mpr (h.trans hw.1))
    · exact Or.inl fun w hw => mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr (h.trans hw.1))
  intro x hx y hy a b ha hb hab
  have hc : Convex ℝ (g.cell i) := convex_Icc _ _
  have hm : a * x + b * y ∈ g.cell i := hc hx hy ha hb hab
  dsimp only
  rcases hsign with h | h
  · rw [max_eq_right (h _ hm), max_eq_right (h _ hx), max_eq_right (h _ hy)]
    ring
  · rw [max_eq_left (h _ hm), max_eq_left (h _ hx), max_eq_left (h _ hy)]
    exact (((CellAffine.id g).sub (CellAffine.const g r)).left c) i hi x hx y hy a b ha hb hab

end Grid

def tensor {R : Type} [Mul R] (p q r : R → R) : R → R → R → R :=
  fun x y z => p x * q y * r z

namespace CellwiseAffine

theorem tensor_of {p q r : ℝ → ℝ} (hp : X.CellAffine p) (hq : Y.CellAffine q)
    (hr : Z.CellAffine r) : CellwiseAffine X Y Z (tensor p q r) :=
  ⟨fun y _ z _ => (hp.right (q y)).right (r z),
   fun x _ z _ => (hq.left (p x)).right (r z),
   fun x _ y _ => hr.left (p x * q y)⟩

theorem add (hf : CellwiseAffine X Y Z f) (hv : CellwiseAffine X Y Z v) :
    CellwiseAffine X Y Z (f + v) :=
  ⟨fun y hy z hz => (hf.1 y hy z hz).add (hv.1 y hy z hz),
   fun x hx z hz => (hf.2.1 x hx z hz).add (hv.2.1 x hx z hz),
   fun x hx y hy => (hf.2.2 x hx y hy).add (hv.2.2 x hx y hy)⟩

theorem scale (hf : CellwiseAffine X Y Z f) (c : ℝ) : CellwiseAffine X Y Z (c • f) :=
  ⟨fun y hy z hz => (hf.1 y hy z hz).left c,
   fun x hx z hz => (hf.2.1 x hx z hz).left c,
   fun x hx y hy => (hf.2.2 x hx y hy).left c⟩

end CellwiseAffine

namespace Ternary

/-- H from the transcript bound, with its original normalization. -/
def H (a b : ℝ) : ℝ := (3/5) * max (b - a) 0 + (2/5) * max (a - (4/3) * b) 0

/-- Both masses and the subtracted bill need only preserve means within each cell. -/
theorem objective_line {g : Grid} {p q r : ℝ → ℝ} (hp : g.CellAffine p)
    (hq : g.CellAffine q) (hr : g.CellAffine r) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    g.CellConvex (fun x => s * (t * H (p x) (q x) - r x)) := by
  intro i hi
  have hzero : ConvexOn ℝ (g.cell i) (fun _ => (0 : ℝ)) :=
    convexOn_const _ (convex_Icc _ _)
  have h₁ := ((hq.sub hp).convex i hi).sup hzero
  have h₂ := ((hp.sub (hq.left (4/3))).convex i hi).sup hzero
  have hH : ConvexOn ℝ (g.cell i) (fun x => H (p x) (q x)) :=
    (h₁.smul (show (0 : ℝ) ≤ 3/5 by norm_num)).add
      (h₂.smul (show (0 : ℝ) ≤ 2/5 by norm_num))
  exact ((hH.smul ht).sub (hr.concave i hi)).smul hs

theorem objective {p q r : Field3} (hp : CellwiseAffine X Y Z p)
    (hq : CellwiseAffine X Y Z q) (hr : CellwiseAffine X Y Z r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    CellwiseConvex X Y Z (fun x y z => s * (t * H (p x y z) (q x y z) - r x y z)) :=
  ⟨fun y hy z hz =>
    objective_line (hp.1 y hy z hz) (hq.1 y hy z hz) (hr.1 y hy z hz) hs ht,
   fun x hx z hz =>
    objective_line (hp.2.1 x hx z hz) (hq.2.1 x hx z hz) (hr.2.1 x hx z hz) hs ht,
   fun x hx y hy =>
    objective_line (hp.2.2 x hx y hy) (hq.2.2 x hx y hy) (hr.2.2 x hx y hy) hs ht⟩



/-! The same three rows and three child positions are used over the integers
and the reals. The two divisions by three are deferred to M and B. -/
section Rows

variable {R : Type} [LinearOrderedRing R]

def L (b : Bool) (x : R) := if b then 7 + x else 7 - x

def localScore (h : R → R → R) (b : Bool) (x : R) := h (L b x) (L (!b) x)

def rowM (a b c : Bool) : R → R → R → R := tensor (L a) (L b) (L c)

def masses (b : Bool) : R → R → R → R :=
  rowM (!b) b b + rowM b (!b) b + rowM b b (!b)

def rowB (h : R → R → R) (a b c : Bool) : R → R → R → R :=
  tensor (localScore h a) (L b) (L c) +
  tensor (L a) (localScore h b) (L c) +
  tensor (L a) (L b) (localScore h c)

def bill (h : R → R → R) : R → R → R → R :=
  rowB h true false false + rowB h false true false + rowB h false false true

def score (a b : R) := 9 * max (b - a) 0 + 2 * max (3 * a - 4 * b) 0

def payoff (x y z : R) :=
  131 * score (masses false x y z) (masses true x y z) - 50 * bill score x y z

end Rows

def M (b : Bool) : Field3 := (1/3 : ℝ) • (masses b : Field3)
def B : Field3 := (1/3 : ℝ) • bill H

def G (x y z : ℝ) := 2250 * ((131/50) * H (M false x y z) (M true x y z) - B x y z)

def Breaks (g : Grid) : Prop := (-1 : ℝ) ∈ g.nodes ∧ (0 : ℝ) ∈ g.nodes ∧ (1 : ℝ) ∈ g.nodes

theorem L_affine (g : Grid) (b : Bool) : g.CellAffine (L b) := by
  cases b
  · exact (CellAffine.const g 7).sub (CellAffine.id g)
  · exact (CellAffine.const g 7).add (CellAffine.id g)

/-- All four local hinges are accounted for, including the two signs of the
second breakpoint. No assumption about the signs of the parent masses is used. -/
theorem local_affine {g : Grid} (hg : Breaks g) (b : Bool) :
    g.CellAffine (localScore H b) := by
  cases b
  · have he : localScore H false = (fun x : ℝ =>
        (3/5) * max (2 * (x - 0)) 0 + (2/5) * max ((-7/3) * (x - (-1))) 0) := by
      funext x
      simp only [localScore, H, L, Bool.not_false, Bool.false_eq_true, if_false, if_true]
      rw [show 7 + x - (7 - x) = 2 * (x - 0) by ring,
        show 7 - x - 4 / 3 * (7 + x) = -7 / 3 * (x - -1) by ring]
    rw [he]
    exact ((hinge hg.2.1 2).left (3/5)).add ((hinge hg.1 (-7/3)).left (2/5))
  · have he : localScore H true = (fun x : ℝ =>
        (3/5) * max (-2 * (x - 0)) 0 + (2/5) * max ((7/3) * (x - 1)) 0) := by
      funext x
      simp only [localScore, H, L, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      rw [show 7 - x - (7 + x) = -2 * (x - 0) by ring,
        show 7 + x - 4 / 3 * (7 - x) = 7 / 3 * (x - 1) by ring]
    rw [he]
    exact ((hinge hg.2.1 (-2)).left (3/5)).add ((hinge hg.2.2 (7/3)).left (2/5))

open CellwiseAffine

theorem M_affine (X Y Z : Grid) (b : Bool) : CellwiseAffine X Y Z (M b) := by
  have hr (p q r : Bool) : CellwiseAffine X Y Z (rowM p q r) :=
    tensor_of (L_affine X p) (L_affine Y q) (L_affine Z r)
  exact (((hr (!b) b b).add (hr b (!b) b)).add (hr b b (!b))).scale (1/3)

theorem B_affine (hx : Breaks X) (hy : Breaks Y) (hz : Breaks Z) :
    CellwiseAffine X Y Z B := by
  have hr (a b c : Bool) : CellwiseAffine X Y Z (rowB H a b c) :=
    ((tensor_of (local_affine hx a) (L_affine Y b) (L_affine Z c)).add
      (tensor_of (L_affine X a) (local_affine hy b) (L_affine Z c))).add
      (tensor_of (L_affine X a) (L_affine Y b) (local_affine hz c))
  exact (((hr true false false).add (hr false true false)).add (hr false false true)).scale (1/3)

theorem G_convex (hx : Breaks X) (hy : Breaks Y) (hz : Breaks Z) :
    CellwiseConvex X Y Z G :=
  objective (M_affine X Y Z false) (M_affine X Y Z true) (B_affine hx hy hz)
    (s := 2250) (t := 131/50) (by norm_num) (by norm_num)

theorem G_majorized_iff (hx : Breaks X) (hy : Breaks Y) (hz : Breaks Z) (v : Field3) :
    Below domain X Y Z G (tri X Y Z v) ↔ Below nodes X Y Z G v :=
  tri_majorizes_iff (G_convex hx hy hz)

#print axioms G_convex
#print axioms G_majorized_iff



/-! ## Scaling and transport of the division-free checks -/

theorem scale_pospart {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    max (c * a) 0 = c * max a 0 := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

theorem H_scale {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) : H (c*a) (c*b) = c * H a b := by
  unfold H
  rw [← mul_sub, show c*a - 4/3 * (c*b) = c * (a - 4/3 * b) by ring,
    scale_pospart hc, scale_pospart hc]
  ring

theorem score_eq (a b : ℝ) : score a b = 15 * H a b := by
  unfold score H
  rw [show 3*a - 4*b = 3 * (a - (4/3)*b) by ring, scale_pospart (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem row_score (a b c : Bool) (x y z : ℝ) :
    rowB score a b c x y z = 15 * rowB H a b c x y z := by
  simp only [rowB, Pi.add_apply, tensor, localScore, score_eq]
  ring

theorem bill_score (x y z : ℝ) : bill score x y z = 15 * bill H x y z := by
  simp only [bill, Pi.add_apply, row_score]
  ring

theorem payoff_eq_G (x y z : ℝ) : payoff x y z = G x y z := by
  unfold payoff G
  rw [score_eq, bill_score]
  simp only [M, B, Pi.smul_apply, smul_eq_mul]
  rw [H_scale (by norm_num : (0:ℝ) ≤ 1/3)]
  ring

theorem cast_L (b : Bool) (x : ℤ) : ((L b x : ℤ) : ℝ) = L b (x : ℝ) := by
  cases b <;> simp [L]

theorem cast_score (a b : ℤ) : ((score a b : ℤ) : ℝ) = score (a : ℝ) (b : ℝ) := by
  simp [score, Int.cast_max]

theorem cast_payoff (x y z : ℤ) : ((payoff x y z : ℤ) : ℝ) = G x y z := by
  rw [← payoff_eq_G]
  simp only [payoff, masses, rowM, bill, rowB, tensor, localScore, Pi.add_apply,
    Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, cast_score, cast_L]

/-- Integer knot coordinates. Indices above four are unused. -/
def knot : ℕ → ℤ
  | 0 => -7
  | 1 => -1
  | 2 => 0
  | 3 => 1
  | _ => 7

def K : Grid where
  n := 4
  pos := by decide
  k i := (knot i : ℝ)
  step i hi := by
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> norm_num [knot]

theorem K_domain : K.domain = Icc (-7 : ℝ) 7 := by
  norm_num [domain, K, knot]

theorem K_breaks : Breaks K := by
  refine ⟨⟨1, by decide, ?_⟩, ⟨2, by decide, ?_⟩, ⟨3, by decide, ?_⟩⟩ <;>
    norm_num [K, knot]

abbrev Table := ℤ → ℤ → ℤ → ℤ

/-- An arbitrary extension for indexing the table. Only evaluations at knots matter. -/
def data (v : Table) (x y z : ℝ) : ℝ := v ⌊x⌋ ⌊y⌋ ⌊z⌋

theorem data_cast (v : Table) (x y z : ℤ) : data v x y z = (v x y z : ℝ) := by
  simp [data]

def surface (v : Table) := tri K K K (data v)

def intGap (i : ℕ) := knot (i + 1) - knot i

/-- The middle index is i + 1. The outer indices are i and i + 2. -/
def IntChords (p : ℤ → ℤ) : Prop :=
  ∀ i : ℕ, i + 1 < 4 →
    intGap (i + 1) * p (knot i) + intGap i * p (knot (i + 2)) ≤
      (intGap (i + 1) + intGap i) * p (knot (i + 1))

def IntTests (v : Table) : Prop :=
  ∀ i : ℕ, i ≤ 4 → ∀ j : ℕ, j ≤ 4 →
    IntChords (fun x => v x (knot i) (knot j)) ∧
    IntChords (fun y => v (knot i) y (knot j)) ∧
    IntChords (v (knot i) (knot j))

def IntMajorizes (v : Table) : Prop :=
  ∀ i : ℕ, i ≤ 4 → ∀ j : ℕ, j ≤ 4 → ∀ k : ℕ, k ≤ 4 →
    payoff (knot i) (knot j) (knot k) ≤ v (knot i) (knot j) (knot k)

theorem chords_cast_iff {p : ℤ → ℤ} {q : ℝ → ℝ}
    (he : ∀ i, q (K.k i) = (p (knot i) : ℝ)) : K.Chords q ↔ IntChords p := by
  have hg (i : ℕ) : K.gap i = (intGap i : ℝ) := by
    simp only [gap, intGap, Int.cast_sub, K]
  unfold Chords IntChords
  have hn : K.n = 4 := rfl
  simp only [he, hg, hn, ← Int.cast_mul, ← Int.cast_add, Int.cast_le]

#print axioms payoff_eq_G
#print axioms cast_payoff


theorem tests_cast_iff (v : Table) : GridTests K K K (data v) ↔ IntTests v := by
  have h₁ (i j : ℕ) : K.Chords (fun x => data v x (K.k i) (K.k j)) ↔
      IntChords (fun u => v u (knot i) (knot j)) :=
    chords_cast_iff (fun r => data_cast v (knot r) (knot i) (knot j))
  have h₂ (i j : ℕ) : K.Chords (fun y => data v (K.k i) y (K.k j)) ↔
      IntChords (fun u => v (knot i) u (knot j)) :=
    chords_cast_iff (fun r => data_cast v (knot i) (knot r) (knot j))
  have h₃ (i j : ℕ) : K.Chords (data v (K.k i) (K.k j)) ↔
      IntChords (v (knot i) (knot j)) :=
    chords_cast_iff (fun r => data_cast v (knot i) (knot j) (knot r))
  constructor
  · intro h i hi j hj
    have a := K.node_mem (i := i) hi
    have b := K.node_mem (i := j) hj
    exact ⟨(h₁ i j).mp (h.1 _ a _ b), (h₂ i j).mp (h.2.1 _ a _ b),
      (h₃ i j).mp (h.2.2 _ a _ b)⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact (h₁ i j).mpr (h i hi j hj).1
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact (h₂ i j).mpr (h i hi j hj).2.1
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact (h₃ i j).mpr (h i hi j hj).2.2

theorem majorizes_cast_iff (v : Table) : Below nodes K K K G (data v) ↔ IntMajorizes v := by
  have he (i j k : ℕ) : G (K.k i) (K.k j) (K.k k) ≤ data v (K.k i) (K.k j) (K.k k) ↔
      payoff (knot i) (knot j) (knot k) ≤ v (knot i) (knot j) (knot k) := by
    change G (knot i) (knot j) (knot k) ≤ data v (knot i) (knot j) (knot k) ↔ _
    rw [← cast_payoff, data_cast, Int.cast_le]
  constructor
  · intro h i hi j hj k hk
    exact (he i j k).mp (h _ (K.node_mem hi) _ (K.node_mem hj) _ (K.node_mem hk))
  · rintro h _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
    exact (he i j k).mpr (h i hi j hj k hk)

theorem surface_origin (v : Table) : surface v 0 0 0 = (v 0 0 0 : ℝ) := by
  have h := K_breaks.2.1
  unfold surface
  rw [tri_node _ h h h]
  simp [data]

/-- Exact interface for the finite proof. The checker supplies the right-hand side.
No symmetry, numeric table entry or infinite family of real inequalities is an input. -/
theorem certificate_iff (v : Table) :
    (SeparatelyConcave K K K (surface v) ∧ Below domain K K K G (surface v) ∧
      surface v 0 0 0 = 0) ↔
    (IntTests v ∧ IntMajorizes v ∧ v 0 0 0 = 0) := by
  rw [surface_origin]
  unfold surface
  rw [tri_concave_iff, G_majorized_iff K_breaks K_breaks K_breaks,
    tests_cast_iff, majorizes_cast_iff, Int.cast_eq_zero]

#print axioms certificate_iff


/-! ## Failure modes -/

/-- The samples are -2, -1, 0, 0, 0. All index-based midpoint tests pass. -/
theorem equal_weights_fail :
    ∃ w : ℝ → ℝ, (∀ i : ℕ, i + 1 < K.n →
      w (K.k i) + w (K.k (i + 2)) ≤ 2 * w (K.k (i + 1))) ∧
      ¬ ConcaveOn ℝ K.domain (K.interp w) := by
  let w (r : ℝ) := min 0 (max (-2) r)
  refine ⟨w, ?_, ?_⟩
  · intro i hi
    change i + 1 < 4 at hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> norm_num [K, knot, w, min_def, max_def]
  · intro h
    have hw := (K.concave_iff w).mp h 0 (by decide)
    norm_num [gap, K, knot, w, min_def, max_def] at hw

/-- A single slice rules out deleting any interior knot of K in the
cellwise-convexity argument. Evaluate the integer expression in the kernel. -/
theorem axis_bends {r : ℝ} (hr : r = -1 ∨ r = 0 ∨ r = 1) :
    G (r - 1) 0 0 + G (r + 1) 0 0 < 2 * G r 0 0 := by
  have lift_lt (i : ℤ) (h : payoff (i-1) 0 0 + payoff (i+1) 0 0 < 2 * payoff i 0 0) :
      G ((i : ℝ) - 1) 0 0 + G ((i : ℝ) + 1) 0 0 < 2 * G i 0 0 := by
    have hc := (Int.cast_lt (R := ℝ)).mpr h
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, cast_payoff,
      Int.cast_sub, Int.cast_one, Int.cast_zero] using hc
  rcases hr with rfl | rfl | rfl
  · simpa only [Int.cast_neg, Int.cast_one] using lift_lt (-1) (by decide)
  · simpa only [Int.cast_zero] using lift_lt 0 (by decide)
  · simpa only [Int.cast_one] using lift_lt 1 (by decide)

theorem no_coarse_cell {l r u : ℝ} (hr : r = -1 ∨ r = 0 ∨ r = 1)
    (hl : l ≤ r - 1) (hu : r + 1 ≤ u) :
    ¬ ConvexOn ℝ (Icc l u) (fun x => G x 0 0) := by
  intro h
  have h₁ : r - 1 ∈ Icc l u := ⟨hl, by linarith only [hu]⟩
  have h₂ : r + 1 ∈ Icc l u := ⟨by linarith only [hl], hu⟩
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  have hc := h.2 h₁ h₂ hp hp (by norm_num)
  simp only [smul_eq_mul, show 1/2 * (r - 1) + 1/2 * (r + 1) = r by ring] at hc
  linarith only [hc, axis_bends hr]

#print axioms equal_weights_fail
#print axioms no_coarse_cell

end Ternary


/-! ## Finite one-coordinate splits

Leaves store points in the box. The indices of a branch enforce equality of
the two inactive coordinates and the exact barycenter of the active one.
No probabilistic independence assumption occurs in the induction.
-/

structure Weights where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  total : a + b = 1

def Weights.mean (w : Weights) (x y : ℝ) := w.a * x + w.b * y

theorem Weights.mono (w : Weights) {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) :
    w.mean x y ≤ w.mean u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx w.ha) (mul_le_mul_of_nonneg_left hy w.hb)

theorem Weights.mem (w : Weights) {g : Grid} {x y : ℝ}
    (hx : x ∈ g.domain) (hy : y ∈ g.domain) : w.mean x y ∈ g.domain :=
  (convex_Icc (𝕜 := ℝ) (g.k 0) (g.k g.n)) hx hy w.ha w.hb w.total

inductive Split (X Y Z : Grid) : ℝ → ℝ → ℝ → Type where
  | leaf (x y z : ℝ) (hx : x ∈ X.domain) (hy : y ∈ Y.domain) (hz : z ∈ Z.domain) :
      Split X Y Z x y z
  | first {x t y z : ℝ} (w : Weights) (l : Split X Y Z x y z) (r : Split X Y Z t y z) :
      Split X Y Z (w.mean x t) y z
  | second {x y t z : ℝ} (w : Weights) (l : Split X Y Z x y z) (r : Split X Y Z x t z) :
      Split X Y Z x (w.mean y t) z
  | third {x y z t : ℝ} (w : Weights) (l : Split X Y Z x y z) (r : Split X Y Z x y t) :
      Split X Y Z x y (w.mean z t)

def Split.average (f : Field3) {x y z : ℝ} : Split X Y Z x y z → ℝ
  | .leaf u v r _ _ _ => f u v r
  | .first w l r => w.mean (average f l) (average f r)
  | .second w l r => w.mean (average f l) (average f r)
  | .third w l r => w.mean (average f l) (average f r)

/-- Branches may choose different axes, weights and stopping depths. Root
membership also follows from the leaf conditions. -/
theorem Split.bound {u : Field3} (tree : Split X Y Z x y z)
    (hf : Below domain X Y Z f u) (hu : SeparatelyConcave X Y Z u) :
    x ∈ X.domain ∧ y ∈ Y.domain ∧ z ∈ Z.domain ∧ tree.average f ≤ u x y z := by
  induction tree with
  | leaf x y z hx hy hz => exact ⟨hx, hy, hz, hf x hx y hy z hz⟩
  | first w _ _ ih jh =>
    exact ⟨w.mem ih.1 jh.1, ih.2.1, ih.2.2.1,
      (w.mono ih.2.2.2 jh.2.2.2).trans
        ((hu.1 _ ih.2.1 _ ih.2.2.1).2 ih.1 jh.1 w.ha w.hb w.total)⟩
  | second w _ _ ih jh =>
    exact ⟨ih.1, w.mem ih.2.1 jh.2.1, ih.2.2.1,
      (w.mono ih.2.2.2 jh.2.2.2).trans
        ((hu.2.1 _ ih.1 _ ih.2.2.1).2 ih.2.1 jh.2.1 w.ha w.hb w.total)⟩
  | third w _ _ ih jh =>
    exact ⟨ih.1, ih.2.1, w.mem ih.2.2.1 jh.2.2.1,
      (w.mono ih.2.2.2 jh.2.2.2).trans
        ((hu.2.2 _ ih.1 _ ih.2.1).2 ih.2.2.1 jh.2.2.1 w.ha w.hb w.total)⟩

namespace Ternary

theorem terminal_bound (v : Table) (ht : IntTests v) (hm : IntMajorizes v)
    (h0 : v 0 0 0 = 0) (tree : Split K K K 0 0 0) : tree.average G ≤ 0 := by
  obtain ⟨hc, hd, he⟩ := (certificate_iff v).mpr ⟨ht, hm, h0⟩
  exact (tree.bound hd hc).2.2.2.trans_eq he

end Ternary

#print axioms Split.bound
#print axioms Ternary.terminal_bound

end M3Interp

end
