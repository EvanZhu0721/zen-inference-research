import Seven
import GridExtension
import Move

/-!
# The seven-term field on the real cube

`field` is the tensor interpolation of the exact table in `Seven`.
`field_spec` exposes the witness with equality at the origin.
`exists_field` is the interface for a proof that only needs a majorant.
`field_rate_iff` tests the rate on the whole closed cube for this witness.
-/

noncomputable section
namespace SevenField

open M3Interp M3Interp.Grid SevenTerms

/-- Evaluate a curried field in the coordinate order used by the split theorem. -/
def onCube (u : Field3) (s : Fin 3 → ℝ) : ℝ := u (s 0) (s 1) (s 2)

/-- Fifteen knots specify fourteen cells. -/
def mesh : Grid where
  n := 14
  pos := by decide
  k := knot
  step := fun i hi => knot_strict (Nat.lt_succ_self i) (Nat.succ_lt_succ hi)

theorem mesh_domain : mesh.domain = Set.Icc (-25 : ℝ) 25 := by
  change Set.Icc (knot 0) (knot 14) = _
  have lo : plus 0 = 0 := rfl
  have hi : plus 14 = 50 := rfl
  norm_num [knot, lo, hi]

/-- Off-grid values of the lookup are immaterial to interpolation on the cube. -/
def index (x : ℝ) : ℕ := by
  classical
  exact if h : x ∈ mesh.nodes then Classical.choose h else 0

theorem index_knot {i : ℕ} (hi : i < 15) : index (knot i) = i := by
  have h : knot i ∈ mesh.nodes := mesh.node_mem (i := i) (Nat.le_of_lt_succ hi)
  rw [index, dif_pos h]
  obtain ⟨hj, he⟩ := Classical.choose_spec h
  have hj' : Classical.choose h < 15 := Nat.lt_succ_of_le hj
  change knot _ = knot _ at he
  rcases lt_trichotomy (Classical.choose h) i with l | e | l
  · exact False.elim ((knot_strict l hi).ne he)
  · exact e
  · exact False.elim ((knot_strict l hj').ne he.symm)

def data (x y z : ℝ) : ℝ := table (index x) (index y) (index z)

def surface : Field3 := tri mesh mesh mesh data

def field : (Fin 3 → ℝ) → ℝ := onCube surface

theorem surface_node {i j k : ℕ} (hi : i < 15) (hj : j < 15) (hk : k < 15) :
    surface (knot i) (knot j) (knot k) = table i j k := by
  have mem {t : ℕ} (ht : t < 15) : knot t ∈ mesh.nodes :=
    mesh.node_mem (i := t) (Nat.le_of_lt_succ ht)
  rw [surface, tri_node data (mem hi) (mem hj) (mem hk), data,
    index_knot hi, index_knot hj, index_knot hk]

theorem field_zero : field (fun _ => 0) = 0 := by
  obtain ⟨h₀, ht⟩ := seven_terms.2.2
  change surface 0 0 0 = 0
  simpa only [h₀] using
    (surface_node (i := 7) (j := 7) (k := 7) (by decide) (by decide) (by decide)).trans ht

/-! ## From curried fields to axis moves -/

/-- Works for any grid with the specified domain and any separately concave field. -/
theorem axis_of_separate {g : Grid} {r : ℝ} {u : Field3}
    (hd : g.domain = Set.Icc (-r) r) (hu : SeparatelyConcave g g g u) :
    M3Move.AxisConcave r (onCube u) := by
  intro j x y hx hy same a b ha hb hab
  have xm (i) : x i ∈ g.domain := hd.symm ▸ (show x i ∈ Set.Icc (-r) r from hx i)
  have ym (i) : y i ∈ g.domain := hd.symm ▸ (show y i ∈ Set.Icc (-r) r from hy i)
  have fixed (i) (hi : i ≠ j) : a * x i + b * y i = x i := by
    rw [← same i hi, ← add_mul, hab, one_mul]
  dsimp only [onCube]
  have axes : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases axes with rfl | rfl | rfl
  · rw [fixed 1 (by decide), fixed 2 (by decide), ← same 1 (by decide), ← same 2 (by decide)]
    exact (hu.1 _ (xm 1) _ (xm 2)).2 (xm 0) (ym 0) ha hb hab
  · rw [fixed 0 (by decide), fixed 2 (by decide), ← same 0 (by decide), ← same 2 (by decide)]
    exact (hu.2.1 _ (xm 0) _ (xm 2)).2 (xm 1) (ym 1) ha hb hab
  · rw [fixed 0 (by decide), fixed 1 (by decide), ← same 0 (by decide), ← same 1 (by decide)]
    exact (hu.2.2 _ (xm 0) _ (xm 1)).2 (xm 2) (ym 2) ha hb hab

/-- Apply the finite criterion to a cellwise affine candidate and return its
two continuous guarantees in the coordinate convention of `M3Move`. -/
theorem extend_to_cube {g : Grid} {r : ℝ} {f u : Field3}
    (hd : g.domain = Set.Icc (-r) r) (hu : CellwiseAffine g g g u)
    (hf : CellwiseConvex g g g f) (ht : GridTests g g g u) (hv : Below nodes g g g f u) :
    M3Move.AxisConcave r (onCube u) ∧
    ∀ s, M3Move.cube r s → onCube f s ≤ onCube u s := by
  obtain ⟨hc, hb⟩ := (criterion hu hf).mpr ⟨ht, hv⟩
  refine ⟨axis_of_separate hd hc, ?_⟩
  intro s hs
  have mem (i) : s i ∈ g.domain := by rw [hd]; exact hs i
  exact hb _ (mem 0) _ (mem 1) _ (mem 2)

/-! ## Transport of the finite checks -/

/-- The adjacent spacings can differ. Their sum is the full span. -/
theorem chords_of_adjacent {p : ℝ → ℝ} {q : ℕ → ℝ}
    (hn : ∀ i, i < 15 → p (knot i) = q i) (ha : ∀ t : Fin 13, Adjacent q t) :
    mesh.Chords p := by
  intro t ht
  change t + 1 < 14 at ht
  change (knot (t+2) - knot (t+1)) * p (knot t) +
      (knot (t+1) - knot t) * p (knot (t+2)) ≤
      (knot (t+2) - knot (t+1) + (knot (t+1) - knot t)) * p (knot (t+1))
  rw [hn t (by omega), hn (t+2) (by omega), hn (t+1) (by omega), sub_add_sub_cancel]
  exact ha ⟨t, by omega⟩

theorem node_index {x : ℝ} (hx : x ∈ mesh.nodes) : ∃ i : Fin 15, knot i = x := by
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩

theorem surface_tests : GridTests mesh mesh mesh surface := by
  have h := seven_terms.2.1
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro x hx y hy
    obtain ⟨i, rfl⟩ := node_index hx
    obtain ⟨j, rfl⟩ := node_index hy
  · exact chords_of_adjacent (fun _ hk => surface_node hk i.isLt j.isLt) (fun t => (h i j t).1)
  · exact chords_of_adjacent (fun _ hk => surface_node i.isLt hk j.isLt) (fun t => (h i j t).2.1)
  · exact chords_of_adjacent (fun _ hk => surface_node i.isLt j.isLt hk) (fun t => (h i j t).2.2)

theorem surface_majorizes_nodes : Below nodes mesh mesh mesh deficit surface := by
  intro x hx y hy z hz
  obtain ⟨i, rfl⟩ := node_index hx
  obtain ⟨j, rfl⟩ := node_index hy
  obtain ⟨k, rfl⟩ := node_index hz
  rw [surface_node i.isLt j.isLt k.isLt]
  exact seven_terms.1 i j k

/-! ## The local score on either orientation of a likelihood pair -/

/-- A sufficient condition for any refinement of the seven-term partition. -/
def HasBreaks (g : Grid) : Prop :=
  (0 : ℝ) ∈ g.nodes ∧
  ∀ x ∈ ([1, 2, 3, 4, 9, 10] : List ℝ), x ∈ g.nodes ∧ -x ∈ g.nodes

theorem mesh_breaks : HasBreaks mesh := by
  have mem (x : ℝ) : x ∈ mesh.nodes ↔ x ∈ (List.range 15).map knot := by
    rw [List.mem_map]
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := node_index hx
      exact ⟨i, List.mem_range.mpr i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact mesh.node_mem (i := i) (Nat.le_of_lt_succ (List.mem_range.mp hi))
  unfold HasBreaks
  simp only [mem, knots, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · simp
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

variable {g : Grid}

/-- The same factorization locates both the affine pieces and the strict bends. -/
theorem local_term_eq {x e : ℝ} (he : e = 1 ∨ e = -1) (hx : 25 - x ≠ 0)
    (w t : ℝ) :
    term x w (25 + e*t) (25 - e*t) = w * max ((50*e/(25-x)) * (t - e*x)) 0 := by
  unfold term
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_div' _ _ _ hx]
  congr 3
  rcases he with rfl | rfl <;> ring

/-- With sign e the hinge is at e*x. `Grid.hinge` allows a negative slope. -/
theorem local_term_affine {x e : ℝ} (he : e = 1 ∨ e = -1) (hx : 25 - x ≠ 0)
    (hk : e * x ∈ g.nodes) (w : ℝ) :
    g.CellAffine (fun t => term x w (25 + e*t) (25 - e*t)) := by
  simp only [local_term_eq he hx]
  exact (hinge hk (50*e/(25-x))).left w

theorem local_score_affine (hg : HasBreaks g) {e : ℝ} (he : e = 1 ∨ e = -1) :
    g.CellAffine (fun t => H (25 + e*t) (25 - e*t)) := by
  have hk (x : ℝ) (hx : x ∈ ([1, 2, 3, 4, 9, 10] : List ℝ)) : e * x ∈ g.nodes := by
    rcases he with rfl | rfl
    · simpa only [one_mul] using (hg.2 x hx).1
    · simpa only [neg_one_mul] using (hg.2 x hx).2
  have h₀ : g.CellAffine (fun t => 567310 * max ((25 - e*t) - (25 + e*t)) 0) := by
    have eq (t : ℝ) : 25 - e*t - (25 + e*t) = -2*e * (t - 0) := by ring
    simp only [eq]
    exact (hinge hg.1 (-2*e)).left 567310
  have h₁ := local_term_affine he (by norm_num) (hk 1 (by simp)) 184014
  have h₂ := local_term_affine he (by norm_num) (hk 2 (by simp)) 19989
  have h₃ := local_term_affine he (by norm_num) (hk 3 (by simp)) 135037
  have h₄ := local_term_affine he (by norm_num) (hk 4 (by simp)) 52339
  have h₉ := local_term_affine he (by norm_num) (hk 9 (by simp)) 8253
  have h₁₀ := local_term_affine he (by norm_num) (hk 10 (by simp)) 33058
  simp only [H, div_eq_mul_inv]
  exact ((((((h₀.add h₁).add h₂).add h₃).add h₄).add h₉).add h₁₀).right _

/-! ## Separate affinity of the masses and the full nine-charge bill -/

section Rows

variable {f : Field3}

theorem affine_swap (hf : CellwiseAffine g g g f) :
    CellwiseAffine g g g (fun x y z => f y x z) :=
  ⟨hf.2.1, hf.1, fun x hx y hy => hf.2.2 y hy x hx⟩

theorem affine_cycle (hf : CellwiseAffine g g g f) :
    CellwiseAffine g g g (fun x y z => f z x y) :=
  ⟨fun y hy z hz => hf.2.1 z hz y hy, fun x hx z hz => hf.2.2 z hz x hx, hf.1⟩

/-- Place the minority in each of the three positions with weight one third. -/
def meanRows (f : Field3) : Field3 := fun x y z => (f x y z + f y x z + f z x y) / 3

theorem affine_mean (hf : CellwiseAffine g g g f) : CellwiseAffine g g g (meanRows f) := by
  have eq : meanRows f = (3 : ℝ)⁻¹ •
      (f + (fun x y z => f y x z) + (fun x y z => f z x y)) := by
    funext x y z
    simp only [meanRows, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [eq]
  exact ((hf.add (affine_swap hf)).add (affine_cycle hf)).scale _

theorem affine_product {p q r : ℝ → ℝ}
    (hp : g.CellAffine p) (hq : g.CellAffine q) (hr : g.CellAffine r) :
    CellwiseAffine g g g (fun x y z => p x * (q y * r z)) := by
  simp only [← mul_assoc]
  exact CellwiseAffine.tensor_of hp hq hr

theorem plus_affine (g : Grid) : g.CellAffine (fun t => 25 + t) :=
  (CellAffine.const g 25).add (CellAffine.id g)

theorem minus_affine (g : Grid) : g.CellAffine (fun t => 25 - t) :=
  (CellAffine.const g 25).sub (CellAffine.id g)

theorem M₀_affine (g : Grid) : CellwiseAffine g g g M₀ :=
  affine_mean (affine_product (plus_affine g) (minus_affine g) (minus_affine g))

theorem M₁_affine (g : Grid) : CellwiseAffine g g g M₁ :=
  affine_mean (affine_product (minus_affine g) (plus_affine g) (plus_affine g))

theorem costRow_affine (hg : HasBreaks g) : CellwiseAffine g g g costRow := by
  have pos : g.CellAffine (fun t => H (25+t) (25-t)) := by
    simpa only [one_mul] using local_score_affine hg (e := 1) (Or.inl rfl)
  have neg : g.CellAffine (fun t => H (25-t) (25+t)) := by
    simpa only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add] using
      local_score_affine hg (e := -1) (Or.inr rfl)
  have first := affine_product pos (minus_affine g) (minus_affine g)
  have other := affine_product neg (plus_affine g) (minus_affine g)
  exact first.add ((affine_swap other).add (affine_cycle other))

theorem B_affine (hg : HasBreaks g) : CellwiseAffine g g g B :=
  affine_mean (costRow_affine hg)

end Rows

/-! ## Parent score and cellwise convexity

The parent score can bend in the interior of a cell. Only the two inputs
must preserve means there. Each positive part is a maximum with zero.
-/

section Parent

variable {p q c : ℝ → ℝ} {i : ℕ}

theorem term_convex (hp : g.CellAffine p) (hq : g.CellAffine q)
    (hi : i < g.n) (x : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ConvexOn ℝ (g.cell i) (fun t => term x w (p t) (q t)) := by
  have h := (hp.sub (hq.left ((25+x)/(25-x)))).convex i hi
  exact (h.sup (convexOn_const (0 : ℝ) (convex_Icc _ _))).smul hw

theorem score_convex (hp : g.CellAffine p) (hq : g.CellAffine q) :
    g.CellConvex (fun t => H (p t) (q t)) := by
  intro i hi
  have h₀ : ConvexOn ℝ (g.cell i) (fun t => 567310 * max (q t - p t) 0) :=
    (((hq.sub hp).convex i hi).sup (convexOn_const (0 : ℝ) (convex_Icc _ _))).smul
      (show (0 : ℝ) ≤ 567310 by norm_num)
  have h₁ := term_convex hp hq hi 1 (w := 184014) (by norm_num)
  have h₂ := term_convex hp hq hi 2 (w := 19989) (by norm_num)
  have h₃ := term_convex hp hq hi 3 (w := 135037) (by norm_num)
  have h₄ := term_convex hp hq hi 4 (w := 52339) (by norm_num)
  have h₉ := term_convex hp hq hi 9 (w := 8253) (by norm_num)
  have h₁₀ := term_convex hp hq hi 10 (w := 33058) (by norm_num)
  have sum := (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₉).add h₁₀
  simp only [H, div_eq_inv_mul]
  exact sum.smul (show (0 : ℝ) ≤ (1000000 : ℝ)⁻¹ by norm_num)

theorem objective_line (hp : g.CellAffine p) (hq : g.CellAffine q)
    (hc : g.CellAffine c) {r : ℝ} (hr : 0 ≤ r) :
    g.CellConvex (fun t => r * H (p t) (q t) - c t) := by
  intro i hi
  exact ((score_convex hp hq i hi).smul hr).sub (hc.concave i hi)

end Parent

/-- A general line-by-line result for any three grids and nonnegative rate. -/
theorem objective_convex {X Y Z : Grid} {p q c : Field3}
    (hp : CellwiseAffine X Y Z p) (hq : CellwiseAffine X Y Z q)
    (hc : CellwiseAffine X Y Z c) {r : ℝ} (hr : 0 ≤ r) :
    CellwiseConvex X Y Z (fun x y z => r * H (p x y z) (q x y z) - c x y z) :=
  ⟨fun y hy z hz => objective_line (hp.1 y hy z hz) (hq.1 y hy z hz) (hc.1 y hy z hz) hr,
   fun x hx z hz => objective_line (hp.2.1 x hx z hz) (hq.2.1 x hx z hz) (hc.2.1 x hx z hz) hr,
   fun x hx y hy => objective_line (hp.2.2 x hx y hy) (hq.2.2 x hx y hy) (hc.2.2 x hx y hy) hr⟩

theorem deficit_convex (hg : HasBreaks g) : CellwiseConvex g g g deficit :=
  objective_convex (M₀_affine g) (M₁_affine g) (B_affine hg) (r := 2629/1000) (by norm_num)

/-! ## The certified field -/

/-- A specific witness, including its exact normalization. -/
theorem field_spec :
    M3Move.AxisConcave 25 field ∧
    (∀ s, M3Move.cube 25 s → deficit (s 0) (s 1) (s 2) ≤ field s) ∧
    field (fun _ => 0) = 0 := by
  obtain ⟨ha, hd⟩ := extend_to_cube mesh_domain (tri_affine mesh mesh mesh data)
    (deficit_convex mesh_breaks) surface_tests surface_majorizes_nodes
  exact ⟨ha, hd, field_zero⟩

/-- The unscaled seven-term deficit at rate 2629/1000 on the entire cube. -/
theorem exists_field :
    ∃ F : (Fin 3 → ℝ) → ℝ, M3Move.AxisConcave 25 F ∧
      (∀ s, M3Move.cube 25 s → SevenTerms.deficit (s 0) (s 1) (s 2) ≤ F s) ∧
      F (fun _ => 0) ≤ 0 :=
  ⟨field, field_spec.1, field_spec.2.1, field_zero.le⟩

/-- Restriction to knots recovers the table obstruction. In the other
direction nonnegativity of the score suffices, even for negative rates. -/
theorem field_rate_iff (r : ℝ) :
    (∀ s : Fin 3 → ℝ, M3Move.cube 25 s →
      r * H (M₀ (s 0) (s 1) (s 2)) (M₁ (s 0) (s 1) (s 2)) - B (s 0) (s 1) (s 2) ≤
        field s) ↔ r ≤ 2629 / 1000 := by
  constructor
  · intro h
    apply (fixed_table_rate r).mp
    intro i j k
    have mem (l : Fin 15) : knot l ∈ Set.Icc (-25 : ℝ) 25 := by
      rw [← mesh_domain]
      exact mesh.nodes_sub (mesh.node_mem (i := l) (Nat.le_of_lt_succ l.isLt))
    let s : Fin 3 → ℝ := fun a => if a = 0 then knot i else if a = 1 then knot j else knot k
    have hs : M3Move.cube 25 s := by
      intro a
      dsimp only [s]
      split
      · exact mem i
      split
      · exact mem j
      · exact mem k
    rw [← surface_node i.isLt j.isLt k.isLt]
    exact h s hs
  · intro hr s hs
    exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hr (H_nonneg _ _)) _)
      (field_spec.2.1 s hs)

/-! ## Are all thirteen interior knots needed for the cellwise proof?

On the line (t, -25, -10) the parent score is affine. Both orientations
of the local score enter the bill with strictly positive coefficients.
Consequently a cell crossing any one of the signed breaks fails Jensen.
-/

section Necessity

private def diff₂ (f : ℝ → ℝ) (x d : ℝ) := f (x-d) + f (x+d) - 2 * f x

/-- Track a sufficient condition for strictness through positive sums. -/
private def Bend (x d : ℝ) (P : Prop) (f : ℝ → ℝ) : Prop :=
  0 ≤ diff₂ f x d ∧ (P → 0 < diff₂ f x d)

variable {x d : ℝ} {P Q : Prop} {f h : ℝ → ℝ}

private theorem Bend.add (hf : Bend x d P f) (hh : Bend x d Q h) :
    Bend x d (P ∨ Q) (fun t => f t + h t) := by
  have eq : diff₂ (fun t => f t + h t) x d = diff₂ f x d + diff₂ h x d := by
    unfold diff₂
    ring
  rw [Bend, eq]
  refine ⟨add_nonneg hf.1 hh.1, ?_⟩
  rintro (p | q)
  · exact add_pos_of_pos_of_nonneg (hf.2 p) hh.1
  · exact add_pos_of_nonneg_of_pos hf.1 (hh.2 q)

private theorem Bend.scale (hf : Bend x d P f) {c : ℝ} (hc : 0 < c) :
    Bend x d P (fun t => c * f t) := by
  have eq : diff₂ (fun t => c * f t) x d = c * diff₂ f x d := by
    unfold diff₂
    ring
  rw [Bend, eq]
  exact ⟨mul_nonneg hc.le hf.1, fun p => mul_pos hc (hf.2 p)⟩

private theorem hinge_bend (x a : ℝ) (hd : 0 < d) {c : ℝ} (hc : c ≠ 0) :
    Bend x d (x = a) (fun t => max (c * (t-a)) 0) := by
  have lm := le_max_left (c * (x-d-a)) 0
  have lp := le_max_left (c * (x+d-a)) 0
  have zm := le_max_right (c * (x-d-a)) 0
  have zp := le_max_right (c * (x+d-a)) 0
  dsimp only [Bend, diff₂]
  constructor
  · rcases le_total (c * (x-a)) 0 with h | h
    · rw [max_eq_right h]
      linarith only [zm, zp]
    · rw [max_eq_left h]
      linarith only [lm, lp]
  · rintro rfl
    rw [sub_self, mul_zero, max_self]
    rcases lt_or_gt_of_ne hc with h | h
    · linarith only [lm, zp, mul_neg_of_neg_of_pos h hd]
    · linarith only [lp, zm, mul_pos h hd]

private theorem term_bend (x : ℝ) (hd : 0 < d) {a w : ℝ} (ha : 25 - a ≠ 0) (hw : 0 < w) :
    Bend x d (x = a) (fun t => term a w (25+t) (25-t)) := by
  have eq (t : ℝ) : term a w (25+t) (25-t) = w * max (50/(25-a) * (t-a)) 0 := by
    simpa only [one_mul, mul_one] using local_term_eq (e := 1) (Or.inl rfl) ha w t
  simp only [eq]
  exact (hinge_bend x a hd (div_ne_zero (by norm_num) ha)).scale hw

private def child (t : ℝ) := H (25+t) (25-t)

private theorem child_bend (x : ℝ) (hd : 0 < d) :
    Bend x d (x ∈ ([0, 1, 2, 3, 4, 9, 10] : List ℝ)) child := by
  have h₀ : Bend x d (x = 0) (fun t => 567310 * max ((25-t) - (25+t)) 0) := by
    have eq (t : ℝ) : 25-t - (25+t) = -2 * (t-0) := by ring
    simp only [eq]
    exact (hinge_bend x 0 hd (by norm_num : (-2 : ℝ) ≠ 0)).scale (by norm_num)
  have h₁ := term_bend x hd (a := 1) (w := 184014) (by norm_num) (by norm_num)
  have h₂ := term_bend x hd (a := 2) (w := 19989) (by norm_num) (by norm_num)
  have h₃ := term_bend x hd (a := 3) (w := 135037) (by norm_num) (by norm_num)
  have h₄ := term_bend x hd (a := 4) (w := 52339) (by norm_num) (by norm_num)
  have h₉ := term_bend x hd (a := 9) (w := 8253) (by norm_num) (by norm_num)
  have h₁₀ := term_bend x hd (a := 10) (w := 33058) (by norm_num) (by norm_num)
  have sum := (((((h₀.add h₁).add h₂).add h₃).add h₄).add h₉).add h₁₀
  unfold child
  simpa only [H, div_eq_inv_mul, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
    using sum.scale (by norm_num : (0 : ℝ) < (1000000 : ℝ)⁻¹)

private def parent (t : ℝ) := H (M₀ t (-25) (-10)) (M₁ t (-25) (-10))

/-- Even the steepest parent hinge stays on its linear branch, including
the tie at t = 25. The coefficients are the sums of w and w*k before scaling. -/
private theorem parent_linear {t : ℝ} (ht : t ∈ Set.Icc (-25 : ℝ) 25) :
    parent t = (432690 * M₀ t (-25) (-10) -
      (1136738605 / 2024) * M₁ t (-25) (-10)) / 1000000 := by
  have hb : 0 ≤ M₁ t (-25) (-10) := by unfold M₁; linarith only [ht.1]
  have ha : 7 * M₁ t (-25) (-10) ≤ 3 * M₀ t (-25) (-10) := by
    unfold M₀ M₁
    linarith only [ht.2]
  unfold parent
  generalize M₀ t (-25) (-10) = a at *
  generalize M₁ t (-25) (-10) = b at *
  have active (k : ℝ) (hk : k ≤ 7/3) : max (a - k * b) 0 = a - k * b := by
    apply max_eq_left
    linarith only [ha, mul_le_mul_of_nonneg_right hk hb]
  simp only [H, term]
  rw [max_eq_right (show b - a ≤ 0 by linarith only [ha, hb])]
  rw [active _ (by norm_num), active _ (by norm_num), active _ (by norm_num),
    active _ (by norm_num), active _ (by norm_num), active _ (by norm_num)]
  ring

private theorem bill_diff (x d : ℝ) :
    3 * diff₂ (fun t => B t (-25) (-10)) x d =
      1750 * diff₂ child x d + 750 * diff₂ child (-x) d := by
  dsimp only [diff₂, child, B, costRow]
  have flip (u : ℝ) : H (25+(-u)) (25-(-u)) = H (25-u) (25+u) := by
    rw [← sub_eq_add_neg, sub_neg_eq_add]
  rw [show -x-d = -(x+d) by ring, show -x+d = -(x-d) by ring,
    flip (x+d), flip (x-d), flip x]
  ring

/-- A strict reversed midpoint inequality at every signed breakpoint,
for every positive step whose endpoints stay in the cube. -/
theorem slice_bend (hx : x ∈ ([0, 1, 2, 3, 4, 9, 10] : List ℝ) ∨
    -x ∈ ([0, 1, 2, 3, 4, 9, 10] : List ℝ)) (hd : 0 < d)
    (hm : x-d ∈ Set.Icc (-25 : ℝ) 25) (hp : x+d ∈ Set.Icc (-25 : ℝ) 25) :
    deficit (x-d) (-25) (-10) + deficit (x+d) (-25) (-10) <
      2 * deficit x (-25) (-10) := by
  have zero : diff₂ parent x d = 0 := by
    have hm' : x ∈ Set.Icc (-25 : ℝ) 25 := by
      constructor <;> linarith only [hm.1, hp.2, hd]
    rw [diff₂, parent_linear hm, parent_linear hp, parent_linear hm']
    unfold M₀ M₁
    ring
  have pos : 0 < diff₂ (fun t => B t (-25) (-10)) x d := by
    have h₁ := child_bend x hd
    have h₂ := child_bend (-x) hd
    rcases hx with h | h
    · linarith only [bill_diff x d, h₁.2 h, h₂.1]
    · linarith only [bill_diff x d, h₁.1, h₂.2 h]
  dsimp only [diff₂, parent] at zero pos
  unfold deficit
  linarith only [zero, pos]

/-- An arbitrarily short strict reversed midpoint test forces a partition node. -/
theorem node_of_bend (hf : g.CellConvex f) (hx : x ∈ g.domain)
    (hb : ∀ d : ℝ, 0 < d → x-d ∈ g.domain → x+d ∈ g.domain →
      f (x-d) + f (x+d) < 2 * f x) : x ∈ g.nodes := by
  obtain ⟨i, hi, h⟩ := g.cover hx
  by_contra hn
  have lo : g.k i < x :=
    lt_of_le_of_ne h.1 (fun e => hn ⟨i, hi.le, e⟩)
  have up : x < g.k (i+1) :=
    lt_of_le_of_ne h.2 (fun e => hn ⟨i+1, hi, e.symm⟩)
  let δ := min (x - g.k i) (g.k (i+1) - x)
  have hd : 0 < δ := lt_min (sub_pos.mpr lo) (sub_pos.mpr up)
  have hm : x-δ ∈ g.cell i :=
    ⟨le_sub_comm.mp (min_le_left _ _), (sub_le_self _ hd.le).trans up.le⟩
  have hp : x+δ ∈ g.cell i :=
    ⟨lo.le.trans (le_add_of_nonneg_right hd.le), add_le_of_le_sub_left (min_le_right _ _)⟩
  have hh : (0 : ℝ) ≤ 1/2 := by norm_num
  have hc := (hf i hi).2 hm hp hh hh (by norm_num)
  simp only [smul_eq_mul, show (1:ℝ)/2 * (x-δ) + 1/2 * (x+δ) = x by ring] at hc
  linarith only [hc, hb δ hd (g.cell_sub hi hm) (g.cell_sub hi hp)]

/-- For a common grid on this cube, the sufficient breakpoint condition
is necessary, even if arbitrary additional real nodes are allowed. -/
theorem deficit_convex_iff (hd : g.domain = Set.Icc (-25 : ℝ) 25) :
    CellwiseConvex g g g deficit ↔ HasBreaks g := by
  refine ⟨fun hc => ?_, deficit_convex⟩
  have line := hc.1 (-25) (by rw [hd]; norm_num) (-10) (by rw [hd]; norm_num)
  have necessary (t : ℝ) (ht : t ∈ mesh.nodes)
      (hb : t ∈ ([0, 1, 2, 3, 4, 9, 10] : List ℝ) ∨
        -t ∈ ([0, 1, 2, 3, 4, 9, 10] : List ℝ)) : t ∈ g.nodes := by
    apply node_of_bend line
    · rw [hd, ← mesh_domain]
      exact mesh.nodes_sub ht
    · rw [hd]
      exact fun _ => slice_bend hb
  refine ⟨necessary 0 mesh_breaks.1 (by simp), ?_⟩
  intro t ht
  obtain ⟨hl, hr⟩ := mesh_breaks.2 t ht
  exact ⟨necessary t hl (Or.inl (List.mem_cons_of_mem _ ht)),
    necessary (-t) hr (Or.inr (by rw [neg_neg]; exact List.mem_cons_of_mem _ ht))⟩

end Necessity

#print axioms deficit_convex
#print axioms field_spec
#print axioms exists_field
#print axioms field_rate_iff
#print axioms deficit_convex_iff

end SevenField
