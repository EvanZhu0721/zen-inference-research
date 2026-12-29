import Grid

/-!
Split off a column on a grid ray of width d, allowing zero mass.
The diagonal or singular remainder carries the full signed width deviation.
The proof never divides by an input mass.
-/

noncomputable section
open Finset
namespace Switch.Cut

variable {I O Z : Type} [Fintype I] [Fintype O] [Fintype Z]

private def upgradeGap (d a b : ℝ) : ℝ := (|a - b| - d * (a + b)) / 2

private theorem upgrade_gap_swap (d a b : ℝ) :
    upgradeGap d a b = upgradeGap d b a := by
  unfold upgradeGap
  rw [abs_sub_comm, add_comm a b]

private theorem upgrade_mass_gap (e : Device Z) (z : Z) (d : ℝ) :
    mu e z * (width e z - d) = upgradeGap d (e.a z) (e.b z) := by
  unfold mu upgradeGap
  linarith only [Chord.mass_width e z]

/-- The first child has masses x,y. The second gets the residual masses. -/
private structure UpgradePiece (d a b : ℝ) where
  x : ℝ
  y : ℝ
  hx : 0 ≤ x ∧ x ≤ a
  hy : 0 ≤ y ∧ y ≤ b
  knot : y = base d * x ∨ x = base d * y
  edge : a - x = 0 ∨ b - y = 0 ∨ a - x = b - y
  knotGap : upgradeGap d x y = 0
  edgeGap : upgradeGap d (a - x) (b - y) = upgradeGap d a b

/-- For a ≥ b, remove as much of the ray (t,1) as possible while keeping
the residual rows in the same order. One of the two constraints binds. -/
private def upgradeOrdered {d a b : ℝ} (hd : 0 < d) (h1 : d < 1)
    (hb : 0 ≤ b) (hba : b ≤ a) : UpgradePiece d a b := by
  let v := min b ((a - b) / (base d - 1))
  have ht := base_gt hd h1
  have hp := sub_pos.mpr ht
  have hv : 0 ≤ v := le_min hb (div_nonneg (sub_nonneg.mpr hba) hp.le)
  have hvb : v ≤ b := min_le_left _ _
  have hdiff : v * (base d - 1) ≤ a - b :=
    (le_div_iff hp).mp (min_le_right _ _)
  have hu : v ≤ base d * v := le_mul_of_one_le_left hv ht.le
  have hrest : b - v ≤ a - base d * v := by linarith only [hdiff]
  have hbase : base d * (1 - d) = 1 + d := div_mul_cancel₀ _ (sub_pos.mpr h1).ne'
  have hzero : base d * v - v = d * (base d * v + v) := by
    linarith only [congrArg (fun r : ℝ => r * v) hbase]
  refine ⟨base d * v, v, ⟨hv.trans hu, sub_nonneg.mp ((sub_nonneg.mpr hvb).trans hrest)⟩,
    ⟨hv, hvb⟩, Or.inr rfl, ?_, ?_, ?_⟩
  · rcases min_choice b ((a - b) / (base d - 1)) with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.mpr h.symm))
    · refine Or.inr (Or.inr ?_)
      have he : v * (base d - 1) = a - b := by
        rw [show v = _ from h, div_mul_cancel₀ _ hp.ne']
      linarith only [he]
  · unfold upgradeGap
    rw [abs_of_nonneg (sub_nonneg.mpr hu), hzero, sub_self, zero_div]
  · unfold upgradeGap
    rw [abs_of_nonneg (sub_nonneg.mpr hrest), abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith only [hzero]

private def upgradeSwap {d a b : ℝ} (c : UpgradePiece d b a) : UpgradePiece d a b where
  x := c.y
  y := c.x
  hx := c.hy
  hy := c.hx
  knot := c.knot.symm
  edge := by
    rcases c.edge with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  knotGap := (upgrade_gap_swap _ _ _).trans c.knotGap
  edgeGap := (upgrade_gap_swap _ _ _).trans (c.edgeGap.trans (upgrade_gap_swap _ _ _))

private def upgradeRow (a x : Z → ℝ) (w : Z × Bool) : ℝ :=
  if w.2 then x w.1 else a w.1 - x w.1

private theorem upgrade_row_prob {a x : Z → ℝ} (ha : Repeat.Prob a)
    (hx : ∀ z, 0 ≤ x z ∧ x z ≤ a z) : Repeat.Prob (upgradeRow a x) := by
  constructor
  · rintro ⟨z, b⟩
    cases b
    · exact sub_nonneg.mpr (hx z).2
    · exact (hx z).1
  · rw [Fintype.sum_prod_type, ← ha.total]
    apply sum_congr rfl
    intro z _
    rw [Fintype.sum_bool]
    exact add_sub_cancel _ _

/-- Merging the two children increases overlap weakly. In mid the overlap
is subtracted, so refinement gives the upper comparison. -/
private theorem upgrade_overlap (p : EndLaw I) (q : EndLaw O) (a b x y : ℝ) :
    overlap p q x y + overlap p q (a - x) (b - y) ≤ overlap p q a b := by
  simpa only [one_mul] using Chord.mixing_overlap p q
    zero_le_one zero_le_one zero_le_one
    (by simp : 1 * x + 1 * (a - x) ≤ 1 * a)
    (by simp : 1 * y + 1 * (b - y) ≤ 1 * b)

/-- A single refinement works for all surrounding records and preserves
both budgets separately at the specified reference width. -/
theorem grid_upgrade (e : Device Z) {d : ℝ} (hd : 0 < d) (h1 : d < 1) :
    ∃ s : Sensor, OnGrid (base d) s.dev ∧ above s.dev d = above e d ∧
      below s.dev d = below e d ∧
      ∀ p q : Record, mid p.law q.law e ≤ mid p.law q.law s.dev := by
  let c : ∀ z, UpgradePiece d (e.a z) (e.b z) := fun z =>
    if h : e.b z ≤ e.a z then upgradeOrdered hd h1 (e.hb.nn z) h
    else upgradeSwap (upgradeOrdered hd h1 (e.ha.nn z) (le_of_not_ge h))
  let f : Device (Z × Bool) := {
    a := upgradeRow e.a (fun z => (c z).x)
    b := upgradeRow e.b (fun z => (c z).y)
    ha := upgrade_row_prob e.ha (fun z => (c z).hx)
    hb := upgrade_row_prob e.hb (fun z => (c z).hy) }
  -- Each original gap is replaced by zero and the very same gap.
  have preserve (g : ℝ → ℝ) (hg : g 0 = 0) :
      (∑ w, g (upgradeGap d (f.a w) (f.b w))) =
        ∑ z, g (upgradeGap d (e.a z) (e.b z)) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro z _
    rw [Fintype.sum_bool]
    change g (upgradeGap d (c z).x (c z).y) +
      g (upgradeGap d (e.a z - (c z).x) (e.b z - (c z).y)) = _
    rw [(c z).knotGap, (c z).edgeGap, hg, zero_add]
  refine ⟨sensor f, ?_, ?_, ?_, ?_⟩
  · rintro ⟨z, b⟩
    cases b
    · rcases (c z).edge with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (c z).knot))
  · simp only [above, mul_max_of_nonneg _ _ (mu_nn _ _), mul_zero, upgrade_mass_gap]
    exact preserve (fun u => max u 0) (max_self _)
  · simp only [below, mul_max_of_nonneg _ _ (mu_nn _ _), mul_zero,
      ← neg_sub (width _ _) d, mul_neg, upgrade_mass_gap]
    exact preserve (fun u => max (-u) 0) (by simp)
  · intro p q
    change mid p.law q.law e ≤ mid p.law q.law f
    unfold mid
    apply sub_le_sub_left
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro z _
    rw [Fintype.sum_bool]
    exact upgrade_overlap p.law q.law (e.a z) (e.b z) (c z).x (c z).y

#print axioms grid_upgrade

end Switch.Cut
