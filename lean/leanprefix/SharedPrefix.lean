import Bridge

/-!
# Common reports in the switch experiment

A maximum of product likelihoods can be summed on the coordinates where
the candidates differ. This gives the path independence used just before
(10) and the price of appending an adjacent report in Chapter 3.
-/

open Finset
noncomputable section
namespace Switch.Global.SharedPrefix

variable {K D S : Type} [Fintype S]

/-- A zero common factor is allowed. -/
lemma sup_scale {B : Finset K} (h : B.Nonempty) {f g : K → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (he : ∀ k ∈ B, f k = g k * c) :
    B.sup' h f = B.sup' h g * c := by
  apply le_antisymm
  · refine sup'_le h f fun k hk => ?_
    rw [he k hk]
    exact mul_le_mul_of_nonneg_right (le_sup' g hk) hc
  · obtain ⟨k, hk, eq⟩ := exists_mem_eq_sup' h g
    rw [eq, ← he k hk]
    exact le_sup' f hk

/-- Marginalize an arbitrary set of independent reports common to all
candidates in B. The retained coordinates need not be consecutive. -/
theorem sum_sup_prod [Fintype D] [DecidableEq D] (p : D → Prop) [DecidablePred p]
    {B : Finset K} (h : B.Nonempty) (R : K → D → Row S) (U : D → Row S)
    (same : ∀ k ∈ B, ∀ i, ¬ p i → R k i = U i) :
    (∑ z : D → S, B.sup' h fun k => ∏ i, (R k i).p (z i)) =
    ∑ z : {i // p i} → S, B.sup' h fun k => ∏ i : {i // p i}, (R k i).p (z i) := by
  let main := fun z : {i // p i} → S =>
    B.sup' h fun k => ∏ i : {i // p i}, (R k i).p (z i)
  let extra := fun z : {i // ¬ p i} → S => ∏ i : {i // ¬ p i}, (U i).p (z i)
  have total : ∑ z, extra z = 1 := by
    dsimp only [extra]
    rw [← Fintype.prod_sum (κ := fun _ : {i // ¬ p i} => S) (fun i => (U i).p)]
    simp only [Row.total, prod_const_one]
  refine (Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd p (fun _ => S)) _
    (fun w => main w.1 * extra w.2) ?_).trans ?_
  · intro z
    change _ = main (fun i => z i) * extra (fun i => z i)
    refine sup_scale h (prod_nonneg fun i _ => (U i).nonneg _) fun k hk => ?_
    rw [← Fintype.prod_subtype_mul_prod_subtype p (fun i => (R k i).p (z i))]
    apply congrArg (_ * ·)
    refine prod_congr rfl fun i _ => ?_
    rw [same k hk i i.property]
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, total, mul_one, main]

/-- The candidate times associated to a set of adjacent comparisons. -/
def ends (A : Finset ℕ) := A ∪ A.image Nat.succ

variable {A : Finset ℕ}

lemma ends_ne (h : A.Nonempty) : (ends A).Nonempty := h.mono subset_union_left

lemma ends_sup (h : A.Nonempty) (f : ℕ → ℝ) :
    (ends A).sup' (ends_ne h) f = A.sup' h (fun k => max (f k) (f (k+1))) := by
  apply le_antisymm
  · refine sup'_le _ _ fun i hi => ?_
    rcases mem_union.mp hi with hi | hi
    · exact le_trans (le_max_left _ _) (le_sup' (fun k => max (f k) (f (k+1))) hi)
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      exact le_trans (le_max_right _ _) (le_sup' (fun k => max (f k) (f (k+1))) hk)
  · refine sup'_le _ _ fun k hk => max_le ?_ ?_
    · exact le_sup' f (mem_union_left _ hk)
    · exact le_sup' f (mem_union_right A (mem_image_of_mem Nat.succ hk))

variable {Y : Type} [Fintype Y] [DecidableEq Y] [DecidableEq S]
variable (T : Tree Y) (C : Join.Channel Y S)

/-- A range of coordinates in the padded record. -/
abbrev Window (l r : ℕ) := {i : Slot T // l ≤ i.val ∧ i.val ≤ r}

/-- The actual row of the frozen product experiment, including padding. -/
abbrev device (y : Y) (k : ℕ) :=
  reportRow T (Join.rows T C.unread) (Join.rows T C.paid) C.pad y k

/-- Remove all reports outside a window containing the selected steps.
Switch times range from l through r+1. No extra candidates fill gaps in A. -/
theorem chain_window (y : Y) {l r : ℕ} (h : A.Nonempty)
    (bounds : ∀ k ∈ A, l ≤ k ∧ k ≤ r) :
    chain (Join.experiment T C) y A =
      (∑ z : Window T l r → S, (ends A).sup' (ends_ne h) fun k =>
        ∏ i : Window T l r, (device T C y k i).p (z i)) - 1 := by
  unfold chain
  rw [dif_pos h]
  apply congrArg (· - 1)
  refine (sum_congr rfl fun z _ =>
    (ends_sup h (fun k => (Join.experiment T C).L y k z)).symm).trans ?_
  refine sum_sup_prod (fun i : Slot T => l ≤ i.val ∧ i.val ≤ r)
    (ends_ne h) (device T C y) (device T C y l) ?_
  intro k hk i hi
  have bk : l ≤ k ∧ k ≤ r + 1 := by
    rcases mem_union.mp hk with hk | hk
    · have := bounds k hk
      omega
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hk
      have := bounds u hu
      omega
  have cut : i.val < k ↔ i.val < l := by omega
  simp only [device, reportRow, cut]

/-- A chain supported in a common prefix has the same price on both
leaves, even if one leaf has more reports than the other. -/
theorem chain_shared (y x : Y) (j : ℕ) (hx : x ∈ T.cell y (j+1))
    (hy : j < T.n y) (hx' : j < T.n x) (A : Finset ℕ)
    (ha : ∀ k ∈ A, k ≤ j) :
    chain (Join.experiment T C) y A = chain (Join.experiment T C) x A := by
  by_cases h : A.Nonempty
  · have hb : ∀ k ∈ A, 0 ≤ k ∧ k ≤ j := fun k hk => ⟨Nat.zero_le k, ha k hk⟩
    rw [chain_window T C y h hb, chain_window T C x h hb]
    apply congrArg (· - 1)
    refine sum_congr rfl fun z _ => sup'_congr _ rfl fun k _ => prod_congr rfl fun i _ => ?_
    have hi := i.property.2
    have node : Join.node T x (i.val.val+1) = Join.node T y (i.val.val+1) :=
      Prod.ext rfl (T.agree y _ x (T.shrink y (Nat.succ_le_succ hi) hx))
    simp only [device, reportRow, if_pos (lt_of_le_of_lt hi hy),
      if_pos (lt_of_le_of_lt hi hx'), Join.rows, node]
  · simp only [chain, dif_neg h]

/-! ## One report and adjacent increments -/

/-- Total variation in the half-L1 convention. -/
def tv (α β : Row S) := (∑ s, |α.p s - β.p s|) / 2

lemma max_tv (α β : Row S) : (∑ s, max (β.p s) (α.p s)) - 1 = tv α β := by
  have pair (a b : ℝ) : max b a = (a + b + |a - b|) / 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [pair]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, α.total, β.total, tv]
  ring

variable {Z : Type} [Fintype Z] {U : Tree Y} (W : Laws U Z)

lemma chain_singleton (y : Y) (j : ℕ) :
    chain W y {j} = (∑ z, max (W.L y j z) (W.L y (j+1) z)) - 1 := by
  simp only [chain, dif_pos (singleton_nonempty j), sup'_singleton]

/-- The price of an isolated step is the variation of the channel
at its vertex, even for disjoint or vanishing entries. -/
theorem singleton_tv (y : Y) (j : ℕ) (hj : j < T.n y) :
    chain (Join.experiment T C) y {j} =
      tv (C.unread (Join.node T y (j+1))) (C.paid (Join.node T y (j+1))) := by
  have bounds : ∀ k ∈ ({j} : Finset ℕ), j ≤ k ∧ k ≤ j := by simp
  rw [chain_window T C y (singleton_nonempty j) bounds, ← max_tv]
  let u : Window T j j := ⟨⟨j, lt_of_lt_of_le hj (Join.height_le T y)⟩, le_rfl, le_rfl⟩
  letI : Unique (Window T j j) :=
    ⟨⟨u⟩, fun i => Subtype.ext (Fin.ext (le_antisymm i.property.2 i.property.1))⟩
  apply congrArg (· - 1)
  refine Fintype.sum_equiv (Equiv.funUnique (Window T j j) S) _ _ fun z => ?_
  rw [ends_sup, sup'_singleton, Fintype.prod_unique, Fintype.prod_unique]
  change max ((device T C y j u).p (z u)) ((device T C y (j+1) u).p (z u)) =
    max ((C.paid (Join.node T y (j+1))).p (z u)) ((C.unread (Join.node T y (j+1))).p (z u))
  simp only [device, reportRow, u, if_pos hj, lt_self_iff_false, if_false,
    if_pos (Nat.lt_succ_self j), Join.rows]

/-- Previous maximum when appending j. Before the first insertion use
the single law L_j, whose excess is zero and which the new pair contains. -/
def prior (y : Y) (A : Finset ℕ) (j : ℕ) (z : Z) :=
  if h : A.Nonempty then A.sup' h (fun k => max (W.L y k z) (W.L y (k+1) z))
  else W.L y j z

lemma chain_prior (y : Y) (A : Finset ℕ) (j : ℕ) (hj : j ≤ U.n y) :
    chain W y A = (∑ z, prior W y A j z) - 1 := by
  by_cases h : A.Nonempty
  · simp only [chain, prior, dif_pos h]
  · simp only [chain, prior, dif_neg h, W.total y j hj, sub_self]

lemma prior_insert (y : Y) (A : Finset ℕ) (j : ℕ) (z : Z) :
    prior W y (insert j A) j z =
      max (max (W.L y j z) (W.L y (j+1) z)) (prior W y A j z) := by
  by_cases h : A.Nonempty
  · simp only [prior, dif_pos (insert_nonempty j A), dif_pos h, sup'_insert h, sup_eq_max]
  · rw [not_nonempty_iff_eq_empty.mp h, show insert j (∅ : Finset ℕ) = {j} by ext i; simp]
    simp only [prior, dif_pos (singleton_nonempty j), sup'_singleton,
      dif_neg Finset.not_nonempty_empty, max_eq_left (le_max_left _ _)]

/-- An exact correction for any insertion, even across a gap. The bound
by the singleton price holds precisely when the overlap sums to at least one. -/
theorem insert_identity (y : Y) (A : Finset ℕ) (j : ℕ) (hj : j ≤ U.n y) :
    chain W y (insert j A) - chain W y A =
      chain W y {j} + 1 -
        ∑ z, min (max (W.L y j z) (W.L y (j+1) z)) (prior W y A j z) := by
  rw [chain_prior W y (insert j A) j hj, chain_prior W y A j hj,
    sub_sub_sub_cancel_right, chain_singleton, sub_add_cancel,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [prior_insert, sub_eq_sub_iff_add_eq_add, max_add_min]

theorem insert_nonneg (y : Y) (A : Finset ℕ) (j : ℕ) (hj : j ≤ U.n y) :
    0 ≤ chain W y (insert j A) - chain W y A := by
  rw [insert_identity W y A j hj, chain_singleton, sub_add_cancel, sub_nonneg]
  exact sum_le_sum fun _ _ => min_le_left _ _

/-- For arbitrary selected steps the overlap gives necessary and
sufficient tests for the upper bound and for equality. -/
theorem insert_test (y : Y) (A : Finset ℕ) (j : ℕ) (hj : j ≤ U.n y) :
    let d := chain W y (insert j A) - chain W y A
    let b := ∑ z, min (max (W.L y j z) (W.L y (j+1) z)) (prior W y A j z)
    (d ≤ chain W y {j} ↔ 1 ≤ b) ∧ (d = chain W y {j} ↔ 1 = b) := by
  dsimp only
  rw [insert_identity W y A j hj, sub_le_iff_le_add, add_le_add_iff_left,
    sub_eq_iff_eq_add, add_right_inj]
  exact ⟨Iff.rfl, Iff.rfl⟩

lemma le_prior (y : Y) (A : Finset ℕ) (j : ℕ) (touch : A.Nonempty → j ∈ ends A)
    (z : Z) : W.L y j z ≤ prior W y A j z := by
  unfold prior
  by_cases h : A.Nonempty
  · rw [dif_pos h, ← ends_sup h (fun k => W.L y k z)]
    exact le_sup' (fun k => W.L y k z) (touch h)
  · rw [dif_neg h]

/-- The recordwise increments used in (15) and (16) sum to the chain gain. -/
theorem insert_gain (y : Y) (A : Finset ℕ) (j : ℕ) (hj : j ≤ U.n y)
    (touch : A.Nonempty → j ∈ ends A) :
    chain W y (insert j A) - chain W y A =
      ∑ z, max (W.L y (j+1) z - prior W y A j z) 0 := by
  rw [chain_prior W y (insert j A) j hj, chain_prior W y A j hj,
    sub_sub_sub_cancel_right, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [prior_insert, max_comm (W.L y j z), max_assoc, max_eq_right (le_prior W y A j touch z),
    ← max_sub_sub_right, sub_self]

lemma overlap_eq {a b m : ℝ} (ha : a ≤ m) :
    a = min (max a b) m ↔ (a < b → m = a) := by
  rcases le_or_gt b a with h | h
  · simp only [max_eq_left h, min_eq_left ha, not_lt.mpr h, false_implies, iff_true]
  · rw [max_eq_right h.le]
    constructor
    · intro eq _
      rcases min_choice b m with left | right
      · exact (h.ne (eq.trans left)).elim
      · exact (eq.trans right).symm
    · intro eq
      rw [eq h, min_eq_right h.le]

/-- A previously available left endpoint guarantees the bound. Equality
requires that this endpoint tie for the previous maximum on every record
where the right endpoint improves on it. -/
theorem insert_adjacent (y : Y) (A : Finset ℕ) (j : ℕ) (hj : j ≤ U.n y)
    (touch : A.Nonempty → j ∈ ends A) :
    chain W y (insert j A) - chain W y A ≤ chain W y {j} ∧
    (chain W y (insert j A) - chain W y A = chain W y {j} ↔
      ∀ z, W.L y j z < W.L y (j+1) z → prior W y A j z = W.L y j z) := by
  have dom := le_prior W y A j touch
  let overlap (z : Z) := min (max (W.L y j z) (W.L y (j+1) z)) (prior W y A j z)
  have lower : ∀ z ∈ univ, W.L y j z ≤ overlap z :=
    fun z _ => le_min (le_max_left _ _) (dom z)
  have lb := sum_le_sum lower
  have tight := sum_eq_sum_iff_of_le lower
  rw [W.total y j hj] at lb tight
  obtain ⟨bound, eq⟩ := insert_test W y A j hj
  refine ⟨bound.mpr lb, eq.trans (tight.trans ?_)⟩
  simp only [mem_univ, forall_true_left, overlap, overlap_eq (dom _)]

/-- Apply the adjacent bound to the frozen channel. The premise covers
both starting a chain and appending j after j-1. -/
theorem insert_tv (y : Y) (A : Finset ℕ) (j : ℕ) (hj : j < T.n y)
    (touch : A.Nonempty → j ∈ ends A) :
    let W := Join.experiment T C
    let v := Join.node T y (j+1)
    let d := chain W y (insert j A) - chain W y A
    0 ≤ d ∧ d ≤ tv (C.unread v) (C.paid v) ∧
    (d = tv (C.unread v) (C.paid v) ↔
      ∀ z, W.L y j z < W.L y (j+1) z → prior W y A j z = W.L y j z) := by
  refine ⟨insert_nonneg _ y A j hj.le, ?_⟩
  rw [← singleton_tv T C y j hj]
  exact insert_adjacent _ y A j hj.le touch

/-- A skipped comparison can already be represented by the two other
pairs. Both its endpoints are present when the selected steps are j and j+2. -/
lemma gap_lower (y : Y) (j : ℕ) :
    chain W y {j+1} ≤ chain W y (insert (j+2) {j}) := by
  rw [chain_singleton]
  unfold chain
  rw [dif_pos (insert_nonempty _ _)]
  refine sub_le_sub_right (sum_le_sum fun z _ => ?_) _
  rw [sup'_insert (singleton_nonempty j), sup'_singleton, sup_eq_max]
  exact max_le ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_left _ _))

/-- Without adjacency, a blank report can increase the price by at least
one. The middle report reveals the state and the other reports are blank. -/
theorem gap_example (y : Y) (j : ℕ) (hj : j+2 < T.n y) :
    ∃ C : Join.Channel Y Bool,
      tv (C.unread (Join.node T y (j+3))) (C.paid (Join.node T y (j+3))) = 0 ∧
      1 ≤ chain (Join.experiment T C) y (insert (j+2) {j}) -
        chain (Join.experiment T C) y {j} := by
  let B : Join.Channel Y Bool :=
    ⟨fun _ => Join.dummy false,
      fun v => if v.1 = j+2 then Join.dummy true else Join.dummy false, false⟩
  have blank (k : ℕ) (hk : k ≠ j+2) :
      tv (B.unread (Join.node T y k)) (B.paid (Join.node T y k)) = 0 := by
    simp [B, Join.node, hk, tv]
  refine ⟨B, blank (j+3) (by omega), ?_⟩
  rw [singleton_tv T B y j (by omega), blank (j+1) (by omega), sub_zero]
  refine le_trans ?_ (gap_lower (Join.experiment T B) y j)
  rw [singleton_tv T B y (j+1) (by omega)]
  norm_num [B, Join.node, tv, Fintype.sum_bool, Join.dummy, atom]

#print axioms sum_sup_prod
#print axioms chain_window
#print axioms chain_shared
#print axioms singleton_tv
#print axioms insert_identity
#print axioms insert_nonneg
#print axioms insert_test
#print axioms insert_gain
#print axioms insert_adjacent
#print axioms insert_tv
#print axioms gap_example

end Switch.Global.SharedPrefix
