import Bridge

/-!
# Relinking preferred suffixes in Chapter 3

A report with index j lies at depth j+1. If its preferred child holds
all marks of this split vertex, exchange the starts of two suffixes.
The second suffix used to have no split reports. The two new segments
share one switch law, so their combined excess cannot decrease.
-/

open Finset
noncomputable section

namespace Switch.Global.Relink

variable {I Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
variable {T : Tree Y} {m : I → Y} {a : Y → ℕ} {x y : Y} {j k : ℕ}

/-- A mark in the parent, outside the child pointing towards y. -/
def Sibling (T : Tree Y) (m : I → Y) (y : Y) (j : ℕ) : Prop :=
  ∃ i, m i ∈ T.cell y (j+1) ∧ m i ∉ T.cell y (j+2)

lemma mem_splits :
    j ∈ splits T m a y ↔ j < T.n y ∧ a y ≤ j ∧
      (∃ i, m i ∈ T.cell y (j+1)) ∧ ∃ i, m i ∉ T.cell y (j+1) := by
  simp only [splits, mem_filter, mem_range]

/-- Along a suffix the split indices have no holes. -/
lemma split_between {l : ℕ} (hj : j ∈ splits T m a y) (hl : l ∈ splits T m a y)
    (hjk : j ≤ k) (hkl : k ≤ l) : k ∈ splits T m a y := by
  obtain ⟨_, ha, _, i, hi⟩ := mem_splits.mp hj
  obtain ⟨hn, _, ⟨u, hu⟩, _⟩ := mem_splits.mp hl
  exact mem_splits.mpr ⟨hkl.trans_lt hn, ha.trans hjk,
    ⟨u, T.shrink y (Nat.succ_le_succ hkl) hu⟩,
    ⟨i, fun h => hi (T.shrink y (Nat.succ_le_succ hjk) h)⟩⟩

variable (W : Laws T Z)

/-- Two lists that meet at time j+1 can be charged separately.
The boundary likelihood is subtracted exactly once, including at zeros. -/
theorem chain_union_le {A B : Finset ℕ} (hA : j ∈ A) (hB : j+1 ∈ B)
    (hj : j < T.n y) :
    chain W y (A ∪ B) ≤ chain W y A + chain W y B := by
  have neA : A.Nonempty := ⟨_, hA⟩
  have neB : B.Nonempty := ⟨_, hB⟩
  have neU : (A ∪ B).Nonempty := ⟨_, mem_union_left _ hA⟩
  let f := fun z k => max (W.L y k z) (W.L y (k+1) z)
  have step (z : Z) :
      (A ∪ B).sup' neU (f z) ≤ A.sup' neA (f z) + B.sup' neB (f z) - W.L y (j+1) z := by
    have left : W.L y (j+1) z ≤ A.sup' neA (f z) :=
      (le_max_right _ _).trans (le_sup' (f z) hA)
    have right : W.L y (j+1) z ≤ B.sup' neB (f z) :=
      (le_max_left _ _).trans (le_sup' (f z) hB)
    apply sup'_le
    intro k hk
    apply le_sub_iff_add_le.mpr
    rcases mem_union.mp hk with h | h
    · exact add_le_add (le_sup' (f z) h) right
    · rw [add_comm]
      exact add_le_add left (le_sup' (f z) h)
  have bound := sum_le_sum (s := univ) (fun z _ => step z)
  rw [sum_sub_distrib, sum_add_distrib, W.total y (j+1) hj] at bound
  unfold chain
  rw [dif_pos neU, dif_pos neA, dif_pos neB]
  refine (sub_le_sub_right bound 1).trans_eq ?_
  dsimp [f]
  ring

/-- Cut the original split list just after j. If the tail is nonempty
it contains the next report, so the boundary law really occurs twice. -/
lemma cut_le (hj : j ∈ splits T m a y) :
    chain W y (splits T m a y) ≤
      chain W y ((splits T m a y).filter (· ≤ j)) +
      chain W y ((splits T m a y).filter (fun k => ¬ k ≤ j)) := by
  let s := splits T m a y
  have eq := filter_union_filter_neg_eq (· ≤ j) s
  by_cases ht : (s.filter (fun k => ¬ k ≤ j)).Nonempty
  · obtain ⟨k, hk⟩ := ht
    obtain ⟨hk', hlt⟩ := mem_filter.mp hk
    have hnext := split_between hj hk' (Nat.le_succ j) (Nat.lt_of_not_ge hlt)
    have h := chain_union_le W (mem_filter.mpr ⟨hj, le_rfl⟩ :
        j ∈ s.filter (· ≤ j))
      (mem_filter.mpr ⟨hnext, Nat.not_succ_le_self j⟩ :
        j+1 ∈ s.filter (fun k => ¬ k ≤ j)) (mem_splits.mp hj).1
    rw [eq] at h
    exact h
  · rw [not_nonempty_iff_eq_empty.mp ht, union_empty] at eq
    change chain W y s ≤ chain W y (s.filter (· ≤ j)) +
      chain W y (s.filter (fun k => ¬ k ≤ j))
    rw [eq, not_nonempty_iff_eq_empty.mp ht]
    simp [chain]

/-- A failed sibling test leaves a whole child free of marks. Choose
its current follower x. Its start is exactly j+1 by uniqueness at j. -/
lemma empty_child (hr : Reduced T) (ha : Valid T a)
    (hj : j ∈ splits T m a y) (bad : ¬ Sibling T m y j) :
    ∃ x, x ∈ T.cell y (j+1) ∧ a x = j+1 ∧ ∀ i, m i ∉ T.cell x (j+2) := by
  obtain ⟨hn, hy, _⟩ := mem_splits.mp hj
  obtain ⟨v, hv, hv'⟩ := hr y j hn
  obtain ⟨x, hx, ax⟩ := (ha.2 v (j+1)).exists
  have same : T.cell x (j+2) = T.cell v (j+2) := T.agree v _ x hx
  have sub : T.cell x (j+2) ⊆ T.cell y (j+1) := by
    rw [same, ← T.agree y _ v hv]
    exact T.shrink v (Nat.le_succ _)
  have parent := sub (T.own x _)
  have away (u : Y) (hu : u ∈ T.cell x (j+2)) : u ∉ T.cell y (j+2) := by
    intro hu'
    apply hv'
    rw [← T.agree y _ _ hu', T.agree x _ _ hu, same]
    exact T.own _ _
  refine ⟨x, parent, le_antisymm ax ?_, fun i hi => bad ⟨i, sub hi, away _ hi⟩⟩
  apply Nat.lt_of_not_ge
  intro h
  have eq : x = y := (ha.2 y j).unique ⟨parent, h⟩ ⟨T.own _ _, hy⟩
  exact away x (T.own x _) (eq.symm ▸ T.own y _)

/-- Through j the transposition preserves each cell. Below j both
leaves are already selected, so the transposition has no effect there. -/
lemma exchange_starts (ha : Valid T a) (hp : x ∈ T.cell y (j+1))
    (ax : a x = j+1) (hy : a y ≤ j) (hn : j < T.n y) :
    ∃ b, Valid T b ∧ b y = j+1 ∧ b x = a y ∧
      ∀ u, u ≠ y → u ≠ x → b u = a u := by
  let e := Equiv.swap y x
  let b := fun u => a (e u)
  have by' : b y = j+1 := by simp [b, e, ax]
  have bx : b x = a y := by simp [b, e]
  have rest (u : Y) (uy : u ≠ y) (ux : u ≠ x) : b u = a u :=
    congrArg a (Equiv.swap_apply_of_ne_of_ne uy ux)
  refine ⟨b, ⟨?_, ?_⟩, by', bx, rest⟩
  · intro u
    by_cases uy : u = y
    · rw [uy, by']
      exact hn
    by_cases ux : u = x
    · rw [ux, bx]
      exact hy.trans ((Nat.le_succ j).trans (ax.ge.trans (ha.1 x)))
    rw [rest u uy ux]
    exact ha.1 u
  intro t k
  rcases le_or_lt k j with h | h
  · have same := T.agree y (k+1) x (T.shrink y (Nat.succ_le_succ h) hp)
    have xy : x ∈ T.cell t (k+1) ↔ y ∈ T.cell t (k+1) := by
      constructor
      · intro hx
        rw [← T.agree t _ x hx, same]
        exact T.own _ _
      · intro hy'
        rw [← T.agree t _ y hy', ← same]
        exact T.own _ _
    refine (e.existsUnique_congr (q := fun u => u ∈ T.cell t (k+1) ∧ a u ≤ k) ?_).mpr
      (ha.2 t k)
    intro u
    apply and_congr_left'
    by_cases uy : u = y
    · simpa only [uy, e, Equiv.swap_apply_left] using xy.symm
    by_cases ux : u = x
    · simpa only [ux, e, Equiv.swap_apply_right] using xy
    rw [show e u = u from Equiv.swap_apply_of_ne_of_ne uy ux]
  · refine ((Equiv.refl Y).existsUnique_congr
      (q := fun u => u ∈ T.cell t (k+1) ∧ a u ≤ k) ?_).mpr (ha.2 t k)
    intro u
    apply and_congr_right'
    change b u ≤ k ↔ a u ≤ k
    by_cases uy : u = y
    · rw [uy, by']
      exact iff_of_true h (hy.trans h.le)
    by_cases ux : u = x
    · rw [ux, bx, ax]
      exact iff_of_true (hy.trans h.le) h
    rw [rest u uy ux]

/-- The old selected suffix inside the empty child contributes nothing. -/
lemma no_splits (ax : a x = j+1) (free : ∀ i, m i ∉ T.cell x (j+2)) :
    splits T m a x = ∅ := by
  apply eq_empty_of_forall_not_mem
  intro k hk
  obtain ⟨_, h, ⟨i, hi⟩, _⟩ := mem_splits.mp hk
  exact free i (T.shrink x (Nat.succ_le_succ (ax.ge.trans h)) hi)

variable {b : Y → ℕ}

/-- The incoming part of the old chain moves to x. -/
lemma front (hp : x ∈ T.cell y (j+1)) (hn : j < T.n y) (hn' : j < T.n x)
    (free : ∀ i, m i ∉ T.cell x (j+2)) (bx : b x = a y) :
    splits T m b x = (splits T m a y).filter (· ≤ j) := by
  ext k
  rw [mem_filter]
  by_cases h : k ≤ j
  · have same := T.agree y (k+1) x (T.shrink y (Nat.succ_le_succ h) hp)
    simp only [mem_splits, h.trans_lt hn, h.trans_lt hn', same, bx, h, true_and, and_true]
  · constructor
    · intro hk
      obtain ⟨_, _, ⟨i, hi⟩, _⟩ := mem_splits.mp hk
      exact (free i (T.shrink x (Nat.succ_le_succ (Nat.lt_of_not_ge h)) hi)).elim
    · exact fun hk => (h hk.2).elim

/-- The remaining part stays at y. -/
lemma back (hy : a y ≤ j) (by' : b y = j+1) :
    splits T m b y = (splits T m a y).filter (fun k => ¬ k ≤ j) := by
  ext k
  rw [mem_filter, mem_splits, mem_splits, by']
  constructor
  · rintro ⟨hn, h, hm⟩
    exact ⟨⟨hn, hy.trans ((Nat.le_succ j).trans h), hm⟩, Nat.not_le_of_gt h⟩
  · rintro ⟨⟨hn, _, hm⟩, h⟩
    exact ⟨hn, Nat.lt_of_not_ge h, hm⟩

/-- Count failed sibling tests on each selected suffix. -/
def misses (T : Tree Y) (m : I → Y) (a : Y → ℕ) (y : Y) : Finset ℕ := by
  classical
  exact (splits T m a y).filter fun k => ¬ Sibling T m y k

lemma mem_misses :
    j ∈ misses T m a y ↔ j ∈ splits T m a y ∧ ¬ Sibling T m y j := by
  simp only [misses, mem_filter]

/-- Earlier sibling tests see the same parent and child. At the cut
the preferred child is now empty. The two new sets of misses are
disjoint and together strictly contained in the old set on y. -/
lemma fewer_misses (hp : x ∈ T.cell y (j+1)) (hj : j ∈ splits T m a y)
    (bad : ¬ Sibling T m y j) (free : ∀ i, m i ∉ T.cell x (j+2))
    (hf : splits T m b x = (splits T m a y).filter (· ≤ j))
    (hb : splits T m b y = (splits T m a y).filter (fun k => ¬ k ≤ j)) :
    (misses T m b x).card + (misses T m b y).card < (misses T m a y).card := by
  obtain ⟨i, hi⟩ := (mem_splits.mp hj).2.2.1
  have good : Sibling T m x j :=
    ⟨i, by rw [T.agree y _ x hp]; exact hi, free i⟩
  have before {k : ℕ} (hk : k ∈ misses T m b x) :
      k ∈ splits T m a y ∧ k < j := by
    obtain ⟨h, no⟩ := mem_misses.mp hk
    rw [hf, mem_filter] at h
    exact ⟨h.1, h.2.lt_of_ne (fun e => no (e.symm ▸ good))⟩
  have after {k : ℕ} (hk : k ∈ misses T m b y) :
      k ∈ splits T m a y ∧ ¬ k ≤ j := by
    have h := (mem_misses.mp hk).1
    rwa [hb, mem_filter] at h
  have dis : Disjoint (misses T m b x) (misses T m b y) :=
    disjoint_left.mpr fun _ h₁ h₂ => (after h₂).2 (before h₁).2.le
  rw [← card_union_of_disjoint dis]
  apply card_lt_card
  constructor
  · intro k hk
    rcases mem_union.mp hk with h | h
    · obtain ⟨hs, lt⟩ := before h
      have child := T.shrink y (Nat.succ_le_succ lt) hp
      have parent := T.shrink y (Nat.succ_le_succ lt.le) hp
      refine mem_misses.mpr ⟨hs, fun yes => (mem_misses.mp h).2 ?_⟩
      unfold Sibling
      rw [T.agree y _ x parent, T.agree y _ x child]
      exact yes
    · exact mem_misses.mpr ⟨(after h).1, (mem_misses.mp h).2⟩
  · intro sub
    rcases mem_union.mp (sub (mem_misses.mpr ⟨hj, bad⟩)) with h | h
    · exact lt_irrefl _ (before h).2
    · exact (after h).2 le_rfl

lemma sum_pair {M : Type} [AddCommMonoid M] (f : Y → M) (hne : x ≠ y) :
    ∑ u, f u = (∑ u ∈ (univ.erase y).erase x, f u) + (f x + f y) := by
  rw [← add_assoc, sum_erase_add _ f (mem_erase.mpr ⟨hne, mem_univ x⟩),
    sum_erase_add _ f (mem_univ y)]

lemma same_splits {u : Y} (hu : b u = a u) :
    splits T m b u = splits T m a u := by
  ext k
  rw [mem_splits, mem_splits, hu]

def countMisses (T : Tree Y) (m : I → Y) (a : Y → ℕ) : ℕ :=
  ∑ y, (misses T m a y).card

/-- One exchange weakly raises the score and strictly reduces the
number of split reports without a mark under a sibling. -/
theorem repair_once (hr : Reduced T)
    (shared : ∀ y x j, x ∈ T.cell y (j+1) → j < T.n y → j < T.n x →
      ∀ A : Finset ℕ, (∀ k ∈ A, k ≤ j) → chain W y A = chain W x A)
    (ha : Valid T a) (hj : j ∈ splits T m a y) (bad : ¬ Sibling T m y j) :
    ∃ b, Valid T b ∧ score W m a ≤ score W m b ∧
      countMisses T m b < countMisses T m a := by
  obtain ⟨hn, hy, _⟩ := mem_splits.mp hj
  obtain ⟨x, hp, ax, free⟩ := empty_child hr ha hj bad
  have hn' : j < T.n x := ax.ge.trans (ha.1 x)
  have hne : x ≠ y := fun h => Nat.not_succ_le_self j
    (ax.ge.trans ((congrArg a h).le.trans hy))
  obtain ⟨b, valid, by', bx, rest⟩ := exchange_starts ha hp ax hy hn
  have empty := no_splits ax free
  have hf := front hp hn hn' free bx
  have hb := back (T := T) (m := m) hy by'
  have fixed (u : Y) (hu : u ∈ (univ.erase y).erase x) :
      splits T m b u = splits T m a u :=
    same_splits (rest u (mem_erase.mp (mem_erase.mp hu).2).1 (mem_erase.mp hu).1)
  refine ⟨b, valid, ?_, ?_⟩
  · unfold score
    rw [sum_pair _ hne, sum_pair (fun u => chain W u (splits T m b u)) hne]
    apply add_le_add
    · exact le_of_eq (sum_congr rfl fun u hu => congrArg (chain W u) (fixed u hu).symm)
    have transport := shared y x j hp hn hn' ((splits T m a y).filter (· ≤ j))
      (fun _ hk => (mem_filter.mp hk).2)
    rw [empty, show chain W x ∅ = 0 by simp [chain], zero_add, hf, hb, ← transport]
    exact cut_le W hj
  · unfold countMisses
    rw [sum_pair _ hne, sum_pair (fun u => (misses T m a u).card) hne]
    apply add_lt_add_of_le_of_lt
    · apply le_of_eq
      refine sum_congr rfl fun u hu => ?_
      unfold misses
      rw [fixed u hu]
    exact (fewer_misses hp hj bad free hf hb).trans_le (Nat.le_add_left _ _)

/-- Keep the original marking. Among all valid starts meeting the
initial score, the minimum possible number of misses must be zero. -/
theorem repair (hr : Reduced T)
    (shared : ∀ y x j, x ∈ T.cell y (j+1) → j < T.n y → j < T.n x →
      ∀ A : Finset ℕ, (∀ k ∈ A, k ≤ j) → chain W y A = chain W x A)
    (m : I → Y) (ha : Valid T a) :
    ∃ b, Valid T b ∧ score W m a ≤ score W m b ∧
      ∀ y j, j ∈ splits T m b y → Sibling T m y j := by
  classical
  have possible : ∃ n, ∃ b, Valid T b ∧ score W m a ≤ score W m b ∧
      countMisses T m b = n := ⟨_, a, ha, le_rfl, rfl⟩
  obtain ⟨b, valid, gain, best⟩ := Nat.find_spec possible
  refine ⟨b, valid, gain, ?_⟩
  intro y j hj
  by_contra bad
  obtain ⟨c, ok, gain', less⟩ := repair_once W hr shared valid hj bad
  exact (not_le_of_gt (less.trans_eq best))
    (Nat.find_min' possible ⟨c, ok, gain.trans gain', rfl⟩)

variable [Fintype I]

/-- A sibling mark leaves the path at precisely this report. Since
it is outside the chosen child, it cannot equal the terminal leaf. -/
lemma right_time (hy : a y ≤ j) (hs : Sibling T m y j) :
    j+1 ∈ candidates T m a y := by
  obtain ⟨i, hi, ho⟩ := hs
  have ne : m i ≠ y := fun e => ho (e.symm ▸ T.own y _)
  have path := (split_spec T ne).2
  have eq : splitAt T (m i) y = j+1 :=
    le_antisymm (le_of_not_gt (fun h => ho ((path (j+1)).mpr h))) ((path j).mp hi)
  refine mem_times.mpr ⟨i, ne, ?_⟩
  rw [switchTime, eq, max_eq_right (hy.trans (Nat.le_succ _))]

/-- A mark outside supplies a time at most j. If it supplies a
strictly earlier time, the previous report is itself split and
its sibling mark supplies the missing left endpoint. -/
lemma left_time (good : ∀ k, k ∈ splits T m a y → Sibling T m y k)
    (hj : j ∈ splits T m a y) :
    j ∈ candidates T m a y := by
  obtain ⟨hn, hy, ⟨u, hu⟩, i, hi⟩ := mem_splits.mp hj
  have ne : m i ≠ y := fun e => hi (e.symm ▸ T.own y _)
  have path := (split_spec T ne).2
  have hle : switchTime T a (m i) y ≤ j :=
    max_le hy (le_of_not_gt (fun h => hi ((path j).mpr h)))
  rcases hle.eq_or_lt with eq | lt
  · exact mem_times.mpr ⟨i, ne, eq⟩
  obtain ⟨ha, hs⟩ := max_lt_iff.mp lt
  cases j with
  | zero => exact (Nat.not_lt_zero _ ha).elim
  | succ k =>
    have prev : k ∈ splits T m a y := mem_splits.mpr
      ⟨(Nat.lt_succ_self k).trans hn, Nat.le_of_lt_succ ha,
        ⟨u, T.shrink y (Nat.le_succ _) hu⟩,
        ⟨i, fun h => (not_lt_of_ge (Nat.le_of_lt_succ hs)) ((path k).mp h)⟩⟩
    exact right_time (Nat.le_of_lt_succ ha) (good k prev)

theorem endpoints (good : ∀ k, k ∈ splits T m a y → Sibling T m y k)
    (hj : j ∈ splits T m a y) :
    j ∈ candidates T m a y ∧ j+1 ∈ candidates T m a y :=
  ⟨left_time good hj, right_time (mem_splits.mp hj).2.1 (good j hj)⟩

/-- A single candidate has exactly zero excess. -/
lemma excess_singleton (hm : Spread m) (ha : Valid T a)
    (hk : candidates T m a y = {k}) : excess W hm a y = 0 := by
  have bound : k ≤ T.n y := times_le ha (by rw [hk]; exact mem_singleton_self k :
    k ∈ candidates T m a y)
  have only (z : Z) :
      (candidates T m a y).sup' (times_ne hm T a y) (fun l => W.L y l z) = W.L y k z := by
    obtain ⟨l, hl, h⟩ := exists_mem_eq_sup' (times_ne hm T a y) (fun l => W.L y l z)
    rw [hk, mem_singleton] at hl
    exact h.trans (congrArg (fun t => W.L y t z) hl)
  unfold excess
  simp only [only, W.total y k bound, sub_self]

lemma excess_nonneg (hm : Spread m) (ha : Valid T a) (y : Y) :
    0 ≤ excess W hm a y := by
  obtain ⟨k, hk⟩ := times_ne hm T a y
  unfold excess
  apply sub_nonneg.mpr
  rw [← W.total y k (times_le ha hk)]
  exact sum_le_sum fun z _ => le_sup' (fun l => W.L y l z) hk

/-- Both endpoints are available for every split report. With no
split reports only nonnegativity is required. -/
theorem chain_le_excess (hm : Spread m) (ha : Valid T a)
    (good : ∀ k, k ∈ splits T m a y → Sibling T m y k) :
    chain W y (splits T m a y) ≤ excess W hm a y := by
  unfold chain
  split
  · unfold excess
    apply sub_le_sub_right
    refine sum_le_sum fun z _ => sup'_le _ _ fun j hj => ?_
    obtain ⟨lo, hi⟩ := endpoints good hj
    exact max_le (le_sup' (fun k => W.L y k z) lo) (le_sup' (fun k => W.L y k z) hi)
  · exact excess_nonneg W hm ha y

/-- Chapter 3, lower-bound bridge from (10) to (7). The initial
routing is arbitrary. Only the preferred edges may change. -/
theorem score_le_excess (hr : Reduced T)
    (shared : ∀ y x j, x ∈ T.cell y (j+1) → j < T.n y → j < T.n x →
      ∀ A : Finset ℕ, (∀ k ∈ A, k ≤ j) → chain W y A = chain W x A)
    (m : I → Y) (hm : Spread m) (ha : Valid T a) :
    ∃ a', Valid T a' ∧ score W m a ≤ ∑ y, excess W hm a' y := by
  obtain ⟨b, valid, gain, good⟩ := repair W hr shared m ha
  exact ⟨b, valid, gain.trans (sum_le_sum fun y _ =>
    chain_le_excess W hm valid (good y))⟩

/-- Local obstruction to keeping the old suffix. If the cell at its
start contains marks only at y itself, (7) sees just the start time.
An increase on any record across that first report already gives
the split chain strictly positive excess. -/
theorem marked_leaf_gap (hm : Spread m) (ha : Valid T a)
    (marked : ∃ i, m i = y)
    (alone : ∀ i, m i ∈ T.cell y (a y+1) → m i = y)
    (report : a y < T.n y)
    (inc : ∃ z, W.L y (a y) z < W.L y (a y+1) z) :
    candidates T m a y = {a y} ∧ excess W hm a y = 0 ∧
      excess W hm a y < chain W y (splits T m a y) := by
  obtain ⟨i, hi⟩ := hm y
  have time (u : I) (hu : m u ≠ y) : switchTime T a (m u) y = a y :=
    max_eq_left (le_of_not_gt fun h => hu (alone u (((split_spec T hu).2 _).mpr h)))
  have single : candidates T m a y = {a y} := by
    ext k
    rw [mem_times, mem_singleton]
    constructor
    · rintro ⟨u, hu, eq⟩
      exact eq.symm.trans (time u hu)
    · exact fun eq => ⟨i, hi, (time i hi).trans eq.symm⟩
  have zero := excess_singleton W hm ha single
  refine ⟨single, zero, ?_⟩
  obtain ⟨u, hu⟩ := marked
  have first : a y ∈ splits T m a y := mem_splits.mpr
    ⟨report, le_rfl, ⟨u, hu.symm ▸ T.own y _⟩, ⟨i, fun h => hi (alone i h)⟩⟩
  rw [zero, chain, dif_pos (show (splits T m a y).Nonempty from ⟨_, first⟩)]
  apply sub_pos.mpr
  rw [← W.total y (a y) (ha.1 y)]
  let f := fun z k => max (W.L y k z) (W.L y (k+1) z)
  refine sum_lt_sum (fun z _ => (le_max_left _ _).trans (le_sup' (f z) first)) ?_
  obtain ⟨z, hz⟩ := inc
  exact ⟨z, mem_univ _, hz.trans_le ((le_max_right _ _).trans (le_sup' (f z) first))⟩

#print axioms repair
#print axioms chain_le_excess
#print axioms score_le_excess
#print axioms marked_leaf_gap

end Switch.Global.Relink
