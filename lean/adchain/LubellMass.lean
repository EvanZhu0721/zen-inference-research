import Adaptive
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Chain

/-!
# Local marking and weighted LYM

For a finite ground set, average over the choice of the last element of a
maximal chain. A proper subset of size k survives exactly n - k deletions.
This proves the weighted inequality without constructing a random permutation.

The marking rule is a function on the whole Boolean lattice. Its value at S
only depends on capacities at subsets of S. The final application takes these
capacities from the actual seen sets and answers of adaptive decision trees.
-/

open Finset
noncomputable section

namespace PrivateRead.LubellMass

section BooleanLattice

variable {Q : Type*} [DecidableEq Q]

/-- The budget applies to every finite inclusion chain inside the ground set. -/
def ChainBound (s : Finset Q) (w : Finset Q → ℝ) (E : ℝ) : Prop :=
  ∀ C : Finset (Finset Q), C ⊆ s.powerset →
    IsChain (· ⊆ ·) (C : Set (Finset Q)) → ∑ t ∈ C, w t ≤ E

def lubell (s : Finset Q) (w : Finset Q → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, w t / (s.card.choose t.card : ℝ)

private theorem deletion_factor {n k : ℕ} (hk : k < n) (v : ℝ) :
    ((n - k : ℕ) : ℝ) * (v / ((n - 1).choose k : ℝ)) =
      (n : ℝ) * (v / (n.choose k : ℝ)) := by
  have hstep : (n - 1).choose k * n = n.choose k * (n - k) := by
    have hn : 1 ≤ n := by omega
    simpa only [Nat.sub_add_cancel hn] using Nat.choose_mul_succ_eq (n - 1) k
  have hc : ((n - 1).choose k : ℝ) * n = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast hstep
  have h₁ : 0 < ((n - 1).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₂ : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk.le)
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff h₁.ne' h₂.ne']
  calc
    _ = v * ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) := by ring
    _ = _ := by rw [← hc]; ring

/-- The sum of the Lubell masses of the n lower cubes, counting overlaps. -/
theorem sum_lubell_erase (s : Finset Q) (w : Finset Q → ℝ) :
    (∑ a ∈ s, lubell (s.erase a) w) = (s.card : ℝ) * (lubell s w - w s) := by
  let f (t : Finset Q) := w t / ((s.card - 1).choose t.card : ℝ)
  have expand (a : Q) (ha : a ∈ s) :
      lubell (s.erase a) w = ∑ t ∈ s.powerset, if a ∉ t then f t else 0 := by
    have cube : (s.erase a).powerset = s.powerset.filter (fun t => a ∉ t) := by
      ext t
      simp only [mem_powerset, subset_erase, mem_filter]
    rw [lubell, card_erase_of_mem ha, cube, sum_filter]
  have count (t : Finset Q) (ht : t ∈ s.powerset) :
      (∑ a ∈ s, if a ∉ t then f t else 0) =
        ((s.card - t.card : ℕ) : ℝ) * f t := by
    rw [← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul,
      card_sdiff (mem_powerset.mp ht)]
  have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.refl _)
  rw [sum_congr rfl expand, sum_comm, sum_congr rfl count,
    ← sum_erase_add _ _ hs, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
    lubell, ← sum_erase_add _ _ hs, Nat.choose_self, Nat.cast_one, div_one,
    add_sub_cancel_right, mul_sum]
  refine sum_congr rfl fun t ht => deletion_factor (card_lt_card ?_) (w t)
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨mem_powerset.mp (mem_erase.mp ht).2, (mem_erase.mp ht).1⟩

/-- Weighted LYM for real weights, including the empty set and the full set.
No positivity assumption is needed for this implication. -/
theorem weighted_lym {s : Finset Q} {w : Finset Q → ℝ} {E : ℝ}
    (h : ChainBound s w E) : lubell s w ≤ E := by
  induction s using Finset.strongInductionOn generalizing E with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have ht := h {∅} (by simp) (by rw [coe_singleton]; exact Set.subsingleton_singleton.isChain)
      simpa [lubell] using ht
    have lower (a : Q) (ha : a ∈ s) : lubell (s.erase a) w ≤ E - w s := by
      apply ih _ (erase_ssubset ha)
      intro C hC hc
      have sub : C ⊆ s.powerset := hC.trans (powerset_mono.mpr (erase_subset a s))
      have missing : s ∉ C := fun hm => (erase_ssubset ha).2 (mem_powerset.mp (hC hm))
      have b := h (insert s C) (insert_subset (mem_powerset.mpr (Subset.refl _)) sub)
        (by
          rw [coe_insert]
          exact hc.insert fun t ht _ => Or.inr (mem_powerset.mp (sub ht)))
      rw [sum_insert missing, add_comm] at b
      exact le_sub_iff_add_le.mpr b
    have b := sum_le_card_nsmul s (fun a => lubell (s.erase a) w) (E - w s) lower
    rw [sum_lubell_erase, nsmul_eq_mul] at b
    exact (sub_le_sub_iff_right (w s)).mp
      (le_of_mul_le_mul_left b (Nat.cast_pos.mpr (card_pos.mpr hs)))

/-- All proper subsets, including the empty set when it is proper. -/
def below (t : Finset Q) := t.powerset.erase t

theorem mem_below {u t : Finset Q} : u ∈ below t ↔ u ⊂ t := by
  rw [below, mem_erase, mem_powerset, Finset.ssubset_iff_subset_ne, and_comm]

/-- One rule, independent of any ambient ground set or global mass hypothesis. -/
def mark (E : ℝ) (p : Finset Q → ℝ) (t : Finset Q) : ℝ :=
  Finset.strongInductionOn (p := fun _ => ℝ) t fun v prev =>
    min (p v) (max 0 (E - ∑ u ∈ (below v).attach, prev u.val (mem_below.mp u.property)))

theorem mark_eq (E : ℝ) (p : Finset Q → ℝ) (t : Finset Q) :
    mark E p t = min (p t) (max 0 (E - ∑ u ∈ below t, mark E p u)) := by
  rw [mark, Finset.strongInductionOn_eq, ← sum_attach (below t) (mark E p)]
  rfl

/-- Agreement on the lower interval of t suffices, even for unrelated tables
elsewhere. In particular no choice can depend on an unobserved coordinate. -/
theorem mark_congr {p q : Finset Q → ℝ} {t : Finset Q} (E : ℝ)
    (h : ∀ u ⊆ t, p u = q u) : mark E p t = mark E q t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have hs : ∑ u ∈ below t, mark E p u = ∑ u ∈ below t, mark E q u := by
      refine sum_congr rfl fun u hu => ih u (mem_below.mp hu) ?_
      exact fun v hv => h v (hv.trans (mem_below.mp hu).1)
    rw [mark_eq, mark_eq E q, h t (Subset.refl _), hs]

variable {s t : Finset Q} {p : Finset Q → ℝ} {E : ℝ}

theorem mark_nonneg (E : ℝ) (ht : 0 ≤ p t) : 0 ≤ mark E p t := by
  rw [mark_eq]
  exact le_min ht (le_max_left _ _)

theorem mark_le (E : ℝ) (p : Finset Q → ℝ) (t : Finset Q) : mark E p t ≤ p t := by
  rw [mark_eq]
  exact min_le_left _ _

/-- A single trimmed stop certifies sufficient mass within its own cube. -/
theorem trimmed_covers (h : mark E p t < p t) :
    E ≤ ∑ u ∈ t.powerset, mark E p u := by
  have bound : max 0 (E - ∑ u ∈ below t, mark E p u) ≤ mark E p t := by
    rw [mark_eq] at h ⊢
    exact le_min ((min_lt_iff.mp h).resolve_left (lt_irrefl _)).le le_rfl
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl t)), add_comm]
  exact sub_le_iff_le_add.mp ((le_max_right _ _).trans bound)

theorem mark_total (hp : ∀ t ⊆ s, 0 ≤ p t) (hm : E ≤ ∑ t ∈ s.powerset, p t) :
    E ≤ ∑ t ∈ s.powerset, mark E p t := by
  by_cases h : ∃ t ∈ s.powerset, mark E p t < p t
  · obtain ⟨t, ht, hlt⟩ := h
    exact (trimmed_covers hlt).trans
      (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (mem_powerset.mp ht))
        fun u hu _ => mark_nonneg E (hp u (mem_powerset.mp hu)))
  apply hm.trans
  exact sum_le_sum fun t ht => le_of_not_gt fun hlt => h ⟨t, ht, hlt⟩

/-- At a positive maximum of a chain the residual budget bounds all its
predecessors together. Zero maxima must be discarded before using this fact. -/
theorem mark_chain (hE : 0 ≤ E) (hp : ∀ t ⊆ s, 0 ≤ p t) :
    ChainBound s (mark E p) E := by
  intro C
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro hC hc
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simpa using hE
    obtain ⟨t, ht, hmax⟩ := C.exists_max_image Finset.card hne
    rw [← sum_erase_add _ _ ht]
    by_cases hz : mark E p t ≤ 0
    · have sub := erase_subset t C
      exact (add_le_of_nonpos_right hz).trans
        (ih _ (erase_ssubset ht) (sub.trans hC) (hc.mono (show ↑(C.erase t) ⊆ ↑C from sub)))
    have lower : C.erase t ⊆ below t := by
      intro u hu
      obtain ⟨hne', hu'⟩ := mem_erase.mp hu
      apply mem_below.mpr
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, hne'⟩
      rcases hc hu' ht hne' with h | h
      · exact h
      · exact (hne' (eq_of_subset_of_card_le h (hmax u hu')).symm).elim
    have hs : ∑ u ∈ C.erase t, mark E p u ≤ ∑ u ∈ below t, mark E p u :=
      sum_le_sum_of_subset_of_nonneg lower fun u hu _ =>
        mark_nonneg E (hp u ((mem_below.mp hu).1.trans (mem_powerset.mp (hC ht))))
    have cap : mark E p t ≤ max 0 (E - ∑ u ∈ below t, mark E p u) := by
      rw [mark_eq]
      exact min_le_right _ _
    have remain := (le_max_iff.mp cap).resolve_left hz
    rw [add_comm]
    exact (add_le_add_left hs _).trans (le_sub_iff_add_le.mp remain)

/-- All guarantees on a given finite ground set. -/
structure Marking (s : Finset Q) (E : ℝ) (p w : Finset Q → ℝ) : Prop where
  rule : ∀ t ⊆ s, w t = min (p t) (max 0 (E - ∑ u ∈ below t, w u))
  bounds : ∀ t ⊆ s, 0 ≤ w t ∧ w t ≤ p t
  covers : E ≤ ∑ t ∈ s.powerset, w t
  chains : ChainBound s w E
  weighted : lubell s w ≤ E

theorem mark_spec (hE : 0 ≤ E) (hp : ∀ t ⊆ s, 0 ≤ p t)
    (hm : E ≤ ∑ t ∈ s.powerset, p t) : Marking s E p (mark E p) :=
  ⟨fun t _ => mark_eq E p t, fun t ht => ⟨mark_nonneg E (hp t ht), mark_le E p t⟩,
    mark_total hp hm, mark_chain hE hp, weighted_lym (mark_chain hE hp)⟩

/-- The rule is selected before the capacity table, even before the ground set. -/
theorem exists_local_marking (Q : Type*) [DecidableEq Q] {E : ℝ} (hE : 0 ≤ E) :
    ∃ F : (Finset Q → ℝ) → Finset Q → ℝ,
      (∀ p q t, (∀ u ⊆ t, p u = q u) → F p t = F q t) ∧
      ∀ s p, (∀ t ⊆ s, 0 ≤ p t) → E ≤ ∑ t ∈ s.powerset, p t → Marking s E p (F p) :=
  ⟨mark E, fun _ _ _ h => mark_congr E h, fun _ _ => mark_spec hE⟩

/-- Total mass at rank d (the quantity W_d in Section 6). -/
def rankMass (s : Finset Q) (w : Finset Q → ℝ) (d : ℕ) : ℝ :=
  ∑ t ∈ powersetCard d s, w t

theorem lubell_by_rank (s : Finset Q) (w : Finset Q → ℝ) :
    lubell s w = ∑ d ∈ range (s.card + 1), rankMass s w d / (s.card.choose d : ℝ) := by
  rw [lubell, sum_powerset]
  refine sum_congr rfl fun d _ => ?_
  rw [rankMass, sum_div]
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_powersetCard.mp ht).2]

theorem mark_empty (E : ℝ) (h0 : p ∅ = 0) : mark E p ∅ = 0 :=
  le_antisymm ((mark_le E p ∅).trans h0.le) (mark_nonneg E h0.ge)

/-- The root is separate in Section 6. Setting its capacity to zero removes
it from the recurrence including at singleton stops. -/
theorem mark_eq_nonempty (E : ℝ) (h0 : p ∅ = 0) (t : Finset Q) :
    mark E p t =
      min (p t) (max 0 (E - ∑ u ∈ (below t).erase ∅, mark E p u)) := by
  have hs : ∑ u ∈ (below t).erase ∅, mark E p u = ∑ u ∈ below t, mark E p u := by
    apply sum_subset (erase_subset _ _)
    intro u hu hn
    have he : u = ∅ := by_contra fun h => hn (mem_erase.mpr ⟨h, hu⟩)
    exact he.symm ▸ mark_empty E h0
  rw [hs, mark_eq]

/-- Equation (13), with the full-read term and without the root term. -/
theorem eq13 {w : Finset Q → ℝ} (h0 : w ∅ = 0) (hc : ChainBound s w E) :
    ∑ d ∈ Icc 1 s.card, rankMass s w d / (s.card.choose d : ℝ) ≤ E := by
  have h := weighted_lym hc
  rw [lubell_by_rank, ← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _),
    Nat.Ico_succ_right] at h
  have hz : rankMass s w 0 = 0 := by simp [rankMass, h0]
  simpa only [hz, zero_div, zero_add] using h

end BooleanLattice

section Adaptive

open SquareFlow (Draw hit)

variable {Q A Y : Type} [DecidableEq Q] {E : ℝ}

/-- The indicator for y after reading exactly t, excluding the old root. -/
def stopEvent (x : Q → A) (y : Y) (T : Tree Q A Y) (t : Finset Q) : ℝ :=
  if T.seen x = t ∧ t ≠ ∅ then hit y (T.answer x) else 0

/-- Unconditional stopping mass pooled over all orders of reading t. -/
def stopMass (D : Draw (Tree Q A Y)) (y : Y) (x : Q → A) (t : Finset Q) : ℝ :=
  D.mean fun T => stopEvent x y T t

variable (D : Draw (Tree Q A Y)) (y : Y) {x z : Q → A} {t : Finset Q}

theorem stopMass_empty (x : Q → A) : stopMass D y x ∅ = 0 := by
  simp [stopMass, stopEvent, Draw.mean]

theorem stopMass_nonneg (x : Q → A) (t : Finset Q) : 0 ≤ stopMass D y x t := by
  refine sum_nonneg fun k _ => mul_nonneg (D.law.nonneg k) ?_
  simp only [stopEvent]
  split
  · unfold hit
    split <;> simp
  · exact le_rfl

/-- Agreement is needed in both directions since the event tests equality
of the entire seen set. The two runs use the same private tape. -/
theorem stopMass_agree (h : ∀ i ∈ t, x i = z i) : stopMass D y x t = stopMass D y z t := by
  have point (T : Tree Q A Y) : stopEvent x y T t = stopEvent z y T t := by
    unfold stopEvent
    by_cases hx : T.seen x = t
    · obtain ⟨ha, hs⟩ := T.agree x z (hx.symm ▸ h)
      rw [ha, hs]
    · have hz : T.seen z ≠ t := by
        intro hz
        have hs := (T.agree z x (fun i hi => (h i (hz ▸ hi)).symm)).2
        exact hx (hs.symm.trans hz)
      simp only [hx, hz, false_and, if_false]
  exact congrArg D.mean (funext point)

theorem mark_agree (E : ℝ) (h : ∀ i ∈ t, x i = z i) :
    mark E (stopMass D y x) t = mark E (stopMass D y z) t :=
  mark_congr E fun _ hu => stopMass_agree D y fun i hi => h i (hu hi)

/-- The fraction can be set to zero on a null event, as Lean division does. -/
def fraction (E : ℝ) (x : Q → A) (t : Finset Q) : ℝ :=
  mark E (stopMass D y x) t / stopMass D y x t

theorem fraction_agree (E : ℝ) (h : ∀ i ∈ t, x i = z i) :
    fraction D y E x t = fraction D y E z t := by
  rw [fraction, fraction, mark_agree D y E h, stopMass_agree D y h]

theorem fraction_spec (E : ℝ) (x : Q → A) (t : Finset Q) :
    0 ≤ fraction D y E x t ∧ fraction D y E x t ≤ 1 ∧
    stopMass D y x t * fraction D y E x t = mark E (stopMass D y x) t := by
  have hp := stopMass_nonneg D y x t
  have hw := mark_nonneg E hp
  have hle := mark_le E (stopMass D y x) t
  unfold fraction
  rcases hp.eq_or_lt with hz | hpos
  · have he := le_antisymm (hle.trans hz.ge) hw
    simp [← hz, he]
  · exact ⟨div_nonneg hw hp, (div_le_one hpos).mpr hle, mul_div_cancel₀ _ hpos.ne'⟩

variable [Fintype Q] {P : (Q → A) → Y → ℝ} {D}

private theorem partition (x : Q → A) (T : Tree Q A Y) :
    T.root y + ∑ t, stopEvent x y T t = hit y (T.answer x) := by
  cases T with
  | stop z => simp [Tree.root, stopEvent, Tree.seen, Tree.answer, eq_comm (a := (∅ : Finset Q))]
  | ask q f =>
    have hn : (Tree.ask q f).seen x ≠ ∅ := by simp [Tree.seen]
    rw [Tree.root, zero_add, sum_eq_single_of_mem ((Tree.ask q f).seen x) (mem_univ _)]
    · simp [stopEvent, hn]
    · intro t _ ht
      simp [stopEvent, Ne.symm ht]

theorem stopMass_partition (hP : Exact P D) (x : Q → A) :
    now D y + ∑ t ∈ (univ : Finset Q).powerset, stopMass D y x t = P x y := by
  unfold now stopMass
  rw [powerset_univ, D.mean_sum (stopEvent x y), ← D.mean_add]
  simp_rw [partition]
  exact hP x y

/-- Section 6 for one answer. The envelope inequality is precisely the
available non-root mass condition. All inputs share the same rule. -/
theorem adaptive_marking (hP : Exact P D) (hE : 0 ≤ E)
    (henv : ∀ x, now D y + E ≤ P x y) (x : Q → A) :
    Marking univ E (stopMass D y x) (mark E (stopMass D y x)) ∧
    (∑ d ∈ Icc 1 (Fintype.card Q),
      rankMass univ (mark E (stopMass D y x)) d / ((Fintype.card Q).choose d : ℝ)) ≤ E := by
  have hm := henv x
  rw [← stopMass_partition y hP x] at hm
  have spec := mark_spec hE (fun t _ => stopMass_nonneg D y x t) (le_of_add_le_add_left hm)
  exact ⟨spec, eq13 (mark_empty E (stopMass_empty D y x)) spec.chains⟩

end Adaptive

section Obstruction

open SquareFlow (Draw hit)

/-- Two singleton tests and one joint test for two false bits, equally likely. -/
def twoAddress : Draw (Tree Bool Bool Bool) where
  Seed := Option Bool
  law := {
    prob := fun _ => 1 / 3
    nonneg := fun _ => by norm_num
    mass := by rw [Fintype.sum_option, Fintype.sum_bool]; norm_num }
  decode
    | some i => .ask i fun b => .stop b
    | none => .ask false fun a => .ask true fun b => .stop (!(a || b))

/-- E = 1/3 is available on every input, including the all-false input. -/
theorem twoAddress_covers (x : Bool → Bool) :
    1 / 3 ≤ ∑ t ∈ (univ : Finset Bool).powerset, stopMass twoAddress true x t := by
  let P (z : Bool → Bool) (y : Bool) := twoAddress.mean fun T => hit y (T.answer z)
  have hP : Exact P twoAddress := fun _ _ => rfl
  have h := stopMass_partition true hP x
  have hz : now twoAddress true = 0 := by
    simp [now, Draw.mean, twoAddress, Fintype.sum_option, Fintype.sum_bool, Tree.root]
  rw [hz, zero_add] at h
  rw [h]
  simp only [P, twoAddress, Draw.mean, Fintype.sum_option, Fintype.sum_bool, Tree.answer]
  cases h₀ : x false <;> cases h₁ : x true <;> norm_num [h₀, h₁, hit]

/-- Every local suballocation covering E on every input has mass at least 2E
on the all-true input. Thus the exact-mass comparison in Section 6 cannot
in general be required to respect the information available at each stop. -/
theorem overlap_forced (w : (Bool → Bool) → Finset Bool → ℝ)
    (hlocal : ∀ x z t, (∀ i ∈ t, x i = z i) → w x t = w z t)
    (hb : ∀ x t, 0 ≤ w x t ∧ w x t ≤ stopMass twoAddress true x t)
    (hc : ∀ x, 1 / 3 ≤ ∑ t ∈ (univ : Finset Bool).powerset, w x t) :
    2 / 3 ≤ ∑ t ∈ (univ : Finset Bool).powerset, w (fun _ => true) t := by
  have forced (i : Bool) : 1 / 3 ≤ w (fun _ => true) {i} := by
    let x := fun j : Bool => j == i
    have sole (t : Finset Bool) (ht : t ≠ {i}) : stopMass twoAddress true x t = 0 := by
      cases i <;> simp [stopMass, Draw.mean, twoAddress, Fintype.sum_option, Fintype.sum_bool,
        stopEvent, Tree.answer, Tree.seen, x, hit, Ne.symm ht]
    have h := hc x
    rw [sum_eq_single_of_mem {i} (by simp)
      (fun t _ ht => le_antisymm ((hb x t).2.trans (sole t ht).le) (hb x t).1)] at h
    rw [← hlocal x (fun _ => true) {i} (by simp [x])]
    exact h
  have sub : ({{false}, {true}} : Finset (Finset Bool)) ⊆ (univ : Finset Bool).powerset := by
    rw [powerset_univ]
    exact subset_univ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => (hb _ t).1))
  rw [sum_pair (by simp : ({false} : Finset Bool) ≠ {true})]
  linarith [forced false, forced true]

theorem no_local_exact :
    ¬ ∃ w : (Bool → Bool) → Finset Bool → ℝ,
      (∀ x z t, (∀ i ∈ t, x i = z i) → w x t = w z t) ∧
      (∀ x t, 0 ≤ w x t ∧ w x t ≤ stopMass twoAddress true x t) ∧
      ∀ x, (∑ t ∈ (univ : Finset Bool).powerset, w x t) = 1 / 3 := by
  rintro ⟨w, hlocal, hb, he⟩
  have h := overlap_forced w hlocal hb fun x => (he x).ge
  rw [he] at h
  norm_num at h

end Obstruction

section Cost

variable {Q : Type*} [DecidableEq Q] {s : Finset Q} {w : Finset Q → ℝ} {E : ℝ}

/-- The two forms of the total cap at depth j for origins at depth d. -/
theorem cap_identity {d j r : ℕ} (hd : d ≤ j) (hj : j ≤ r) (E : ℝ) :
    (r.choose j : ℝ) * E / ((r - d).choose (j - d) : ℝ) =
      (r.choose d : ℝ) * E / (j.choose d : ℝ) := by
  have h₁ : 0 < ((r - d).choose (j - d) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hj d))
  have h₂ : 0 < (j.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  have h : (r.choose j : ℝ) * j.choose d =
      (r.choose d : ℝ) * (r - d).choose (j - d) := by
    exact_mod_cast Nat.choose_mul hj hd
  rw [div_eq_div_iff h₁.ne' h₂.ne']
  calc
    _ = ((r.choose j : ℝ) * j.choose d) * E := by ring
    _ = _ := by rw [h]; ring

/-- The diagonal j = d costs at most the central binomial coefficient times E.
Only positive origin sizes strictly below full depth can generate a read. -/
theorem diagonal_bound (hw : ∀ t ⊆ s, 0 ≤ w t) (hc : ChainBound s w E) :
    ∑ d ∈ Ico 1 s.card, rankMass s w d ≤ (s.card.choose (s.card / 2) : ℝ) * E := by
  have hn (d : ℕ) : 0 ≤ rankMass s w d / (s.card.choose d : ℝ) :=
    div_nonneg (sum_nonneg fun t ht => hw t (mem_powersetCard.mp ht).1) (Nat.cast_nonneg _)
  have sub : Ico 1 s.card ⊆ range (s.card + 1) :=
    fun d hd => mem_range.mpr (Nat.lt_succ_of_lt (mem_Ico.mp hd).2)
  have h := weighted_lym hc
  rw [lubell_by_rank] at h
  have h' := (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => hn d)).trans h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp : 0 < (s.card.choose d : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (mem_Ico.mp hd).2.le)
  have hmid : (s.card.choose d : ℝ) ≤ (s.card.choose (s.card / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle d s.card
  exact (mul_div_cancel₀ _ hp.ne').symm.le.trans (mul_le_mul_of_nonneg_right hmid (hn d))

/-- Sum of the numerical upper bounds in the cost paragraph, before thinning.
This expression does not describe the dynamics of a deferral policy. -/
def grossBound (r : ℕ) (W : ℕ → ℝ) (E : ℝ) : ℝ :=
  ∑ d ∈ Ico 1 r, ∑ j ∈ Ico d r,
    min (W d) ((r.choose j : ℝ) * E / ((r - d).choose (j - d) : ℝ))

/-- The finite coefficient on the right of (12). -/
def coefficient (r : ℕ) : ℝ :=
  (r.choose (r / 2) : ℝ) - 1 +
    ∑ d ∈ Ico 1 r, (r.choose d : ℝ) * ∑ j ∈ Ico (d + 1) r, (j.choose d : ℝ)⁻¹

/-- Arithmetic of (12) for one answer, deducting E symbolically.
The saving from thinning and the two flow estimates are separate obligations. -/
theorem cost_arithmetic (hw : ∀ t ⊆ s, 0 ≤ w t) (hc : ChainBound s w E) :
    grossBound s.card (rankMass s w) E - E ≤ coefficient s.card * E := by
  have each (d : ℕ) (hd : d ∈ Ico 1 s.card) :
      (∑ j ∈ Ico d s.card,
        min (rankMass s w d) ((s.card.choose j : ℝ) * E /
          ((s.card - d).choose (j - d) : ℝ))) ≤
      rankMass s w d + ((s.card.choose d : ℝ) *
        ∑ j ∈ Ico (d + 1) s.card, (j.choose d : ℝ)⁻¹) * E := by
    rw [sum_eq_sum_Ico_succ_bot (mem_Ico.mp hd).2, mul_sum, sum_mul]
    refine add_le_add (min_le_left _ _) (sum_le_sum fun j hj => ?_)
    obtain ⟨hdj, hjr⟩ := mem_Ico.mp hj
    rw [cap_identity (Nat.le_of_succ_le hdj) hjr.le E, div_eq_mul_inv]
    exact (min_le_right _ _).trans_eq (by ring)
  have h := sum_le_sum each
  rw [sum_add_distrib, ← sum_mul] at h
  have hdiag := diagonal_bound hw hc
  unfold grossBound coefficient
  rw [add_mul, sub_mul, one_mul]
  linarith

private theorem inverse_step {a k : ℕ} (h : a ≤ k) :
    (a : ℝ) * ((k + 1).choose (a + 1) : ℝ)⁻¹ =
      ((a : ℝ) + 1) / (k.choose a : ℝ) - ((a : ℝ) + 1) / ((k + 1).choose a : ℝ) := by
  have hp : 0 < ((k + 1).choose (a + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.succ_le_succ h))
  have h₁ : 0 < (k.choose a : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have h₂ : 0 < ((k + 1).choose a : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le h))
  have first : ((a : ℝ) + 1) / (k.choose a : ℝ) =
      ((k : ℝ) + 1) / ((k + 1).choose (a + 1) : ℝ) := by
    rw [div_eq_div_iff h₁.ne' hp.ne', mul_comm]
    exact_mod_cast (Nat.succ_mul_choose_eq k a).symm
  have second : ((a : ℝ) + 1) / ((k + 1).choose a : ℝ) =
      ((k : ℝ) + 1 - a) / ((k + 1).choose (a + 1) : ℝ) := by
    rw [div_eq_div_iff h₂.ne' hp.ne', mul_comm, mul_comm ((k : ℝ) + 1 - a),
      ← Nat.cast_add_one, ← Nat.cast_add_one, ← Nat.cast_sub (Nat.le_succ_of_le h)]
    exact_mod_cast Nat.choose_succ_right_eq (k + 1) a
  rw [first, second]
  ring

/-- Retain the terminal correction in the inverse-binomial sum. This identity
also holds at d = 1, where it gives zero on both sides and cannot be divided. -/
theorem inverse_choose_telescope {d r : ℕ} (hd : 1 ≤ d) (hr : d < r) :
    ((d : ℝ) - 1) * (∑ j ∈ Ico (d + 1) r, (j.choose d : ℝ)⁻¹) =
      1 - (d : ℝ) / ((r - 1).choose (d - 1) : ℝ) := by
  obtain _ | a := d
  · omega
  simp only [Nat.succ_eq_add_one, Nat.cast_add_one, add_sub_cancel_right, Nat.add_sub_cancel]
  have h : a + 1 + 1 ≤ r := hr
  clear hr
  induction r, h using Nat.le_induction with
  | base =>
    have hn : (a : ℝ) + 1 ≠ 0 := by positivity
    simp [Nat.choose_succ_self_right, hn]
  | succ r h ih =>
    rw [sum_Ico_succ_top h, mul_add, ih, Nat.add_sub_cancel]
    have hstep := inverse_step (show a ≤ r - 1 by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ r by omega)] at hstep
    rw [hstep]
    ring

theorem inverse_choose_le {d r : ℕ} (hd : 2 ≤ d) (hr : d < r) :
    ∑ j ∈ Ico (d + 1) r, (j.choose d : ℝ)⁻¹ ≤ 1 / ((d : ℝ) - 1) := by
  have hp : 1 < (d : ℝ) := Nat.one_lt_cast.mpr hd
  rw [le_div_iff (sub_pos.mpr hp), mul_comm, inverse_choose_telescope (by omega) hr]
  exact sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Summing over d = 0 through r is important for the exact identity. -/
theorem choose_div_succ_sum (r : ℕ) :
    ∑ d ∈ range (r + 1), (r.choose d : ℝ) / ((d : ℝ) + 1) =
      ((2 : ℝ) ^ (r + 1) - 1) / ((r : ℝ) + 1) := by
  have each (d : ℕ) (_ : d ∈ range (r + 1)) :
      (r.choose d : ℝ) / ((d : ℝ) + 1) =
        ((r + 1).choose (d + 1) : ℝ) / ((r : ℝ) + 1) := by
    rw [div_eq_div_iff (by positivity) (by positivity), mul_comm]
    exact_mod_cast Nat.succ_mul_choose_eq r d
  rw [sum_congr rfl each, ← sum_div]
  have h := Nat.sum_range_choose (r + 1)
  rw [sum_range_succ', Nat.choose_zero_right] at h
  congr 1
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

/-- Explicit finite remainder bound. The d = 1 term is harmonic. -/
theorem coefficient_le {r : ℕ} (hr : 2 ≤ r) :
    coefficient r ≤ (r.choose (r / 2) : ℝ) - 1 +
      ((r : ℝ) * (∑ j ∈ Ico 2 r, (j : ℝ)⁻¹) +
        3 * (((2 : ℝ) ^ (r + 1) - 1) / ((r : ℝ) + 1))) := by
  have small (d : ℕ) (hd : d ∈ Ico 2 r) :
      (r.choose d : ℝ) * (∑ j ∈ Ico (d + 1) r, (j.choose d : ℝ)⁻¹) ≤
        3 * ((r.choose d : ℝ) / ((d : ℝ) + 1)) := by
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hd
    have htwo : (2 : ℝ) ≤ d := by exact_mod_cast hlo
    have cmp : 1 / ((d : ℝ) - 1) ≤ 3 / ((d : ℝ) + 1) := by
      rw [div_le_div_iff (by linarith) (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left ((inverse_choose_le hlo hhi).trans cmp)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have sub : Ico 2 r ⊆ range (r + 1) :=
    fun d hd => mem_range.mpr (Nat.lt_succ_of_lt (mem_Ico.mp hd).2)
  rw [coefficient, sum_eq_sum_Ico_succ_bot (show 1 < r from hr), ← choose_div_succ_sum]
  simp only [Nat.choose_one_right]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  rw [mul_sum]
  exact (sum_le_sum small).trans (sum_le_sum_of_subset_of_nonneg sub fun d _ _ => by positivity)

end Cost

#print axioms sum_lubell_erase
#print axioms weighted_lym
#print axioms mark_eq
#print axioms mark_congr
#print axioms mark_spec
#print axioms exists_local_marking
#print axioms mark_eq_nonempty
#print axioms eq13
#print axioms stopMass_partition
#print axioms mark_agree
#print axioms fraction_agree
#print axioms fraction_spec
#print axioms adaptive_marking
#print axioms twoAddress_covers
#print axioms overlap_forced
#print axioms no_local_exact
#print axioms cap_identity
#print axioms cost_arithmetic
#print axioms inverse_choose_telescope
#print axioms choose_div_succ_sum
#print axioms coefficient_le

end PrivateRead.LubellMass
