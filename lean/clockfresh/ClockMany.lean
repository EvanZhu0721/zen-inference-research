import Mathlib.Topology.Instances.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace ClockMany
open scoped Classical

/-!
A path is the entire run on erasures. The independent clock chooses a point
on this path. A row-dependent completion is a coupling from these stopped
prefixes to the prescribed leaf law. We derive its capacity test below.
-/

class PrefixOrder (V : Type) [PartialOrder V] : Prop where
  chain : ∀ {u v z : V}, u ≤ z → v ≤ z → u ≤ v ∨ v ≤ u

variable {A B V : Type} [Fintype A] [Fintype B] [PartialOrder V]

def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma flag_yes {p : Prop} (h : p) : flag p = 1 := if_pos h
@[simp] lemma flag_no {p : Prop} (h : ¬p) : flag p = 0 := if_neg h
lemma flag_nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> simp
lemma flag_le (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> simp
lemma flag_mono {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag_yes hp, flag_yes (h hp)]
  · rw [flag_no hp]; exact flag_nn _

def avg (w f : A → ℝ) : ℝ := ∑ a, w a * f a

lemma avg_mono {w f g : A → ℝ} (hw : ∀ a, 0 ≤ w a) (h : ∀ a, f a ≤ g a) :
    avg w f ≤ avg w g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hw a)

lemma avg_le_total {w f : A → ℝ} (hw : ∀ a, 0 ≤ w a) (h : ∀ a, f a ≤ 1) :
    avg w f ≤ ∑ a, w a :=
  sum_le_sum fun a _ => mul_le_of_le_one_right (hw a) (h a)

def cone (s : A → V) (u : V) (a : A) := flag (u ≤ s a)

def Coupled (s : A → V) (t : B → V) (w : A → ℝ) (y : B → ℝ) : Prop :=
  ∃ r : A → B → ℝ, (∀ a b, 0 ≤ r a b) ∧ (∀ a b, 0 < r a b → s a ≤ t b) ∧
    (∀ a, ∑ b, r a b = w a) ∧ (∀ b, ∑ a, r a b = y b)

theorem Coupled.dominates {s : A → V} {t : B → V} {w : A → ℝ} {y : B → ℝ}
    (h : Coupled s t w y) (u : V) : avg w (cone s u) ≤ avg y (cone t u) := by
  obtain ⟨r, hn, hs, ha, hb⟩ := h
  unfold avg
  simp_rw [← ha, ← hb, sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun b _ => sum_le_sum fun a _ => ?_
  rcases (hn a b).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (flag_mono fun hu => le_trans hu (hs a b hp)) hp.le

private def takeOut (w : A → ℝ) (a : A) (d : ℝ) (i : A) :=
  w i - if a = i then d else 0

private lemma takeOut_nn {w : A → ℝ} {a : A} {d : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hd : d ≤ w a) (i : A) : 0 ≤ takeOut w a d i := by
  unfold takeOut
  split
  · subst i; exact sub_nonneg.mpr hd
  · simpa using hw i

private lemma takeOut_sum (w : A → ℝ) (a : A) (d : ℝ) :
    ∑ i, takeOut w a d i = (∑ i, w i) - d := by
  simp [takeOut, sum_sub_distrib]

private lemma takeOut_avg (w f : A → ℝ) (a : A) (d : ℝ) :
    avg (takeOut w a d) f = avg w f - d * f a := by
  simp [avg, takeOut, sub_mul, ite_mul, sum_sub_distrib]

private def live (w : A → ℝ) := univ.filter fun i => 0 < w i

private lemma live_takeOut (w : A → ℝ) (a : A) {d : ℝ} (hd : 0 ≤ d) :
    live (takeOut w a d) ⊆ live w := by
  intro i hi
  have h := (mem_filter.mp hi).2
  unfold takeOut at h
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le h
    (sub_le_self _ (ite_nonneg hd le_rfl))⟩

private lemma live_lt {w : A → ℝ} {a : A} (ha : 0 < w a) :
    (live (takeOut w a (w a))).card < (live w).card := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (live_takeOut w a ha.le)).mpr ⟨a, ?_, ?_⟩
  · simp [live, ha]
  · simp [live, takeOut]

private lemma put_back {s : A → V} {t : B → V} {w : A → ℝ} {y : B → ℝ}
    {a : A} {b : B} {d : ℝ} (hd : 0 ≤ d) (hab : s a ≤ t b)
    (h : Coupled s t (takeOut w a d) (takeOut y b d)) : Coupled s t w y := by
  obtain ⟨r, hn, hs, ha, hb⟩ := h
  refine ⟨fun i j => r i j + if a = i then (if b = j then d else 0) else 0,
    fun i j => add_nonneg (hn i j) (ite_nonneg (ite_nonneg hd le_rfl) le_rfl), ?_, ?_, ?_⟩
  · intro i j hp
    by_cases hi : a = i
    · subst i
      by_cases hj : b = j
      · subst j; exact hab
      · exact hs _ _ (by simpa [hj] using hp)
    · exact hs _ _ (by simpa [hi] using hp)
  · intro i
    by_cases hi : a = i <;> simp [sum_add_distrib, ha, takeOut, hi]
  · intro j
    simp [sum_add_distrib, hb, takeOut]


/-- Removing a matched pair preserves every cone inequality. If only the
target belongs to a cone, maximality makes its remaining source mass zero. -/
private lemma residual {s : A → V} {t : B → V} {w : A → ℝ} {y : B → ℝ}
    {a : A} {b : B} {d : ℝ} [PrefixOrder V] (hw : ∀ i, 0 ≤ w i)
    (hy : ∀ j, 0 ≤ y j) (hd : d ≤ y b) (hab : s a ≤ t b)
    (hm : ∀ i, 0 < w i → s a ≤ s i → s a = s i)
    (hc : ∀ u, avg w (cone s u) ≤ avg y (cone t u)) (u : V) :
    avg (takeOut w a d) (cone s u) ≤ avg (takeOut y b d) (cone t u) := by
  by_cases h : u ≤ s a
  · rw [takeOut_avg, takeOut_avg]
    simpa only [cone, flag_yes h, flag_yes (h.trans hab)] using
      sub_le_sub_right (hc u) (d * 1)
  by_cases k : u ≤ t b
  · have hu := (PrefixOrder.chain hab k).resolve_right h
    have hz : avg (takeOut w a d) (cone s u) = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases hi : u ≤ s i
      · have h0 : ¬0 < w i := fun hp => h (by rw [hm i hp (hu.trans hi)]; exact hi)
        have hne : a ≠ i := by rintro rfl; exact h hi
        simp [takeOut, hne, (le_of_not_gt h0).antisymm (hw i)]
      · simp [cone, hi]
    rw [hz]
    exact sum_nonneg fun i _ => mul_nonneg (takeOut_nn hy hd i) (flag_nn _)
  · rw [takeOut_avg, takeOut_avg]
    simpa [cone, h, k] using hc u

/-- Finite ordered transport, including repeated source and target nodes.
Match a deepest live source to some live descendant and exhaust one atom. -/
theorem couple_of_cones [PrefixOrder V] (s : A → V) (t : B → V)
    (w : A → ℝ) (y : B → ℝ) (hw : ∀ i, 0 ≤ w i) (hy : ∀ j, 0 ≤ y j)
    (ht : (∑ i, w i) = ∑ j, y j)
    (hc : ∀ u, avg w (cone s u) ≤ avg y (cone t u)) : Coupled s t w y := by
  suffices ∀ n : ℕ, ∀ (w : A → ℝ) (y : B → ℝ),
      (live w).card + (live y).card ≤ n →
      (∀ i, 0 ≤ w i) → (∀ j, 0 ≤ y j) → (∑ i, w i) = ∑ j, y j →
      (∀ u, avg w (cone s u) ≤ avg y (cone t u)) → Coupled s t w y from
    this _ w y le_rfl hw hy ht hc
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w y hn hw hy ht hc
    by_cases hex : {i | 0 < w i}.Nonempty
    · obtain ⟨a, ha, hm⟩ := Set.Finite.exists_maximal_wrt s _ (Set.toFinite _) hex
      change 0 < w a at ha
      have hp : 0 < avg y (cone t (s a)) := by
        apply lt_of_lt_of_le _ (hc _)
        have h1 := single_le_sum (s := univ) (f := fun i => w i * cone s (s a) i)
          (fun i _ => mul_nonneg (hw i) (flag_nn _)) (mem_univ a)
        exact lt_of_lt_of_le (by simpa [cone] using ha) h1
      have hmatch : ∃ b, 0 < y b ∧ s a ≤ t b := by
        by_contra h
        apply hp.not_le
        refine sum_nonpos fun b _ => ?_
        by_cases k : s a ≤ t b
        · have h0 : y b ≤ 0 := le_of_not_gt fun h' => h ⟨b, h', k⟩
          simpa [cone, k] using h0
        · simp [cone, k]
      obtain ⟨b, hb, hab⟩ := hmatch
      let d := min (w a) (y b)
      have hd := (lt_min ha hb).le
      have hl : (live (takeOut w a d)).card + (live (takeOut y b d)).card < n := by
        apply lt_of_lt_of_le _ hn
        rcases le_total (w a) (y b) with hab' | hab'
        · apply add_lt_add_of_lt_of_le _ (card_le_card (live_takeOut y b hd))
          rw [show d = w a from min_eq_left hab']
          exact live_lt ha
        · apply add_lt_add_of_le_of_lt (card_le_card (live_takeOut w a hd))
          rw [show d = y b from min_eq_right hab']
          exact live_lt hb
      exact put_back hd hab (ih _ hl _ _ le_rfl (takeOut_nn hw (min_le_left _ _))
        (takeOut_nn hy (min_le_right _ _)) (by rw [takeOut_sum, takeOut_sum, ht])
        (residual hw hy (min_le_right _ _) hab hm hc))
    · have hz : ∀ i, w i = 0 := fun i => (le_of_not_gt fun h : 0 < w i => hex ⟨i, h⟩).antisymm (hw i)
      have hy0 : ∀ j, y j = 0 := by
        intro j
        apply le_antisymm _ (hy j)
        have h1 := single_le_sum (fun i _ => hy i) (mem_univ j)
        simpa [← ht, hz] using h1
      exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => (lt_irrefl _ h).elim,
        by simp [hz], by simp [hy0]⟩


/-! ## Clock, exact completion, and the projected constraints -/

structure Law (w : A → ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

variable {T I : Type} [Fintype T] [LinearOrder T] [OrderTop T]
  [Fintype V] [OrderBot V] [Fintype I] [Nonempty I]

/-- Mass at t means disclosure immediately after t, including fallback
after the last date. The remaining mass sees the row before any output. -/
structure Clock (T : Type) [Fintype T] where
  p : T → ℝ
  nn : ∀ t, 0 ≤ p t
  bound : (∑ t, p t) ≤ 1

def Clock.start (c : Clock T) := ∑ t, c.p t
def Clock.last (c : Clock T) [OrderTop T] := c.p ⊤
def Clock.survive (c : Clock T) (k : T) := avg c.p fun t => flag (k ≤ t)

lemma Clock.last_le (c : Clock T) : c.last ≤ c.start :=
  single_le_sum (fun i _ => c.nn i) (mem_univ _)

lemma Clock.start_nn (c : Clock T) : 0 ≤ c.start :=
  sum_nonneg fun i _ => c.nn i

/-- Rows live on all nodes with zero weight at nonterminal nodes. -/
structure Rows (I V : Type) [Fintype V] [PartialOrder V] where
  P : I → V → ℝ
  law : ∀ i, Law (P i)
  terminal : ∀ i v, 0 < P i v → IsMax v

def Rows.mass (R : Rows I V) (i : I) (u : V) := avg (R.P i) (cone id u)
def Rows.cap (R : Rows I V) (u : V) := univ.inf' univ_nonempty fun i => R.mass i u
def Rows.common (R : Rows I V) (v : V) := univ.inf' univ_nonempty fun i => R.P i v
def Rows.C (R : Rows I V) := ∑ v, R.common v

lemma Rows.common_nn (R : Rows I V) (v : V) : 0 ≤ R.common v :=
  le_inf' _ _ fun i _ => (R.law i).nn v

lemma Rows.common_le (R : Rows I V) (i : I) (v : V) : R.common v ≤ R.P i v :=
  inf'_le _ (mem_univ i)

lemma Rows.common_terminal (R : Rows I V) {v : V} (h : 0 < R.common v) : IsMax v :=
  R.terminal (Classical.arbitrary I) v (lt_of_lt_of_le h (R.common_le _ v))

lemma Rows.common_cone (R : Rows I V) (u : V) : avg R.common (cone id u) ≤ R.cap u :=
  le_inf' _ _ fun i _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_right (R.common_le i v) (flag_nn _)

lemma Rows.leaf_cap (R : Rows I V) {v : V} (hv : IsMax v) : R.cap v = R.common v := by
  have h : ∀ i, R.mass i v = R.P i v := by
    intro i
    unfold mass avg
    rw [sum_eq_single v]
    · simp [cone]
    · intro u _ hne
      have hnu : ¬ v ≤ u := fun h => hne (le_antisymm (hv h) h)
      simp [cone, hnu]
    · simp
  simp [cap, common, h]

abbrev Path (T V : Type) [LinearOrder T] [PartialOrder V] :=
  {f : T → V // Monotone f}

def reach (k : T) (u : V) (b : Path T V) := cone (fun q : Path T V => q.val k) u b
def a (w : Path T V → ℝ) (k : T) (u : V) := avg w (reach k u)
def charge (c : Clock T) (u : V) (b : Path T V) :=
  avg c.p (fun k => reach k u b)
def spent (c : Clock T) (w : Path T V → ℝ) (u : V) := avg w (charge c u)

theorem spent_eq (c : Clock T) (w : Path T V → ℝ) (u : V) :
    spent c w u = ∑ k, c.p k * a w k u := by
  unfold spent charge a avg
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun b _ => mul_left_comm _ _ _

def atom (c : Clock T) (w : Path T V → ℝ) (z : Option T × Path T V) : ℝ :=
  (match z.1 with | none => 1 - c.start | some k => c.p k) * w z.2

def stop (z : Option T × Path T V) : V :=
  match z.1 with | none => ⊥ | some k => z.2.val k

lemma atom_law (c : Clock T) {w : Path T V → ℝ} (hw : Law w) : Law (atom c w) := by
  constructor
  · rintro ⟨_ | k, b⟩
    · exact mul_nonneg (sub_nonneg.mpr c.bound) (hw.nn b)
    · exact mul_nonneg (c.nn k) (hw.nn b)
  · rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp [atom, ← mul_sum, hw.total, Clock.start]

lemma atom_cone (c : Clock T) (w : Path T V → ℝ) {u : V} (hu : u ≠ ⊥) :
    avg (atom c w) (cone stop u) = spent c w u := by
  rw [spent_eq]
  have hn : ¬ u ≤ ⊥ := fun h => hu (le_antisymm h bot_le)
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp [atom, cone, stop, hn, a, avg, reach, mul_sum, mul_assoc]

/-- A single blind path distribution and one joint extension per row.
The joint law includes both the independent clock atom and the blind path. -/
def Exact (R : Rows I V) (c : Clock T) (w : Path T V → ℝ) : Prop :=
  Law w ∧ ∀ i, Coupled stop id (atom c w) (R.P i)

def Fits (R : Rows I V) (c : Clock T) (w : Path T V → ℝ) : Prop :=
  Law w ∧ ∀ u, u ≠ ⊥ → spent c w u ≤ R.cap u

theorem exact_iff [PrefixOrder V] (R : Rows I V) (c : Clock T) (w : Path T V → ℝ) :
    Exact R c w ↔ Fits R c w := by
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun u hu => le_inf' _ _ fun i _ => ?_⟩
    rw [← atom_cone c w hu]
    exact (h i).dominates u
  · rintro ⟨hw, h⟩
    have hl := atom_law c hw
    refine ⟨hw, fun i => couple_of_cones _ _ _ _ hl.nn (R.law i).nn
      (hl.total.trans (R.law i).total.symm) ?_⟩
    intro u
    by_cases hu : u = ⊥
    · subst u
      simp [avg, cone, hl.total, (R.law i).total]
    · rw [atom_cone c w hu]
      exact (h u hu).trans (inf'_le (fun j => R.mass j u) (mem_univ i))


/-! ## Eager delivery and deadlines -/

/-- A cut may include the root. Uniqueness is only used to identify
its crossing probability with the sum of its prefix probabilities. -/
structure Cut (V : Type) [PartialOrder V] where
  nodes : Finset V
  once : ∀ v, IsMax v → ∃! u, u ∈ nodes ∧ u ≤ v

def crossed (F : Cut V) (k : T) (b : Path T V) :=
  flag (∃ u ∈ F.nodes, u ≤ b.val k)

lemma crossed_leaf {v : V} (hv : IsMax v) (F : Cut V) :
    ∃ u ∈ F.nodes, u ≤ v := (F.once v hv).exists

lemma crossed_eq (F : Cut V) (k : T) (b : Path T V) :
    crossed F k b = ∑ u ∈ F.nodes, reach k u b := by
  let S : Set V := {v | b.val k ≤ v}
  obtain ⟨v, hv, hm⟩ := Set.Finite.exists_maximal_wrt id S (Set.toFinite _)
    ⟨b.val k, le_rfl⟩
  change b.val k ≤ v at hv
  have hv' : IsMax v := fun z hz => (hm z (hv.trans hz) hz).ge
  obtain ⟨u, ⟨hu, _⟩, huni⟩ := F.once v hv'
  have heq : ∀ z ∈ F.nodes, z ≤ b.val k → z = u :=
    fun z hz h => huni z ⟨hz, h.trans hv⟩
  rw [sum_eq_single u]
  · have hiff : (∃ z ∈ F.nodes, z ≤ b.val k) ↔ u ≤ b.val k := by
      constructor
      · rintro ⟨z, hz, h⟩
        rwa [← heq z hz h]
      · exact fun h => ⟨u, hu, h⟩
    simp only [crossed, hiff, reach, cone]
  · exact fun z hz hne => flag_no fun h => hne (heq z hz h)
  · exact fun h => (h hu).elim

theorem cut_sum (w : Path T V → ℝ) (F : Cut V) (k : T) :
    avg w (crossed F k) = ∑ u ∈ F.nodes, a w k u := by
  unfold a avg
  simp_rw [crossed_eq, mul_sum]
  rw [sum_comm]

/-- On disclosure by k the eager sampler has reached every cut. -/
def eager (k : T) (f : Path T V → ℝ) (z : Option T × Path T V) : ℝ :=
  match z.1 with
  | none => 1
  | some t => if k ≤ t then f z.2 else 1

def delivered (c : Clock T) (w : Path T V → ℝ) (k : T) (f : Path T V → ℝ) :=
  1 - c.survive k + c.survive k * avg w f

theorem eager_eq (c : Clock T) {w : Path T V → ℝ} (hw : Law w)
    (k : T) (f : Path T V → ℝ) :
    avg (atom c w) (eager k f) = delivered c w k f := by
  have h : ∀ t, (∑ b, atom c w (some t, b) * eager k f (some t, b)) =
      c.p t - c.p t * flag (k ≤ t) + c.p t * flag (k ≤ t) * avg w f := by
    intro t
    by_cases ht : k ≤ t
    · simp [atom, eager, ht, avg, mul_assoc, ← mul_sum]
    · simp [atom, eager, ht, ← mul_sum, hw.total]
  rw [avg, Fintype.sum_prod_type, Fintype.sum_option]
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  simp only [atom, eager, mul_one, ← mul_sum, hw.total, delivered, Clock.survive,
    Clock.start, avg]
  ring

structure Deadline (T V : Type) [PartialOrder V] where
  date : T
  cut : Cut V
  lower : ℝ

def Meets (c : Clock T) (Q : Set (Deadline T V)) (w : Path T V → ℝ) : Prop :=
  ∀ q ∈ Q, q.lower ≤ delivered c w q.date (crossed q.cut q.date)

def done (b : Path T V) := flag (IsMax (b.val ⊤))
def finish (w : Path T V → ℝ) := avg w done
def late (c : Clock T) (w : Path T V → ℝ) := c.last * (1 - finish w)

lemma finish_le {w : Path T V → ℝ} (hw : Law w) : finish w ≤ 1 :=
  (avg_le_total hw.nn (fun b => flag_le (IsMax (b.val ⊤)))).trans hw.total.le

lemma late_eq (c : Clock T) {w : Path T V → ℝ} (hw : Law w) :
    late c w = 1 - avg (atom c w) (eager ⊤ done) := by
  have hs : c.survive ⊤ = c.last := by
    unfold Clock.survive avg
    rw [sum_eq_single ⊤]
    · simp [Clock.last]
    · intro t _ h
      simp [show ¬ ⊤ ≤ t from fun h' => h (le_antisymm le_top h')]
    · simp
  rw [eager_eq c hw, delivered, hs, late, finish]
  ring

def feasible (R : Rows I V) (c : Clock T) (Q : Set (Deadline T V)) :=
  {w | Fits R c w ∧ Meets c Q w}

def costs (R : Rows I V) (c : Clock T) (Q : Set (Deadline T V)) : Set ℝ :=
  {h | ∃ w, Exact R c w ∧ Meets c Q w ∧ h = late c w}

private lemma closed_all {X : Type} {J : Sort*} [TopologicalSpace X] {p : J → X → Prop}
    (h : ∀ j, IsClosed {x | p j x}) : IsClosed {x | ∀ j, p j x} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

lemma continuous_avg (f : A → ℝ) : Continuous (fun w => avg w f) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const

theorem feasible_compact (R : Rows I V) (c : Clock T) (Q : Set (Deadline T V)) :
    IsCompact (feasible R c Q) := by
  have hl : IsClosed {w : Path T V → ℝ | Law w} := by
    have he : {w : Path T V → ℝ | Law w} =
        {w | ∀ i, 0 ≤ w i} ∩ {w | ∑ i, w i = 1} := by
      ext w
      exact ⟨fun h => ⟨h.nn, h.total⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [he]
    exact (closed_all fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)
  have hf : IsClosed (feasible R c Q) := by
    apply IsClosed.inter
    · apply IsClosed.inter hl
      exact closed_all fun u => closed_all fun _ =>
        isClosed_le (continuous_avg (charge c u)) continuous_const
    · exact closed_all fun q => closed_all fun _ =>
        isClosed_le continuous_const (continuous_const.add
          (continuous_const.mul (continuous_avg (crossed q.cut q.date))))
  apply (isCompact_Icc (a := (0 : Path T V → ℝ)) (b := 1)).of_isClosed_subset hf
  intro w hw
  have hlw := hw.1.1
  exact ⟨hlw.nn, fun b =>
    (single_le_sum (fun i _ => hlw.nn i) (mem_univ b)).trans hlw.total.le⟩


/-! ## Exchange at a tight ancestor -/

private def move (w : A → ℝ) (b z : A) (d : ℝ) (i : A) :=
  takeOut w b d i + if z = i then d else 0

private lemma move_law {w : A → ℝ} (hw : Law w) {b : A} (z : A) {d : ℝ}
    (hd : 0 ≤ d) (hb : d ≤ w b) : Law (move w b z d) := by
  constructor
  · exact fun i => add_nonneg (takeOut_nn hw.nn hb i) (ite_nonneg hd le_rfl)
  · simp [move, sum_add_distrib, takeOut_sum, hw.total]

private lemma move_avg (w f : A → ℝ) (b z : A) (d : ℝ) :
    avg (move w b z d) f = avg w f - d * f b + d * f z := by
  rw [← takeOut_avg]
  simp [avg, move, add_mul, sum_add_distrib, ite_mul]

private lemma move_ge (w f : A → ℝ) {b z : A} {d : ℝ} (hd : 0 ≤ d)
    (h : f b ≤ f z) : avg w f ≤ avg (move w b z d) f := by
  rw [move_avg]
  linarith only [mul_le_mul_of_nonneg_left h hd]

/-- Replace the suffix beginning with the first visit to u, even when
the old path traverses several edges at that very date. -/
def jump [PrefixOrder V] (b : Path T V) {u v : V}
    (hb : u ≤ b.val ⊤) (hu : u ≤ v) : Path T V :=
  ⟨fun k => if u ≤ b.val k then v else b.val k, by
    intro i j hij
    dsimp only
    by_cases hi : u ≤ b.val i
    · rw [if_pos hi, if_pos (hi.trans (b.property hij))]
    · rw [if_neg hi]
      split
      · exact ((PrefixOrder.chain (b.property (show i ≤ ⊤ from le_top)) hb).resolve_right hi).trans hu
      · exact b.property hij⟩

lemma jump_crossed [PrefixOrder V] (b : Path T V) {u v : V}
    (hb : u ≤ b.val ⊤) (hu : u ≤ v) (hv : IsMax v) (F : Cut V) (k : T) :
    crossed F k b ≤ crossed F k (jump b hb hu) := by
  apply flag_mono
  intro h
  change ∃ x ∈ F.nodes, x ≤ if u ≤ b.val k then v else b.val k
  split
  · exact crossed_leaf hv F
  · exact h

lemma jump_charge [PrefixOrder V] (c : Clock T) (b : Path T V) {u v : V}
    (hb : u ≤ b.val ⊤) (hu : u ≤ v) {x : V} (hx : ¬(u < x ∧ x ≤ v)) :
    charge c x (jump b hb hu) ≤ charge c x b := by
  refine avg_mono c.nn fun k => flag_mono ?_
  change x ≤ (if u ≤ b.val k then v else b.val k) → x ≤ b.val k
  split
  · rename_i hk
    intro hxv
    rcases PrefixOrder.chain hu hxv with h | h
    · by_cases he : u = x
      · rwa [← he]
      · exact (hx ⟨lt_of_le_of_ne h he, hxv⟩).elim
    · exact h.trans hk
  · exact id

private lemma room (s : Finset V) (f : V → ℝ) (h : ∀ x ∈ s, 0 < f x)
    {m : ℝ} (hm : 0 < m) : ∃ d : ℝ, 0 < d ∧ d ≤ m ∧ ∀ x ∈ s, d ≤ f x := by
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx, hmin⟩ := exists_min_image s f hs
    exact ⟨min m (f x), lt_min hm (h x hx), min_le_left _ _,
      fun i hi => (min_le_right _ _).trans (hmin i hi)⟩
  · exact ⟨m, hm, le_rfl, fun i hi => (hs ⟨i, hi⟩).elim⟩

def locked (R : Rows I V) (c : Clock T) (w : Path T V → ℝ) (u : V) :=
  u = ⊥ ∨ spent c w u = R.cap u

def cleared (w : Path T V → ℝ) (u : V) :=
  ∀ b : Path T V, 0 < w b → u ≤ b.val ⊤ → IsMax (b.val ⊤)

variable {R : Rows I V} {c : Clock T} {Q : Set (Deadline T V)} {w : Path T V → ℝ}

/-- A feasible exchange is possible on any unfinished positive atom
whenever all strict descendants on the chosen suffix have slack. -/
theorem exchange [PrefixOrder V] (hw : w ∈ feasible R c Q) {u v : V}
    (hu : u ≤ v) (hv : IsMax v) (hs : ∀ x, u < x → x ≤ v → ¬locked R c w x)
    (bad : ¬cleared w u) : ∃ w' ∈ feasible R c Q, finish w < finish w' := by
  unfold cleared at bad
  push_neg at bad
  obtain ⟨b, hp, hb, hn⟩ := bad
  let z := jump b hb hu
  let s := univ.filter fun x => u < x ∧ x ≤ v
  have hslack : ∀ x ∈ s, 0 < R.cap x - spent c w x := by
    intro x hx
    obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
    have h := hs x h1 h2
    exact sub_pos.mpr (lt_of_le_of_ne (hw.1.2 x (fun h' => h (.inl h')))
      (fun h' => h (.inr h')))
  obtain ⟨d, hd, hdb, hd'⟩ := room s _ hslack hp
  refine ⟨move w b z d, ⟨⟨move_law hw.1.1 z hd.le hdb, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [spent, move_avg]
    have hcap : avg w (charge c x) ≤ R.cap x := hw.1.2 x hx
    by_cases h : u < x ∧ x ≤ v
    · have h₁ := hd' x (mem_filter.mpr ⟨mem_univ _, h⟩)
      unfold spent at h₁
      have h₂ : 0 ≤ charge c x b :=
        sum_nonneg fun k _ => mul_nonneg (c.nn k) (flag_nn _)
      have h₃ : charge c x z ≤ 1 :=
        (avg_le_total c.nn (fun k => flag_le (x ≤ z.val k))).trans c.bound
      linarith only [h₁, mul_nonneg hd.le h₂, mul_le_of_le_one_right hd.le h₃]
    · have hz : charge c x z ≤ charge c x b := jump_charge c b hb hu h
      linarith only [hcap, mul_le_mul_of_nonneg_left hz hd.le]
  · intro q hq
    have he : 0 ≤ c.survive q.date :=
      sum_nonneg fun k _ => mul_nonneg (c.nn k) (flag_nn _)
    exact (hw.2 q hq).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (move_ge w _ hd.le (jump_crossed b hb hu hv q.cut q.date)) he) _)
  · have hz : z.val ⊤ = v := if_pos hb
    have hb' : done b = 0 := flag_no hn
    have hz' : done z = 1 := flag_yes (by rw [hz]; exact hv)
    unfold finish
    rw [move_avg, hb', hz']
    linarith only [hd]

/-- Every leaf has a tight ancestor with no unfinished visitors. -/
theorem tight_cover [PrefixOrder V] (hw : w ∈ feasible R c Q)
    (hm : IsMaxOn finish (feasible R c Q) w) (v : V) (hv : IsMax v) :
    ∃ u, u ≤ v ∧ locked R c w u ∧ cleared w u := by
  let S := {u | u ≤ v ∧ locked R c w u}
  obtain ⟨u, ⟨hu, hl⟩, hm'⟩ := Set.Finite.exists_maximal_wrt id S (Set.toFinite _)
    ⟨⊥, bot_le, Or.inl rfl⟩
  refine ⟨u, hu, hl, ?_⟩
  by_contra h
  obtain ⟨w', hw', hg⟩ := exchange hw hu hv
    (fun x hx hxv hx' => hx.ne (hm' x ⟨hxv, hx'⟩ hx.le)) h
  exact hg.not_le (hm hw')


/-! ## Counting the outermost tight cones -/

def frontier (P : V → Prop) :=
  univ.filter fun u => P u ∧ ∀ z, P z → z ≤ u → u = z

lemma frontier_mem {P : V → Prop} {u : V} (h : u ∈ frontier P) :
    P u ∧ ∀ z, P z → z ≤ u → u = z := (mem_filter.mp h).2

lemma frontier_covers {P : V → Prop} {v : V} (h : ∃ u, u ≤ v ∧ P u) :
    ∃ u ∈ frontier P, u ≤ v := by
  let S := {u | u ≤ v ∧ P u}
  obtain ⟨u, ⟨hu, hp⟩, hmin⟩ := Set.Finite.exists_minimal_wrt id S (Set.toFinite _) h
  exact ⟨u, mem_filter.mpr ⟨mem_univ _, hp, fun z hz hzu =>
    hmin z ⟨hzu.trans hu, hz⟩ hzu⟩, hu⟩

lemma frontier_unique [PrefixOrder V] {P : V → Prop} {u z v : V}
    (hu : u ∈ frontier P) (hz : z ∈ frontier P) (h₁ : u ≤ v) (h₂ : z ≤ v) : z = u := by
  rcases PrefixOrder.chain h₁ h₂ with h | h
  · exact (frontier_mem hz).2 u (frontier_mem hu).1 h
  · exact ((frontier_mem hu).2 z (frontier_mem hz).1 h).symm

lemma common_covered (R : Rows I V) {P : V → Prop}
    (h : ∀ v, IsMax v → ∃ u, u ≤ v ∧ P u) :
    R.C ≤ ∑ u ∈ frontier P, R.cap u := by
  refine le_trans ?_ (sum_le_sum fun u _ => R.common_cone u)
  unfold Rows.C avg
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  by_cases hp : 0 < R.common v
  · obtain ⟨u, hu, huv⟩ := frontier_covers (h v (R.common_terminal hp))
    refine le_trans ?_ (single_le_sum (fun i _ => mul_nonneg (R.common_nn v)
      (flag_nn (i ≤ id v))) hu)
    simp [huv]
  · exact (le_of_not_gt hp).trans (sum_nonneg fun i _ =>
      mul_nonneg (R.common_nn v) (flag_nn _))

lemma frontier_load [PrefixOrder V] {P : V → Prop} (hw : Law w)
    (h : ∀ u, P u → cleared w u) :
    (∑ u ∈ frontier P, a w ⊤ u) ≤ finish w := by
  unfold a finish avg
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  by_cases hp : 0 < w b
  · by_cases hx : ∃ u ∈ frontier P, u ≤ b.val ⊤
    · obtain ⟨u, hu, hb⟩ := hx
      have hm := h u (frontier_mem hu).1 b hp hb
      rw [sum_eq_single u]
      · simp [done, reach, cone, hb, hm]
      · intro z hz hne
        have h' : ¬ z ≤ b.val ⊤ := fun he => hne (frontier_unique hu hz hb he)
        simp [reach, cone, h']
      · exact fun h' => (h' hu).elim
    · have hz : ∀ u ∈ frontier P, w b * reach ⊤ u b = 0 := by
        intro u hu
        have h' : ¬ u ≤ b.val ⊤ := fun he => hx ⟨u, hu, he⟩
        simp [reach, cone, h']
      rw [sum_eq_zero hz]
      exact mul_nonneg hp.le (flag_nn _)
  · simp [(le_of_not_gt hp).antisymm (hw.nn b)]

lemma a_mono (hw : Law w) {j k : T} (hjk : j ≤ k) (u : V) : a w j u ≤ a w k u :=
  avg_mono hw.nn fun b => flag_mono fun hu => le_trans hu (b.property hjk)

lemma spent_le (c : Clock T) (hw : Law w) (u : V) :
    spent c w u ≤ c.start * a w ⊤ u := by
  rw [spent_eq, Clock.start, sum_mul]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (a_mono hw le_top u) (c.nn k)

/-- The exchange bound before converting to late cost. No division by
the initial survival is needed, including at zero survival. -/
theorem completion_bound [PrefixOrder V] (hw : w ∈ feasible R c Q)
    (hm : IsMaxOn finish (feasible R c Q) w) :
    min c.start R.C ≤ c.start * finish w := by
  by_cases hr : cleared w ⊥
  · have hf : finish w = 1 := by
      refine Eq.trans ?_ hw.1.1.total
      refine sum_congr rfl fun b _ => ?_
      rcases (hw.1.1.nn b).eq_or_lt with h | h
      · simp [← h]
      · simp [done, hr b h bot_le]
    rw [hf, mul_one]
    exact min_le_left _ _
  · let P := fun u => locked R c w u ∧ cleared w u
    have h : ∀ u ∈ frontier P, R.cap u ≤ c.start * a w ⊤ u := by
      intro u hu
      have h' : P u := (frontier_mem hu).1
      rcases h'.1 with he | he
      · subst u; exact (hr h'.2).elim
      · rw [← he]
        exact spent_le c hw.1.1 u
    calc
      min c.start R.C ≤ R.C := min_le_right _ _
      _ ≤ ∑ u ∈ frontier P, R.cap u := common_covered R (tight_cover hw hm)
      _ ≤ ∑ u ∈ frontier P, c.start * a w ⊤ u := sum_le_sum h
      _ = c.start * ∑ u ∈ frontier P, a w ⊤ u := (mul_sum _ _ _).symm
      _ ≤ c.start * finish w := mul_le_mul_of_nonneg_left
        (frontier_load hw.1.1 (fun _ hu => hu.2)) c.start_nn

/-- A completed blind leaf must be paid for at least at the last rate. -/
lemma leaf_lower (hw : Fits R c w) {v : V} (hv : IsMax v) :
    c.last * a w ⊤ v ≤ R.common v := by
  rw [← R.leaf_cap hv]
  by_cases h : v = ⊥
  · subst v
    have h1 : R.cap ⊥ = 1 := by
      obtain ⟨i, _, he⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset I).Nonempty)
        (fun i => R.mass i ⊥)
      rw [Rows.cap, he]
      simp [Rows.mass, avg, cone, (R.law i).total]
    rw [h1]
    have ha : a w ⊤ ⊥ = 1 := by simp [a, avg, reach, cone, hw.1.total]
    rw [ha, mul_one]
    exact c.last_le.trans c.bound
  · apply le_trans _ (hw.2 v h)
    rw [spent_eq]
    exact single_le_sum (f := fun k => c.p k * a w k v) (fun k _ => mul_nonneg (c.nn k)
      (sum_nonneg fun b _ => mul_nonneg (hw.1.nn b) (flag_nn _))) (mem_univ ⊤)

theorem baseline_lower (hw : Fits R c w) : max 0 (c.last - R.C) ≤ late c w := by
  have h : c.last * finish w ≤ R.C := by
    let s := univ.filter (fun v : V => IsMax v)
    calc
      c.last * finish w ≤ c.last * ∑ v ∈ s, a w ⊤ v := by
        refine mul_le_mul_of_nonneg_left ?_ (c.nn ⊤)
        unfold a finish avg
        rw [sum_comm]
        refine sum_le_sum fun b _ => ?_
        have hn : ∀ v ∈ s, 0 ≤ w b * reach ⊤ v b :=
          fun _ _ => mul_nonneg (hw.1.nn b) (flag_nn _)
        by_cases hb : IsMax (b.val ⊤)
        · refine le_trans ?_ (single_le_sum hn (mem_filter.mpr ⟨mem_univ _, hb⟩))
          simp [done, hb, reach, cone]
        · simpa [done, hb] using sum_nonneg hn
      _ ≤ ∑ v ∈ s, R.common v := by
        rw [mul_sum]
        exact sum_le_sum fun v hv => leaf_lower hw (mem_filter.mp hv).2
      _ ≤ R.C := sum_le_univ_sum_of_nonneg R.common_nn
  exact max_le (mul_nonneg (c.nn ⊤) (sub_nonneg.mpr (finish_le hw.1)))
    (by unfold late; linarith only [h])


/-! ## The attained optimum and the quarter bound -/

theorem optimal_path [PrefixOrder V] (hne : (costs R c Q).Nonempty) :
    ∃ w ∈ feasible R c Q, IsLeast (costs R c Q) (late c w) ∧
      min c.start R.C ≤ c.start * finish w := by
  obtain ⟨_, b, hb, hq, _⟩ := hne
  obtain ⟨w, hw, hm⟩ := (feasible_compact R c Q).exists_isMaxOn
    ⟨b, (exact_iff R c b).mp hb, hq⟩ (continuous_avg done).continuousOn
  change IsMaxOn finish (feasible R c Q) w at hm
  refine ⟨w, hw, ⟨⟨w, (exact_iff R c w).mpr hw.1, hw.2, rfl⟩, ?_⟩, completion_bound hw hm⟩
  rintro _ ⟨w', hw', hq', rfl⟩
  have hf : finish w' ≤ finish w := hm (show w' ∈ feasible R c Q from
    ⟨(exact_iff R c w').mp hw', hq'⟩)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hf 1) (c.nn ⊤)

private lemma rate_bound {s e C f : ℝ} (he : 0 ≤ e) (hes : e ≤ s)
    (hc : 0 ≤ C) (hf : min s C ≤ s * f) :
    e * (1 - f) ≤ e * (1 - min 1 (C / s)) ∧
    e * (1 - f) - max 0 (e - C) ≤ e * (1 - e / s) ∧
    e * (1 - e / s) ≤ s / 4 := by
  rcases (he.trans hes).eq_or_lt with hs | hs
  · have he' : e = 0 := le_antisymm (hes.trans hs.ge) he
    simp [he', ← hs, hc]
  have h₁ : min 1 (C / s) ≤ f := by
    rcases le_total s C with h | h
    · rw [min_eq_left h] at hf
      exact (min_le_left _ _).trans ((mul_le_mul_left hs).mp (by simpa using hf))
    · rw [min_eq_right h] at hf
      exact (min_le_right _ _).trans ((div_le_iff hs).mpr (by rwa [mul_comm]))
  refine ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ 1) he, ?_, ?_⟩
  · rcases le_total e C with h | h
    · have h₂ : e / s ≤ f := le_trans
        (le_min ((div_le_iff hs).mpr (by simpa using hes)) (div_le_div_of_nonneg_right h hs.le)) h₁
      exact (sub_le_self _ (le_max_left _ _)).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ 1) he)
    · have h₂ : C / s ≤ f := le_trans
        (le_min ((div_le_iff hs).mpr (by simpa using h.trans hes)) le_rfl) h₁
      have h₃ : e / s ≤ 1 := (div_le_iff hs).mpr (by simpa using hes)
      have h₄ := mul_le_of_le_one_right (sub_nonneg.mpr h) h₃
      have h₅ := mul_le_mul_of_nonneg_left h₂ he
      rw [← mul_div_assoc] at h₄ h₅
      rw [sub_mul, sub_div, mul_comm C e] at h₄
      rw [mul_sub e 1 (e / s), mul_one, ← mul_div_assoc]
      linarith only [h₄, h₅, le_max_right (0 : ℝ) (e - C)]
  · rw [mul_sub, mul_one, ← mul_div_assoc]
    have h : e - s / 4 ≤ e * e / s := (le_div_iff hs).mpr
      (by linarith only [sq_nonneg (s - 2 * e)])
    linarith only [h]

/-- Theorem 2. Quotas can use unrelated cuts at unrelated dates.
The inequalities remain valid with Lean's total division when start = 0. -/
theorem many_cuts [PrefixOrder V] (hne : (costs R c Q).Nonempty) :
    ∃ H, IsLeast (costs R c Q) H ∧ max 0 (c.last - R.C) ≤ H ∧
      H ≤ c.last * (1 - min 1 (R.C / c.start)) ∧
      H - max 0 (c.last - R.C) ≤ c.last * (1 - c.last / c.start) ∧
      c.last * (1 - c.last / c.start) ≤ c.start / 4 ∧ c.start / 4 ≤ 1 / 4 := by
  obtain ⟨w, hw, hm, hf⟩ := optimal_path hne
  have hc : 0 ≤ R.C := sum_nonneg fun i _ => R.common_nn i
  obtain ⟨h₁, h₂, h₃⟩ := rate_bound (e := c.last) (c.nn ⊤) c.last_le hc hf
  exact ⟨_, hm, baseline_lower hw.1, h₁, h₂, h₃,
    div_le_div_of_nonneg_right c.bound (by norm_num)⟩


/-! ## No quotas. Delaying a blind run until the last date -/

def push (g : A → B) (w : A → ℝ) (b : B) := ∑ i, if g i = b then w i else 0

lemma push_avg (g : A → B) (w : A → ℝ) (f : B → ℝ) :
    avg (push g w) f = avg w (fun i => f (g i)) := by
  unfold avg push
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma push_law (g : A → B) {w : A → ℝ} (hw : Law w) : Law (push g w) := by
  constructor
  · exact fun _ => sum_nonneg fun i _ => ite_nonneg (hw.nn i) le_rfl
  · unfold push
    rw [sum_comm]
    simp [hw.total]

def lastOnly (c : Clock T) : Clock T where
  p k := if ⊤ = k then c.last else 0
  nn _ := ite_nonneg (c.nn ⊤) le_rfl
  bound := by simpa using c.last_le.trans c.bound

lemma only_start (c : Clock T) : (lastOnly c).start = c.last := by
  simp [Clock.start, lastOnly]

lemma only_last (c : Clock T) : (lastOnly c).last = c.last := by
  simp [Clock.last, lastOnly]

/-- Keep all private choices, but deliver only at the final date. -/
def defer (b : Path T V) : Path T V :=
  ⟨fun k => if k = ⊤ then b.val ⊤ else ⊥, by
    intro i j hij
    by_cases hi : i = ⊤
    · have hj := top_le_iff.mp (hi ▸ hij : ⊤ ≤ j)
      simp [hi, hj]
    · simp [hi]⟩

lemma defer_fits (h : Fits R (lastOnly c) w) : Fits R c (push defer w) := by
  refine ⟨push_law _ h.1, fun u hu => ?_⟩
  have eq : ∀ b : Path T V, charge c u (defer b) = charge (lastOnly c) u b := by
    intro b
    have hn : ¬u ≤ ⊥ := fun h' => hu (le_antisymm h' bot_le)
    unfold charge avg
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k = ⊤
    · subst k; simp [defer, reach, cone, lastOnly, Clock.last]
    · simp [defer, reach, cone, hk, hn, lastOnly, Ne.symm hk]
  rw [spent, push_avg]
  simp_rw [eq]
  exact h.2 u hu

lemma defer_late (c : Clock T) (w : Path T V → ℝ) :
    late c (push defer w) = late (lastOnly c) w := by
  simp [late, only_last, finish, push_avg, done, defer]
  exact Or.inl rfl

theorem empty_feasible [PrefixOrder V] (R : Rows I V) (c : Clock T) :
    (costs R c ∅).Nonempty := by
  let b : Path T V := ⟨fun _ => ⊥, monotone_const⟩
  let w : Path T V → ℝ := fun i => if b = i then 1 else 0
  have h : Fits R c w := by
    refine ⟨⟨fun _ => ite_nonneg zero_le_one le_rfl, by simp [w]⟩, fun u hu => ?_⟩
    have hn : ¬u ≤ ⊥ := fun h' => hu (le_antisymm h' bot_le)
    have he : spent c w u = 0 := by
      simp [spent, avg, w, ite_mul, charge, b, reach, cone, hn]
    rw [he]
    exact le_inf' _ _ fun i _ => sum_nonneg fun v _ =>
      mul_nonneg ((R.law i).nn v) (flag_nn _)
  exact ⟨_, w, (exact_iff R c w).mpr h, by simp [Meets], rfl⟩

theorem baseline [PrefixOrder V] (R : Rows I V) (c : Clock T) :
    IsLeast (costs R c ∅) (max 0 (c.last - R.C)) := by
  obtain ⟨w, hw, _, hf⟩ := optimal_path (empty_feasible R (lastOnly c))
  have hd := defer_fits hw.1
  constructor
  · refine ⟨_, (exact_iff _ _ _).mpr hd, by simp [Meets], le_antisymm (baseline_lower hd) ?_⟩
    rw [only_start] at hf
    rw [defer_late, late, only_last, mul_sub, mul_one]
    rcases le_total c.last R.C with h | h
    · rw [min_eq_left h] at hf
      exact (sub_nonpos.mpr hf).trans (le_max_left _ _)
    · rw [min_eq_right h] at hf
      exact (sub_le_sub_left hf _).trans (le_max_right _ _)
  · rintro _ ⟨w', hw', _, rfl⟩
    exact baseline_lower ((exact_iff R c w').mp hw')

theorem extra_quarter [PrefixOrder V] (hne : (costs R c Q).Nonempty) :
    ∃ H H₀, IsLeast (costs R c Q) H ∧ IsLeast (costs R c ∅) H₀ ∧
      0 ≤ H - H₀ ∧ H - H₀ ≤ c.start / 4 ∧ c.start / 4 ≤ 1 / 4 := by
  obtain ⟨H, hH, hl, _, hg, hs, hb⟩ := many_cuts hne
  exact ⟨H, _, hH, baseline R c, sub_nonneg.mpr hl, hg.trans hs, hb⟩


/-! ## Sharpness. A short answer and two incompatible long answers -/

namespace Sharp

inductive Node where
  | root | short | long | left | right
  deriving DecidableEq
open Node

instance : Fintype Node where
  elems := {root, short, long, left, right}
  complete := by intro x; cases x <;> simp

lemma all_nodes : (univ : Finset Node) = {root, short, long, left, right} := rfl

private def below (x y : Node) :=
  x = root ∨ x = y ∨ (x = long ∧ (y = left ∨ y = right))

instance : PartialOrder Node where
  le := below
  le_refl _ := Or.inr (Or.inl rfl)
  le_trans := by
    intro x y z h k
    rcases h with rfl | rfl | ⟨rfl, rfl | rfl⟩
    · exact .inl rfl
    · exact k
    · cases z <;> simp_all [below]
    · cases z <;> simp_all [below]
  le_antisymm := by intro x y; cases x <;> cases y <;> simp [below]

instance : OrderBot Node where
  bot := root
  bot_le _ := Or.inl rfl

instance : PrefixOrder Node where
  chain := by
    intro x y z h k
    change below x z at h
    change below y z at k
    change below x y ∨ below y x
    rcases h with rfl | rfl | ⟨rfl, hz⟩
    · exact .inl (.inl rfl)
    · exact .inr k
    · rcases k with rfl | rfl | ⟨rfl, _⟩
      · exact .inr (.inl rfl)
      · exact .inl (.inr (.inr ⟨rfl, hz⟩))
      · exact .inl (.inr (.inl rfl))

lemma ord (x y : Node) : x ≤ y ↔
    x = root ∨ x = y ∨ (x = long ∧ (y = left ∨ y = right)) := Iff.rfl

lemma leaves (x : Node) : IsMax x ↔ x = short ∨ x = left ∨ x = right := by
  constructor
  · intro h
    cases x
    · exact False.elim (by have := h (show root ≤ short from bot_le); simp [ord] at this)
    · simp
    · exact False.elim (by have := h (show long ≤ left by simp [ord]); simp [ord] at this)
    · simp
    · simp
  · rintro (rfl | rfl | rfl) y hy <;> simp_all [ord]

def rows : Rows Bool Node where
  P i v := if v = short ∨ v = (if i then right else left) then 1/2 else 0
  law := by
    intro i
    constructor
    · intro v; exact ite_nonneg (by norm_num) le_rfl
    · cases i <;> norm_num [all_nodes]
  terminal := by
    intro i v
    cases i <;> cases v <;> norm_num [leaves]

def clock : Clock Bool where
  p _ := 1/2
  nn _ := by norm_num
  bound := by norm_num [Fintype.sum_bool]

def firstCut : Cut Node where
  nodes := {short, long}
  once := by
    intro v hv
    rcases (leaves v).mp hv with rfl | rfl | rfl
    · exact ⟨short, by simp, by intro x; cases x <;> simp [ord]⟩
    · exact ⟨long, by simp [ord], by intro x; cases x <;> simp [ord]⟩
    · exact ⟨long, by simp [ord], by intro x; cases x <;> simp [ord]⟩

def quota : Deadline Bool Node := ⟨false, firstCut, 1⟩

private def promise (i : Bool) : Path Bool Node :=
  ⟨fun _ => if i then short else long, monotone_const⟩

lemma attainable : (costs rows clock {quota}).Nonempty := by
  let w := push promise clock.p
  have h : Fits rows clock w := by
    refine ⟨push_law _ ⟨clock.nn, by norm_num [clock, Fintype.sum_bool]⟩, fun u _ => ?_⟩
    dsimp only [spent, w]
    rw [push_avg]
    refine le_inf' _ _ fun i _ => ?_
    cases u <;> cases i <;>
      norm_num [Rows.mass, rows, avg, clock, promise, Fintype.sum_bool, charge, reach,
        all_nodes, cone, ord, flag]
  refine ⟨_, w, (exact_iff _ _ _).mpr h, ?_, rfl⟩
  intro q hq
  obtain rfl := Set.mem_singleton_iff.mp hq
  dsimp only [delivered, w]
  rw [push_avg]
  norm_num [quota, firstCut, Clock.survive, clock, avg, Fintype.sum_bool, crossed,
    promise, ord, flag]

lemma half_short : rows.common short = 1/2 := by
  obtain ⟨i, _, he⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset Bool).Nonempty)
    (fun i => rows.P i short)
  rw [Rows.common, he]
  simp [rows]

lemma enough_common : 1/2 ≤ rows.C := by
  rw [← half_short]
  exact single_le_sum (fun i _ => rows.common_nn i) (mem_univ _)

lemma start_one : clock.start = 1 := by norm_num [Clock.start, clock, Fintype.sum_bool]
lemma last_half : clock.last = 1/2 := rfl


private lemma short_only {w : Path Bool Node → ℝ} (hw : Fits rows clock w)
    (b : Path Bool Node) (hb : 0 < w b) (ht : IsMax (b.val ⊤)) : b.val ⊤ = short := by
  have h₁ : w b ≤ a w ⊤ (b.val ⊤) := by
    apply le_trans _ (single_le_sum (f := fun i => w i * reach ⊤ (b.val ⊤) i)
      (fun i _ => mul_nonneg (hw.1.nn i) (flag_nn _)) (mem_univ b))
    simp [reach, cone]
  have h₂ := lt_of_lt_of_le
    (mul_pos (show 0 < clock.last by rw [last_half]; norm_num) (hb.trans_le h₁))
    (leaf_lower hw ht)
  rcases (leaves _).mp ht with he | he | he
  · exact he
  · have := h₂.trans_le (rows.common_le true _)
    rw [he] at this
    simp [rows] at this
  · have := h₂.trans_le (rows.common_le false _)
    rw [he] at this
    simp [rows] at this

private lemma path_bound {w : Path Bool Node → ℝ} (hw : Fits rows clock w)
    (b : Path Bool Node) :
    w b * done b + w b * crossed firstCut false b ≤ w b + w b * charge clock short b := by
  rcases (hw.1.nn b).eq_or_lt with he | hp
  · simp [← he]
  have hc : 0 ≤ charge clock short b :=
    sum_nonneg (s := univ) (f := fun k => clock.p k * reach k short b)
      fun k _ => mul_nonneg (clock.nn k) (flag_nn _)
  have h₁ : crossed firstCut false b ≤ 1 := flag_le _
  have h₂ : done b ≤ 1 := flag_le _
  by_cases ht : IsMax (b.val ⊤)
  · by_cases hf : ∃ u ∈ firstCut.nodes, u ≤ b.val false
    · have hs : b.val ⊤ = short := short_only hw b hp ht
      have he : b.val true = short := hs
      have h₃ := b.property (show false ≤ true from bot_le)
      obtain ⟨u, hu, huf⟩ := hf
      have h₄ := huf.trans (h₃.trans he.le)
      have hu' : u = short := by
        simp [firstCut] at hu
        rcases hu with h | rfl
        · exact h
        · simp [ord] at h₄
      have h₅ : b.val false = short := le_antisymm (h₃.trans he.le) (hu' ▸ huf)
      have h₆ : charge clock short b = 1 := by
        norm_num [charge, clock, avg, Fintype.sum_bool, reach, cone, he, h₅]
      rw [h₆]
      linarith only [mul_le_of_le_one_right hp.le h₁, mul_le_of_le_one_right hp.le h₂]
    · have hz : crossed firstCut false b = 0 := flag_no hf
      rw [hz]
      linarith only [mul_nonneg hp.le hc, mul_le_of_le_one_right hp.le h₂]
  · have hz : done b = 0 := flag_no ht
    rw [hz]
    linarith only [mul_nonneg hp.le hc, mul_le_of_le_one_right hp.le h₁]

theorem lower {H : ℝ} (h : H ∈ costs rows clock {quota}) : 1/4 ≤ H := by
  obtain ⟨w, he, hq, rfl⟩ := h
  have hw := (exact_iff _ _ _).mp he
  have h₁ := sum_le_sum (s := univ) fun b _ => path_bound hw b
  rw [sum_add_distrib, sum_add_distrib, hw.1.total] at h₁
  change finish w + avg w (crossed firstCut false) ≤ 1 + spent clock w short at h₁
  have h₂ := hw.2 short (show short ≠ root by simp)
  rw [rows.leaf_cap ((leaves short).mpr (.inl rfl)), half_short] at h₂
  have h₃ := hq quota (Set.mem_singleton _)
  have hs : clock.survive false = 1 := by
    norm_num [Clock.survive, clock, avg, Fintype.sum_bool, flag]
  change 1 ≤ delivered clock w false (crossed firstCut false) at h₃
  rw [delivered, hs] at h₃
  rw [late, last_half]
  linarith only [h₁, h₂, h₃]

/-- Both optima for actual rows, clock, cut and quota, with feasibility. -/
theorem sharp : IsLeast (costs rows clock ∅) 0 ∧ IsLeast (costs rows clock {quota}) (1/4) := by
  have h₀ := baseline rows clock
  rw [last_half, max_eq_left (sub_nonpos.mpr enough_common)] at h₀
  obtain ⟨H, B, hH, hB, _, hg, _⟩ := extra_quarter attainable
  rw [hB.unique h₀, start_one] at hg
  have he : H = 1/4 := le_antisymm (by simpa using hg) (lower hH.1)
  exact ⟨h₀, he ▸ hH⟩

end Sharp


/-! ## Recovering a blind path law from a prefix table

An edge is a cover in the prefix order. The local residual at a node is
exactly the probability of stopping there at that date.
-/

def edge (u v : V) := u < v ∧ ∀ y, u ≤ y → y < v → u = y

def node (f : V → ℝ) (u : V) := f u - ∑ v, if edge u v then f v else 0

private lemma parent_sum [PrefixOrder V] (f : V → ℝ) (u v : V) :
    (∑ y, (if edge y v then f v else 0) * cone id u y) =
      if u < v then f v else 0 := by
  by_cases h : u < v
  · rw [if_pos h]
    let S := {y | u ≤ y ∧ y < v}
    obtain ⟨z, ⟨hz, hzv⟩, hm⟩ :=
      Set.Finite.exists_maximal_wrt id S (Set.toFinite _) ⟨u, le_rfl, h⟩
    have he : edge z v := ⟨hzv, fun y hy hyv => hm y ⟨hz.trans hy, hyv⟩ hy⟩
    rw [sum_eq_single z]
    · simp [he, cone, hz]
    · intro y _ hne
      have hn : ¬edge y v := by
        intro hy
        rcases PrefixOrder.chain hy.1.le hzv.le with h' | h'
        · exact hne (hy.2 z h' hzv)
        · exact hne (he.2 y h' hy.1).symm
      simp [hn]
    · simp
  · rw [if_neg h]
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : edge y v
    · have hn : ¬u ≤ y := fun h' => h (lt_of_le_of_lt h' hy.1)
      simp [cone, hn]
    · simp [hy]

theorem node_recovery [PrefixOrder V] (f : V → ℝ) (u : V) :
    avg (node f) (cone id u) = f u := by
  unfold avg node
  simp_rw [sub_mul, sum_mul]
  rw [sum_sub_distrib, sum_comm (f := fun y v =>
    (if edge y v then f v else 0) * cone id u y)]
  simp_rw [parent_sum]
  rw [← sum_sub_distrib, sum_eq_single u]
  · simp [cone]
  · intro y _ hy
    by_cases h : u ≤ y
    · simp [cone, h, lt_of_le_of_ne h (Ne.symm hy)]
    · simp [cone, h, show ¬u < y from fun h' => h h'.le]
  · simp

lemma node_law [PrefixOrder V] {f : V → ℝ} (h : f ⊥ = 1)
    (hn : ∀ u, 0 ≤ node f u) : Law (node f) := by
  exact ⟨hn, by simpa [avg, cone, h] using node_recovery f ⊥⟩

private lemma children_le [PrefixOrder V] (u x : V) :
    (∑ v, if edge u v then flag (v ≤ x) else 0) ≤ flag (u ≤ x) := by
  by_cases h : ∃ v, edge u v ∧ v ≤ x
  · obtain ⟨v, he, hv⟩ := h
    rw [sum_eq_single v]
    · simp [he, hv, he.1.le.trans hv]
    · intro z _ hne
      by_cases hz : edge u z
      · have hn : ¬z ≤ x := by
          intro hzx
          rcases PrefixOrder.chain hzx hv with h' | h'
          · exact hz.1.ne (he.2 z hz.1.le (lt_of_le_of_ne h' hne))
          · exact he.1.ne (hz.2 v he.1.le (lt_of_le_of_ne h' (Ne.symm hne)))
        simp [hn]
      · simp [hz]
    · simp
  · apply le_trans _ (flag_nn _)
    refine sum_nonpos fun v _ => ?_
    by_cases he : edge u v
    · simp [show ¬ v ≤ x from fun h' => h ⟨v, he, h'⟩]
    · simp [he]

lemma node_nonneg [PrefixOrder V] (hw : Law w) (k : T) (u : V) :
    0 ≤ node (a w k) u := by
  apply sub_nonneg.mpr
  have he : ∀ v, (if edge u v then a w k v else 0) =
      ∑ b, w b * (if edge u v then reach k v b else 0) := by
    intro v
    by_cases h : edge u v <;> simp [h, a, avg]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (children_le u (b.val k)) (hw.nn b)


private def extendAt (j : T) (b : Path T V) (v : V) : Path T V :=
  ⟨fun t => if t ≤ j then b.val t else if b.val j ≤ v then v else b.val j, by
    intro i k hik
    dsimp only
    by_cases hk : k ≤ j
    · rw [if_pos hk, if_pos (hik.trans hk)]
      exact b.property hik
    · rw [if_neg hk]
      by_cases hi : i ≤ j
      · rw [if_pos hi]
        split
        · exact (b.property hi).trans (by assumption)
        · exact b.property hi
      · rw [if_neg hi]⟩

private lemma propagate {j k : T} (hjk : j < k) {y : V → ℝ}
    (hw : Law w) (hc : Coupled (fun b : Path T V => b.val j) id w y) :
    ∃ w' : Path T V → ℝ, Law w' ∧
      (∀ i, i ≤ j → ∀ u, a w' i u = a w i u) ∧
      (∀ u, a w' k u = avg y (cone id u)) := by
  obtain ⟨r, hn, hs, hb, hv⟩ := hc
  let m : Path T V × V → ℝ := fun z => r z.1 z.2
  let g := fun z : Path T V × V => extendAt j z.1 z.2
  have hl : Law m := by
    refine ⟨fun _ => hn _ _, ?_⟩
    rw [Fintype.sum_prod_type]
    simp [m, hb, hw.total]
  refine ⟨push g m, push_law _ hl, ?_, ?_⟩
  · intro i hi u
    rw [a, push_avg, avg, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    simp [m, g, reach, cone, extendAt, hi, ← sum_mul, hb]
  · intro u
    rw [a, push_avg, avg, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← hv, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rcases (hn b v).eq_or_lt with hz | hp
    · simp [m, ← hz]
    · have he : b.val j ≤ v := hs b v hp
      simp [m, g, reach, cone, extendAt, hjk.not_le, he]

/-- There is one joint law on monotone runs, even at dates of zero
survival. At each insertion we couple entire histories to the next node. -/
theorem realize [PrefixOrder V] (F : T → V → ℝ)
    (hr : ∀ k, F k ⊥ = 1) (hn : ∀ k u, 0 ≤ node (F k) u)
    (hm : ∀ j k, j ≤ k → ∀ u, F j u ≤ F k u) :
    ∃ w : Path T V → ℝ, Law w ∧ ∀ k u, a w k u = F k u := by
  let flat := fun v : V => (⟨fun _ => v, monotone_const⟩ : Path T V)
  have hl (k : T) : Law (node (F k)) := node_law (hr k) (hn k)
  suffices ∀ s : Finset T, ∃ w : Path T V → ℝ, Law w ∧
      ∀ k ∈ s, ∀ u, a w k u = F k u by
    obtain ⟨w, hw, he⟩ := this univ
    exact ⟨w, hw, fun k => he k (mem_univ k)⟩
  intro s
  induction s using Finset.induction_on_max with
  | h0 => exact ⟨_, push_law flat (hl ⊤), by simp⟩
  | step k s hk ih =>
    by_cases hs : s.Nonempty
    · let j := s.max' hs
      have hj : j ∈ s := s.max'_mem hs
      obtain ⟨w, hw, he⟩ := ih
      have hc : Coupled (fun b : Path T V => b.val j) id w (node (F k)) := by
        apply couple_of_cones _ _ _ _ hw.nn (hl k).nn (hw.total.trans (hl k).total.symm)
        intro u
        change a w j u ≤ _
        rw [he j hj u, node_recovery]
        exact hm j k (hk j hj).le u
      obtain ⟨w', hw', he', hnew⟩ := propagate (hk j hj) hw hc
      refine ⟨w', hw', fun i hi u => ?_⟩
      rcases mem_insert.mp hi with rfl | hi
      · exact (hnew u).trans (node_recovery _ _)
      · exact (he' i (le_max' _ _ hi) u).trans (he i hi u)
    · refine ⟨_, push_law flat (hl k), fun i hi u => ?_⟩
      have hik := (mem_insert.mp hi).resolve_right (fun h => hs ⟨i, h⟩)
      subst i
      rw [a, push_avg]
      exact node_recovery _ _

/-- A check using only the supplied prefix table. -/
def TableOK (R : Rows I V) (c : Clock T) (Q : Set (Deadline T V))
    (F : T → V → ℝ) : Prop :=
  (∀ k, F k ⊥ = 1) ∧ (∀ k u, 0 ≤ node (F k) u) ∧
  (∀ j k, j ≤ k → ∀ u, F j u ≤ F k u) ∧
  (∀ u, u ≠ ⊥ → (∑ k, c.p k * F k u) ≤ R.cap u) ∧
  (∀ q ∈ Q, q.lower ≤ 1 - c.survive q.date +
    c.survive q.date * ∑ u ∈ q.cut.nodes, F q.date u)

/-- Theorem 1, including simultaneous lower quotas. The root is handled
separately. Nonnegativity follows from the node residuals and recovery. -/
theorem table_iff [PrefixOrder V] (R : Rows I V) (c : Clock T)
    (Q : Set (Deadline T V)) (F : T → V → ℝ) :
    TableOK R c Q F ↔ ∃ w, Exact R c w ∧ Meets c Q w ∧ a w = F := by
  constructor
  · rintro ⟨hr, hn, hm, hc, hq⟩
    obtain ⟨w, hw, he⟩ := realize F hr hn hm
    have ha : a w = F := funext fun k => funext (he k)
    refine ⟨w, (exact_iff _ _ _).mpr ⟨hw, ?_⟩, ?_, ha⟩
    · intro u hu
      rw [spent_eq, ha]
      exact hc u hu
    · intro q h
      rw [delivered, cut_sum, ha]
      exact hq q h
  · rintro ⟨w, he, hq, rfl⟩
    refine ⟨fun k => ?_, node_nonneg he.1, fun _ _ hjk => a_mono he.1 hjk, ?_, ?_⟩
    · simp [a, avg, reach, cone, he.1.total]
    · intro u hu
      rw [← spent_eq]
      exact ((exact_iff R c w).mp he).2 u hu
    · intro q h
      rw [← cut_sum]
      exact hq q h


/-- A clock charge can be written with the survival weight at first
crossing. The hypothesis says d is the cumulative table's increment. -/
theorem survival_weights (c : Clock T) (F d : T → ℝ)
    (h : ∀ k, F k = ∑ j, d j * flag (j ≤ k)) :
    (∑ k, c.p k * F k) = ∑ j, c.survive j * d j := by
  simp_rw [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Clock.survive, avg, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  ring

def first (u : V) (k : T) (b : Path T V) :=
  flag (u ≤ b.val k ∧ ∀ j, j < k → ¬ u ≤ b.val j)

lemma first_sum (u : V) (k : T) (b : Path T V) :
    reach k u b = ∑ j, first u j b * flag (j ≤ k) := by
  by_cases h : u ≤ b.val k
  · let s := univ.filter fun j => u ≤ b.val j
    have hk : k ∈ s := mem_filter.mpr ⟨mem_univ _, h⟩
    let j := s.min' ⟨k, hk⟩
    have hj : j ∈ s := min'_mem _ _
    have hmin : ∀ t, u ≤ b.val t → j ≤ t :=
      fun t ht => min'_le s t (mem_filter.mpr ⟨mem_univ _, ht⟩)
    have he : u ≤ b.val j := (mem_filter.mp hj).2
    have hf : first u j b = 1 :=
      flag_yes ⟨he, fun t ht hu => ht.not_le (hmin t hu)⟩
    rw [sum_eq_single j]
    · simp [reach, cone, h, hf, hmin k h]
    · intro t _ ht
      have hz : first u t b = 0 := flag_no fun hp =>
        hp.2 j (lt_of_le_of_ne (hmin t hp.1) (Ne.symm ht)) he
      simp [hz]
    · simp
  · rw [show reach k u b = 0 from flag_no h]
    symm
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j ≤ k
    · have hz : first u j b = 0 := flag_no fun hp => h (hp.1.trans (b.property hj))
      simp [hz]
    · simp [hj]

theorem cumulative_first (w : Path T V → ℝ) (u : V) (k : T) :
    a w k u = ∑ j, avg w (first u j) * flag (j ≤ k) := by
  unfold a avg
  simp_rw [first_sum, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem spent_first (c : Clock T) (w : Path T V → ℝ) (u : V) :
    spent c w u = ∑ j, c.survive j * avg w (first u j) := by
  rw [spent_eq]
  exact survival_weights c _ _ (cumulative_first w u)

/-- Read the cost directly off the last row of the prefix table. -/
def tableLate (c : Clock T) (F : T → V → ℝ) :=
  c.last * (1 - ∑ v ∈ univ.filter (fun v : V => IsMax v), F ⊤ v)

lemma tableLate_eq (c : Clock T) (w : Path T V → ℝ) :
    tableLate c (a w) = late c w := by
  have he : ∀ b : Path T V, (∑ v ∈ univ.filter (fun v : V => IsMax v),
      w b * reach ⊤ v b) = w b * done b := by
    intro b
    rw [sum_filter, sum_eq_single (b.val ⊤)]
    · by_cases hb : IsMax (b.val ⊤) <;> simp [done, reach, cone, hb]
    · intro v _ hne
      by_cases hv : IsMax v
      · have hn : ¬v ≤ b.val ⊤ := fun h => hne (le_antisymm h (hv h))
        simp [reach, cone, hn]
      · simp [hv]
    · simp
  unfold tableLate late finish a avg
  rw [sum_comm]
  simp_rw [he]

theorem table_costs [PrefixOrder V] (R : Rows I V) (c : Clock T)
    (Q : Set (Deadline T V)) :
    costs R c Q = {H | ∃ F, TableOK R c Q F ∧ H = tableLate c F} := by
  ext H
  constructor
  · rintro ⟨w, hw, hq, rfl⟩
    exact ⟨_, (table_iff R c Q (a w)).mpr ⟨w, hw, hq, rfl⟩, (tableLate_eq c w).symm⟩
  · rintro ⟨F, hf, rfl⟩
    obtain ⟨w, hw, hq, rfl⟩ := (table_iff R c Q F).mp hf
    exact ⟨w, hw, hq, tableLate_eq c w⟩


/-! ## Observed runs, including arbitrary delay after disclosure -/

/-- Forgetting both the date and the tape still suffices. The coupling's
row at a stopped node can be normalized once for every positive visit. -/
theorem pooled_iff [PrefixOrder V] (R : Rows I V) (c : Clock T) (w : Path T V → ℝ) :
    Exact R c w ↔ Law w ∧ ∀ i, Coupled id id (push stop (atom c w)) (R.P i) := by
  constructor
  · rintro ⟨hw, h⟩
    have hl := push_law stop (atom_law c hw)
    refine ⟨hw, fun i => couple_of_cones _ _ _ _ hl.nn (R.law i).nn
      (hl.total.trans (R.law i).total.symm) ?_⟩
    intro u
    rw [push_avg]
    exact (h i).dominates u
  · rintro ⟨hw, h⟩
    have hl := atom_law c hw
    refine ⟨hw, fun i => couple_of_cones _ _ _ _ hl.nn (R.law i).nn
      (hl.total.trans (R.law i).total.symm) ?_⟩
    intro u
    have hi := (h i).dominates u
    rw [push_avg] at hi
    exact hi

abbrev Sample (T V : Type) [LinearOrder T] [PartialOrder V] := Option T × Path T V

def blind (z : Sample T V) (k : T) : Prop :=
  match z.1 with | none => False | some j => k ≤ j

/-- D indexes a joint finite law. Its weights may depend on the input.
The clock and erasure tape must retain their common product marginal.
The visible path can continue to wait after learning the row. -/
structure Run (I T V D : Type) [LinearOrder T] [PartialOrder V] where
  mass : I → D → ℝ
  sample : D → Sample T V
  visible : D → Path T V
  answer : D → V

variable {D : Type} [Fintype D]

structure Valid (R : Rows I V) (c : Clock T) (w : Path T V → ℝ) (r : Run I T V D) : Prop where
  law : Law w
  nn : ∀ i d, 0 ≤ r.mass i d
  product : ∀ i, push r.sample (r.mass i) = atom c w
  output : ∀ i, push r.answer (r.mass i) = R.P i
  agree : ∀ i d, 0 < r.mass i d → ∀ k, blind (r.sample d) k →
    (r.visible d).val k = (r.sample d).2.val k
  extendsFinal : ∀ i d, 0 < r.mass i d → (r.visible d).val ⊤ ≤ r.answer d

def observed (r : Run I T V D) (i : I) (f : Path T V → ℝ) :=
  avg (r.mass i) fun d => f (r.visible d)

def onTime (r : Run I T V D) (Q : Set (Deadline T V)) :=
  ∀ i, ∀ q ∈ Q, q.lower ≤ observed r i (crossed q.cut q.date)

variable {r : Run I T V D}

lemma Valid.extendsStop (h : Valid R c w r) (i : I) (d : D) (hp : 0 < r.mass i d) :
    stop (r.sample d) ≤ r.answer d := by
  cases he : (r.sample d).1 with
  | none => simp [stop, he]
  | some j =>
    have hb : blind (r.sample d) j := by simp [blind, he]
    have ha := h.agree i d hp j hb
    simp only [stop, he]
    rw [← ha]
    exact ((r.visible d).property le_top).trans (h.extendsFinal i d hp)

theorem Valid.exact [PrefixOrder V] (h : Valid R c w r) : Exact R c w := by
  have hl := atom_law c h.law
  refine ⟨h.law, fun i => couple_of_cones _ _ _ _ hl.nn (R.law i).nn
    (hl.total.trans (R.law i).total.symm) ?_⟩
  intro u
  rw [← h.product i, ← h.output i, push_avg, push_avg]
  refine sum_le_sum fun d _ => ?_
  rcases (h.nn i d).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (flag_mono fun hu =>
      le_trans hu (h.extendsStop i d hp)) hp.le

lemma eager_at (z : Sample T V) (k : T) (f : Path T V → ℝ) :
    eager k f z = if blind z k then f z.2 else 1 := by
  rcases z with ⟨_ | j, b⟩ <;> simp [eager, blind]

theorem Valid.upper (h : Valid R c w r) (i : I) (k : T) (F : V → ℝ) (hf : ∀ v, F v ≤ 1) :
    observed r i (fun b => F (b.val k)) ≤
      avg (atom c w) (eager k (fun b => F (b.val k))) := by
  rw [← h.product i, push_avg]
  refine sum_le_sum fun d _ => ?_
  rcases (h.nn i d).eq_or_lt with hz | hp
  · simp [← hz]
  · apply mul_le_mul_of_nonneg_left _ hp.le
    dsimp only
    rw [eager_at]
    split
    · rename_i hb
      rw [h.agree i d hp k hb]
    · exact hf _

theorem Valid.project (h : Valid R c w r) (hq : onTime r Q) :
    Meets c Q w ∧ ∀ i, late c w ≤ 1 - observed r i done := by
  constructor
  · intro q hmem
    let i := Classical.arbitrary I
    rw [← eager_eq c h.law]
    exact (hq i q hmem).trans (h.upper i q.date
      (fun v => flag (∃ u ∈ q.cut.nodes, u ≤ v)) (fun _ => flag_le _))
  · intro i
    rw [late_eq c h.law]
    exact sub_le_sub_left (h.upper i ⊤ (fun v => flag (IsMax v)) (fun _ => flag_le _)) _


def prompt (r : Run I T V D) :=
  ∀ i d, 0 < r.mass i d → ∀ k, ¬ blind (r.sample d) k →
    (r.visible d).val k = r.answer d

private def fast (z : Sample T V) (v : V) : Path T V :=
  match z.1 with
  | none => ⟨fun _ => v, monotone_const⟩
  | some j => extendAt j z.2 v

private lemma fast_eq (z : Sample T V) {v : V} (h : stop z ≤ v) (k : T) :
    (fast z v).val k = if blind z k then z.2.val k else v := by
  rcases z with ⟨_ | j, b⟩
  · simp [fast, blind]
  · change b.val j ≤ v at h
    simp [fast, extendAt, blind, h]

private lemma last_blind {z : Sample T V} (hk : blind z ⊤) :
    stop z = z.2.val ⊤ := by
  rcases z with ⟨_ | j, b⟩
  · exact False.elim hk
  · have hj : ⊤ ≤ j := hk
    simp [stop, top_le_iff.mp hj]

theorem realize_prompt (h : Exact R c w) :
    ∃ r : Run I T V (Sample T V × V), Valid R c w r ∧ prompt r := by
  obtain ⟨hw, h⟩ := h
  unfold Coupled at h
  choose m hn hs ha hb using h
  let r : Run I T V (Sample T V × V) :=
    ⟨fun i d => m i d.1 d.2, Prod.fst, fun d => fast d.1 d.2, Prod.snd⟩
  have he (i : I) (d : Sample T V × V) (hp : 0 < r.mass i d) (k : T) :
      (r.visible d).val k =
        if blind (r.sample d) k then (r.sample d).2.val k else r.answer d :=
    fast_eq d.1 (hs i _ _ hp) k
  refine ⟨r, ⟨hw, fun i d => hn i _ _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    funext z
    unfold push
    rw [Fintype.sum_prod_type, sum_comm]
    simp [r, ha]
  · intro i
    funext v
    unfold push
    rw [Fintype.sum_prod_type]
    simp [r, hb]
  · intro i d hp k hk
    rw [he i d hp k, if_pos hk]
  · intro i d hp
    rw [he i d hp]
    split
    · rename_i hk
      have hs' : stop (r.sample d) ≤ r.answer d := hs i _ _ hp
      rwa [last_blind hk] at hs'
    · exact le_rfl
  · intro i d hp k hk
    rw [he i d hp k, if_neg hk]

lemma Valid.answer_terminal (h : Valid R c w r) (i : I) (d : D) (hp : 0 < r.mass i d) :
    IsMax (r.answer d) := by
  apply R.terminal i
  rw [← h.output i]
  unfold push
  exact lt_of_lt_of_le (by simpa using hp) (single_le_sum
    (f := fun x => if r.answer x = r.answer d then r.mass i x else 0)
    (fun x _ => ite_nonneg (h.nn i x) le_rfl) (mem_univ d))

lemma Valid.prompt_eq (h : Valid R c w r) (he : prompt r)
    (i : I) (k : T) (F : V → ℝ) (hf : ∀ v, IsMax v → F v = 1) :
    observed r i (fun b => F (b.val k)) =
      avg (atom c w) (eager k (fun b => F (b.val k))) := by
  rw [← h.product i, push_avg]
  refine sum_congr rfl fun d _ => ?_
  rcases (h.nn i d).eq_or_lt with hz | hp
  · simp [← hz]
  · dsimp only
    rw [eager_at]
    split
    · rename_i hb
      rw [h.agree i d hp k hb]
    · rename_i hb
      rw [he i d hp k hb, hf _ (h.answer_terminal i d hp)]

/-- One common rule realizes this cost on every input. -/
theorem attained {H : ℝ} (h : H ∈ costs R c Q) :
    ∃ w, ∃ r : Run I T V (Sample T V × V), Valid R c w r ∧ prompt r ∧
      onTime r Q ∧ ∀ i, 1 - observed r i done = H := by
  obtain ⟨w, hw, hq, rfl⟩ := h
  obtain ⟨r, hr, he⟩ := realize_prompt hw
  refine ⟨w, r, hr, he, ?_, ?_⟩
  · intro i q hm
    have h' : observed r i (crossed q.cut q.date) =
        avg (atom c w) (eager q.date (crossed q.cut q.date)) :=
      hr.prompt_eq he i q.date (fun v => flag (∃ u ∈ q.cut.nodes, u ≤ v))
        (fun _ hv => flag_yes (crossed_leaf hv _))
    rw [h', eager_eq c hw.1]
    exact hq q hm
  · intro i
    have h' : observed r i done = avg (atom c w) (eager ⊤ done) :=
      hr.prompt_eq he i ⊤ (fun v => flag (IsMax v)) (fun _ hv => flag_yes hv)
    rw [h', late_eq c hw.1]

theorem lower_each [PrefixOrder V] {H : ℝ} (h : IsLeast (costs R c Q) H)
    (hr : Valid R c w r) (hq : onTime r Q) (i : I) : H ≤ 1 - observed r i done := by
  obtain ⟨hm, hl⟩ := hr.project hq
  exact (h.2 (show late c w ∈ costs R c Q from ⟨w, hr.exact, hm, rfl⟩)).trans (hl i)


/-- A single prompt witness attains H for all rows. Even a delayed rule
with a different finite sample space cannot improve on H for any row. -/
def Best (R : Rows I V) (c : Clock T) (Q : Set (Deadline T V)) (H : ℝ) : Prop :=
  (∃ w, ∃ s : Run I T V (Sample T V × V), Valid R c w s ∧ prompt s ∧
    onTime s Q ∧ ∀ i, 1 - observed s i done = H) ∧
  ∀ (D : Type) [Fintype D] (w : Path T V → ℝ) (s : Run I T V D),
    Valid R c w s → onTime s Q → ∀ i, H ≤ 1 - observed s i done

lemma best_of_least [PrefixOrder V] {H : ℝ} (h : IsLeast (costs R c Q) H) :
    Best R c Q H :=
  ⟨attained h.1, fun _ _ _ _ hs hq => lower_each h hs hq⟩

/-- Starting from any feasible observed run, compare the two actual optima. -/
theorem operational [PrefixOrder V] (hr : Valid R c w r) (hq : onTime r Q) :
    ∃ H, Best R c Q H ∧ Best R c ∅ (max 0 (c.last - R.C)) ∧
      0 ≤ H - max 0 (c.last - R.C) ∧ H - max 0 (c.last - R.C) ≤ 1/4 := by
  have hn : (costs R c Q).Nonempty := ⟨_, w, hr.exact, (hr.project hq).1, rfl⟩
  obtain ⟨H, h, hl, _, hg, hs, hb⟩ := many_cuts hn
  exact ⟨H, best_of_least h, best_of_least (baseline R c), sub_nonneg.mpr hl,
    hg.trans (hs.trans hb)⟩

#print axioms couple_of_cones
#print axioms exact_iff
#print axioms pooled_iff
#print axioms cut_sum
#print axioms eager_eq
#print axioms exchange
#print axioms completion_bound
#print axioms baseline
#print axioms many_cuts
#print axioms extra_quarter
#print axioms Sharp.sharp
#print axioms realize
#print axioms table_iff
#print axioms spent_first
#print axioms table_costs
#print axioms Valid.exact
#print axioms Valid.project
#print axioms attained
#print axioms lower_each
#print axioms operational

end ClockMany
