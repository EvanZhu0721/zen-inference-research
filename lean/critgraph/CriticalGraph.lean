import WalkList
import WalkSwitch
import Address
import Mathlib.Tactic.Ring

/-!
# Properly colored exchanges on list positions

An edge has an identity independent of its endpoints. Only position indices
must differ. The cell values at distinct indices may coincide. The graph
chooses all permutations before any cells or costs are supplied.
-/

noncomputable section
open Finset
open scoped Classical

namespace Matched

/-- Endpoints are ordered for bookkeeping. Properness is insensitive to this order. -/
structure CriticalGraph (n : ℕ) (Y E : Type) where
  a : E → Fin n
  b : E → Fin n
  color : E → Y
  loopless : ∀ e, a e ≠ b e
  proper : ∀ u e f, (u = a e ∨ u = b e) → (u = a f ∨ u = b f) →
    color e = color f → e = f

namespace CriticalGraph

variable {n : ℕ} {Y E I J : Type} [Fintype E] (G : CriticalGraph n Y E)

/-- Edges incident at a position, counted by identity even for parallel edges. -/
def incident (u : Fin n) : Finset E :=
  univ.filter fun e => u = G.a e ∨ u = G.b e

def degree (u : Fin n) : ℕ := (G.incident u).card

theorem degree_le [Fintype Y] (u : Fin n) : G.degree u ≤ Fintype.card Y := by
  have hinj : Set.InjOn G.color (G.incident u) := by
    intro e he f hf
    exact G.proper u e f (mem_filter.mp he).2 (mem_filter.mp hf).2
  rw [degree, ← card_image_of_injOn hinj]
  exact card_le_univ _

/-- Weighted handshaking, with no regularity or size hypothesis. -/
theorem degree_sum (w : Fin n → ℝ) :
    ∑ u, (G.degree u : ℝ) * w u = ∑ e, (w (G.a e) + w (G.b e)) := by
  calc
    _ = ∑ u, ∑ _e ∈ G.incident u, w u := by simp [degree]
    _ = _ := by
      simp only [incident, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter, ← sum_pair (G.loopless e)]
      congr 1
      ext u
      simp

/-- Each color class is a matching. The witness from `WalkSwitch.matching`
is built by adjoining one transposition at a time. -/
private theorem one_color (y : Y) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ e, G.color e = y → σ (G.a e) = G.b e ∧ σ (G.b e) = G.a e) ∧
      (∀ u, (∀ e, G.color e = y → u ≠ G.a e ∧ u ≠ G.b e) → σ u = u) ∧
      ∀ w : Fin n → Fin n → ℝ,
        (∑ u, w u (σ u)) = (∑ u, w u u) +
          ∑ e ∈ univ.filter (fun e => G.color e = y),
            (w (G.a e) (G.b e) + w (G.b e) (G.a e) -
             w (G.a e) (G.a e) - w (G.b e) (G.b e)) := by
  let s := univ.filter fun e => G.color e = y
  have sep (e) (he : e ∈ s) (f) (hf : f ∈ s) (hne : e ≠ f) :
      G.a e ≠ G.a f ∧ G.a e ≠ G.b f ∧ G.b e ≠ G.a f ∧ G.b e ≠ G.b f := by
    have same := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
    have disj (u) (h : u = G.a e ∨ u = G.b e) (h' : u = G.a f ∨ u = G.b f) :=
      hne (G.proper u e f h h' same)
    exact ⟨fun h => disj _ (.inl rfl) (.inl h), fun h => disj _ (.inl rfl) (.inr h),
      fun h => disj _ (.inr rfl) (.inl h), fun h => disj _ (.inr rfl) (.inr h)⟩
  obtain ⟨σ, move, fix, change⟩ :=
    WalkSwitch.matching G.a G.b s (fun e _ => G.loopless e) sep
  exact ⟨σ, fun e he => move e (mem_filter.mpr ⟨mem_univ _, he⟩),
    fun u hu => fix u fun e he => hu e (mem_filter.mp he).2, fun w => change w⟩

/-- The same permutations serve all tables, slacks and potentials. -/
def perm (y : Y) : Equiv.Perm (Fin n) := (G.one_color y).choose

theorem perm_swap (e : E) :
    G.perm (G.color e) (G.a e) = G.b e ∧ G.perm (G.color e) (G.b e) = G.a e :=
  (G.one_color (G.color e)).choose_spec.1 e rfl

theorem perm_fix (y : Y) (u : Fin n)
    (hu : ∀ e, G.color e = y → u ≠ G.a e ∧ u ≠ G.b e) : G.perm y u = u :=
  (G.one_color y).choose_spec.2.1 u hu

theorem perm_involutive (y : Y) : Function.Involutive (G.perm y) := by
  intro u
  by_cases hu : ∀ e, G.color e = y → u ≠ G.a e ∧ u ≠ G.b e
  · simp only [G.perm_fix y u hu]
  push_neg at hu
  obtain ⟨e, rfl, h⟩ := hu
  rcases eq_or_ne u (G.a e) with rfl | ha
  · rw [(G.perm_swap e).1, (G.perm_swap e).2]
  · rw [h ha, (G.perm_swap e).2, (G.perm_swap e).1]

/-- Literal lists in the original paper's representation, with a common
pair of marginals and integral counts for their empirical plans. -/
theorem balanced [Fintype I] [Fintype J] (hn : 0 < n) (x : Fin n → I × J) :
    Common (WalkList.plan x G.perm) ∧
      ∀ y i j, ∃ m : ℕ, (n : ℝ) * WalkList.plan x G.perm y i j = (m : ℝ) :=
  ⟨WalkList.plan_common hn x G.perm, WalkList.plan_grid hn x G.perm⟩

variable [Fintype Y]

/-- Count every edge once across the separately permuted lists. -/
theorem exchange (w : Y → Fin n → Fin n → ℝ) :
    (∑ y, ∑ u, w y u (G.perm y u)) = (∑ u, ∑ y, w y u u) +
      ∑ e, (w (G.color e) (G.a e) (G.b e) + w (G.color e) (G.b e) (G.a e) -
        w (G.color e) (G.a e) (G.a e) - w (G.color e) (G.b e) (G.b e)) := by
  unfold perm
  simp_rw [fun y => (G.one_color y).choose_spec.2.2 (w y)]
  rw [sum_add_distrib, sum_comm]
  congr 1
  simp only [sum_filter]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]

/-- The sum over the actual column partners, before division by the length. -/
def entries (c : Y → I → J → ℝ) (x : Fin n → I × J) (σ : Y → Equiv.Perm (Fin n)) : ℝ :=
  ∑ y, ∑ u, c y (x u).1 (x (σ y u)).2

/-- Relative list value in normalized slack units. -/
def relative (z : Y → I → J → ℝ) (x : Fin n → I × J) (σ : Y → Equiv.Perm (Fin n)) : ℝ :=
  1 - entries z x σ / n

/-- Total slack S at one cell. -/
def total (z : Y → I → J → ℝ) (p : I × J) : ℝ := ∑ y, z y p.1 p.2

/-- The centered edge score c(x,y,v). -/
def score (z : Y → I → J → ℝ) (p : I × J) (y : Y) (q : I × J) : ℝ :=
  z y p.1 p.2 - total z p / Fintype.card Y + z y q.1 q.2 - total z q / Fintype.card Y

/-- Slack paid on the two new entries, which need not vanish for arbitrary edges. -/
def crossed (z : Y → I → J → ℝ) (p : I × J) (y : Y) (q : I × J) : ℝ :=
  z y p.1 q.2 + z y q.1 p.2

variable (z : Y → I → J → ℝ) (x : Fin n → I × J)

/-- Both crossings must be tight, even when one of the old entries is tight. -/
def ZeroCross : Prop :=
  ∀ e, z (G.color e) (x (G.a e)).1 (x (G.b e)).2 = 0 ∧
       z (G.color e) (x (G.b e)).1 (x (G.a e)).2 = 0

def remainder : ℝ :=
  ∑ u, (1 - (G.degree u : ℝ) / Fintype.card Y) * (1 - total z (x u))

theorem remainder_eq :
    G.remainder z x = (n : ℝ) - (∑ u, total z (x u)) -
      ∑ e, ((1 - total z (x (G.a e))) / Fintype.card Y +
            (1 - total z (x (G.b e))) / Fintype.card Y) := by
  calc
    _ = ∑ u, ((1 - total z (x u)) -
          (G.degree u : ℝ) * ((1 - total z (x u)) / Fintype.card Y)) := by
      apply sum_congr rfl
      intro u _
      ring
    _ = _ := by
      rw [sum_sub_distrib, G.degree_sum (fun u => (1 - total z (x u)) / Fintype.card Y),
        sum_sub_distrib]
      simp

theorem remainder_nonneg [Nonempty Y] (hS : ∀ u, total z (x u) ≤ 1) :
    0 ≤ G.remainder z x := by
  have hk : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  refine sum_nonneg fun u _ => mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr (hS u))
  exact (div_le_one hk).mpr (by exact_mod_cast G.degree_le u)

private theorem collect_terms (n s d b c r p : ℝ) :
    n - (s + d) - b = c + (n - s - r) - p ↔ d + b = p - c + r := by
  constructor <;> intro h <;> linarith

/-- Unnormalized accounting for *any* edge count and *any* real table.
The two possible corrections are explicit: the baseline uses |E|, and
each new pair of entries costs its actual crossed slack. -/
theorem accounting :
    (n : ℝ) - entries z x G.perm - (Fintype.card E : ℝ) * (2 / Fintype.card Y) =
      (∑ e, score z (x (G.a e)) (G.color e) (x (G.b e))) + G.remainder z x -
      ∑ e, crossed z (x (G.a e)) (G.color e) (x (G.b e)) := by
  have base : (Fintype.card E : ℝ) * (2 / Fintype.card Y) =
      ∑ _e : E, (2 : ℝ) / Fintype.card Y := by simp
  rw [entries, G.exchange (fun y u v => z y (x u).1 (x v).2), G.remainder_eq, base]
  apply (collect_terms _ _ _ _ _ _ _).mpr
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold crossed score
  ring

private theorem normalized (hn : 0 < n) (hsize : Fintype.card E = n) :
    (n : ℝ) * (relative z x G.perm - 2 / Fintype.card Y) =
      (∑ e, score z (x (G.a e)) (G.color e) (x (G.b e))) + G.remainder z x -
      ∑ e, crossed z (x (G.a e)) (G.color e) (x (G.b e)) := by
  rw [relative, mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  simpa only [hsize] using G.accounting z x

/-- Equation (2), equality part. No sign or upper bound on z is used. -/
theorem equation_two (hn : 0 < n) (hsize : Fintype.card E = n)
    (hz : G.ZeroCross z x) :
    (n : ℝ) * (relative z x G.perm - 2 / Fintype.card Y) =
      (∑ e, score z (x (G.a e)) (G.color e) (x (G.b e))) + G.remainder z x := by
  have hc : (∑ e, crossed z (x (G.a e)) (G.color e) (x (G.b e))) = 0 := by
    exact sum_eq_zero fun e _ => by rw [crossed, (hz e).1, (hz e).2, add_zero]
  rw [G.normalized z x hn hsize, hc, sub_zero]

/-- With nonnegative slacks, losing even one tight crossing destroys the
exact identity. The inequality can still hold if the remainder pays for it. -/
theorem equation_two_iff (hn : 0 < n) (hsize : Fintype.card E = n)
    (nn : ∀ y i j, 0 ≤ z y i j) :
    (n : ℝ) * (relative z x G.perm - 2 / Fintype.card Y) =
      (∑ e, score z (x (G.a e)) (G.color e) (x (G.b e))) + G.remainder z x ↔
      G.ZeroCross z x := by
  refine ⟨?_, G.equation_two z x hn hsize⟩
  intro h
  have ha := G.normalized z x hn hsize
  rw [h] at ha
  let f (e : E) := crossed z (x (G.a e)) (G.color e) (x (G.b e))
  have zero : (∑ e, f e) = 0 := sub_eq_self.mp ha.symm
  have hnn : ∀ e ∈ univ, 0 ≤ f e := fun _ _ => add_nonneg (nn _ _ _) (nn _ _ _)
  intro e
  have he := (sum_eq_zero_iff_of_nonneg hnn).mp zero e (mem_univ _)
  dsimp only [f, crossed] at he
  exact ⟨le_antisymm ((le_add_of_nonneg_right (nn _ _ _)).trans he.le) (nn _ _ _),
    le_antisymm ((le_add_of_nonneg_left (nn _ _ _)).trans he.le) (nn _ _ _)⟩

/-- The exact condition for retaining the lower bound with arbitrary crossings. -/
theorem score_le_iff (hn : 0 < n) (hsize : Fintype.card E = n) :
    (∑ e, score z (x (G.a e)) (G.color e) (x (G.b e))) ≤
      (n : ℝ) * (relative z x G.perm - 2 / Fintype.card Y) ↔
    (∑ e, crossed z (x (G.a e)) (G.color e) (x (G.b e))) ≤ G.remainder z x := by
  rw [G.normalized z x hn hsize, add_sub_assoc, le_add_iff_nonneg_right, sub_nonneg]

/-- Equation (2), lower bound. Only the occupied positions need the cap. -/
theorem score_le (hn : 0 < n) (hsize : Fintype.card E = n)
    (hz : G.ZeroCross z x) (hS : ∀ u, total z (x u) ≤ 1) :
    (∑ e, score z (x (G.a e)) (G.color e) (x (G.b e))) ≤
      (n : ℝ) * (relative z x G.perm - 2 / Fintype.card Y) := by
  have hE : 0 < Fintype.card E := by rwa [hsize]
  haveI : Nonempty Y := (Fintype.card_pos_iff.mp hE).map G.color
  rw [G.equation_two z x hn hsize hz]
  exact le_add_of_nonneg_right (G.remainder_nonneg z x hS)

/-! ## From support edges and additive potentials to the actual list value -/

/-- The product test in the derivation. It refers to two crossed cells of
the *input* plan, not to the cost after applying a permutation. -/
def Allowed (π : Y → I → J → ℝ) (x : Fin n → I × J) : Prop :=
  ∀ e, 0 < π (G.color e) (x (G.a e)).1 (x (G.b e)).2 *
           π (G.color e) (x (G.b e)).1 (x (G.a e)).2 / Fintype.card Y

theorem zeroCross_of_allowed {π : Y → I → J → ℝ}
    (support : ∀ y i j, π y i j ≠ 0 → z y i j = 0)
    (allowed : G.Allowed π x) : G.ZeroCross z x := by
  intro e
  have h := (allowed e).ne'
  constructor <;> apply support <;> intro he <;> simp [he] at h

/-- Feasible additive potentials for the costs c with constant total 1-t.
No individual sign restrictions on the two potentials are needed. -/
structure Potentials (c : Y → I → J → ℝ) (t : ℝ) where
  row : Y → I → ℝ
  col : Y → J → ℝ
  feasible : ∀ y i j, row y i + col y j ≤ c y i j
  constant : ∀ i j, (∑ y, (row y i + col y j)) = 1 - t

variable {c : Y → I → J → ℝ} {t : ℝ} (D : Potentials c t)

def Potentials.slack (y : Y) (i : I) (j : J) : ℝ :=
  (c y i j - (D.row y i + D.col y j)) / t

theorem Potentials.slack_nonneg (ht : 0 < t) (y : Y) (i : I) (j : J) :
    0 ≤ D.slack y i j :=
  div_nonneg (sub_nonneg.mpr (D.feasible y i j)) ht.le

theorem Potentials.total_le (ht : 0 < t) (cap : ∀ i j, (∑ y, c y i j) ≤ 1) (p : I × J) :
    total D.slack p ≤ 1 := by
  unfold total slack
  rw [← sum_div, sum_sub_distrib, D.constant, div_le_one ht]
  linarith only [cap p.1 p.2]

variable [Fintype I] [Fintype J]

/-- Total cost of the label-indexed plans in the original variational formula. -/
def cost (π c : Y → I → J → ℝ) : ℝ := ∑ y, ∑ i, ∑ j, π y i j * c y i j

/-- A literal sum and its empirical counterpart have the same mean. -/
theorem entries_div (hn : 0 < n) (σ : Y → Equiv.Perm (Fin n)) :
    entries z x σ / n = cost (WalkList.plan x σ) z := by
  unfold entries cost
  simp_rw [← WalkList.plan_cost hn z x σ, ← mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

variable [Nonempty Y] {π : Y → I → J → ℝ}

/-- Common marginals let us use one reference plan for all additive terms. -/
theorem Potentials.additive_cost (hπ : Common π) :
    cost π (fun y i j => D.row y i + D.col y j) = 1 - t := by
  let y₀ := Classical.arbitrary Y
  unfold cost
  calc
    _ = ∑ y, ∑ i, ∑ j, π y₀ i j * (D.row y i + D.col y j) := by
      refine sum_congr rfl fun y _ => ?_
      simp only [mul_add, sum_add_distrib]
      congr 1
      · simp_rw [← sum_mul, hπ.2.2.1 y y₀]
      · conv_lhs => rw [sum_comm]
        conv_rhs => rw [sum_comm]
        simp_rw [← sum_mul, hπ.2.2.2 y y₀]
    _ = ∑ i, ∑ j, π y₀ i j * (1 - t) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp_rw [← mul_sum, D.constant]
    _ = _ := by simp_rw [← sum_mul, hπ.2.1, one_mul]

theorem Potentials.slack_cost (hπ : Common π) :
    cost π D.slack = (cost π c - (1 - t)) / t := by
  conv_rhs => rw [← D.additive_cost hπ]
  unfold cost slack
  simp_rw [← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib]

/-- Equality of the primal and dual costs forces tightness wherever mass is nonzero. -/
theorem Potentials.support (ht : 0 < t) (hπ : Common π) (opt : cost π c = 1 - t)
    (y : Y) (i : I) (j : J) (pos : π y i j ≠ 0) : D.slack y i j = 0 := by
  have zero : cost π D.slack = 0 := by rw [D.slack_cost hπ, opt, sub_self, zero_div]
  have nn (a : Y) (b : I) (d : J) := mul_nonneg (hπ.1 a b d) (D.slack_nonneg ht a b d)
  have le : π y i j * D.slack y i j ≤ cost π D.slack := by
    calc
      _ ≤ ∑ d, π y i d * D.slack y i d :=
        single_le_sum (fun d _ => nn y i d) (mem_univ j)
      _ ≤ ∑ b, ∑ d, π y b d * D.slack y b d :=
        single_le_sum (fun b _ => sum_nonneg fun d _ => nn y b d) (mem_univ i)
      _ ≤ _ := single_le_sum
        (fun a _ => sum_nonneg fun b _ => sum_nonneg fun d _ => nn a b d) (mem_univ y)
  rw [zero] at le
  exact (mul_eq_zero.mp (le_antisymm le (nn y i j))).resolve_left pos

/-- Identification of ρ with the certificate value divided by t. -/
theorem Potentials.relative_eq (ht : 0 < t) (hn : 0 < n) (σ : Y → Equiv.Perm (Fin n)) :
    relative D.slack x σ = (1 - cost (WalkList.plan x σ) c) / t := by
  rw [relative, entries_div _ _ hn, D.slack_cost (WalkList.plan_common hn x σ)]
  apply (eq_div_iff ht.ne').mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ ht.ne']
  ring

/-- The same graph realizes both parts of (2) with the original empirical
cost in the numerator. The only edge condition here is product positivity. -/
theorem certificate (hn : 0 < n) (hsize : Fintype.card E = n) (ht : 0 < t)
    (cap : ∀ i j, (∑ y, c y i j) ≤ 1)
    (hπ : Common π) (opt : cost π c = 1 - t) (allowed : G.Allowed π x) :
    let ρ := (1 - cost (WalkList.plan x G.perm) c) / t
    let C := ∑ e, score D.slack (x (G.a e)) (G.color e) (x (G.b e))
    (n : ℝ) * (ρ - 2 / Fintype.card Y) = C + G.remainder D.slack x ∧
      C ≤ (n : ℝ) * (ρ - 2 / Fintype.card Y) := by
  have hz := G.zeroCross_of_allowed D.slack x (D.support ht hπ opt) allowed
  dsimp only
  rw [← D.relative_eq x ht hn]
  exact ⟨G.equation_two D.slack x hn hsize hz,
    G.score_le D.slack x hn hsize hz (fun u => D.total_le ht cap (x u))⟩

variable [Nonempty I] [Nonempty J] {P : I → J → Y → ℝ}

/-- Obtain constant-total potentials for the *clipped* table from the
legacy dual test. Nonnegative row and column terms survive clipping. -/
theorem potentials_of_tests (hp : ∀ i j y, 0 ≤ P i j y) (ht : t ≤ 1)
    (tests : Tests (matrix P) (1 - t)) : Nonempty (Potentials (matrix P) t) := by
  obtain ⟨u, v, _, _, hu, hv, feas, _, _, _, _, _, total_eq⟩ :=
    (equal_cost (fun y i j => P i j y) (fun y i j => hp i j y)
      (1 - t) (sub_nonneg.mpr ht)).mp tests
  refine ⟨⟨u, v, ?_, total_eq⟩⟩
  intro y i j
  refine le_min (feas y i j) (add_le_add ?_ ?_)
  · exact le_inf' _ _ fun j' _ => (le_add_of_nonneg_right (hv y j')).trans (feas y i j')
  · exact le_inf' _ _ fun i' _ => (le_add_of_nonneg_left (hu y i')).trans (feas y i' j)

/-- The cap used by `certificate` comes from normalization before clipping. -/
theorem matrix_cap (hp : ∀ i j, ∑ y, P i j y = 1) (i : I) (j : J) :
    (∑ y, matrix P y i j) ≤ 1 :=
  (sum_le_sum (fun y _ => show matrix P y i j ≤ P i j y from min_le_left _ _)).trans
    (hp i j).le

end CriticalGraph
end Matched

#print axioms Matched.CriticalGraph.perm_swap
#print axioms Matched.CriticalGraph.perm_fix
#print axioms Matched.CriticalGraph.perm_involutive
#print axioms Matched.CriticalGraph.balanced
#print axioms Matched.CriticalGraph.exchange
#print axioms Matched.CriticalGraph.accounting
#print axioms Matched.CriticalGraph.equation_two
#print axioms Matched.CriticalGraph.equation_two_iff
#print axioms Matched.CriticalGraph.score_le_iff
#print axioms Matched.CriticalGraph.score_le
#print axioms Matched.CriticalGraph.Potentials.support
#print axioms Matched.CriticalGraph.Potentials.relative_eq
#print axioms Matched.CriticalGraph.certificate
#print axioms Matched.CriticalGraph.potentials_of_tests
#print axioms Matched.CriticalGraph.matrix_cap
