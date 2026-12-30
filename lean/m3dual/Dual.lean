import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local certificates and finite stopping

A legal move is a finite lottery on successor states. Its outcome index is observable.
There is no acyclicity, finiteness or decidability requirement on the graph.
The grid application uses the actual neighbors of a knot in a finite set of reals.

The main results are Grid.grid_duality and Grid.separate_duality. The counterexample
Grid.Truncation.no_uniform_cutoff explains the quantifier over every finite horizon.
-/

noncomputable section

namespace M3Dual

universe u
variable {S : Type u}

structure Move (S : Type u) where
  arity : ℕ
  next : Fin arity → S
  prob : Fin arity → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  mass : ∑ i, prob i = 1

namespace Move

def avg (m : Move S) (f : Fin m.arity → ℝ) : ℝ :=
  ∑ i, m.prob i * f i

theorem avg_mono_on_support (m : Move S) {f g : Fin m.arity → ℝ}
    (h : ∀ j, 0 < m.prob j → f j ≤ g j) : m.avg f ≤ m.avg g := by
  apply Finset.sum_le_sum
  intro j _
  rcases (m.nonneg j).eq_or_lt with e | hpos
  · simp only [← e, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (h j hpos) hpos.le

theorem avg_mono (m : Move S) {f g : Fin m.arity → ℝ}
    (h : ∀ i, f i ≤ g i) : m.avg f ≤ m.avg g :=
  m.avg_mono_on_support fun i _ => h i

theorem avg_const (m : Move S) (c : ℝ) : m.avg (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, m.mass, one_mul]

theorem avg_add_const (m : Move S) (f : Fin m.arity → ℝ) (c : ℝ) :
    m.avg (fun i => f i + c) = m.avg f + c := by
  simp only [avg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, m.mass, one_mul]

theorem avg_affine (m : Move S) (f : Fin m.arity → ℝ) (t b : ℝ) :
    m.avg (fun j => t * f j + b) = t * m.avg f + b := by
  rw [m.avg_add_const]
  unfold Move.avg
  rw [Finset.mul_sum]
  simp only [mul_left_comm t]

end Move

abbrev Graph (S : Type u) := S → Move S → Prop

/-- A history-dependent strategy. Every node can stop, even if moves are available.
Each outcome carries its own continuation, even at a repeated state. -/
inductive Plan (G : Graph S) : S → Type u where
  | stop (s : S) : Plan G s
  | play {s : S} (m : Move S) (legal : G s m)
      (k : ∀ i, Plan G (m.next i)) : Plan G s

variable {G : Graph S} {s : S} {D V : S → ℝ}

/-- A superharmonic majorant, with no normalization imposed yet. -/
def Majorant (G : Graph S) (D V : S → ℝ) : Prop :=
  (∀ s, D s ≤ V s) ∧ ∀ s m, G s m → m.avg (fun i => V (m.next i)) ≤ V s

namespace Plan

/-- Worst-case number of moves before stopping. -/
def depth : {s : S} → Plan G s → ℕ
  | _, .stop _ => 0
  | _, .play _ _ k => (Finset.univ.sup fun i => (k i).depth) + 1

theorem depth_child_lt (m : Move S) (h : G s m) (k : ∀ i, Plan G (m.next i))
    (i : Fin m.arity) : (k i).depth < (play m h k).depth := by
  rw [depth]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (k j).depth) (Finset.mem_univ i))

/-- Expected terminal reward by conditioning on the observed outcome at the root. -/
def expect (D : S → ℝ) : {s : S} → Plan G s → ℝ
  | _, .stop x => D x
  | _, .play m _ k => m.avg fun i => (k i).expect D

/-- An explicit finite set of terminal histories, indexed without identifying
paths that finish at the same state. -/
structure Leaves (S : Type u) where
  Path : Type
  paths : Finset Path
  last : Path → S
  weight : Path → ℝ
  nonneg : ∀ t, 0 ≤ weight t
  mass : ∑ t ∈ paths, weight t = 1

/-- Prefix each child history by its outcome and multiply the two probabilities. -/
def leaves : {s : S} → Plan G s → Leaves S
  | _, .stop x => ⟨Unit, {()}, fun _ => x, fun _ => 1, fun _ => zero_le_one, by simp⟩
  | _, .play m _ k =>
    { Path := Σ i, (k i).leaves.Path
      paths := Finset.univ.sigma fun i => (k i).leaves.paths
      last := fun t => (k t.1).leaves.last t.2
      weight := fun t => m.prob t.1 * (k t.1).leaves.weight t.2
      nonneg := fun t => mul_nonneg (m.nonneg t.1) ((k t.1).leaves.nonneg t.2)
      mass := by
        rw [Finset.sum_sigma]
        simp only [← Finset.mul_sum, Leaves.mass, mul_one, m.mass] }

theorem expect_eq_sum (p : Plan G s) (D : S → ℝ) :
    p.expect D = ∑ t ∈ p.leaves.paths, p.leaves.weight t * D (p.leaves.last t) := by
  induction p with
  | stop x => simp [expect, leaves]
  | play m legal k ih =>
    simp only [expect, leaves, Move.avg, Finset.sum_sigma, ih, Finset.mul_sum, mul_assoc]

theorem expect_le (h : Majorant G D V) (p : Plan G s) : p.expect D ≤ V s := by
  induction p with
  | stop x => exact h.1 x
  | play m legal k ih =>
    rw [expect]
    exact (m.avg_mono ih).trans (h.2 _ m legal)

/-- A time-dependent upper bound for every policy with a fixed horizon. -/
theorem expect_le_barrier (W : ℕ → S → ℝ) (N : ℕ)
    (stop_le : ∀ n, n ≤ N → ∀ x, D x ≤ W n x)
    (step_le : ∀ n, n < N → ∀ x m, G x m → m.avg (fun i => W n (m.next i)) ≤ W (n+1) x)
    {n : ℕ} (hn : n ≤ N) (p : Plan G s) (hp : p.depth ≤ n) :
    p.expect D ≤ W n s := by
  induction p generalizing n with
  | stop x => exact stop_le n hn x
  | play m legal k ih =>
    cases n with
    | zero => simp [Plan.depth] at hp
    | succ r =>
      rw [Plan.expect]
      refine le_trans (m.avg_mono ?_) (step_le r hn _ m legal)
      intro i
      exact ih i (Nat.le_of_succ_le hn)
        (Nat.le_of_lt_succ (lt_of_lt_of_le (Plan.depth_child_lt m legal k i) hp))

end Plan

/-- Every finite horizon, including zero. The stopping depth can vary by branch. -/
def UpperAt (G : Graph S) (D : S → ℝ) (s : S) (c : ℝ) : Prop :=
  ∀ n : ℕ, ∀ p : Plan G s, p.depth ≤ n → p.expect D ≤ c

def returns (G : Graph S) (D : S → ℝ) (s : S) : Set ℝ :=
  Set.range fun p : Plan G s => p.expect D

def envelope (G : Graph S) (D : S → ℝ) (s : S) : ℝ :=
  sSup (returns G D s)

theorem stop_mem (G : Graph S) (D : S → ℝ) (s : S) : D s ∈ returns G D s :=
  ⟨Plan.stop s, rfl⟩

theorem upperAt_iff {c : ℝ} : UpperAt G D s c ↔ c ∈ upperBounds (returns G D s) := by
  constructor
  · rintro h _ ⟨p, rfl⟩
    exact h p.depth p le_rfl
  · exact fun h _ p _ => h (Set.mem_range_self p)

theorem envelope_le {c : ℝ} (h : UpperAt G D s c) : envelope G D s ≤ c :=
  csSup_le ⟨_, stop_mem G D s⟩ (fun _ hx => upperAt_iff.mp h hx)

theorem envelope_le_majorant (h : Majorant G D V) (s : S) : envelope G D s ≤ V s :=
  envelope_le fun _ p _ => p.expect_le h

/-- Near-maximizers are enough. The optimum need not be attained at any depth. -/
theorem near_envelope (G : Graph S) (D : S → ℝ) (s : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Plan G s, envelope G D s ≤ p.expect D + ε := by
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_lt_of_lt_csSup
    (show (returns G D s).Nonempty from ⟨_, stop_mem G D s⟩)
    (sub_lt_self (envelope G D s) hε)
  exact ⟨p, sub_le_iff_le_add.mp hp.le⟩

/-- Paste one near-maximizer per outcome. The resulting finite tree has a common
depth bound even when the continuations have very different depths. -/
theorem envelope_step (hb : BddAbove (returns G D s)) (m : Move S) (legal : G s m) :
    m.avg (fun i => envelope G D (m.next i)) ≤ envelope G D s := by
  apply le_of_forall_pos_le_add
  intro ε hε
  choose k hk using fun i => near_envelope G D (m.next i) hε
  refine (m.avg_mono hk).trans ?_
  rw [m.avg_add_const]
  have hp : (Plan.play m legal k).expect D ≤ envelope G D s :=
    le_csSup hb (Set.mem_range_self _)
  rw [Plan.expect] at hp
  exact add_le_add_right hp ε

theorem envelope_majorant (hb : ∀ x, BddAbove (returns G D x)) :
    Majorant G D (envelope G D) :=
  ⟨fun x => le_csSup (hb x) (stop_mem G D x), fun x => envelope_step (hb x)⟩

/-- The exact extra condition when the reward is unbounded on an infinite graph. -/
theorem duality (G : Graph S) (D : S → ℝ) (o : S) :
    (∃ V, Majorant G D V ∧ V o = D o) ↔
    (∀ x, BddAbove (returns G D x)) ∧ UpperAt G D o (D o) := by
  constructor
  · rintro ⟨V, h, ho⟩
    exact ⟨fun x => ⟨V x, upperAt_iff.mp (fun _ p _ => p.expect_le h)⟩,
      fun _ p _ => (p.expect_le h).trans_eq ho⟩
  · rintro ⟨hb, ho⟩
    have h := envelope_majorant hb
    exact ⟨envelope G D, h, le_antisymm (envelope_le ho) (h.1 o)⟩

theorem bdd_returns (G : Graph S) (hD : BddAbove (Set.range D)) (x : S) :
    BddAbove (returns G D x) := by
  obtain ⟨c, hc⟩ := hD
  have h : Majorant G D (fun _ => c) :=
    ⟨fun y => hc (Set.mem_range_self y), fun _ m _ => (m.avg_const c).le⟩
  exact ⟨c, upperAt_iff.mp (fun _ p _ => p.expect_le h)⟩

theorem bounded_duality (G : Graph S) (hD : BddAbove (Set.range D)) (o : S) :
    (∃ V, Majorant G D V ∧ V o = D o) ↔ UpperAt G D o (D o) :=
  (duality G D o).trans (and_iff_right (bdd_returns G hD))

/-- Reachability discards outcomes of probability zero. -/
inductive Reach (G : Graph S) (o : S) : S → Prop where
  | root : Reach G o o
  | step {x : S} (hx : Reach G o x) (m : Move S) (legal : G x m)
      (i : Fin m.arity) (pos : 0 < m.prob i) : Reach G o (m.next i)

/-- Continuing only on outcome i transfers an upper bound to that successor.
The other outcomes stop immediately, with their actual (possibly negative) rewards. -/
theorem bdd_child (hb : BddAbove (returns G D s)) (m : Move S) (legal : G s m)
    (i : Fin m.arity) (pos : 0 < m.prob i) : BddAbove (returns G D (m.next i)) := by
  obtain ⟨c, hc⟩ := hb
  let f := fun j => D (m.next j)
  refine ⟨(c - m.avg f) / m.prob i + f i, ?_⟩
  rintro _ ⟨p, rfl⟩
  let k : ∀ j, Plan G (m.next j) := fun j =>
    if e : i = j then e ▸ p else Plan.stop _
  have h : (Plan.play m legal k).expect D ≤ c := hc (Set.mem_range_self _)
  have term (j) : m.prob j * (k j).expect D =
      m.prob j * f j + if i = j then m.prob i * (p.expect D - f i) else 0 := by
    by_cases e : i = j
    · subst j
      simp only [k, dif_pos, if_true]
      ring
    · simp only [k, dif_neg e, if_neg e, add_zero, Plan.expect, f]
  rw [Plan.expect, Move.avg] at h
  simp only [term, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  rw [← sub_le_iff_le_add, le_div_iff pos, mul_comm]
  unfold Move.avg
  linarith only [h]

theorem bdd_reachable {o : S} {c : ℝ} (ho : UpperAt G D o c) (hr : Reach G o s) :
    BddAbove (returns G D s) := by
  induction hr with
  | root => exact ⟨c, upperAt_iff.mp ho⟩
  | step _ m legal i pos ih => exact bdd_child ih m legal i pos

/-- For a graph restricted to states reachable from the start, even an unbounded
reward causes no extra hypothesis. No bound is asserted at unreachable states. -/
theorem reachable_duality (G : Graph S) (D : S → ℝ) (o : S) :
    (∃ V : S → ℝ, V o = D o ∧ ∀ x, Reach G o x →
      D x ≤ V x ∧ ∀ m, G x m → m.avg (fun i => V (m.next i)) ≤ V x) ↔
      UpperAt G D o (D o) := by
  constructor
  · rintro ⟨V, hv, h⟩
    have bound {x : S} (p : Plan G x) (hr : Reach G o x) : p.expect D ≤ V x := by
      induction p with
      | stop y => exact (h y hr).1
      | play m legal k ih =>
        rw [Plan.expect]
        exact (m.avg_mono_on_support fun i hi => ih i (.step hr m legal i hi)).trans
          ((h _ hr).2 m legal)
    exact fun _ p _ => (bound p .root).trans_eq hv
  · intro ho
    have lower (x) (hr : Reach G o x) : D x ≤ envelope G D x :=
      le_csSup (bdd_reachable ho hr) (stop_mem G D x)
    exact ⟨envelope G D, le_antisymm (envelope_le ho) (lower o .root),
      fun x hr => ⟨lower x hr, envelope_step (bdd_reachable ho hr)⟩⟩

/-- A root-only test cannot control a disconnected unbounded component.
Zero is isolated. From state one, every deterministic jump is legal. -/
theorem root_test_insufficient :
    ∃ (G : Graph ℕ) (D : ℕ → ℝ), D 0 = 0 ∧ UpperAt G D 0 0 ∧ ¬ ∃ V, Majorant G D V := by
  let G : Graph ℕ := fun x _ => x ≠ 0
  let D := fun n : ℕ => (n : ℝ)
  refine ⟨G, D, Nat.cast_zero, ?_, ?_⟩
  · intro _ p _
    cases p with
    | stop => exact (Nat.cast_zero (R := ℝ)).le
    | play _ legal _ => exact (legal rfl).elim
  · rintro ⟨V, hV⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (V 1)
    let m : Move ℕ := ⟨1, fun _ => n, fun _ => 1, fun _ => zero_le_one, by simp⟩
    have h := hV.2 1 m (by exact one_ne_zero)
    exact hn.not_le ((hV.1 n).trans ((m.avg_const (V n)).symm.trans_le h))

namespace Grid

variable {K : Finset ℝ} {d : ℕ}

abbrev Point (K : Finset ℝ) (d : ℕ) := Fin d → ↥K

def origin (d : ℕ) (hz : (0 : ℝ) ∈ K) : Point K d := fun _ => ⟨0, hz⟩

/-- The linear inequality obtained by clearing the positive chord length. -/
def Chord (f : ↥K → ℝ) (a b c : ↥K) : Prop :=
  (c.val - b.val) * f a + (b.val - a.val) * f c ≤ (c.val - a.val) * f b

/-- The rows actually needed in the linear system. The order is the order on K. -/
def Adjacent (V : Point K d → ℝ) : Prop :=
  ∀ (x : Point K d) (i : Fin d) (a b c : ↥K), a ⋖ b → b ⋖ c →
    Chord (fun t => V (Function.update x i t)) a b c

/-- Concavity along every grid line, for every triple of distinct ordered knots. -/
def SeparatelyConcave (V : Point K d → ℝ) : Prop :=
  ∀ (x : Point K d) (i : Fin d) (a b c : ↥K), a < b → b < c →
    Chord (fun t => V (Function.update x i t)) a b c

/-- A negative minimum between nonnegative endpoints would have a leftmost
attainment. At that point the adjacent chord would be strictly higher. -/
private theorem minimum_principle {f : ↥K → ℝ}
    (h : ∀ a b c, a ⋖ b → b ⋖ c → Chord f a b c)
    {u x v : ↥K} (hux : u ≤ x) (hxv : x ≤ v) (hu : 0 ≤ f u) (hv : 0 ≤ f v) :
    0 ≤ f x := by
  letI : LocallyFiniteOrder ↥K := Fintype.toLocallyFiniteOrder
  let I := Finset.univ.filter (fun y : ↥K => u ≤ y ∧ y ≤ v)
  have mem (y : ↥K) : y ∈ I ↔ u ≤ y ∧ y ≤ v := by simp [I]
  obtain ⟨m, hm, hmin⟩ := I.exists_min_image f ⟨x, (mem x).mpr ⟨hux, hxv⟩⟩
  let J := I.filter (fun y => f y = f m)
  obtain ⟨b, hb, hfirst⟩ := J.exists_min_image id ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  obtain ⟨hbI, hbm⟩ := Finset.mem_filter.mp hb
  obtain ⟨hub, hbv⟩ := (mem b).mp hbI
  have least (y : ↥K) (hy : y ∈ I) : f b ≤ f y := hbm.trans_le (hmin y hy)
  by_contra hn
  have neg := lt_of_le_of_lt (least x ((mem x).mpr ⟨hux, hxv⟩)) (lt_of_not_ge hn)
  have left : u < b := hub.lt_of_ne fun e => neg.not_le (e ▸ hu)
  have right : b < v := hbv.lt_of_ne fun e => neg.not_le (e.symm ▸ hv)
  obtain ⟨a, hua, hab⟩ := exists_le_covBy_of_lt left
  obtain ⟨c, hbc, hcv⟩ := exists_covBy_le_of_lt right
  have ha := (mem a).mpr ⟨hua, hab.le.trans hbv⟩
  have hc := (mem c).mpr ⟨hub.trans hbc.le, hcv⟩
  have strict : f b < f a := (least a ha).lt_of_ne fun e =>
    hab.lt.not_le (hfirst a (Finset.mem_filter.mpr ⟨ha, e.symm.trans hbm⟩))
  have hl := mul_lt_mul_of_pos_left strict (sub_pos.mpr (show b.val < c.val from hbc.lt))
  have hr := mul_le_mul_of_nonneg_left (least c hc)
    (sub_nonneg.mpr (show a.val ≤ b.val from hab.le))
  have hch := h a b c hab hbc
  unfold Chord at hch
  linarith only [hl, hr, hch]

/-- Subtract the full chord and apply the minimum principle to the residual. -/
theorem chord_of_adjacent {f : ↥K → ℝ}
    (h : ∀ a b c, a ⋖ b → b ⋖ c → Chord f a b c)
    {a b c : ↥K} (hab : a < b) (hbc : b < c) : Chord f a b c := by
  let g := fun y : ↥K => (c.val - a.val) * f y -
    ((c.val - y.val) * f a + (y.val - a.val) * f c)
  have hg : ∀ l m r, l ⋖ m → m ⋖ r → Chord g l m r := by
    intro l m r hl hr
    have hc := h l m r hl hr
    unfold Chord at hc ⊢
    have hpos : 0 ≤ c.val - a.val := sub_nonneg.mpr (hab.trans hbc).le
    dsimp only [g]
    linarith only [mul_le_mul_of_nonneg_left hc hpos]
  have ha : 0 ≤ g a := by simp [g]
  have hc : 0 ≤ g c := by simp [g]
  exact sub_nonneg.mp (minimum_principle hg hab.le hbc.le ha hc)

theorem adjacent_iff {V : Point K d → ℝ} :
    Adjacent V ↔ SeparatelyConcave V :=
  ⟨fun h x i _ _ _ hab hbc => chord_of_adjacent (h x i) hab hbc,
   fun h x i a b c hab hbc => h x i a b c hab.lt hbc.lt⟩

/-- The two probabilities are proportional to the opposite gaps. -/
def split (x : Point K d) (i : Fin d) (a c : ↥K) (hl : a < x i) (hr : x i < c) :
    Move (Point K d) where
  arity := 2
  next := fun j => Function.update x i (if j = 0 then a else c)
  prob := fun j => if j = 0 then (c.val - (x i).val) / (c.val - a.val)
                   else ((x i).val - a.val) / (c.val - a.val)
  nonneg := by
    intro j
    have den : 0 ≤ c.val - a.val := sub_nonneg.mpr (hl.trans hr).le
    dsimp only
    split
    · exact div_nonneg (sub_nonneg.mpr hr.le) den
    · exact div_nonneg (sub_nonneg.mpr hl.le) den
  mass := by
    have den : 0 < c.val - a.val := sub_pos.mpr (hl.trans hr)
    rw [Fin.sum_univ_two]
    simp only [if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    rw [← add_div, div_eq_iff den.ne']
    ring

/-- These are the only weights with total mass one and the prescribed mean. -/
theorem weights_unique {a b c p q : ℝ} (hac : a < c) (mass : p + q = 1)
    (mean : p * a + q * c = b) :
    p = (c - b) / (c - a) ∧ q = (b - a) / (c - a) := by
  have ne := (sub_pos.mpr hac).ne'
  constructor
  · rw [eq_div_iff ne]
    linarith only [mean, congrArg (fun r => r * c) mass]
  · rw [eq_div_iff ne]
    linarith only [mean, congrArg (fun r => r * a) mass]

theorem split_avg (x : Point K d) (i : Fin d) (a c : ↥K)
    (hl : a < x i) (hr : x i < c) (V : Point K d → ℝ) :
    (split x i a c hl hr).avg (fun j => V ((split x i a c hl hr).next j)) =
    ((c.val - (x i).val) * V (Function.update x i a) +
      ((x i).val - a.val) * V (Function.update x i c)) / (c.val - a.val) := by
  simp only [Move.avg, split, Fin.sum_univ_two, if_true,
    if_neg (show (1 : Fin 2) ≠ 0 by decide), div_mul_eq_mul_div, add_div]

theorem split_unchanged (x : Point K d) (i : Fin d) (a c : ↥K)
    (hl : a < x i) (hr : x i < c) (j : Fin 2) {k : Fin d} (hk : k ≠ i) :
    (split x i a c hl hr).next j k = x k :=
  Function.update_noteq hk _ _

theorem split_mean (x : Point K d) (i : Fin d) (a c : ↥K)
    (hl : a < x i) (hr : x i < c) (k : Fin d) :
    (split x i a c hl hr).avg (fun j => ((split x i a c hl hr).next j k).val) =
    (x k).val := by
  have den : 0 < c.val - a.val := sub_pos.mpr (hl.trans hr)
  rw [split_avg x i a c hl hr (fun y => (y k).val), div_eq_iff den.ne']
  by_cases e : k = i
  · subst k
    simp only [Function.update_same]
    ring
  · simp only [Function.update_noteq e]
    ring

/-- Only immediate predecessors and successors in K are legal in the test. -/
def neighbors (K : Finset ℝ) (d : ℕ) : Graph (Point K d) :=
  fun x m => ∃ (i : Fin d) (a c : ↥K) (hl : a ⋖ x i) (hr : x i ⋖ c),
    m = split x i a c hl.lt hr.lt

theorem split_iff_chord (x : Point K d) (i : Fin d) (a c : ↥K)
    (hl : a < x i) (hr : x i < c) (V : Point K d → ℝ) :
    (split x i a c hl hr).avg (fun j => V ((split x i a c hl hr).next j)) ≤ V x ↔
    Chord (fun t => V (Function.update x i t)) a (x i) c := by
  have den : 0 < c.val - a.val := sub_pos.mpr (hl.trans hr)
  rw [split_avg, div_le_iff den, mul_comm (V x), Chord, Function.update_eq_self]

theorem majorant_iff {D V : Point K d → ℝ} :
    Majorant (neighbors K d) D V ↔ (∀ x, D x ≤ V x) ∧ Adjacent V := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h x i a b c hab hbc
    let y := Function.update x i b
    have hl : a ⋖ y i := by simpa only [y, Function.update_same] using hab
    have hr : y i ⋖ c := by simpa only [y, Function.update_same] using hbc
    have hc := (split_iff_chord y i a c hl.lt hr.lt V).mp
      (h y _ ⟨i, a, c, hl, hr, rfl⟩)
    simpa only [y, Function.update_same, Function.update_idem] using hc
  · rintro h x _ ⟨i, a, c, hl, hr, rfl⟩
    exact (split_iff_chord x i a c hl.lt hr.lt V).mpr (h x i a _ c hl hr)

/-- The finite linear constraints on vertices and consecutive triples, anchored at zero. -/
def Feasible (D : Point K d → ℝ) (hz : (0 : ℝ) ∈ K) : Prop :=
  ∃ V : Point K d → ℝ, (∀ x, D x ≤ V x) ∧ Adjacent V ∧ V (origin d hz) = 0

/-- Feasibility of the adjacent rows is equivalent to passing every bounded test. -/
theorem grid_duality (D : Point K d → ℝ) (hz : (0 : ℝ) ∈ K)
    (h0 : D (origin d hz) = 0) :
    Feasible D hz ↔ UpperAt (neighbors K d) D (origin d hz) 0 := by
  have h := bounded_duality (neighbors K d) (Finite.bddAbove_range D) (origin d hz)
  simp only [majorant_iff, and_assoc, h0] at h
  exact h

/-- The all-chords formulation, with the quantifiers over stopping strategies exposed. -/
theorem separate_duality (D : Point K d → ℝ) (hz : (0 : ℝ) ∈ K)
    (h0 : D (origin d hz) = 0) :
    (∃ V : Point K d → ℝ, (∀ x, D x ≤ V x) ∧ SeparatelyConcave V ∧ V (origin d hz) = 0) ↔
    ∀ n : ℕ, ∀ p : Plan (neighbors K d) (origin d hz), p.depth ≤ n → p.expect D ≤ 0 := by
  simp only [← adjacent_iff]
  exact grid_duality D hz h0

/-- Failure always has a strictly profitable, finite strategy witness. -/
theorem infeasible_iff (D : Point K d → ℝ) (hz : (0 : ℝ) ∈ K)
    (h0 : D (origin d hz) = 0) :
    ¬ Feasible D hz ↔ ∃ p : Plan (neighbors K d) (origin d hz), 0 < p.expect D := by
  rw [grid_duality D hz h0]
  constructor
  · intro h
    by_contra hn
    exact h fun _ p _ => le_of_not_gt fun hp => hn ⟨p, hp⟩
  · rintro ⟨p, hp⟩ h
    exact hp.not_le (h p.depth p le_rfl)

/-- On a finite line, the largest right secant slope supports the function.
At the right endpoint any lower bound for the left slopes works. -/
theorem supporting_line {f : ↥K → ℝ}
    (h : ∀ a b c, a < b → b < c → Chord f a b c) (b : ↥K) :
    ∃ t : ℝ, ∀ y : ↥K, f y ≤ t * (y.val - b.val) + f b := by
  let slope := fun y : ↥K => (f y - f b) / (y.val - b.val)
  let R := Finset.univ.filter fun y : ↥K => b < y
  by_cases hr : R.Nonempty
  · obtain ⟨c, hc, hmax⟩ := R.exists_max_image slope hr
    have hbc := (Finset.mem_filter.mp hc).2
    have den : 0 < c.val - b.val := sub_pos.mpr hbc
    have eq : slope c * (c.val - b.val) = f c - f b := div_mul_cancel₀ _ den.ne'
    refine ⟨slope c, fun y => ?_⟩
    rcases lt_trichotomy y b with hy | rfl | hy
    · have ch := h y b c hy hbc
      unfold Chord at ch
      apply le_of_mul_le_mul_left _ den
      linarith only [ch, congrArg (fun r => r * (y.val - b.val)) eq]
    · simp
    · exact sub_le_iff_le_add.mp ((div_le_iff (show 0 < y.val - b.val from sub_pos.mpr hy)).mp
        (hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)))
  · obtain ⟨t, ht⟩ := Finite.bddBelow_range (fun y : { z : ↥K // z < b } => slope y.val)
    refine ⟨t, fun y => ?_⟩
    rcases lt_trichotomy y b with hy | rfl | hy
    · have le : t ≤ slope y := ht ⟨⟨y, hy⟩, rfl⟩
      exact sub_le_iff_le_add.mp ((le_div_iff_of_neg
        (show y.val - b.val < 0 from sub_neg.mpr hy)).mp le)
    · simp
    · exact (hr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩).elim

/-- Any finite lottery on a coordinate line that preserves its mean.
Zero-weight outcomes impose no constraint on the other coordinates. -/
def oneAxis (K : Finset ℝ) (d : ℕ) : Graph (Point K d) :=
  fun x m => ∃ i : Fin d,
    (∀ j, 0 < m.prob j → ∀ k, k ≠ i → m.next j k = x k) ∧
    m.avg (fun j => (m.next j i).val) = (x i).val

theorem neighbors_oneAxis {x : Point K d} {m : Move (Point K d)}
    (h : neighbors K d x m) : oneAxis K d x m := by
  obtain ⟨i, a, c, hl, hr, rfl⟩ := h
  exact ⟨i, fun j _ _ hk => split_unchanged x i a c hl.lt hr.lt j hk,
    split_mean x i a c hl.lt hr.lt i⟩

theorem oneAxis_iff {D V : Point K d → ℝ} :
    Majorant (oneAxis K d) D V ↔ Majorant (neighbors K d) D V := by
  constructor
  · exact fun h => ⟨h.1, fun x m hm => h.2 x m (neighbors_oneAxis hm)⟩
  · intro h
    have conc := adjacent_iff.mp (majorant_iff.mp h).2
    refine ⟨h.1, ?_⟩
    rintro x m ⟨i, fixed, mean⟩
    obtain ⟨t, ht⟩ := supporting_line (conc x i) (x i)
    let g := fun j => t * (m.next j i).val + (V x - t * (x i).val)
    have bound (j) (hj : 0 < m.prob j) : V (m.next j) ≤ g j := by
      have eq : Function.update x i (m.next j i) = m.next j := by
        funext k
        by_cases e : k = i
        · subst k
          exact Function.update_same _ _ _
        · exact (Function.update_noteq e _ _).trans (fixed j hj k e).symm
      have line := ht (m.next j i)
      simp only [eq, Function.update_eq_self] at line
      dsimp only [g]
      linarith only [line]
    refine (m.avg_mono_on_support bound).trans ?_
    dsimp only [g]
    rw [m.avg_affine, mean]
    exact le_of_eq (by ring)

/-- Allowing all such moves changes neither the supremum at any vertex
nor the normalized certificate problem. -/
theorem same_envelope (D : Point K d → ℝ) (x : Point K d) :
    envelope (oneAxis K d) D x = envelope (neighbors K d) D x := by
  have h (G : Graph (Point K d)) :=
    envelope_majorant (bdd_returns G (Finite.bddAbove_range D))
  exact le_antisymm (envelope_le_majorant (oneAxis_iff.mpr (h _)) x)
    (envelope_le_majorant (oneAxis_iff.mp (h _)) x)

theorem oneAxis_duality (D : Point K d → ℝ) (hz : (0 : ℝ) ∈ K)
    (h0 : D (origin d hz) = 0) :
    Feasible D hz ↔ UpperAt (oneAxis K d) D (origin d hz) 0 := by
  have h := bounded_duality (oneAxis K d) (Finite.bddAbove_range D) (origin d hz)
  simp only [oneAxis_iff, majorant_iff, and_assoc, h0] at h
  exact h

namespace Truncation

/-- Five fixed knots, in order -1, 0, 1, 2, 3. -/
def knots : Finset ℝ := (Finset.range 5).image fun j : ℕ => (j : ℝ) - 1

theorem zero_mem : (0 : ℝ) ∈ knots :=
  Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by decide), by norm_num⟩

private theorem index_of (x : ↥knots) : ∃ j : ℕ, j < 5 ∧ x.val = (j : ℝ) - 1 := by
  obtain ⟨j, hj, e⟩ := Finset.mem_image.mp x.property
  exact ⟨j, Finset.mem_range.mp hj, e.symm⟩

private theorem consecutive {x y : ↥knots} {i j : ℕ} (hj : j < 5)
    (ex : x.val = (i : ℝ) - 1) (ey : y.val = (j : ℝ) - 1) (h : x ⋖ y) :
    j = i + 1 := by
  have lt : x.val < y.val := h.lt
  rw [ex, ey, sub_lt_sub_iff_right, Nat.cast_lt] at lt
  by_contra ne
  have gap : i + 1 < j := by omega
  let t : ↥knots := ⟨((i + 1 : ℕ) : ℝ) - 1,
    Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (gap.trans hj), rfl⟩⟩
  refine h.2 (show x < t from ?_) (show t < y from ?_)
  · change x.val < ((i + 1 : ℕ) : ℝ) - 1
    rw [ex, sub_lt_sub_iff_right, Nat.cast_lt]
    exact Nat.lt_succ_self _
  · change ((i + 1 : ℕ) : ℝ) - 1 < y.val
    rw [ey, sub_lt_sub_iff_right, Nat.cast_lt]
    exact gap

private theorem rows {a b c : ↥knots} (h : a ⋖ b) (g : b ⋖ c) :
    (a.val = -1 ∧ b.val = 0 ∧ c.val = 1) ∨
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 2) ∨
    (a.val = 1 ∧ b.val = 2 ∧ c.val = 3) := by
  obtain ⟨i, _, ha⟩ := index_of a
  obtain ⟨j, hj, hb⟩ := index_of b
  obtain ⟨k, hk, hc⟩ := index_of c
  have ej := consecutive hj ha hb h
  have ek := consecutive hk hb hc g
  subst k j
  have small : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases small with rfl | rfl | rfl <;> norm_num [ha, hb, hc]

/-- The last knot pays 2^(-N). At knots 1 and 2, subtract 2^(-n) for the mass
that can still be trapped in the interior with n moves left. -/
def barrier (N n : ℕ) (x : Point knots 1) : ℝ :=
  if (x 0).val ≤ 0 then 0 else
  if (x 0).val = 3 then (1/2 : ℝ)^N else (1/2 : ℝ)^N - (1/2 : ℝ)^n

private theorem barrier_step (N n : ℕ) (hn : n < N) (x : Point knots 1)
    (m : Move (Point knots 1)) (legal : neighbors knots 1 x m) :
    m.avg (fun j => barrier N n (m.next j)) ≤ barrier N (n+1) x := by
  obtain ⟨i, a, c, hl, hr, rfl⟩ := legal
  have ei : i = 0 := Subsingleton.elim _ _
  subst i
  rw [split_avg]
  have dec : (1/2 : ℝ)^N ≤ (1/2 : ℝ)^n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.le
  have pos : 0 < ((2 : ℝ)^N)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) _)
  norm_num at dec
  rcases rows hl hr with ⟨ha, hx, hc⟩ | ⟨ha, hx, hc⟩ | ⟨ha, hx, hc⟩ <;>
    norm_num [barrier, Function.update_same, ha, hx, hc, pow_succ] <;>
    linarith only [dec, pos]

private theorem barrier_stop (N n : ℕ) (x : Point knots 1) :
    barrier N 0 x ≤ barrier N n x := by
  have h : (1/2 : ℝ)^n ≤ 1 := pow_le_one n (by norm_num) (by norm_num)
  unfold barrier
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · rw [pow_zero]
      exact sub_le_sub_left h _

private theorem impossible (N : ℕ) : ¬ Feasible (barrier N 0) zero_mem := by
  rintro ⟨V, major, adj, center⟩
  let a : ↥knots := ⟨-1, Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr (by decide), by norm_num⟩⟩
  let c : ↥knots := ⟨3, Finset.mem_image.mpr
    ⟨4, Finset.mem_range.mpr (by decide), by norm_num⟩⟩
  let o := origin 1 zero_mem
  have row := adjacent_iff.mp adj o 0 a (o 0) c
    (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 3 by norm_num)
  unfold Chord at row
  simp only [Function.update_eq_self, show V o = 0 from center] at row
  have ha := major (Function.update o 0 a)
  have hc := major (Function.update o 0 c)
  have pos : 0 < ((2 : ℝ)^N)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) _)
  norm_num [barrier, a, c, o, origin] at row ha hc
  linarith only [row, ha, hc, pos]

/-- Even on this one fixed grid, no depth chosen independently of the payoff is
enough. The second strategy must have strictly greater depth than the cutoff. -/
theorem no_uniform_cutoff (N : ℕ) :
    ∃ D : Point knots 1 → ℝ, D (origin 1 zero_mem) = 0 ∧
      (∀ p : Plan (neighbors knots 1) (origin 1 zero_mem), p.depth ≤ N → p.expect D ≤ 0) ∧
      ¬ Feasible D zero_mem ∧
      ∃ p : Plan (neighbors knots 1) (origin 1 zero_mem), N < p.depth ∧ 0 < p.expect D := by
  have root (n : ℕ) : barrier N n (origin 1 zero_mem) = 0 := by simp [barrier, origin]
  have test : ∀ p : Plan (neighbors knots 1) (origin 1 zero_mem),
      p.depth ≤ N → p.expect (barrier N 0) ≤ 0 := by
    intro p hp
    exact (Plan.expect_le_barrier (barrier N) N (fun n _ => barrier_stop N n)
      (barrier_step N) le_rfl p hp).trans_eq (root N)
  obtain ⟨p, hp⟩ := (infeasible_iff _ zero_mem (root 0)).mp (impossible N)
  exact ⟨barrier N 0, root 0, test, impossible N, p,
    lt_of_not_ge (fun h => hp.not_le (test p h)), hp⟩

end Truncation

end Grid
end M3Dual

end

#print axioms M3Dual.Plan.expect_eq_sum
#print axioms M3Dual.Plan.expect_le
#print axioms M3Dual.Plan.expect_le_barrier
#print axioms M3Dual.envelope_majorant
#print axioms M3Dual.envelope_le_majorant
#print axioms M3Dual.duality
#print axioms M3Dual.bounded_duality
#print axioms M3Dual.reachable_duality
#print axioms M3Dual.root_test_insufficient
#print axioms M3Dual.Grid.adjacent_iff
#print axioms M3Dual.Grid.weights_unique
#print axioms M3Dual.Grid.split_mean
#print axioms M3Dual.Grid.majorant_iff
#print axioms M3Dual.Grid.grid_duality
#print axioms M3Dual.Grid.separate_duality
#print axioms M3Dual.Grid.infeasible_iff
#print axioms M3Dual.Grid.oneAxis_duality
#print axioms M3Dual.Grid.same_envelope
#print axioms M3Dual.Grid.Truncation.no_uniform_cutoff
