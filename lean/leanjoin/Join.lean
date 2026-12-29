import Variation
import Routing

/-!
# From a finite feedback game to the routing maximum

The only tree here is Routing's tree of leaf partitions. Each actual
vertex is identified by both its depth and its cell. In particular a
unary step need not have the same channel as the preceding step.
-/

open Finset Filter Asymptotics
open scoped Topology BigOperators
noncomputable section

namespace Switch.Join

local notation "F" => 𝓝[>] (0 : ℝ)

variable {I Y S : Type} [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S]

abbrev Node (Y : Type) := ℕ × Finset Y

def root (Y : Type) [Fintype Y] : Node Y := (0, univ)

variable (T : Tree Y)

abbrev height := univ.sup T.n

def node (y : Y) (j : ℕ) : Node Y := (j, T.cell y j)

def children (v : Node Y) : Finset (Node Y) :=
  v.2.image fun x => node T x (v.1 + 1)

lemma root_eq (y : Y) : node T y 0 = root Y := by
  simp [node, root, T.root]

lemma height_le (y : Y) : T.n y ≤ height T := le_sup (mem_univ y)

lemma terminal (y : Y) : T.cell y (height T + 1) = {y} :=
  past_leaf y (height_le T y)

lemma child_mem (y : Y) (j : ℕ) : node T y (j+1) ∈ children T (node T y j) :=
  mem_image_of_mem _ (T.own y j)

/-- A child reached by several leaves must contribute only once.
Its fiber consists of exactly the leaves of its next cell. -/
lemma sum_children (y : Y) (j : ℕ) (f : Node Y → ℝ) (g : Y → ℝ)
    (h : ∀ x ∈ T.cell y j, f (node T x (j+1)) = ∑ u ∈ T.cell x (j+1), g u) :
    ∑ w ∈ children T (node T y j), f w = ∑ u ∈ T.cell y j, g u := by
  let next := fun x => node T x (j+1)
  have into : ∀ x ∈ T.cell y j, next x ∈ children T (node T y j) :=
    fun _ hx => mem_image_of_mem _ hx
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to into g)
  apply sum_congr rfl
  intro w hw
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
  change f (node T x (j+1)) = ∑ u ∈ (T.cell y j).filter (fun u => next u = next x), g u
  rw [h x hx]
  have fiber : (T.cell y j).filter (fun u => next u = next x) = T.cell x (j+1) := by
    ext u
    rw [mem_filter]
    constructor
    · rintro ⟨_, eq⟩
      have e : T.cell u (j+1) = T.cell x (j+1) := congrArg Prod.snd eq
      exact e ▸ T.own u (j+1)
    · intro hu
      refine ⟨?_, Prod.ext rfl (T.agree x (j+1) u hu)⟩
      rw [← T.agree y j x hx]
      exact T.shrink x (Nat.le_succ j) hu
  rw [fiber]

/-- Real rows are indexed by vertices, never by the eventual leaf.
Both states share a deterministic symbol at the root and after stopping. -/
structure Channel (Y S : Type) [Fintype S] where
  unread : Node Y → Row S
  paid : Node Y → Row S
  pad : S

variable (C : Channel Y S)

def dummy (s : S) : Row S :=
  ⟨atom s, fun _ => by unfold atom; split <;> simp, atom_total s⟩

def row (R : Node Y → Row S) (v : Node Y) : Row S :=
  if 0 < v.1 ∧ v.1 ≤ v.2.sup T.n then R v else dummy C.pad

def rows (R : Node Y → Row S) (y : Y) (j : Slot T) : Row S :=
  R (node T y (j.val+1))

def experiment := productLaws T (rows T C.unread) (rows T C.paid) C.pad

lemma row_root (R : Node Y → Row S) (y : Y) :
    row T C R (node T y 0) = dummy C.pad := by simp [row, node]

lemma row_path (R : Node Y → Row S) (y : Y) (j : ℕ) :
    row T C R (node T y (j+1)) =
      if j < T.n y then R (node T y (j+1)) else dummy C.pad := by
  by_cases hj : j < T.n y
  · have h : j+1 ≤ (T.cell y (j+1)).sup T.n :=
      le_trans hj (le_sup (T.own y (j+1)))
    simp [row, node, hj, h]
  · simp [row, node, hj, past_leaf y (Nat.le_of_not_gt hj), Nat.succ_le_iff]

variable (B : Base Y) (H : I → Y → ℝ) (P : ℝ → I → Y → ℝ)

/-- All three arrays are lifted by summation over the very same cell.
At the horizon that cell is a singleton. -/
def game : Game I (Node Y) S where
  kids := children T
  a := fun v => (row T C C.unread v).p
  b := fun v => (row T C C.paid v).p
  a0 := fun v => (row T C C.unread v).nonneg
  b0 := fun v => (row T C C.paid v).nonneg
  a1 := fun v => (row T C C.unread v).total
  b1 := fun v => (row T C C.paid v).total
  B := fun v => mass B.p v.2
  H := fun i v => mass (H i) v.2
  P := fun t i v => mass (P t i) v.2

local notation "G" => game T C B H P

lemma game_mass (u : Y → ℝ) (n j : ℕ) (y : Y) :
    (G).mass (fun v => mass u v.2) n (node T y j) = mass u (T.cell y j) := by
  induction n generalizing j y with
  | zero => rfl
  | succ n ih =>
    rw [Game.mass]
    exact sum_children T y j _ u (fun x _ => ih (j+1) x)

theorem score_eq (i : I) (n j : ℕ) (y : Y) :
    (G).score n (node T y j) i = mass (H i) (T.cell y j) / mass B.p (T.cell y j) :=
  congrArg₂ (· / ·) (game_mass T C B H P (H i) n j y) (game_mass T C B H P B.p n j y)

structure Perturbation (q : Bool) : Prop where
  balanced : ∀ i, ∑ y, H i y = 0
  normalized : ∀ᶠ t in F, ∀ i, ∑ y, P t i y = 1
  expansion : ∀ i y, Rem q (fun t => P t i y - B.p y - t * H i y)

variable {q : Bool}

lemma valid (h : Perturbation B H P q) (n j : ℕ) (y : Y) (hj : j+n = height T + 1) :
    (G).Valid q n (node T y j) := by
  induction n generalizing j y with
  | zero =>
    rw [Nat.add_zero] at hj
    subst j
    simp only [Game.Valid, game, node, terminal, mass, sum_singleton]
    exact ⟨B.pos y, fun i => h.expansion i y⟩
  | succ n ih =>
    rw [Game.Valid]
    refine ⟨⟨_, child_mem T y j⟩, ?_⟩
    intro w hw
    obtain ⟨x, _, rfl⟩ := mem_image.mp hw
    exact ih (j+1) x (by omega)

variable [Nonempty Y]

theorem game_root (h : Perturbation B H P q) :
    (G).Root q (height T + 1) (root Y) := by
  let y := Classical.arbitrary Y
  rw [← root_eq T y]
  refine ⟨valid T C B H P h _ _ y (zero_add _), ?_, ?_, ?_⟩
  · exact (game_mass T C B H P B.p _ _ y).trans (by rw [T.root]; exact B.total)
  · intro i
    exact (game_mass T C B H P (H i) _ _ y).trans (by rw [T.root]; exact h.balanced i)
  · filter_upwards [h.normalized] with t ht i
    exact (game_mass T C B H P (P t i) _ _ y).trans (by rw [T.root]; exact ht i)

/-! ## Record probabilities and score increments -/

def slope (x : Y) (j : ℕ) (i : I) :=
  mass (H i) (T.cell x j) / mass B.p (T.cell x j)

def path (x : Y) (p : ℕ → S) : History I where
  a := fun j => (row T C C.unread (node T x j)).p (p j)
  b := fun j => (row T C C.paid (node T x j)).p (p j)
  delta := fun j i => slope T B H x (j+1) i - slope T B H x j i

/-- A switch at edge k uses a through row k, including the dummy at 0.
The real report positions are shifted down by one. -/
lemma weight_product (a b : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N) :
    Path.weight a b (N+1) k =
      a 0 * ∏ j : Fin N, if j.val < k then a (j.val+1) else b (j.val+1) := by
  let f := fun j => if j ≤ k then a j else b j
  have h : Path.weight a b (N+1) k = ∏ j ∈ range (N+1), f j := by
    rw [← prod_range_mul_prod_Ico f (Nat.succ_le_succ hk)]
    unfold Path.weight Path.prefixA Path.suffixB
    congr 1
    · exact prod_congr rfl fun j hj => (if_pos (Nat.le_of_lt_succ (mem_range.mp hj))).symm
    · exact prod_congr rfl fun j hj => (if_neg (not_le_of_gt (show k < j from (mem_Ico.mp hj).1))).symm
  rw [h, prod_range_succ', mul_comm, ← Fin.prod_univ_eq_prod_range]
  simp only [f, Nat.zero_le, if_true, Nat.succ_le_iff]

theorem weight_eq (x : Y) (p : ℕ → S) {k : ℕ} (hk : k ≤ height T) :
    Path.weight (path T C B H x p).a (path T C B H x p).b (height T + 1) k =
      atom C.pad (p 0) * (experiment T C).L x k (fun j => p (j.val+1)) := by
  rw [weight_product _ _ _ _ hk]
  simp only [path, row_root, dummy, experiment, productLaws]
  congr 1
  apply prod_congr rfl
  intro j _
  simp only [reportRow, rows, row_path, dummy]
  split_ifs <;> rfl

/-- Individual signed masses match even for zero-probability records.
Every edge beyond the true horizon has equal endpoint scores. -/
theorem record_eq (x : Y) (p : ℕ → S) (i : I) :
    B.p x * (path T C B H x p).total (height T + 1) i =
      atom C.pad (p 0) * D (experiment T C) B (H i) x (fun j => p (j.val+1)) := by
  unfold History.total Path.value D
  rw [mul_left_comm (atom _ _) (B.p x)]
  conv_rhs => rhs; rw [mul_sum]
  congr 1
  have keep : range (T.n x + 1) ⊆ range (height T + 1) :=
    range_mono (Nat.succ_le_succ (height_le T x))
  refine Eq.trans (sum_subset keep ?_).symm ?_
  · intro k _ hk
    have hx := Nat.le_of_not_gt (mt mem_range.mpr hk)
    obtain _ | k := k
    · omega
    · have ha : T.n x ≤ k := by omega
      have hb : T.n x ≤ k+1 := by omega
      simp only [path, slope, past_leaf x ha, past_leaf x hb, sub_self, mul_zero]
  · apply sum_congr rfl
    intro k hk
    rw [weight_eq T C B H x p (le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) (height_le T x)),
        mul_assoc]
    rfl

/-! ## Enumerating the reports

The past is a stream. A future of length n overwrites exactly the interval
[d,d+n). Splitting off one symbol gives the recursive sum in Game.enumerate.
-/

def prepend {n : ℕ} (s : S) (z : Fin n → S) : Fin (n+1) → S :=
  Fin.cons (α := fun _ => S) s z

lemma sum_prepend (n : ℕ) (f : (Fin (n+1) → S) → ℝ) :
    (∑ z, f z) = ∑ s, ∑ z : Fin n → S, f (prepend s z) := by
  let e : S × (Fin n → S) ≃ (Fin (n+1) → S) :=
    { toFun := fun a => prepend a.1 a.2
      invFun := fun z => (z 0, Fin.tail z)
      left_inv := by
        rintro ⟨s,z⟩
        simp [prepend]
      right_inv := fun z => Fin.cons_self_tail z }
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

def fill {n : ℕ} (d : ℕ) (p : ℕ → S) (z : Fin n → S) (k : ℕ) : S :=
  if h : d ≤ k ∧ k < d+n then z ⟨k-d, by omega⟩ else p k

lemma fill_prepend {n : ℕ} (d : ℕ) (p : ℕ → S) (s : S) (z : Fin n → S) :
    fill (d+1) (Function.update p d s) z = fill d p (prepend s z) := by
  funext k
  by_cases h : k = d
  · subst k
    simp [fill, prepend]
  by_cases h' : d+1 ≤ k ∧ k < d+1+n
  · have h'' : d ≤ k ∧ k < d+(n+1) := by omega
    let j : Fin n := ⟨k-(d+1), by omega⟩
    have e : (⟨k-d, by omega⟩ : Fin (n+1)) = j.succ :=
      Fin.ext (show k-d = k-(d+1)+1 by omega)
    unfold fill
    rw [dif_pos h', dif_pos h'', e, prepend, Fin.cons_succ]
  · have h'' : ¬ (d ≤ k ∧ k < d+(n+1)) := by omega
    simp [fill, h', h'', h]

/-- Agreement of the first d rows with every possible continuation. -/
def Prefix (y : Y) (d : ℕ) (p : ℕ → S) (r : History I) : Prop :=
  ∀ x ∈ T.cell y d, ∀ j < d, r.a j = (path T C B H x p).a j ∧
    r.b j = (path T C B H x p).b j ∧ r.delta j = (path T C B H x p).delta j

lemma extend_prefix {y x : Y} {d : ℕ} {p : ℕ → S} {r : History I}
    (hr : Prefix T C B H y d p r) (hx : x ∈ T.cell y d) (n : ℕ) (s : S) :
    Prefix T C B H x (d+1) (Function.update p d s)
      ((G).record n (node T y d) s (node T x (d+1)) d r) := by
  intro u hu j hj
  have hy : u ∈ T.cell y d := by
    rw [← T.agree y d x hx]
    exact T.shrink x (Nat.le_succ d) hu
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
  · simpa [Game.record, History.push, path, h.ne] using hr u hy j h
  · simp [Game.record, History.push, path, score_eq, slope]
    simp only [node, T.agree x _ u hu, T.agree y _ u hy]
    simp [game]

/-- Unfold the game without any positivity or tangent assumptions. -/
lemma enumerate_eq (f : (I → ℝ) → ℝ) (n d : ℕ) (y : Y) (p : ℕ → S) (r : History I)
    (hd : d+n = height T + 1) (hr : Prefix T C B H y d p r) :
    (G).enumerate f n (node T y d) d r =
      ∑ x ∈ T.cell y d, ∑ z : Fin n → S,
        f (fun i => B.p x * (path T C B H x (fill d p z)).total (height T + 1) i) := by
  induction n generalizing d y p r with
  | zero =>
    rw [Nat.add_zero] at hd
    subst d
    rw [Game.enumerate, terminal, sum_singleton, Fintype.sum_unique]
    have e : fill (height T + 1) p (default : Fin 0 → S) = p := by
      funext k
      have hh : ¬ (height T + 1 ≤ k ∧ k < height T + 1 + 0) := by omega
      simp [fill, hh]
    rw [e]
    have hb : (G).B (node T y (height T + 1)) = B.p y := by
      simp [game, node, terminal, mass]
    rw [hb]
    congr 1
    funext i
    congr 1
    apply Path.value_congr
    intro j hj
    obtain ⟨ha,hb,hc⟩ := hr y (T.own y _) j hj
    exact ⟨ha,hb,congrFun hc i⟩
  | succ n ih =>
    rw [Game.enumerate]
    simp_rw [sum_prepend n]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_children T y d
    intro x hx
    rw [ih (d+1) x (Function.update p d s) _ (by omega)
      (extend_prefix T C B H P hr hx n s)]
    simp_rw [fill_prepend]

lemma first_fill (s : S) (p : ℕ → S) {n : ℕ} (z : Fin n → S) :
    fill 0 p (prepend s z) 0 = s ∧
    (fun j : Fin n => fill 0 p (prepend s z) (j.val+1)) = z := by
  constructor
  · simp [fill, prepend]
  · funext j
    have h : 0 ≤ j.val+1 ∧ j.val+1 < 0+(n+1) := by omega
    rw [fill, dif_pos h]
    exact Fin.cons_succ (α := fun _ => S) s z j

/-- Remove only the impossible root records. The zero condition on f
is essential when additional, impossible records are counted. -/
theorem sum_records_eq (f : (I → ℝ) → ℝ) (hf : f (fun _ => 0) = 0) :
    (G).sumRecords f (height T + 1) (root Y) =
      ∑ x, ∑ z, f (fun i => D (experiment T C) B (H i) x z) := by
  let y := Classical.arbitrary Y
  rw [Game.sumRecords, ← root_eq T y,
    enumerate_eq T C B H P f _ 0 y (fun _ => C.pad) History.empty (zero_add _)
      (by intro x _ j hj; omega), T.root]
  apply sum_congr rfl
  intro x _
  rw [sum_prepend, sum_eq_single C.pad]
  · apply sum_congr rfl
    intro z _
    obtain ⟨e₀,e₁⟩ := first_fill C.pad (fun _ => C.pad) z
    congr 1
    funext i
    rw [record_eq, e₀, e₁]
    simp [atom]
  · intro s _ hs
    apply sum_eq_zero
    intro z _
    obtain ⟨e₀,_⟩ := first_fill s (fun _ => C.pad) z
    simp_rw [record_eq, e₀]
    simp [atom, Ne.symm hs, hf]
  · simp

variable [Fintype I] [Nonempty I]

lemma low_eq_inf (v : I → ℝ) : low v = univ.inf' univ_nonempty v :=
  le_antisymm (le_inf' _ _ (fun i _ => low_le v i))
    (le_low fun i => inf'_le _ (mem_univ i))

/-- The two coefficients agree for every direction, even before restricting
to probability tangents. -/
theorem coefficient_eq :
    (G).coefficient (height T + 1) (root Y) = price (experiment T C) B H := by
  rw [Game.coefficient_formula, sum_records_eq T C B H P low (low_const 0), price_eq]
  simp only [low_eq_inf]

/-! ## The denominator is itself a game optimum -/

/-- If a read leaves the channel unchanged, every plan has the same
leaf cap. This works for stochastic as well as deterministic reports. -/
lemma silent_cap {V : Type} (A : Game I V S) (same : A.b = A.a)
    {t : ℝ} {n : ℕ} {v : V} (hl : A.Live t n v) (π : Game.Plan I V S)
    (c : ℝ) (hc : 0 ≤ c) :
    A.cap t n v π (fun i => c * A.law n v i t) =
      c * A.mass (fun w => low (fun i => A.P t i w)) n v := by
  induction n generalizing v π c with
  | zero =>
    simp only [Game.cap, Game.law, Game.mass]
    simpa only [zero_add] using low_affine (fun i => A.P t i v) 0 hc
  | succ n ih =>
    rw [Game.cap]
    calc
      _ = ∑ z, (c * A.a v z) *
          A.mass (fun w => low (fun i => A.P t i w)) (n+1) v := by
        apply sum_congr rfl
        intro z _
        rw [Game.mass, mul_sum]
        apply sum_congr rfl
        intro w hw
        rw [← ih (hl.2 w hw) (Game.tail π z w) _ (mul_nonneg hc (A.a0 v z))]
        congr 1
        funext i
        have hne := (hl.pos i).ne'
        simp only [Game.nextP, Game.step, Game.mix, same, sub_self, zero_mul, add_zero, Game.cond]
        field_simp
        ring
      _ = _ := by rw [← sum_mul, ← mul_sum, A.a1, mul_one]

/-- No attainment assumption is needed. In the hidden case greedy actually
attains the exact minimum at each positive, normalized law. -/
theorem silent_minimum {V : Type} (A : Game I V S) (same : A.b = A.a)
    {t : ℝ} {n : ℕ} {v : V} (hl : A.Live t n v) (hn : ∀ i, A.law n v i t = 1) :
    IsLeast (A.costs n v t)
      (1 - A.mass (fun w => low (fun i => A.P t i w)) n v) := by
  have cap (π : Game.Plan I V S) :
      A.cap t n v π Game.unitP = A.mass (fun w => low (fun i => A.P t i w)) n v := by
    simpa only [hn, one_mul, Game.unitP] using silent_cap A same hl π 1 zero_le_one
  constructor
  · refine ⟨Game.greedy, Game.live_greedy hl, ?_⟩
    rw [Game.cost, Game.greedy_cap, cap]
  · rintro _ ⟨π,hπ,rfl⟩
    exact sub_le_sub_left (hπ.2.le_cap.trans_eq (cap π)) 1

/-- On the true horizon, one may replace any function of end nodes
by its value at each singleton. -/
lemma terminal_mass (u : Node Y → ℝ) (n j : ℕ) (y : Y) (hj : j+n = height T + 1) :
    (G).mass u n (node T y j) =
      ∑ x ∈ T.cell y j, u (node T x (height T + 1)) := by
  induction n generalizing j y with
  | zero =>
    rw [Nat.add_zero] at hj
    subst j
    rw [Game.mass, terminal, sum_singleton]
  | succ n ih =>
    rw [Game.mass]
    exact sum_children T y j _ _ (fun x _ => ih (j+1) x (by omega))

def hidden : Channel Y S := { C with paid := C.unread }

abbrev opt := (G).optimum (height T + 1) (root Y)

def overlapCost (t : ℝ) : ℝ := 1 - ∑ x, low (fun i => P t i x)

theorem private_optimum (t : ℝ)
    (hl : (G).Live t (height T + 1) (root Y))
    (hn : ∀ i, (G).law (height T + 1) (root Y) i t = 1)
    (same : C.paid = C.unread) :
    opt T C B H P t = overlapCost P t := by
  have he : (G).b = (G).a := by simp [game, same]
  unfold opt Game.optimum
  rw [(silent_minimum (G) he hl hn).csInf_eq, ← root_eq T (Classical.arbitrary Y),
    terminal_mass T C B H P _ _ _ _ (zero_add _), T.root]
  simp only [game, node, terminal, mass, sum_singleton, overlapCost]

theorem hidden_eventually (h : Perturbation B H P q) :
    opt T (hidden C) B H P =ᶠ[F] overlapCost P := by
  have r := game_root T (hidden C) B H P h
  filter_upwards [r.valid.live, r.law] with t ht hn
  exact private_optimum T (hidden C) B H P t ht hn rfl

lemma overlap_expansion (h : Perturbation B H P q) :
    Rem q (fun t => overlapCost P t - t * privateCost H) := by
  have hr (x : Y) : Rem q (fun t =>
      low (fun i => P t i x) - B.p x - t * common H x) := by
    have e : common H x = low (fun i => H i x) := (low_eq_inf _).symm
    rw [e]
    exact lowRem (p := fun t i => P t i x) (a := fun _ => B.p x)
      (d := fun i => H i x) (fun i => h.expansion i x)
  apply ((sumRem (s := univ) (u := fun x t =>
    low (fun i => P t i x) - B.p x - t * common H x) (fun x _ => hr x)).scale (-1)).eq
  refine eventually_of_forall fun t => ?_
  simp only [sum_sub_distrib, ← mul_sum, B.total, privateCost, overlapCost]
  ring

theorem hidden_expansion (h : Perturbation B H P q) :
    Rem q (fun t => opt T (hidden C) B H P t - t * privateCost H) := by
  apply (overlap_expansion B H P h).eq
  filter_upwards [hidden_eventually T C B H P h] with t ht
  rw [ht]

/-! ## Local amplification for genuine laws -/

theorem expansion (h : Perturbation B H P q) :
    Rem q (fun t => opt T C B H P t - t * price (experiment T C) B H) ∧
    Rem q (fun t => (G).cost (height T + 1) (root Y) Game.greedy t -
      t * price (experiment T C) B H) := by
  rw [← coefficient_eq T C B H P]
  have r := game_root T C B H P h
  exact ⟨Game.optimum_expansion r, Game.greedy_expansion r⟩

lemma value_at_zero (h : Perturbation B H P q) (h₀ : ∀ i, P 0 i = B.p) :
    opt T C B H P 0 = 0 := by
  exact (Game.at_zero (game_root T C B H P h) (by intro i; simp [game, h₀])).1

/-- Two right derivatives of actual infima, with the base point specified. -/
theorem right_derivatives (h : Perturbation B H P false) (h₀ : ∀ i, P 0 i = B.p) :
    HasDerivWithinAt (opt T C B H P) (price (experiment T C) B H) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (opt T (hidden C) B H P) (privateCost H) (Set.Ici 0) 0 := by
  refine ⟨?_, Game.deriv_right (value_at_zero T (hidden C) B H P h h₀)
    (hidden_expansion T C B H P h)⟩
  rw [← coefficient_eq T C B H P]
  exact (Game.right_derivatives (game_root T C B H P h)
    (by intro i; simp [game, h₀])).1

lemma leading {f : ℝ → ℝ} {d : ℝ} (h : Rem false (fun t => f t - t*d)) :
    Tendsto (fun t => f t / t) F (𝓝 d) := by
  have ho : (fun t => f t - t*d) =o[F] (fun t => t) := h
  have e := ho.tendsto_div_nhds_zero.add (tendsto_const_nhds (x := d))
  rw [zero_add] at e
  apply e.congr'
  filter_upwards [posT] with t ht
  field_simp
  ring

/-- The denominator stays positive on a punctured right neighborhood.
Division here is by the hidden optimum at t, not its linearization. -/
theorem amplification (h : Perturbation B H P false) (hp : 0 < privateCost H) :
    (∀ᶠ t in F, 0 < opt T (hidden C) B H P t) ∧
    Tendsto (fun t => opt T C B H P t / opt T (hidden C) B H P t) F
      (𝓝 (price (experiment T C) B H / privateCost H)) := by
  have hn := leading (f := opt T C B H P) (expansion T C B H P h).1
  have hd := leading (f := opt T (hidden C) B H P) (hidden_expansion T C B H P h)
  constructor
  · filter_upwards [posT, hd.eventually (lt_mem_nhds hp)] with t ht he
    exact (div_pos_iff_of_pos_right ht).mp he
  · apply (hn.div hd hp.ne').congr'
    filter_upwards [posT] with t ht
    rw [Pi.div_apply, div_div_eq_mul_div, div_mul_cancel₀ _ ht.ne']

/-- Every admissible tangent is realized by a common neighborhood of
strictly positive normalized laws. -/
def line (t : ℝ) (i : I) (x : Y) := B.p x + t * H i x

lemma line_valid (hb : ∀ i, ∑ x, H i x = 0) :
    Perturbation B H (line B H) q := by
  refine ⟨hb, ?_, ?_⟩
  · filter_upwards [tends.eventually (local_laws B H hb)] with t ht i
    exact (ht i).2
  · intro i x
    apply remZero.eq
    exact eventually_of_forall fun t => by unfold line; ring

lemma line_zero (i : I) : line B H 0 i = B.p := by funext x; simp [line]

/-- Set of limits of quotients of two game infima. Its definition makes
no reference to D, price, the routing problem, or a proposed limit value. -/
def localRates (I : Type) [Fintype I] [Nonempty I] : Set ℝ :=
  {r | ∃ (b : Base Y) (u : I → Y → ℝ) (p : ℝ → I → Y → ℝ),
    Perturbation b u p false ∧ (∀ i, p 0 i = b.p) ∧ 0 < privateCost u ∧
    (∀ᶠ t in F, 0 < opt T (hidden C) b u p t) ∧
    Tendsto (fun t => opt T C b u p t / opt T (hidden C) b u p t) F (𝓝 r)}

theorem rates_eq : localRates T C I = ratios I (experiment T C) := by
  ext r
  constructor
  · rintro ⟨b,u,p,h,_,hp,_,hr⟩
    exact ⟨b,u,h.balanced,hp,tendsto_nhds_unique hr (amplification T C b u p h hp).2⟩
  · rintro ⟨b,u,hu,hp,rfl⟩
    have h := line_valid (q := false) b u hu
    exact ⟨b,u,line b u,h,line_zero b u,hp,amplification T C b u (line b u) h hp⟩

/-- Chapter 3, (8), for local ratios of actual optimal costs on the same
tree. The routing maximum is attained. The left side is a supremum. -/
theorem theorem_eight [Nontrivial I] [Nontrivial Y] :
    (routed I (experiment T C)).Finite ∧
    IsGreatest (routed I (experiment T C)) (sSup (routed I (experiment T C))) ∧
    IsLUB (localRates T C I) (1 + sSup (routed I (experiment T C))) ∧
    sSup (localRates T C I) = 1 + sSup (routed I (experiment T C)) := by
  rw [rates_eq]
  exact theorem2 (experiment T C)

/-! ## Removing the deterministic continuation at finite t

This second description takes only the current leaf laws L. A closing node
has no children and generates no report. There is no common horizon,
base, tangent, or asymptotic parameter in the definition of Delivery.
-/

variable (L : I → Y → ℝ)

def stopped (v : Node Y) : Prop := v.2.sup T.n < v.1

lemma stopped_iff (y : Y) (j : ℕ) :
    stopped T (node T y j) ↔ T.n y < j := by
  constructor
  · exact fun h => lt_of_le_of_lt (le_sup (T.own y j)) h
  · cases j with
    | zero => exact fun h => False.elim (Nat.not_lt_zero _ h)
    | succ j =>
      intro h
      simp only [stopped, node, past_leaf y (Nat.le_of_lt_succ h), sup_singleton]
      exact h

def send (v : Node Y) (p : I → ℝ) (s : ℝ) (z : S) (w : Node Y) (i : I) : ℝ :=
  ((row T C C.unread v).p z * s + (row T C C.paid v).p z * (p i - s)) *
    (mass (L i) w.2 / mass (L i) v.2)

/-- Delivery v p s r means that at this history, input masses p support
common unread mass s now and total final unread mass r. Branch witnesses
can depend on the visible history. The common decision is a scalar. -/
inductive Delivery : Node Y → (I → ℝ) → ℝ → ℝ → Prop
  | close {v p s} (halt : stopped T v) (nonneg : 0 ≤ s) (bound : ∀ i, s ≤ p i) :
      Delivery v p s s
  | branch {v p s} (active : ¬ stopped T v) (nonneg : 0 ≤ s) (bound : ∀ i, s ≤ p i)
      (u r : S → Node Y → ℝ)
      (supply : ∀ z, ∑ w ∈ children T v, u z w ≤ (row T C C.unread v).p z * s)
      (sub : ∀ z, ∀ w ∈ children T v, Delivery w (send T C L v p s z w) (u z w) (r z w)) :
      Delivery v p s (∑ z, ∑ w ∈ children T v, r z w)

def stopCosts : Set ℝ :=
  {c | ∃ r, Delivery T C L (root Y) Game.unitP 1 r ∧ 1 - r = c}

def stopOpt : ℝ := sInf (stopCosts T C L)

lemma next_eq (t : ℝ) (n j : ℕ) (y : Y) {w : Node Y} (hw : w ∈ children T (node T y j))
    (p : I → ℝ) (s : ℝ) (z : S) :
    (G).step n (node T y j) t p s z w = send T C (P t) (node T y j) p s z w := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hw
  change (G).step n (node T y j) t p s z (node T x (j+1)) =
    send T C (P t) (node T y j) p s z (node T x (j+1))
  funext i
  have law (m k : ℕ) (u : Y) : (G).law m (node T u k) i t = mass (P t i) (T.cell u k) :=
    game_mass T C B H P (P t i) m k u
  simp only [Game.step, Game.cond, Game.mix, law, send]
  congr 1
  change (G).b _ _ * p i + ((G).a _ _ - (G).b _ _) * s =
    (G).a (node T y j) z * s + (G).b (node T y j) z * (p i - s)
  ring

/-- Stopping a plan early can only increase its unread reward. -/
theorem prune {t : ℝ} {n j : ℕ} {y : Y} {p : I → ℝ} {π : Game.Plan I (Node Y) S}
    (hj : j+n = height T + 1) (h : (G).Feasible t n (node T y j) π p) :
    ∃ r, Delivery T C (P t) (node T y j) p (π [] p) r ∧
      (G).reward t n (node T y j) π p ≤ r := by
  induction n generalizing y j π p with
  | zero =>
    have halt := (stopped_iff T y j).mpr (by have := height_le T y; omega)
    exact ⟨_, .close halt h.local_bounds.1 h.local_bounds.2, h.reward_bounds.2⟩
  | succ n ih =>
    by_cases halt : stopped T (node T y j)
    · exact ⟨_, .close halt h.local_bounds.1 h.local_bounds.2, h.reward_bounds.2⟩
    let v := node T y j
    let b := (G).nextP t n v π p
    let u := fun z w => Game.tail π z w [] (b z w)
    have sub (z : S) (w : Node Y) : ∃ r, w ∈ children T v →
        Delivery T C (P t) w (send T C (P t) v p (π [] p) z w) (u z w) r ∧
        (G).reward t n w (Game.tail π z w) (b z w) ≤ r := by
      by_cases hw : w ∈ children T v
      · have hw' := hw
        obtain ⟨x, _, rfl⟩ := mem_image.mp hw
        rw [← next_eq T C B H P t n j y hw']
        obtain ⟨r,hr⟩ := ih (y := x) (j := j+1) (by omega) (h.2.2 z _ hw')
        exact ⟨r,fun _ => hr⟩
      · exact ⟨0,fun hw' => False.elim (hw hw')⟩
    choose r hr using sub
    refine ⟨_, .branch halt h.local_bounds.1 h.local_bounds.2 u r h.2.1
      (fun z w hw => (hr z w hw).1), ?_⟩
    rw [Game.reward]
    exact sum_le_sum fun z _ => sum_le_sum fun w hw => (hr z w hw).2

/-! The reverse construction selects a continuation for every report and
child. Its root decision and its history table do not inspect the input. -/

def realize {V : Type} (A : Game I V S) (t : ℝ) (n : ℕ) (v : V)
    (p : I → ℝ) (s r : ℝ) : Prop :=
  ∃ π, π [] p = s ∧ A.Feasible t n v π p ∧ A.reward t n v π p = r

lemma assemble {V : Type} (A : Game I V S) {t : ℝ} {n : ℕ} {v : V}
    {p : I → ℝ} {s : ℝ} (hs : 0 ≤ s) (hp : ∀ i, s ≤ p i)
    (u r : S → V → ℝ) (hu : ∀ z, ∑ w ∈ A.kids v, u z w ≤ A.a v z * s)
    (sub : ∀ z, ∀ w ∈ A.kids v, realize A t n w (A.step n v t p s z w) (u z w) (r z w)) :
    realize A t (n+1) v p s (∑ z, ∑ w ∈ A.kids v, r z w) := by
  classical
  let b := A.step n v t p s
  have aux (z : S) (w : V) : ∃ π : Game.Plan I V S, w ∈ A.kids v →
      π [] (b z w) = u z w ∧ A.Feasible t n w π (b z w) ∧ A.reward t n w π (b z w) = r z w := by
    by_cases hw : w ∈ A.kids v
    · obtain ⟨π,hπ⟩ := sub z w hw
      exact ⟨π,fun _ => hπ⟩
    · exact ⟨Game.greedy,fun h => False.elim (hw h)⟩
  choose next hnext using aux
  let π : Game.Plan I V S := fun l => match l with
    | [] => fun _ => s
    | (z,w) :: tail => next z w tail
  refine ⟨π,rfl,⟨⟨hs,hp⟩,?_,fun z w hw => (hnext z w hw).2.1⟩,?_⟩
  · intro z
    exact le_trans (le_of_eq (sum_congr rfl fun w hw => (hnext z w hw).1)) (hu z)
  · rw [Game.reward]
    exact sum_congr rfl fun z _ => sum_congr rfl fun w hw => (hnext z w hw).2.2

/-- On a completed path the only child is the same singleton at the
next depth. Its conditional is one. A zero row receives zero supply. -/
lemma continue_at_leaf {t : ℝ} {n j : ℕ} {y : Y} {p : I → ℝ} {s : ℝ}
    (halt : stopped T (node T y j)) (hl : (G).Live t n (node T y j))
    (hs : 0 ≤ s) (hp : ∀ i, s ≤ p i) :
    realize (G) t n (node T y j) p s s := by
  induction n generalizing j p s with
  | zero => exact ⟨fun _ _ => s,rfl,⟨hs,hp⟩,rfl⟩
  | succ n ih =>
    have hj := (stopped_iff T y j).mp halt
    have cell : T.cell y j = {y} := by
      cases j with
      | zero => omega
      | succ j => exact past_leaf y (Nat.le_of_lt_succ hj)
    let v := node T y j
    let w := node T y (j+1)
    have ek : (G).kids v = {w} := by
      change (T.cell y j).image (fun x => node T x (j+1)) = {w}
      rw [cell, image_singleton]
    have same : (G).b v = (G).a v := by
      have no : ¬ (0 < v.1 ∧ v.1 ≤ v.2.sup T.n) := fun h => (not_le_of_gt halt) h.2
      simp only [game, row, if_neg no]
    let u := fun (z : S) (_ : Node Y) => (G).a v z * s
    have total : (∑ z, ∑ a ∈ (G).kids v, u z a) = s := by
      simp only [ek, sum_singleton, u, ← sum_mul, Game.a1, one_mul]
    refine (congrArg (realize (G) t (n+1) v p s) total).mp (assemble (G) hs hp u u ?_ ?_)
    · intro z
      rw [ek, sum_singleton]
    · intro z a ha
      rw [ek, mem_singleton] at ha
      subst a
      have cond (i : I) : (G).cond n v w i t = 1 := by
        have e := hl.cond_sum i
        rw [show (G).kids (node T y j) = {w} from ek, sum_singleton] at e
        exact e
      have send_eq : (G).step n v t p s z w = fun i => (G).a v z * p i := by
        funext i
        simp only [Game.step, Game.mix, same, cond, sub_self, zero_mul, add_zero, mul_one]
      rw [send_eq]
      exact ih ((stopped_iff T y (j+1)).mpr (by omega)) (hl.2 _ (child_mem T y j))
        (mul_nonneg ((G).a0 v z) hs) (fun i => mul_le_mul_of_nonneg_left (hp i) ((G).a0 v z))

/-- Every feasible table on the original tree has a plan with exactly
the same reward on the padded tree. -/
theorem extend_delivery {t : ℝ} {n j : ℕ} {y : Y} {p : I → ℝ} {s r : ℝ}
    (hj : j+n = height T + 1) (hl : (G).Live t n (node T y j))
    (h : Delivery T C (P t) (node T y j) p s r) :
    realize (G) t n (node T y j) p s r := by
  induction n generalizing j y p s r with
  | zero =>
    cases h with
    | close halt hs hp => exact continue_at_leaf T C B H P halt hl hs hp
    | branch active => exact False.elim (active ((stopped_iff T y j).mpr
        (by have := height_le T y; omega)))
  | succ n ih =>
    cases h with
    | close halt hs hp => exact continue_at_leaf T C B H P halt hl hs hp
    | branch _ hs hp u r hu sub =>
      apply assemble (G) hs hp u r hu
      intro z w hw
      rw [next_eq T C B H P t n j y hw]
      have hw' := hw
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      exact ih (j := j+1) (y := x) (by omega) (hl.2 _ hw') (sub z _ hw')

/-- The two models accept exactly the same upper bounds on read cost,
whether or not an optimizer exists. -/
theorem budget_iff {t : ℝ} (hl : (G).Live t (height T + 1) (root Y)) (b : ℝ) :
    (∃ c ∈ (G).costs (height T + 1) (root Y) t, c ≤ b) ↔
    ∃ c ∈ stopCosts T C (P t), c ≤ b := by
  let y := Classical.arbitrary Y
  rw [← root_eq T y] at hl
  unfold stopCosts
  rw [← root_eq T y]
  constructor
  · rintro ⟨_,⟨π,⟨hs,hπ⟩,rfl⟩,hc⟩
    obtain ⟨r,hr,e⟩ := prune T C B H P (zero_add _) hπ
    rw [hs] at hr
    exact ⟨_,⟨r,hr,rfl⟩,(sub_le_sub_left e _).trans hc⟩
  · rintro ⟨_,⟨r,hr,rfl⟩,hc⟩
    obtain ⟨π,hs,hπ,e⟩ := extend_delivery T C B H P (zero_add _) hl hr
    exact ⟨_,⟨π,⟨hs,hπ⟩,rfl⟩,by rw [Game.cost,e]; exact hc⟩

lemma inf_eq_of_budgets {a b : Set ℝ} (ne : a.Nonempty) (bd : BddBelow a)
    (e : ∀ x, (∃ y ∈ a, y ≤ x) ↔ ∃ y ∈ b, y ≤ x) : sInf a = sInf b := by
  have nb : b.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy,_⟩ := (e x).mp ⟨x,hx,le_rfl⟩
    exact ⟨y,hy⟩
  have lb : sInf a ∈ lowerBounds b := by
    intro x hx
    obtain ⟨y,hy,h⟩ := (e x).mpr ⟨x,hx,le_rfl⟩
    exact (csInf_le bd hy).trans h
  refine le_antisymm (le_csInf nb lb) (le_csInf ne ?_)
  intro x hx
  obtain ⟨y,hy,h⟩ := (e x).mp ⟨x,hx,le_rfl⟩
  exact (csInf_le ⟨_,lb⟩ hy).trans h

theorem opt_eq_stop {t : ℝ} (hl : (G).Live t (height T + 1) (root Y)) :
    opt T C B H P t = stopOpt T C (P t) := by
  refine inf_eq_of_budgets ⟨_, Game.greedy, Game.live_greedy hl, rfl⟩ ?_
    (budget_iff T C B H P hl)
  refine ⟨0, ?_⟩
  rintro _ ⟨π,hπ,rfl⟩
  exact hπ.nonneg

theorem stop_eventually (h : Perturbation B H P q) :
    opt T C B H P =ᶠ[F] fun t => stopOpt T C (P t) := by
  filter_upwards [(game_root T C B H P h).valid.live] with t ht
  exact opt_eq_stop T C B H P ht

theorem stop_derivative (h : Perturbation B H P false) (h₀ : ∀ i, P 0 i = B.p) :
    HasDerivWithinAt (fun t => stopOpt T C (P t)) (price (experiment T C) B H)
      (Set.Ici 0) 0 := by
  apply Game.deriv_right
  · have live := (game_root T C B H P h).valid.live_zero (by intro i; simp [game,h₀])
    exact (opt_eq_stop T C B H P live).symm.trans (value_at_zero T C B H P h h₀)
  · have e := (expansion T C B H P h).1
    apply Rem.eq (q := false) e
    filter_upwards [stop_eventually T C B H P h] with t ht
    rw [ht]

theorem stop_amplification (h : Perturbation B H P false) (hp : 0 < privateCost H) :
    (∀ᶠ t in F, 0 < stopOpt T (hidden C) (P t)) ∧
    Tendsto (fun t => stopOpt T C (P t) / stopOpt T (hidden C) (P t)) F
      (𝓝 (price (experiment T C) B H / privateCost H)) := by
  obtain ⟨hd,hr⟩ := amplification T C B H P h hp
  have he := stop_eventually T (hidden C) B H P h
  refine ⟨?_,hr.congr' ((stop_eventually T C B H P h).div he)⟩
  filter_upwards [he,hd] with t ht hpos
  exact ht ▸ hpos

def stopRates (I : Type) [Fintype I] [Nonempty I] : Set ℝ :=
  {r | ∃ (b : Base Y) (u : I → Y → ℝ) (p : ℝ → I → Y → ℝ),
    Perturbation b u p false ∧ (∀ i, p 0 i = b.p) ∧ 0 < privateCost u ∧
    (∀ᶠ t in F, 0 < stopOpt T (hidden C) (p t)) ∧
    Tendsto (fun t => stopOpt T C (p t) / stopOpt T (hidden C) (p t)) F (𝓝 r)}

/-- No derivative quotient occurs in the definition of stopRates. -/
theorem stop_rates_eq : stopRates T C I = localRates T C I := by
  rw [rates_eq]
  ext r
  constructor
  · rintro ⟨b,u,p,h,_,hp,_,hr⟩
    exact ⟨b,u,h.balanced,hp,tendsto_nhds_unique hr (stop_amplification T C b u p h hp).2⟩
  · rintro ⟨b,u,hu,hp,rfl⟩
    have h := line_valid (q := false) b u hu
    exact ⟨b,u,line b u,h,line_zero b u,hp,stop_amplification T C b u (line b u) h hp⟩

/-- Equation (8) with neither padding nor first-order costs in the ratio. -/
theorem theorem_eight_stopped [Nontrivial I] [Nontrivial Y] :
    (routed I (experiment T C)).Finite ∧
    IsGreatest (routed I (experiment T C)) (sSup (routed I (experiment T C))) ∧
    IsLUB (stopRates T C I) (1 + sSup (routed I (experiment T C))) ∧
    sSup (stopRates T C I) = 1 + sSup (routed I (experiment T C)) := by
  rw [stop_rates_eq]
  exact theorem_eight T C

/-! ## Two distinctions that matter for interpreting the limit -/

/-- Summing out the records gives back a centered direction at each leaf. -/
lemma sum_signed {Z : Type} [Fintype Z] (W : Laws T Z)
    (u : Y → ℝ) (hu : ∑ y, u y = 0) (x : Y) :
    ∑ z, D W B u x z = u x := by
  let g := fun j => mass u (T.cell x j) / mass B.p (T.cell x j)
  unfold D
  rw [← mul_sum,sum_comm]
  calc
    _ = B.p x * ∑ k ∈ range (T.n x + 1), (g (k+1) - g k) := by
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [← sum_mul, W.total x k (Nat.le_of_lt_succ (mem_range.mp hk)), one_mul]
    _ = _ := by
      rw [sum_range_sub g]
      simp only [g, T.leaf, T.root, mass, sum_singleton, hu, zero_div, sub_zero]
      exact mul_div_cancel₀ _ (B.pos x).ne'

theorem private_le_price {Z : Type} [Fintype Z] (W : Laws T Z) (hb : ∀ i, ∑ y, H i y = 0) :
    privateCost H ≤ price W B H := by
  rw [price_eq, privateCost]
  apply neg_le_neg
  apply sum_le_sum
  intro x _
  obtain ⟨i,hi⟩ := common_hit H x
  rw [hi, ← sum_signed T B W (H i) (hb i) x]
  exact sum_le_sum fun _ _ => inf'_le _ (mem_univ i)

/-- The root score itself is never the positive scalar price.
The signed record sum followed by the negative minima is essential. -/
theorem root_score_lt_price (h : Perturbation B H P false) (hp : 0 < privateCost H) (i : I) :
    (G).score (height T + 1) (root Y) i < price (experiment T C) B H := by
  rw [(game_root T C B H P h).score_zero i]
  exact hp.trans_le (private_le_price T B H (experiment T C) h.balanced)

lemma square_right : Tendsto (fun t : ℝ => t * t) F F := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [mul_zero] using tends.mul tends
  · exact posT.mono fun _ ht => mul_pos ht ht

lemma flat_line (hb : ∀ i, ∑ y, H i y = 0) :
    Perturbation B (fun _ : I => fun _ => 0) (fun t => line B H (t*t)) false := by
  have h := line_valid (q := false) B H hb
  refine ⟨by simp, square_right.eventually h.normalized, ?_⟩
  intro i x
  have e : Rem false (fun t => t*t) := squareSmall
  apply (e.scale (H i x)).eq
  exact eventually_of_forall fun t => by unfold line; ring

lemma zero_price {Z : Type} [Fintype Z] (W : Laws T Z) :
    price W B (fun _ : I => fun _ => 0) = 0 := by
  rw [price_eq]
  simp only [D, mass, sum_const_zero, zero_div, sub_zero, mul_zero, ← low_eq_inf, low_const,
    neg_zero]

/-- Replacing t by t² preserves *every* attainable local rate while making
both first derivatives vanish. Eventual positive denominator alone cannot
justify the quotient of derivatives. -/
theorem flat_realization {r : ℝ} (hr : r ∈ stopRates T C I) :
    1 ≤ r ∧ ∃ (b : Base Y) (p : ℝ → I → Y → ℝ),
      Perturbation b (fun _ : I => fun _ => 0) p false ∧ (∀ i, p 0 i = b.p) ∧
      (∀ K : Channel Y S, HasDerivWithinAt (fun t => stopOpt T K (p t)) 0 (Set.Ici 0) 0) ∧
      (∀ᶠ t in F, 0 < stopOpt T (hidden C) (p t)) ∧
      Tendsto (fun t => stopOpt T C (p t) / stopOpt T (hidden C) (p t)) F (𝓝 r) := by
  rw [stop_rates_eq,rates_eq] at hr
  obtain ⟨b,u,hb,hp,rfl⟩ := hr
  have h := flat_line b u hb
  have e : ∀ i, line b u (0*0) i = b.p := by simp only [mul_zero, line_zero, implies_true]
  obtain ⟨hd,hl⟩ := stop_amplification T C b u (line b u) (line_valid b u hb) hp
  refine ⟨(one_le_div hp).mpr (private_le_price T b u (experiment T C) hb),
    b,fun t => line b u (t*t),h,e,?_,square_right.eventually hd,hl.comp square_right⟩
  intro K
  have he := stop_derivative T K b _ _ h e
  rw [zero_price] at he
  exact he

/-- Nonvacuity in the regime of (8). -/
theorem rates_nonempty [Nontrivial I] [Nontrivial Y] :
    (stopRates T C I).Nonempty := by
  rw [stop_rates_eq,rates_eq]
  exact ratios_ne (experiment T C)

/-- For any strict target below (8), a single fixed marked segment beats
it at every sufficiently small positive t. Its hidden optimum is exactly
t. In particular, there is no need to change the base with t. -/
theorem sharp_marked [Nontrivial I] [Nontrivial Y] {a : ℝ}
    (ha : a < 1 + sSup (routed I (experiment T C))) :
    ∃ (b : Base Y) (m : I → Y), Spread m ∧
      ∀ᶠ t in F, let p := line b (direction b m) t
        (∀ i y, 0 < p i y) ∧ (∀ i, ∑ y, p i y = 1) ∧
        stopOpt T (hidden C) p = t ∧ a < stopOpt T C p / stopOpt T (hidden C) p := by
  have lub := (theorem_eight_stopped (I := I) T C).2.2.1
  have ex : ∃ r ∈ stopRates T C I, a < r := by
    by_contra h
    exact (not_le_of_gt ha) (lub.2 fun r hr => le_of_not_gt fun e => h ⟨r,hr,e⟩)
  obtain ⟨r,hr,har⟩ := ex
  rw [stop_rates_eq,rates_eq] at hr
  obtain ⟨b,u,hb,hp,rfl⟩ := hr
  obtain ⟨m,hm,h⟩ := first_reduction (experiment T C) b u hb hp
  obtain ⟨hz,hc,he⟩ := realize_marks (experiment T C) b m hm
  have hv := line_valid (q := false) b (direction b m) hz
  have limit := (stop_amplification T C b _ _ hv (hc.symm ▸ zero_lt_one)).2
  rw [hc, div_one, he] at limit
  have eq := (stop_eventually T (hidden C) b _ _ hv).symm.trans (hidden_eventually T C b _ _ hv)
  refine ⟨b,m,hm,?_⟩
  filter_upwards [posT, tends.eventually (gt_mem_nhds zero_lt_one), eq,
    limit.eventually (lt_mem_nhds (har.trans_le h))] with t ht hu ht' ha'
  obtain ⟨pos,norm,common_eq⟩ := marked_segment b hm ht hu
  refine ⟨pos,norm,ht'.trans ?_,ha'⟩
  simpa only [overlapCost, low_eq_inf, common, line] using common_eq

#print axioms score_eq
#print axioms game_root
#print axioms weight_eq
#print axioms record_eq
#print axioms sum_records_eq
#print axioms coefficient_eq
#print axioms silent_minimum
#print axioms private_optimum
#print axioms expansion
#print axioms right_derivatives
#print axioms amplification
#print axioms rates_eq
#print axioms theorem_eight
#print axioms prune
#print axioms extend_delivery
#print axioms budget_iff
#print axioms opt_eq_stop
#print axioms stop_derivative
#print axioms stop_amplification
#print axioms stop_rates_eq
#print axioms theorem_eight_stopped
#print axioms private_le_price
#print axioms root_score_lt_price
#print axioms flat_realization
#print axioms rates_nonempty
#print axioms sharp_marked

end Switch.Join
