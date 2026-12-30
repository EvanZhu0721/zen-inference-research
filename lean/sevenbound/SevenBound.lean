import Seven
import GridExtension
import Move

/-!
# A finite obstruction for the seven-term price

The tree uses long chords. We first test an arbitrary adjacent-chord
certificate against any finite posterior tree, by interpolating both
the proposed bound and the payoff. Only the latter's values at leaves
will matter. In particular we need no convexity of the payoff.
-/

noncomputable section

namespace SevenBound

open M3Interp SevenTerms

/-- A necessary inequality for any grid certificate. The root is a
node. Off-grid leaves get the interpolated payoff, not the original one. -/
theorem split_test {X Y Z : Grid} {x y z : ℝ} {f V : Field3}
    (T : Split X Y Z x y z) (hx : x ∈ X.nodes) (hy : y ∈ Y.nodes) (hz : z ∈ Z.nodes)
    (hc : GridTests X Y Z V) (hd : Below Grid.nodes X Y Z f V) :
    T.average (tri X Y Z f) ≤ V x y z := by
  have h := tri_concave hc
  have d : Below Grid.nodes X Y Z f (tri X Y Z V) := by
    intro a ha b hb c hcc
    rw [tri_node V ha hb hcc]
    exact hd a ha b hb c hcc
  exact (T.bound (tri_le h d) h).2.2.2.trans_eq (tri_node V hx hy hz)

/-- Only these five coordinates are used. Additional knots are allowed. -/
structure Knots (g : Grid) : Prop where
  low : (-25 : ℝ) ∈ g.nodes
  stop : (-1 : ℝ) ∈ g.nodes
  zero : (0 : ℝ) ∈ g.nodes
  go : (10 : ℝ) ∈ g.nodes
  high : (25 : ℝ) ∈ g.nodes

/-- Change the displayed indices of a tree by proved equalities. -/
private def atMean {g : Grid} {x y z a b c : ℝ} (T : Split g g g x y z)
    (hx : x = a) (hy : y = b) (hz : z = c) : Split g g g a b c :=
  hx ▸ hy ▸ hz ▸ T

private theorem average_atMean {g : Grid} {x y z a b c : ℝ} (T : Split g g g x y z)
    (hx : x = a) (hy : y = b) (hz : z = c) (f : Field3) :
    (atMean T hx hy hz).average f = T.average f := by
  subst a b c
  rfl

private def start : Weights := ⟨10/11, 1/11, by norm_num, by norm_num, by norm_num⟩
private def fair : Weights := ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num⟩
private def finish : Weights := ⟨3/10, 7/10, by norm_num, by norm_num, by norm_num⟩

private theorem start_mean : start.mean (-1) 10 = 0 := by norm_num [Weights.mean, start]
private theorem fair_mean : fair.mean (-25) 25 = 0 := by norm_num [Weights.mean, fair]
private theorem finish_mean : finish.mean (-25) 25 = 10 := by norm_num [Weights.mean, finish]

variable {g : Grid}

private def leaf (x y z : ℝ) (hx : x ∈ g.nodes) (hy : y ∈ g.nodes) (hz : z ∈ g.nodes) :
    Split g g g x y z :=
  .leaf x y z (g.nodes_sub hx) (g.nodes_sub hy) (g.nodes_sub hz)

/-- On disagreement of the last two signs, reveal the first sign. -/
private def disagree (h : Knots g) (y z : ℝ) (hy : y ∈ g.nodes) (hz : z ∈ g.nodes) :
    Split g g g 10 y z :=
  atMean (.first finish (leaf _ _ _ h.low hy hz) (leaf _ _ _ h.high hy hz))
    finish_mean rfl rfl

/-- A depth-four policy. The indices of each constructor enforce a
single active coordinate and its exact posterior mean. -/
def policy (h : Knots g) : Split g g g 0 0 0 :=
  let left : Split g g g 10 (-25) 0 :=
    atMean (.third fair (leaf _ _ _ h.go h.low h.low) (disagree h _ _ h.low h.high))
      rfl rfl fair_mean
  let right : Split g g g 10 25 0 :=
    atMean (.third fair (disagree h _ _ h.high h.low) (leaf _ _ _ h.go h.high h.high))
      rfl rfl fair_mean
  let proceed := atMean (.second fair left right) rfl fair_mean rfl
  atMean (.first start (leaf _ _ _ h.stop h.zero h.zero) proceed) start_mean rfl rfl

/-- Ordered endpoints. Nothing here assumes symmetry of the function. -/
def expectation (f : Field3) : ℝ :=
  (400 * f (-1) 0 0 +
    10 * f 10 (-25) (-25) + 3 * f (-25) (-25) 25 + 7 * f 25 (-25) 25 +
    3 * f (-25) 25 (-25) + 7 * f 25 25 (-25) + 10 * f 10 25 25) / 440

theorem policy_average (h : Knots g) (f : Field3) :
    (policy h).average f = expectation f := by
  simp only [policy, disagree, leaf, average_atMean, Split.average]
  unfold expectation Weights.mean start fair finish
  ring

/-- The interpolated and original payoffs agree at all seven leaves. -/
theorem policy_test (h : Knots g) {f V : Field3}
    (hc : GridTests g g g V) (hd : Below Grid.nodes g g g f V) :
    expectation f ≤ V 0 0 0 := by
  have e := split_test (policy h) h.zero h.zero h.zero hc hd
  rw [policy_average] at e
  unfold expectation at e
  rw [tri_node f h.stop h.zero h.zero, tri_node f h.go h.low h.low,
      tri_node f h.low h.low h.high, tri_node f h.high h.low h.high,
      tri_node f h.low h.high h.low, tri_node f h.high h.high h.low,
      tri_node f h.go h.high h.high] at e
  exact e


/-- A common linear test for any parent payoff and charge. -/
theorem expectation_gap (p c : Field3) (r : ℝ) :
    expectation (fun x y z => r * p x y z - c x y z) =
      r * expectation p - expectation c := by
  unfold expectation
  ring

theorem grid_ratio (h : Knots g) {p c V : Field3} {r : ℝ}
    (hc : GridTests g g g V) (h0 : V 0 0 0 ≤ 0)
    (hd : Below Grid.nodes g g g (fun x y z => r * p x y z - c x y z) V)
    (hp : 0 < expectation p) : r ≤ expectation c / expectation p := by
  have e := (policy_test h hc hd).trans h0
  rw [expectation_gap] at e
  exact (le_div_iff hp).mpr (sub_nonpos.mp e)

/-- Aggregation is justified separately for each cyclically invariant
quantity. In particular it is never imposed on the proposed table. -/
theorem five_points (f : Field3) (cyc : ∀ x y z, f x y z = f y z x) :
    expectation f =
      (200 * f (-1) 0 0 + 5 * f (-25) (-25) 10 + 5 * f 10 25 25 +
        3 * f (-25) (-25) 25 + 7 * f (-25) 25 25) / 220 := by
  unfold expectation
  rw [cyc 10 (-25) (-25), cyc 25 25 (-25), cyc 25 (-25) 25,
      cyc (-25) 25 (-25), cyc 25 (-25) (-25)]
  ring

/-- Equation (7), with the seven-term score and scale 25 from Seven. -/
def parent (x y z : ℝ) : ℝ := H (M₀ x y z) (M₁ x y z)
def gap (r : ℝ) (x y z : ℝ) : ℝ := r * parent x y z - B x y z

theorem parent_cycle (x y z : ℝ) : parent x y z = parent y z x := by
  unfold parent
  congr 1 <;> simp only [M₀, M₁] <;> ring

theorem bill_cycle (x y z : ℝ) : B x y z = B y z x := by
  unfold B costRow
  ring

theorem parent_mean : expectation parent = 381731 / 264 := by
  rw [five_points parent parent_cycle]
  norm_num [parent, M₀, M₁, H, term, max_def]

theorem bill_mean : expectation B = 16253392277 / 4274688 := by
  rw [five_points B bill_cycle]
  norm_num [B, costRow]
  norm_num [H, term, max_def]

theorem policy_ratio :
    0 < expectation parent ∧ expectation B / expectation parent = 16253392277 / 6180988352 := by
  rw [parent_mean, bill_mean]
  norm_num

theorem policy_gap (r : ℝ) :
    expectation (gap r) = r * (381731 / 264) - 16253392277 / 4274688 := by
  unfold gap
  rw [expectation_gap, parent_mean, bill_mean]

/-- Sharp for this one policy, without asserting optimality among trees. -/
theorem policy_threshold (r : ℝ) :
    expectation (gap r) ≤ 0 ↔ r ≤ 16253392277 / 6180988352 := by
  rw [policy_gap]
  constructor <;> intro h <;> linarith only [h]

theorem strict : (16253392277 : ℝ) / 6180988352 < 263 / 100 := by norm_num

theorem excess : expectation (gap (263 / 100)) = 65177219 / 106867200 := by
  rw [policy_gap]
  norm_num

/-- Any real table on any grid containing the five knots. -/
theorem grid_bound (h : Knots g) {V : Field3} {r : ℝ}
    (hc : GridTests g g g V) (h0 : V 0 0 0 = 0)
    (hd : Below Grid.nodes g g g (gap r) V) :
    r ≤ 16253392277 / 6180988352 ∧ (16253392277 : ℝ) / 6180988352 < 263 / 100 :=
  ⟨(grid_ratio h (p := parent) (c := B) (r := r) hc h0.le hd policy_ratio.1).trans_eq
    policy_ratio.2, strict⟩


/-- The fifteen knots of the manuscript, in exactly the order used by Seven. -/
def K : Grid where
  n := 14
  pos := by decide
  k := knot
  step := fun i hi => knot_strict (Nat.lt_succ_self i) (Nat.succ_lt_succ hi)

private theorem low_knot : knot 0 = -25 := by
  rw [knot, show plus 0 = 0 from rfl]
  norm_num

private theorem high_knot : knot 14 = 25 := by
  rw [knot, show plus 14 = 50 from rfl]
  norm_num

theorem K_knots : Knots K where
  low := ⟨0, by decide, low_knot⟩
  stop := ⟨6, by decide, by
    change knot 6 = -1
    rw [knot, show plus 6 = 24 from rfl]
    norm_num⟩
  zero := ⟨7, by decide, knot_center⟩
  go := ⟨13, by decide, by
    change knot 13 = 10
    rw [knot, show plus 13 = 35 from rfl]
    norm_num⟩
  high := ⟨14, by decide, high_knot⟩

theorem K_domain : K.domain = Set.Icc (-25 : ℝ) 25 := by
  change Set.Icc (knot 0) (knot 14) = _
  rw [low_knot, high_knot]

/-- The box version. Majorization need only hold on the grid. -/
theorem separate_bound {V : Field3} {r : ℝ}
    (hc : SeparatelyConcave K K K V) (h0 : V 0 0 0 = 0)
    (hd : Below Grid.nodes K K K (gap r) V) :
    r ≤ 16253392277 / 6180988352 ∧ (16253392277 : ℝ) / 6180988352 < 263 / 100 :=
  grid_bound K_knots (restrict_chords hc) h0 hd

/-! ## Equation (6) with the exact indexing convention of Seven -/

abbrev Table := ℕ → ℕ → ℕ → ℝ

/-- All uses of the array are confined to indices 0 through 14. -/
def Certificate (v : Table) (r : ℝ) : Prop :=
  (∀ i j k : Fin 15, gap r (knot i) (knot j) (knot k) ≤ v i j k) ∧
  (∀ i j : Fin 15, ∀ t : Fin 13,
    Adjacent (fun z => v z i j) t ∧
    Adjacent (fun z => v i z j) t ∧
    Adjacent (fun z => v i j z) t) ∧
  v 7 7 7 = 0

private def idx (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, i ≤ K.n ∧ knot i = x then h.choose else 0

private theorem idx_knot {i : ℕ} (hi : i ≤ K.n) : idx (knot i) = i := by
  have hex : ∃ j : ℕ, j ≤ K.n ∧ knot j = knot i := ⟨i, hi, rfl⟩
  rw [idx, dif_pos hex]
  obtain ⟨hj, eq⟩ := hex.choose_spec
  rcases lt_trichotomy hex.choose i with lt | e | gt
  · exact ((knot_strict lt (Nat.lt_succ_of_le hi)).ne eq).elim
  · exact e
  · exact ((knot_strict gt (Nat.lt_succ_of_le hj)).ne eq.symm).elim

private theorem line {u : ℕ → ℝ} (hc : ∀ t : Fin 13, Adjacent u t) :
    K.Chords (fun x => u (idx x)) := by
  intro i hi
  change i + 1 < 14 at hi
  change (knot (i+2) - knot (i+1)) * u (idx (knot i)) +
      (knot (i+1) - knot i) * u (idx (knot (i+2))) ≤
    ((knot (i+2) - knot (i+1)) + (knot (i+1) - knot i)) * u (idx (knot (i+1)))
  rw [idx_knot (i := i) (show i ≤ 14 by omega),
      idx_knot (i := i+2) (show i+2 ≤ 14 by omega),
      idx_knot (i := i+1) (show i+1 ≤ 14 by omega), sub_add_sub_cancel]
  exact hc ⟨i, by omega⟩

/-- An arbitrary indexed table gives grid data. Its dummy off-grid
values will never be used by the chord or domination tests. -/
theorem indexed_bound {v : Table} {r : ℝ} (hv : Certificate v r) :
    r ≤ 16253392277 / 6180988352 ∧ (16253392277 : ℝ) / 6180988352 < 263 / 100 := by
  obtain ⟨hd, hc, h0⟩ := hv
  let V : Field3 := fun x y z => v (idx x) (idx y) (idx z)
  have atNode {i : ℕ} (hi : i ≤ K.n) : idx (K.k i) = i := idx_knot hi
  apply grid_bound K_knots (V := V)
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
      simp only [V, atNode hj, atNode hk]
      exact line (u := fun i => v i j k) fun t =>
        (hc ⟨j, Nat.lt_succ_of_le hj⟩ ⟨k, Nat.lt_succ_of_le hk⟩ t).1
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨k, hk, rfl⟩
      simp only [V, atNode hi, atNode hk]
      exact line (u := fun j => v i j k) fun t =>
        (hc ⟨i, Nat.lt_succ_of_le hi⟩ ⟨k, Nat.lt_succ_of_le hk⟩ t).2.1
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      simp only [V, atNode hi, atNode hj]
      exact line (u := fun k => v i j k) fun t =>
        (hc ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ t).2.2
  · have h : idx 0 = 7 := knot_center ▸ idx_knot (i := 7) (by decide)
    simpa only [V, h] using h0
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
    simp only [V, atNode hi, atNode hj, atNode hk]
    exact hd ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ⟨k, Nat.lt_succ_of_le hk⟩

/-- Keeping Seven's entries fixes a smaller threshold than our obstruction. -/
theorem fixed_iff (r : ℝ) : Certificate table r ↔ r ≤ 2629 / 1000 :=
  ⟨fun h => (fixed_table_rate r).mp h.1,
   fun hr => ⟨(fixed_table_rate r).mpr hr, seven_terms.2.1, center⟩⟩


/-- Bounds on the supremum over all tables. No assumption of
attainment or uniqueness of a maximizing table enters the proof. -/
theorem rate_bracket :
    (2629 : ℝ) / 1000 ≤ sSup {r : ℝ | ∃ v, Certificate v r} ∧
    sSup {r : ℝ | ∃ v, Certificate v r} ≤ 16253392277 / 6180988352 := by
  let rates := {r : ℝ | ∃ v, Certificate v r}
  have start_mem : (2629 : ℝ) / 1000 ∈ rates := ⟨table, (fixed_iff _).mpr le_rfl⟩
  have bound : ∀ r ∈ rates, r ≤ 16253392277 / 6180988352 := by
    rintro r ⟨v, hv⟩
    exact (indexed_bound hv).1
  exact ⟨le_csSup ⟨_, fun {_} hr => bound _ hr⟩ start_mem, csSup_le ⟨_, start_mem⟩ bound⟩

/-! ## Independent realization using Move's finite conditional laws

The three local symbols are stop, negative sign and positive sign.
The last two children always hold their sign. The first child can
instead hold the stop symbol, which gives only partial evidence.
-/

namespace Signal

open M3Move

abbrev I := Fin 3
abbrev Ω := Fin 3

def reach (i : I) (b : Bool) : ℝ :=
  if i = 0 then (if b then 7/55 else 3/55) else 1

private theorem two_ne_zero : (2 : Ω) ≠ 0 := by decide
private theorem two_ne_one : (2 : Ω) ≠ 1 := by decide

def law : Laws I Ω where
  p i b x := if x = 0 then 1 - reach i b else if x = (if b then 2 else 1) then reach i b else 0
  nonneg := by
    intro i b x
    dsimp only [reach]
    split_ifs <;> norm_num
  total := by
    intro i b
    rw [Fin.sum_univ_three]
    cases b <;> norm_num [two_ne_zero, two_ne_one]
    ring_nf

def proceed (x : Ω) : Bool := decide (x ≠ 0)
def positive (x : Ω) : Bool := decide (x = 2)

def experiment : Tree I Ω :=
  let again := Tree.ask 0 positive .stop .stop
  .ask 0 proceed .stop (.ask 1 positive (.ask 2 positive .stop again)
    (.ask 2 positive again .stop))

/-- Expected terminal payoff under the independent fair auxiliary bits. -/
def value (f : Field3) (A : Box I Ω) : ℝ :=
  let l := law.ell A
  let s := post 25 l
  mass l * f (s 0) (s 1) (s 2)

theorem realize (f : Field3) : experiment.leaves root (value f) = expectation f := by
  simp only [experiment, Tree.leaves, value, mass, Fin.prod_univ_three, d, post]
  simp (config := {decide := true}) only [Laws.ell, Fin.sum_univ_three, law, reach,
    root, refineBox, proceed, positive, ite_true, ite_false, Bool.and_true, Bool.and_false]
  norm_num [two_ne_zero, two_ne_one, Ne.symm two_ne_zero, Ne.symm two_ne_one]
  unfold expectation
  ring_nf

theorem move_bound {F : (I → ℝ) → ℝ} {r : ℝ}
    (hc : AxisConcave 25 F) (h0 : F (fun _ => 0) = 0)
    (hd : ∀ s : I → ℝ, cube 25 s → gap r (s 0) (s 1) (s 2) ≤ F s) :
    r ≤ 16253392277 / 6180988352 ∧ (16253392277 : ℝ) / 6180988352 < 263 / 100 := by
  refine ⟨(policy_threshold r).mp ?_, strict⟩
  rw [← realize]
  exact (experiment.majorant law (by norm_num : (0 : ℝ) ≤ 25) hc
    (G := fun s => gap r (s 0) (s 1) (s 2)) hd).trans_eq h0

end Signal

#print axioms split_test
#print axioms policy_average
#print axioms grid_ratio
#print axioms policy_ratio
#print axioms policy_threshold
#print axioms excess
#print axioms grid_bound
#print axioms separate_bound
#print axioms indexed_bound
#print axioms fixed_iff
#print axioms rate_bracket
#print axioms Signal.realize
#print axioms Signal.move_bound

end SevenBound

end
