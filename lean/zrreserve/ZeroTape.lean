import Reserve

/-!
# Exact immediate outputs on a finite private tape

A tree already has three root actions. Inspecting the root distinguishes a
zero-read leaf from a one-read leaf, even when their returned symbols agree.
All masses below are unconditional, including on a table with no residual mass.
-/

noncomputable section
open Finset SquareFlow
namespace Matched

variable {I J Y : Type}

/-- The event that the root itself returns y, before seeing either input. -/
def atRoot (y : Y) : Y ⊕ Bool → ℝ := Sum.elim (hit y) (fun _ => 0)

def zeroMass (d : Draw (Tree I J Y)) (y : Y) : ℝ :=
  d.mean (fun t => atRoot y t.first)

/-- Count the addresses actually visited by the interpreter on this seed. -/
def readCount (t : Tree I J Y) (i : I) (j : J) : ℕ :=
  match t.first with
  | .inl _ => 0
  | .inr _ => if (t.run i j).1 then 2 else 1

/-- Even at a fixed input, the returned flag and symbol alone lose
the distinction between an immediate leaf and a one-address leaf. -/
theorem no_count_from_run (i : I) (j : J) (y : Y) :
    ¬ ∃ c : Bool × Y → ℕ, ∀ t : Tree I J Y, c (t.run i j) = readCount t i j := by
  rintro ⟨c, hc⟩
  let s : Tree I J Y := ⟨.inl y, fun _ => ⟨some y, fun _ => y⟩,
    fun _ => ⟨some y, fun _ => y⟩⟩
  have h₀ : c (false, y) = 0 := hc s
  have h₁ : c (false, y) = 1 := hc { s with first := .inr false }
  exact Nat.zero_ne_one (h₀.symm.trans h₁)

def expectedReads (d : Draw (Tree I J Y)) (i : I) (j : J) : ℝ :=
  d.mean (fun t => (readCount t i j : ℝ))

variable [Fintype Y]
variable {P : I → J → Y → ℝ} {a g : Y → ℝ} {d : Draw (Tree I J Y)} {x : ℝ}

private theorem root_partition (t : Tree I J Y) (i : I) (j : J) :
    (∑ y, atRoot y t.first) + (readCount t i j : ℝ) = 1 + readAgain (t.run i j) := by
  cases h : t.first with
  | inl z =>
    have hz : ∑ y, hit y z = 1 := delivered_sum (false, z)
    simp [atRoot, readCount, Tree.run, h, readAgain, hz]
  | inr b =>
    cases h' : (t.run i j).1 <;> simp [atRoot, readCount, h, h', readAgain, one_add_one_eq_two]

theorem expectedReads_eq (d : Draw (Tree I J Y)) (i : I) (j : J) :
    expectedReads d i j = 1 - (∑ y, zeroMass d y) + twice d i j := by
  have h := congrArg d.mean (funext (fun t => root_partition t i j))
  rw [Draw.mean_add, Draw.mean_add, Draw.mean_const] at h
  unfold expectedReads zeroMass twice
  rw [Draw.mean_sum]
  linarith only [h]

theorem twice_nonneg (d : Draw (Tree I J Y)) (i : I) (j : J) : 0 ≤ twice d i j := by
  rw [← d.mean_const 0]
  apply d.mean_mono
  intro t
  unfold readAgain
  split <;> simp

/-! Necessity. Split each stopped event into its actual root and the two
one-address leaves. No independence between decisions on a seed is needed. -/

private def onLeft (t : Tree I J Y) (i : I) (y : Y) : ℝ :=
  match t.first with
  | .inr false => Option.elim (t.onA i).stop 0 (hit y)
  | _ => 0

private def onRight (t : Tree I J Y) (j : J) (y : Y) : ℝ :=
  match t.first with
  | .inr true => Option.elim (t.onB j).stop 0 (hit y)
  | _ => 0

private theorem split_leaf (t : Tree I J Y) (i : I) (j : J) (y : Y) :
    stopped y (t.run i j) = atRoot y t.first + (onLeft t i y + onRight t j y) := by
  rcases h : t.first with z | (_ | _) <;>
    simp [Tree.run, h, Continuation.stopped_eq, atRoot, onLeft, onRight]
  rfl

private theorem option_nonneg (o : Option Y) (y : Y) : 0 ≤ Option.elim o 0 (hit y) := by
  cases o <;> simp [hit]
  split <;> simp

/-- Recover unconditional one-read masses and the entire second-read profile. -/
theorem Returns.split_zero (hd : Returns P d) :
    (∀ y, 0 ≤ zeroMass d y) ∧
    ∃ (u : Y → I → ℝ) (v : Y → J → ℝ),
      (∀ y i, 0 ≤ u y i) ∧ (∀ y j, 0 ≤ v y j) ∧
      (∀ y i j, u y i + v y j ≤ P i j y - zeroMass d y) ∧
      ∀ i j, twice d i j = 1 - ((∑ y, zeroMass d y) + ∑ y, (u y i + v y j)) := by
  let u := fun y i => d.mean (fun t => onLeft t i y)
  let v := fun y j => d.mean (fun t => onRight t j y)
  have ht : TapeRealizes d P (fun i j y => zeroMass d y + (u y i + v y j)) := by
    refine ⟨hd, fun i j y => ?_⟩
    simp only [split_leaf, Draw.mean_add, zeroMass, u, v]
  refine ⟨?_, u, v, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [← d.mean_const 0]
    apply d.mean_mono
    intro t
    cases t.first <;> simp [atRoot, hit]
    split <;> simp
  · intro y i
    rw [← d.mean_const 0]
    apply d.mean_mono
    intro t
    rcases h : t.first with _ | (_ | _) <;> simp [onLeft, h, option_nonneg]
  · intro y j
    rw [← d.mean_const 0]
    apply d.mean_mono
    intro t
    rcases h : t.first with _ | (_ | _) <;> simp [onRight, h, option_nonneg]
  · intro y i j
    exact le_sub_iff_add_le'.mpr ((tape_necessary ht).1.dominated i j y)
  · intro i j
    rw [← sum_add_distrib]
    exact ht.price_eq i j

theorem Returns.reserve (hd : Returns P d) (hc : ∀ i j, twice d i j ≤ x) :
    Reserve P (zeroMass d) x := by
  obtain ⟨ha, u, v, hu, hv, hp, ht⟩ := hd.split_zero
  refine ⟨ha, u, v, hu, hv, hp, fun i j => ?_⟩
  linarith only [ht i j, hc i j]


/-! Sufficiency. Put a at the root, with the two remaining probabilities
chosen once for all inputs. Allocate one-read mass locally, then complete
both read orders with the same conditional residual law. -/

private def rootLaw (a : Y → ℝ) (q r : ℝ) (ha : ∀ y, 0 ≤ a y)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : (∑ y, a y) + (r + q) = 1) : Law (Y ⊕ Bool) where
  prob := Sum.elim a (fun b => if b then r else q)
  nonneg := by
    rintro (y | (_ | _))
    · exact ha y
    · exact hq
    · exact hr
  mass := by rw [Fintype.sum_sum_type, Fintype.sum_bool]; exact hs

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

private theorem compile_root (s : Policy I J Y) :
    ∃ d : Draw (Tree I J Y), TapeRealizes d s.total s.early ∧ zeroMass d = s.blind := by
  obtain ⟨d, ht, hr⟩ := s.to_tape
  refine ⟨d, ht, funext (fun y => ?_)⟩
  unfold zeroMass
  rw [hr (atRoot y), Fintype.sum_sum_type]
  simp [atRoot, sum_hit (fun z => s.start.prob (.inl z)), Policy.blind]

/-- The compiler preserves every cell's cost, even if some root action
has probability zero. In particular, it never converts a root answer into a read. -/
theorem realize_reserved (hr : ∀ i j, ∑ y, P i j y = 1) (ha : ∀ y, 0 ≤ a y)
    (u : Y → I → ℝ) (v : Y → J → ℝ)
    (hu : ∀ y i, 0 ≤ u y i) (hv : ∀ y j, 0 ≤ v y j)
    (hp : ∀ y i j, u y i + v y j ≤ P i j y - a y) :
    ∃ d : Draw (Tree I J Y), Returns P d ∧ zeroMass d = a ∧
      ∀ i j, twice d i j = 1 - ((∑ y, a y) + ∑ y, (u y i + v y j)) := by
  let p := fun i j y => a y + (u y i + v y j)
  have hb : Bounds P p :=
    ⟨fun i j y => add_nonneg (ha _) (add_nonneg (hu _ _) (hv _ _)),
     fun i j y => le_sub_iff_add_le'.mp (hp y i j), hr⟩
  let q := peak (fun i y => u y i)
  let r := 1 - (∑ y, a y) - q
  obtain ⟨i₀, hi⟩ : ∃ i, q = ∑ y, u y i := peak_attained (fun i y => u y i)
  have capA (i : I) : ∑ y, u y i ≤ q := le_peak (fun i y => u y i) i
  have capB (j : J) : ∑ y, v y j ≤ r := by
    have h := hb.early_le_one i₀ j
    simp only [p, sum_add_distrib] at h
    dsimp only [r]
    linarith only [h, hi]
  have hq : 0 ≤ q := hi.symm ▸ sum_nonneg (fun y _ => hu y i₀)
  have hr' : 0 ≤ r :=
    (sum_nonneg (fun y _ => hv y (Classical.arbitrary J))).trans (capB _)
  have hs : (∑ y, a y) + (r + q) = 1 := by dsimp only [r]; ring
  let s : Policy I J Y := {
    start := rootLaw a q r ha hq hr' hs
    afterA := fun i => Law.step q (fun y => u y i) (fun y => hu y i) (capA i)
    afterB := fun j => Law.step r (fun y => v y j) (fun y => hv y j) (capB j)
    lastAB := hb.residual
    lastBA := fun j i => hb.residual i j }
  have he : s.early = p := by
    funext i j y
    change a y + q * (Law.step q _ (fun y => hu y i) (capA i)).prob (some y) +
      r * (Law.step r _ (fun y => hv y j) (capB j)).prob (some y) = _
    rw [Law.step_stop, Law.step_stop, add_assoc]
  have ht : s.total = P := by
    funext i j y
    have hprice : s.price i j = 1 - ∑ z, p i j z := by
      have h := s.early_add_price i j
      rw [he] at h
      exact eq_sub_of_add_eq' h
    unfold Policy.total
    rw [he]
    change p i j y + (s.ab i * (hb.residual i j).prob y +
        s.ba j * (hb.residual i j).prob y) = _
    rw [← add_mul, ← Policy.price, hprice, hb.residual_apply, add_sub_cancel]
  obtain ⟨d, hd, hroot⟩ := compile_root s
  rw [ht, he] at hd
  refine ⟨d, hd.1, hroot, fun i j => ?_⟩
  rw [← sum_add_distrib]
  exact hd.price_eq i j

/-- The exact operational meaning of Reserve, with the immediate law fixed. -/
theorem reserve_tape_iff (hr : ∀ i j, ∑ y, P i j y = 1) (a : Y → ℝ) (x : ℝ) :
    Reserve P a x ↔ ∃ d : Draw (Tree I J Y),
      Returns P d ∧ zeroMass d = a ∧ ∀ i j, twice d i j ≤ x := by
  constructor
  · rintro ⟨ha, u, v, hu, hv, hp, hc⟩
    obtain ⟨d, hd, hz, ht⟩ := realize_reserved hr ha u v hu hv hp
    refine ⟨d, hd, hz, fun i j => ?_⟩
    linarith only [ht i j, hc i j]
  · rintro ⟨d, hd, rfl, hc⟩
    exact hd.reserve hc


/-! The maximum is over inputs, after averaging over one private tape. -/

def worstInput (f : I → J → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun z : I × J => f z.1 z.2)

theorem worstInput_attained (f : I → J → ℝ) :
    ∃ i j, worstInput f = f i j := by
  obtain ⟨⟨i,j⟩, _, h⟩ := exists_mem_eq_sup' univ_nonempty (fun z : I × J => f z.1 z.2)
  exact ⟨i, j, h⟩

theorem le_worstInput (f : I → J → ℝ) (i : I) (j : J) : f i j ≤ worstInput f :=
  le_sup' (fun z : I × J => f z.1 z.2) (mem_univ (i, j))

theorem worstInput_le_iff (f : I → J → ℝ) (x : ℝ) :
    worstInput f ≤ x ↔ ∀ i j, f i j ≤ x := by
  refine ⟨fun h i j => (le_worstInput f i j).trans h, fun h => ?_⟩
  obtain ⟨i, j, he⟩ := worstInput_attained f
  exact he.trans_le (h i j)

theorem worst_expectedReads (d : Draw (Tree I J Y)) :
    worstInput (expectedReads d) =
      1 - (∑ y, zeroMass d y) + worstInput (twice d) := by
  apply le_antisymm
  · rw [worstInput_le_iff]
    intro i j
    rw [expectedReads_eq]
    exact add_le_add_left (le_worstInput _ i j) _
  · obtain ⟨i, j, he⟩ := worstInput_attained (twice d)
    rw [he, ← expectedReads_eq]
    exact le_worstInput _ i j

/-- At fixed zero-read probability the scalar budget has a tape witness. -/
theorem reserve_total_iff (hr : ∀ i j, ∑ y, P i j y = 1) (b x : ℝ) :
    (∃ a : Y → ℝ, (∑ y, a y) = b ∧ Reserve P a x) ↔
      ∃ d : Draw (Tree I J Y), Returns P d ∧ (∑ y, zeroMass d y) = b ∧
        worstInput (twice d) ≤ x := by
  simp_rw [reserve_tape_iff hr, worstInput_le_iff]
  constructor
  · rintro ⟨a, hb, d, hd, rfl, hc⟩
    exact ⟨d, hd, hb, hc⟩
  · rintro ⟨d, hd, hb, hc⟩
    exact ⟨_, hb, d, hd, rfl, hc⟩

/-- A two-sided characterization, including attainment, of the objective
at fixed b. It makes no assumption that the algebraic frontier exists. -/
theorem frontier_expected_iff (hr : ∀ i j, ∑ y, P i j y = 1) (b t : ℝ) :
    Frontier P b t ↔ IsLeast
      {c : ℝ | ∃ d : Draw (Tree I J Y), Returns P d ∧
        (∑ y, zeroMass d y) = b ∧ worstInput (expectedReads d) = c} (1 - b + t) := by
  unfold Frontier
  simp_rw [reserve_total_iff hr]
  constructor
  · intro hf
    obtain ⟨d, hd, hb, hc⟩ := (hf t).mpr le_rfl
    have he := le_antisymm hc ((hf _).mp ⟨d, hd, hb, le_rfl⟩)
    constructor
    · exact ⟨d, hd, hb, by rw [worst_expectedReads, hb, he]⟩
    · rintro c ⟨e, he', hb', rfl⟩
      rw [worst_expectedReads, hb']
      exact add_le_add_left ((hf _).mp ⟨e, he', hb', le_rfl⟩) _
  · rintro ⟨⟨d, hd, hb, he⟩, hl⟩ x
    constructor
    · rintro ⟨e, he', hb', hc⟩
      have h := hl (show worstInput (expectedReads e) ∈ _ from ⟨e, he', hb', rfl⟩)
      rw [worst_expectedReads, hb'] at h
      exact (le_of_add_le_add_left h).trans hc
    · intro hx
      rw [worst_expectedReads, hb] at he
      exact ⟨d, hd, hb, (add_left_cancel he).le.trans hx⟩


/-! Raising the immediate law. For a single answer, trim the increase
from both one-read masses, stopping at zero. Their sum loses at most twice
the increase, while the immediate answer saves two reads. -/

private theorem trim_cap {u v a z p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : z ≤ a) (ha : a ≤ p) (hp : u + v ≤ p - z) :
    max 0 (u - (a - z)) + max 0 (v - (a - z)) ≤ p - a := by
  simp only [max_def]
  split_ifs <;> linarith only [hu, hv, hz, ha, hp]

/-- One replacement tape works for every input. Neither optimality nor
a uniform cost for the original tape is assumed. -/
theorem Returns.raise_zero (hd : Returns P d) (hr : ∀ i j, ∑ y, P i j y = 1)
    (hz : ∀ y, zeroMass d y ≤ a y) (ha : ∀ i j y, a y ≤ P i j y) :
    ∃ e : Draw (Tree I J Y), Returns P e ∧ zeroMass e = a ∧
      ∀ i j, expectedReads e i j ≤ expectedReads d i j := by
  obtain ⟨h0, u, v, hu, hv, hp, ht⟩ := hd.split_zero
  let δ := fun y => a y - zeroMass d y
  let U := fun y i => max 0 (u y i - δ y)
  let V := fun y j => max 0 (v y j - δ y)
  obtain ⟨e, he, he0, he2⟩ := realize_reserved hr (fun y => (h0 y).trans (hz y)) U V
    (fun _ _ => le_max_left _ _) (fun _ _ => le_max_left _ _)
    (fun y i j => trim_cap (hu y i) (hv y j) (hz y) (ha i j y) (hp y i j))
  refine ⟨e, he, he0, fun i j => ?_⟩
  have h : (∑ y, (u y i + v y j)) - ((∑ y, δ y) + ∑ y, δ y) ≤
      ∑ y, (U y i + V y j) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro y _
    rw [add_sub_add_comm]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
  simp only [δ, sum_sub_distrib] at h
  rw [expectedReads_eq, expectedReads_eq, he0, he2, ht]
  linarith only [h]

theorem Returns.zero_le_floor (hd : Returns P d) (hg : FloorLaw P g) :
    ∀ y, zeroMass d y ≤ g y :=
  (hd.reserve (le_worstInput (twice d))).le_floor hg

/-- A tape with maximal total immediate probability must take every
individual minimum. -/
theorem floor_after_iff_frontier (hg : FloorLaw P g) (t : ℝ) :
    After P g t ↔ Frontier P (∑ y, g y) t := by
  have h (x : ℝ) : (∃ a : Y → ℝ, (∑ y, a y) = ∑ y, g y ∧ Reserve P a x) ↔
      Reserve P g x := by
    refine ⟨?_, fun hx => ⟨g, rfl, hx⟩⟩
    rintro ⟨a, he, hx⟩
    have hs : ∑ y, (g y - a y) = 0 := by rw [sum_sub_distrib, he, sub_self]
    have eq : g = a := by
      funext y
      exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
        (fun z _ => sub_nonneg.mpr (hx.le_floor hg z))).mp hs y (mem_univ y))
    exact eq.symm ▸ hx
  simp only [After, Frontier, h]

/-- At the floor, the fixed-total optimum is also globally optimal.
The comparison holds before taking the maximum over inputs. -/
theorem floor_optimal (hr : ∀ i j, ∑ y, P i j y = 1) (hg : FloorLaw P g)
    {u : ℝ} (hu : After P g u) :
    IsLeast {c : ℝ | ∃ d : Draw (Tree I J Y),
      Returns P d ∧ worstInput (expectedReads d) = c} (1 - (∑ y, g y) + u) := by
  have hf := (floor_after_iff_frontier hg u).mp hu
  obtain ⟨⟨d, hd, _, he⟩, hl⟩ := (frontier_expected_iff hr _ _).mp hf
  refine ⟨⟨d, hd, he⟩, ?_⟩
  rintro c ⟨e, he', rfl⟩
  obtain ⟨f, hP, hz, hc⟩ := he'.raise_zero hr (he'.zero_le_floor hg) hg.2.1
  apply le_trans (b := worstInput (expectedReads f))
  · exact hl ⟨f, hP, by rw [hz], rfl⟩
  · exact (worstInput_le_iff _ _).mpr (fun i j => (hc i j).trans (le_worstInput _ i j))


/-! The complete-overlap endpoint. The witness below has no reading
branches even on seeds of probability zero. -/

private def rootOnly (I J : Type) (w : Law Y) : Draw (Tree I J Y) where
  Seed := Y
  law := w
  decode y := ⟨.inl y, fun _ => ⟨some y, fun _ => y⟩, fun _ => ⟨some y, fun _ => y⟩⟩

theorem floor_full (hr : ∀ i j, ∑ y, P i j y = 1) (hg : FloorLaw P g)
    (hh : ∑ y, g y = 1) :
    (∀ i j, P i j = g) ∧ Frontier P 1 0 ∧
      ∃ d : Draw (Tree I J Y), Returns P d ∧ zeroMass d = g ∧
        (∀ k i j, readCount (d.decode k) i j = 0) ∧
        ∀ i j, twice d i j = 0 ∧ expectedReads d i j = 0 := by
  have hP (i : I) (j : J) : P i j = g := by
    have hs : ∑ y, (P i j y - g y) = 0 := by rw [sum_sub_distrib, hr, hh, sub_self]
    funext y
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun z _ => sub_nonneg.mpr (hg.2.1 i j z))).mp hs y (mem_univ y))
  let d := rootOnly I J (⟨g, hg.1, hh⟩ : Law Y)
  have hd : Returns P d := by
    intro i j y
    rw [hP]
    exact sum_hit g y
  have hz : zeroMass d = g := funext (fun y => sum_hit g y)
  have ht (i : I) (j : J) : twice d i j = 0 := d.mean_const 0
  refine ⟨hP, ?_, d, hd, hz, fun _ _ _ => rfl, fun i j => ⟨ht i j, ?_⟩⟩
  · have haf : After P g 0 := by
      intro x
      rw [reserve_tape_iff hr]
      constructor
      · rintro ⟨e, _, _, hc⟩
        exact (twice_nonneg e (Classical.arbitrary I) (Classical.arbitrary J)).trans (hc _ _)
      · intro hx
        exact ⟨d, hd, hz, fun i j => (ht i j).trans_le hx⟩
    exact hh ▸ (floor_after_iff_frontier hg 0).mp haf
  · rw [expectedReads_eq, hz, hh, ht, sub_self, add_zero]

/-! Existence without a postulated price. Apply common marginals directly
to P - a, which is nonnegative and need not be a probability law. -/

variable [Nonempty Y]

/-- The least feasible cap for any admissible vector is attained by
a single tape with the same second-read probability at every input. -/
theorem reserved_optimum (hr : ∀ i j, ∑ y, P i j y = 1)
    (ha : ∀ y, 0 ≤ a y) (hc : ∀ i j y, a y ≤ P i j y) :
    ∃ t : ℝ, After P a t ∧ ∃ d : Draw (Tree I J Y),
      Returns P d ∧ zeroMass d = a ∧ ∀ i j, twice d i j = t := by
  let p := fun y i j => P i j y - a y
  have hp (y : Y) (i : I) (j : J) : 0 ≤ p y i j := sub_nonneg.mpr (hc i j y)
  obtain ⟨w, hw, hmin⟩ := plan_min_extreme (fun y => clipped (p y))
  let s := ∑ y, ∑ i, ∑ j, w y i j * clipped (p y) i j
  have hs : 0 ≤ s := (common_marginals p hp 0).mp
    ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => le_rfl,
     fun y i j => by simpa only [zero_add] using hp y i j, fun _ _ => by simp⟩ w hw.1
  obtain ⟨u, v, _, _, hu, hv, hcap, _, _, _, _, _, he⟩ := (equal_cost p hp s hs).mp hmin
  obtain ⟨d, hd, hz, h2⟩ := realize_reserved hr ha u v hu hv hcap
  have ht (i : I) (j : J) : twice d i j = 1 - ((∑ y, a y) + s) := by rw [h2, he]
  refine ⟨_, ?_, d, hd, hz, ht⟩
  intro x
  constructor
  · rintro ⟨_, f, k, hf, hk, hb, ht'⟩
    have h : 1 - x - (∑ y, a y) ≤ s := (common_marginals p hp _).mp
      ⟨f, k, hf, hk, hb, fun i j => sub_le_iff_le_add'.mpr (ht' i j)⟩ w hw.1
    linarith only [h]
  · intro hx
    exact (reserve_tape_iff hr a x).mpr ⟨d, hd, hz, fun i j => (ht i j).trans_le hx⟩

/-- Equation (3) with an optimal tape and an attained F(h), for all h. -/
theorem zero_read_optimum (hr : ∀ i j, ∑ y, P i j y = 1) (hg : FloorLaw P g) :
    ∃ u : ℝ, Frontier P (∑ y, g y) u ∧
      IsLeast {c : ℝ | ∃ d : Draw (Tree I J Y),
        Returns P d ∧ worstInput (expectedReads d) = c} (1 - (∑ y, g y) + u) ∧
      ∃ d : Draw (Tree I J Y), Returns P d ∧ zeroMass d = g ∧
        ∀ i j, twice d i j = u ∧ expectedReads d i j = 1 - (∑ y, g y) + u := by
  obtain ⟨u, hu, d, hd, hz, ht⟩ := reserved_optimum hr hg.1 hg.2.1
  refine ⟨u, (floor_after_iff_frontier hg u).mp hu, floor_optimal hr hg hu,
    d, hd, hz, fun i j => ⟨ht i j, ?_⟩⟩
  rw [expectedReads_eq, hz, ht]

end Matched

#print axioms Matched.no_count_from_run
#print axioms Matched.expectedReads_eq
#print axioms Matched.Returns.split_zero
#print axioms Matched.realize_reserved
#print axioms Matched.reserve_tape_iff
#print axioms Matched.worst_expectedReads
#print axioms Matched.reserve_total_iff
#print axioms Matched.frontier_expected_iff
#print axioms Matched.Returns.raise_zero
#print axioms Matched.floor_optimal
#print axioms Matched.floor_full
#print axioms Matched.reserved_optimum
#print axioms Matched.zero_read_optimum
