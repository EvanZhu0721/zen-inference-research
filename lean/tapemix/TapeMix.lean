import Paid
import Coins
import Mathlib.MeasureTheory.Integral.SetIntegral

/-!
# Finite private tapes

A single atom records the outputs and read sets on *all* inputs. Trees need
only exist on almost every tape. We choose one tree on each positive fiber
and integrate finite-valued observables by summing over those fibers.
-/

noncomputable section
namespace TapeMix

open MeasureTheory M3Paid M3Coins
variable {Ω : Type*} [MeasurableSpace Ω] {X Q Y : Type}

/-- A common labelled tree obeys the read budget on each input. -/
def Realizable (bit : X → Q → Bool) (u : X → Y) (s : X → Finset Q) : Prop :=
  ∃ (T : M3Paid.Tree Q) (label : T.Leaf → Y), ∀ x,
    label (T.run (bit x)) = u x ∧ T.probes (bit x) ≤ ((s x).card : ℝ)

section Fibers

variable {I : Type*} (μ : Measure Ω) (Z : Ω → I)

/-- Probability mass when the source measure is a probability measure. -/
def mass (i : I) : ℝ := (μ {ω | Z ω = i}).toReal

abbrev Support := {i : I // 0 < mass μ Z i}

/-- A positive fiber cannot consist entirely of exceptional points.
No measurability of a selector for the witnesses of `P` is involved. -/
theorem on_support {P : I → Prop} (h : ∀ᵐ ω ∂μ, P (Z ω)) (i : Support μ Z) :
    P i.val := by
  by_contra hi
  have hz : μ {ω | Z ω = i.val} = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro ω he hp
    exact hi ((show Z ω = i.val from he) ▸ hp)
  simpa [mass, hz] using i.property

variable [Fintype I] [IsFiniteMeasure μ]

/-- The finite sum formula also certifies integrability. The integral on
the left is the ordinary real Bochner integral on the original space. -/
theorem integral_fibers (hZ : ∀ i, MeasurableSet {ω | Z ω = i}) (g : I → ℝ) :
    Integrable (fun ω => g (Z ω)) μ ∧
    (∫ ω, g (Z ω) ∂μ) = ∑ i, mass μ Z i * g i := by
  classical
  let t (i : I) := {ω | Z ω = i}.indicator (fun _ : Ω => g i)
  have hi (i : I) (_ : i ∈ Finset.univ) : Integrable (t i) μ :=
    (integrable_const (g i)).indicator (hZ i)
  have e : (fun ω => g (Z ω)) = fun ω => ∑ i, t i ω := by
    funext ω
    simp [t, Set.indicator]
  rw [e]
  refine ⟨integrable_finset_sum _ hi, ?_⟩
  rw [integral_finset_sum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [t]
  rw [integral_indicator (hZ i), setIntegral_const, smul_eq_mul]
  rfl

/-- Removing zero-mass fibers preserves every real observable. -/
theorem sum_support (hZ : ∀ i, MeasurableSet {ω | Z ω = i}) (g : I → ℝ) :
    (∑ i : Support μ Z, mass μ Z i.val * g i.val) = ∫ ω, g (Z ω) ∂μ := by
  rw [(integral_fibers μ Z hZ g).2]
  have splitSum := Fintype.sum_subtype_add_sum_subtype
    (fun i => 0 < mass μ Z i) (fun i => mass μ Z i * g i)
  have hz : (∑ i : {i // ¬ 0 < mass μ Z i}, mass μ Z i.val * g i.val) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have he : mass μ Z i.val = 0 :=
      le_antisymm (le_of_not_gt i.property) ENNReal.toReal_nonneg
    rw [he, zero_mul]
  rw [hz, add_zero] at splitSum
  exact splitSum

end Fibers

theorem measurable_fiber_pi {U : Type*} [Fintype X] (u : Ω → X → U)
    (hu : ∀ x y, MeasurableSet {ω | u ω x = y}) (v : X → U) :
    MeasurableSet {ω | u ω = v} := by
  have e : {ω | u ω = v} = {ω | ∀ x, u ω x = v x} := by
    ext ω
    exact ⟨fun h x => congrFun h x, fun h => funext h⟩
  rw [e, Set.setOf_forall]
  exact MeasurableSet.iInter fun x => hu x (v x)

/-- A finite output law gives the probability of every event, even if no
measurable structure has been chosen for the output alphabet. -/
theorem event_of_law [Fintype Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Ω → Y) (hu : ∀ y, MeasurableSet {ω | u ω = y})
    (p : Y → ℝ) (hp : ∀ y, p y = (μ {ω | u ω = y}).toReal) (B : Set Y) :
    MeasurableSet {ω | u ω ∈ B} ∧
      (∑ y, B.indicator p y) = (μ {ω | u ω ∈ B}).toReal := by
  classical
  have hB : MeasurableSet {ω | u ω ∈ B} := by
    have e : {ω | u ω ∈ B} = ⋃ y : B, {ω | u ω = y.val} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      exact ⟨fun h => ⟨⟨u ω, h⟩, rfl⟩, fun ⟨y, h⟩ => h.symm ▸ y.property⟩
    rw [e]
    exact MeasurableSet.iUnion fun y => hu y.val
  refine ⟨hB, ?_⟩
  have e : (fun ω => B.indicator (1 : Y → ℝ) (u ω)) =
      {ω | u ω ∈ B}.indicator (1 : Ω → ℝ) := by
    funext ω
    simp [Set.indicator]
  have he := (integral_fibers μ u hu (B.indicator 1)).2
  rw [e, integral_indicator_one hB] at he
  rw [he]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ B <;> simp [hy, hp, mass]

section Protocols

variable [Fintype X] [Fintype Q] [Fintype Y]

/-- Jointly discretize the private tape before any input is chosen.
Only positive fibers require trees. The result includes integrability and
an event formula for each individual input. -/
theorem finite_protocol_full
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bit : X → Q → Bool)
    (f : Ω → X → Y) (S : Ω → X → Finset Q)
    (hf : ∀ x y, MeasurableSet {ω | f ω x = y})
    (hS : ∀ x s, MeasurableSet {ω | S ω x = s})
    (h : ∀ᵐ ω ∂μ, Realizable bit (f ω) (S ω)) :
    ∃ (R : Type) (_ : Fintype R) (A : M3Coins.Protocol R Q Y),
      (∀ r, 0 < A.weight r) ∧
      (∀ x y, A.channel bit x y = (μ {ω | f ω x = y}).toReal) ∧
      (∀ x (B : Set Y), MeasurableSet {ω | f ω x ∈ B} ∧
        (∑ y, B.indicator (A.channel bit x) y) = (μ {ω | f ω x ∈ B}).toReal) ∧
      (∀ x, Integrable (fun ω => ((S ω x).card : ℝ)) μ) ∧
      (∀ x, A.expected (bit x) ≤ ∫ ω, ((S ω x).card : ℝ) ∂μ) := by
  classical
  let I := (X → Y) × (X → Finset Q)
  let Z : Ω → I := fun ω => (f ω, S ω)
  have hZ (i : I) : MeasurableSet {ω | Z ω = i} := by
    change MeasurableSet {ω | (f ω, S ω) = (i.1, i.2)}
    simp only [Prod.mk.injEq, Set.setOf_and]
    exact (measurable_fiber_pi f hf i.1).inter (measurable_fiber_pi S hS i.2)

  let R := Support μ Z
  let w : R → ℝ := fun r => mass μ Z r.val
  have ht : ∑ r, w r = 1 := by
    simpa [w] using sum_support μ Z hZ (fun _ => 1)
  have hr (r : R) : Realizable bit r.val.1 r.val.2 :=
    on_support μ Z (P := fun i => Realizable bit i.1 i.2) h r
  unfold Realizable at hr
  choose T label hT using hr
  let A := Protocol.labelled w (fun r => r.property.le) ht T label

  have hc (x : X) (y : Y) : A.channel bit x y = (μ {ω | f ω x = y}).toReal := by
    let g : I → ℝ := fun i => if i.1 x = y then 1 else 0
    have e : (fun ω => g (Z ω)) = {ω | f ω x = y}.indicator (1 : Ω → ℝ) := by
      funext ω
      simp [g, Z, Set.indicator]
    calc
      _ = ∑ r : R, w r * g r.val := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [A, Protocol.labelled, g, (hT r x).1]
      _ = ∫ ω, g (Z ω) ∂μ := sum_support μ Z hZ g
      _ = _ := by rw [e, integral_indicator_one (hf x y)]

  refine ⟨R, inferInstance, A, fun r => r.property, hc, ?_, ?_, ?_⟩
  · exact fun x => event_of_law μ (fun ω => f ω x) (hf x) (A.channel bit x) (hc x)
  · exact fun x => (integral_fibers μ Z hZ (fun i => ((i.2 x).card : ℝ))).1
  · intro x
    calc
      _ ≤ ∑ r : R, w r * ((r.val.2 x).card : ℝ) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hT r x).2 r.property.le
      _ = _ := sum_support μ Z hZ (fun i => ((i.2 x).card : ℝ))

/-- Point probabilities and inputwise costs, with the finite index hidden. -/
theorem finite_protocol
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bit : X → Q → Bool)
    (f : Ω → X → Y) (S : Ω → X → Finset Q)
    (hf : ∀ x y, MeasurableSet {ω | f ω x = y})
    (hS : ∀ x s, MeasurableSet {ω | S ω x = s})
    (h : ∀ᵐ ω ∂μ, Realizable bit (f ω) (S ω)) :
    ∃ (R : Type) (_ : Fintype R) (A : M3Coins.Protocol R Q Y),
      (∀ x y, A.channel bit x y = (μ {ω | f ω x = y}).toReal) ∧
      (∀ x, A.expected (bit x) ≤ ∫ ω, ((S ω x).card : ℝ) ∂μ) := by
  obtain ⟨R, iR, A, _, hc, _, _, he⟩ := finite_protocol_full μ bit f S hf hS h
  exact ⟨R, iR, A, hc, he⟩

/-- A front end for measurable maps into finite products with measurable
singletons. No measurable structure on the tree type is needed. -/
theorem finite_protocol_of_measurable
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace (Finset Q)] [MeasurableSingletonClass (Finset Q)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bit : X → Q → Bool)
    (f : Ω → X → Y) (S : Ω → X → Finset Q)
    (hf : Measurable f) (hS : Measurable S)
    (h : ∀ᵐ ω ∂μ, Realizable bit (f ω) (S ω)) :
    ∃ (R : Type) (_ : Fintype R) (A : M3Coins.Protocol R Q Y),
      (∀ x y, A.channel bit x y = (μ {ω | f ω x = y}).toReal) ∧
      (∀ x, A.expected (bit x) ≤ ∫ ω, ((S ω x).card : ℝ) ∂μ) :=
  finite_protocol μ bit f S
    (fun x y => (hf.eval (a := x)) (measurableSet_singleton y))
    (fun x s => (hS.eval (a := x)) (measurableSet_singleton s)) h

end Protocols

section Obstruction

open M3Paid.Ternary

private theorem leaf_gap [Fintype Y] (T : M3Paid.Tree Q) (k : T.Leaf → Y → ℝ)
    (hn : ∀ t y, 0 ≤ k t y) (ht : ∀ t, ∑ y, k t y = 1)
    (a b : Q → Bool) (y : Y) :
    k (T.run a) y - k (T.run b) y ≤ T.probes a := by
  cases T with
  | stop => exact sub_nonpos.mpr le_rfl
  | ask q l r =>
    have h1 (t) : k t y ≤ 1 := by
      rw [← ht t]
      exact Finset.single_le_sum (f := k t) (fun z _ => hn t z) (Finset.mem_univ y)
    refine le_trans (sub_le_self _ (hn _ _)) ((h1 _).trans ?_)
    rw [Tree.probes, Tree.work]
    exact le_add_of_nonneg_right (by
      split
      · exact probes_nonneg a r
      · exact probes_nonneg a l)

/-- A change in one output probability forces paid probes, even for a
general stochastic readout. Stopping at the root gives the same law on
both inputs, while asking any question costs at least one. -/
theorem channel_gap_le_expected {R : Type} [Fintype R] [Fintype Y]
    (A : Protocol R Q Y) (bit : X → Q → Bool) (x x' : X) (y : Y) :
    A.channel bit x y - A.channel bit x' y ≤ A.expected (bit x) := by
  unfold Protocol.channel Protocol.expected
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (leaf_gap (A.tree r) (A.emit r) (A.emit_nonneg r) (A.emit_total r)
      (bit x) (bit x') y) (A.nonneg r)

/-- The input bit is available at the only address. A separate stop tree
labelled by each input reports it for free. No input-independent protocol
can match those laws with the same zero budgets. -/
theorem per_input_trees_insufficient (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let bit : Bool → Unit → Bool := fun x _ => x
    let f : Ω → Bool → Bool := fun _ x => x
    let S : Ω → Bool → Finset Unit := fun _ _ => ∅
    (∀ x y, MeasurableSet {ω | f ω x = y}) ∧
    (∀ x s, MeasurableSet {ω | S ω x = s}) ∧
    (∀ ω x, ∃ (T : M3Paid.Tree Unit) (label : T.Leaf → Bool),
      label (T.run (bit x)) = f ω x ∧ T.probes (bit x) ≤ ((S ω x).card : ℝ)) ∧
    ¬ ∃ (R : Type) (_ : Fintype R) (A : M3Coins.Protocol R Unit Bool),
      (∀ x y, A.channel bit x y = (μ {ω | f ω x = y}).toReal) ∧
      (∀ x, A.expected (bit x) ≤ ∫ ω, ((S ω x).card : ℝ) ∂μ) := by
  intro bit f S
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases he : x = y <;> simp [f, he]
  · intro x s
    by_cases he : (∅ : Finset Unit) = s <;> simp [S, he]
  · intro ω x
    refine ⟨Tree.stop, fun _ => x, rfl, ?_⟩
    simp [Tree.probes, Tree.work, S]
  · rintro ⟨R, _, A, hc, he⟩
    have gap := (channel_gap_le_expected A bit true false true).trans (he true)
    rw [hc, hc] at gap
    simp [f, S] at gap
    exact (not_le.mpr zero_lt_one) gap

end Obstruction

#print axioms finite_protocol_full
#print axioms finite_protocol
#print axioms finite_protocol_of_measurable
#print axioms channel_gap_le_expected
#print axioms per_input_trees_insufficient

end TapeMix
