import HistoryCut
import TapeMix
import SevenLower
import TernaryLower

/-!
# From a history strategy on a probability space to a finite protocol

Keep the entire table of outputs and distinct address sets on the promise.
Compile one terminating strategy per positive table, with all inputs using
that same strategy. No measurable choice of trees or uniform clock is used.
-/

noncomputable section
namespace TapeFinish

open MeasureTheory HistoryCut M3Coins
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {X Q Y : Type}

section Runs

/-- The tape is fixed before the run. The next action can inspect the entire
chronological history, including repeated reads. -/
def MeasurableSteps (s : Ω → Strategy Q Y) : Prop :=
  ∀ (h : History Q) (d : Y ⊕ Q), MeasurableSet {ω | s ω h = d}

variable {s : Ω → Strategy Q Y}

theorem MeasurableSteps.runs (hs : MeasurableSteps s) (a : Q → Bool)
    (h t : History Q) (y : Y) : MeasurableSet {ω | Runs (s ω) a h t y} := by
  induction t generalizing h with
  | nil =>
    have eq : {ω | Runs (s ω) a h [] y} = {ω | s ω h = .inl y} := by
      ext ω
      exact ⟨fun r => by cases r with | done e => exact e, fun e => .done e⟩
    rw [eq]
    exact hs _ _
  | cons p t ih =>
    obtain ⟨q,b⟩ := p
    by_cases e : b = a q
    · subst b
      have eq : {ω | Runs (s ω) a h ((q, a q) :: t) y} =
          {ω | s ω h = .inr q} ∩ {ω | Runs (s ω) a (h ++ [(q, a q)]) t y} := by
        ext ω
        constructor
        · intro r
          cases r with
          | ask ask next => exact ⟨ask, next⟩
        · rintro ⟨ask, next⟩
          exact .ask ask next
      rw [eq]
      exact (hs _ _).inter (ih _)
    · have eq : {ω | Runs (s ω) a h ((q,b) :: t) y} = ∅ := by
        apply Set.eq_empty_of_forall_not_mem
        intro ω r
        exact e (Runs.replies r q b (List.mem_cons_self ..))
      rw [eq]
      exact MeasurableSet.empty

variable [Countable Q] [Countable Y]

theorem MeasurableSteps.returns (hs : MeasurableSteps s) (a : Q → Bool) (y : Y) :
    MeasurableSet {ω | ∃ t, Runs (s ω) a [] t y} := by
  rw [Set.setOf_exists]
  exact MeasurableSet.iUnion fun t => hs.runs a [] t y

theorem MeasurableSteps.halts (hs : MeasurableSteps s) (a : Q → Bool) :
    MeasurableSet {ω | Halts (s ω) a} := by
  unfold Halts
  simp only [Set.setOf_exists]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun y => hs.runs a [] t y

variable [Nonempty Y]

/-- A total observation for integration. On divergence we use a dummy pair.
The same pair could also come from a genuine immediate return. -/
def record (p : Strategy Q Y) (a : Q → Bool) : History Q × Y :=
  if h : Halts p a then (h.choose, h.choose_spec.choose) else ([], Classical.ofNonempty)

theorem record_eq {p : Strategy Q Y} {a : Q → Bool} {t : History Q} {y : Y}
    (r : Runs p a [] t y) : record p a = (t, y) := by
  have h : Halts p a := ⟨t, y, r⟩
  rw [record, dif_pos h]
  exact Prod.ext (h.choose_spec.choose_spec.unique r).1 (h.choose_spec.choose_spec.unique r).2

theorem runs_record {p : Strategy Q Y} {a : Q → Bool} (h : Halts p a) :
    Runs p a [] (record p a).1 (record p a).2 := by
  obtain ⟨t, y, r⟩ := h
  rw [record_eq r]
  exact r

/-- Countably many possible finite transcripts suffice even for properties
that depend on their full order and length. -/
theorem MeasurableSteps.test (hs : MeasurableSteps s) (a : Q → Bool)
    (P : History Q × Y → Prop) : MeasurableSet {ω | P (record (s ω) a)} := by
  let good := {p : History Q × Y // P p}
  have eq : {ω | P (record (s ω) a)} =
      (⋃ p : good, {ω | Runs (s ω) a [] p.val.1 p.val.2}) ∪
      ({ω | Halts (s ω) a}ᶜ ∩ {_ω : Ω | P ([], Classical.ofNonempty)}) := by
    ext ω
    constructor
    · intro hp
      by_cases h : Halts (s ω) a
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨record (s ω) a, hp⟩, runs_record h⟩)
      · right
        exact ⟨h, by simpa only [Set.mem_setOf_eq, record, dif_neg h] using hp⟩
    · rintro (h | ⟨h,hp⟩)
      · obtain ⟨p,r⟩ := Set.mem_iUnion.mp h
        change P (record (s ω) a)
        rw [record_eq r]
        exact p.property
      · change ¬ Halts (s ω) a at h
        change P (record (s ω) a)
        rw [record, dif_neg h]
        exact hp
  rw [eq]
  refine (MeasurableSet.iUnion fun p => hs.runs _ _ _ _).union ((hs.halts a).compl.inter ?_)
  by_cases h : P ([], Classical.ofNonempty) <;> simp [h]

end Runs

section Finite

variable [Fintype X] [Fintype Q] [Fintype Y] [DecidableEq Q]
variable {μ : Measure Ω} {bit : X → Q → Bool} {f : Ω → X → Y} {S : Ω → X → Finset Q}
variable {R : Type} [Fintype R] {A : Protocol R Q Y}

/-- The output and all address fees are coupled across every promised input.
The last clause tests the joint table against every real statistic. -/
structure Simulation (μ : Measure Ω) (bit : X → Q → Bool)
    (f : Ω → X → Y) (S : Ω → X → Finset Q) (A : Protocol R Q Y) : Prop where
  positive : ∀ r, 0 < A.weight r
  readOnce : ∀ r, ReadOnce (A.tree r) ∅
  measurable_output : ∀ x y, MeasurableSet {ω | f ω x = y}
  joint : ∃ (u : R → X → Y) (v : R → X → Finset Q),
    (∀ r x y, A.emit r ((A.tree r).run (bit x)) y = if u r x = y then 1 else 0) ∧
    (∀ r x (fee : Q → ℝ), (A.tree r).work (bit x) fee = ∑ q ∈ v r x, fee q) ∧
    ∀ g : (X → Y) → (X → Finset Q) → ℝ,
      Integrable (fun ω => g (f ω) (S ω)) μ ∧
        (∑ r, A.weight r * g (u r) (v r)) = ∫ ω, g (f ω) (S ω) ∂μ

theorem Simulation.channel (h : Simulation μ bit f S A) (x : X) (y : Y) :
    A.channel bit x y = (μ {ω | f ω x = y}).toReal := by
  obtain ⟨u, v, emit, _, joint⟩ := h.joint
  let g := fun (z : X → Y) (_ : X → Finset Q) => if z x = y then (1 : ℝ) else 0
  have e : (fun ω => g (f ω) (S ω)) = {ω | f ω x = y}.indicator (1 : Ω → ℝ) := by
    funext ω
    simp [g, Set.indicator]
  calc
    _ = ∑ r, A.weight r * g (u r) (v r) := by simp only [Protocol.channel, emit, g]
    _ = _ := (joint g).2
    _ = _ := by rw [e, integral_indicator_one (h.measurable_output x y)]

theorem Simulation.events [IsFiniteMeasure μ] (h : Simulation μ bit f S A)
    (x : X) (B : Set Y) : MeasurableSet {ω | f ω x ∈ B} ∧
    (∑ y, B.indicator (A.channel bit x) y) = (μ {ω | f ω x ∈ B}).toReal :=
  TapeMix.event_of_law μ (fun ω => f ω x) (h.measurable_output x)
    (A.channel bit x) (h.channel x) B

theorem Simulation.work (h : Simulation μ bit f S A) (x : X) (fee : Q → ℝ) :
    Integrable (fun ω => ∑ q ∈ S ω x, fee q) μ ∧
    (∑ r, A.weight r * (A.tree r).work (bit x) fee) = ∫ ω, ∑ q ∈ S ω x, fee q ∂μ := by
  obtain ⟨u, v, _, bill, joint⟩ := h.joint
  simp only [bill]
  exact joint (fun _ z => ∑ q ∈ z x, fee q)

theorem Simulation.integrable (h : Simulation μ bit f S A) (x : X) :
    Integrable (fun ω => ((S ω x).card : ℝ)) μ := by
  simpa using (h.work x (fun _ => 1)).1

theorem Simulation.expected (h : Simulation μ bit f S A) (x : X) :
    A.expected (bit x) = ∫ ω, ((S ω x).card : ℝ) ∂μ := by
  simpa [Protocol.expected, M3Paid.Tree.probes] using (h.work x (fun _ => 1)).2

/-- Entry point for callers who already have measurable output and address
tables. Only pointwise almost sure agreement with actual runs is required. -/
theorem finite_protocol_of_runs [Nonempty Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bit : X → Q → Bool) (s : Ω → Strategy Q Y)
    (f : Ω → X → Y) (S : Ω → X → Finset Q)
    (hf : ∀ x y, MeasurableSet {ω | f ω x = y})
    (hS : ∀ x z, MeasurableSet {ω | S ω x = z})
    (hr : ∀ x, ∀ᵐ ω ∂μ, ∃ t, Runs (s ω) (bit x) [] t (f ω x) ∧ seen t = S ω x) :
    ∃ (R : Type) (_ : Fintype R) (A : Protocol R Q Y), Simulation μ bit f S A := by
  classical
  let I := (X → Y) × (X → Finset Q)
  let Z : Ω → I := fun ω => (f ω, S ω)
  have hZ (i : I) : MeasurableSet {ω | Z ω = i} := by
    change MeasurableSet {ω | (f ω, S ω) = (i.1, i.2)}
    simp only [Prod.mk.injEq, Set.setOf_and]
    exact (TapeMix.measurable_fiber_pi f hf _).inter (TapeMix.measurable_fiber_pi S hS _)
  let R := TapeMix.Support μ Z
  let w : R → ℝ := fun r => TapeMix.mass μ Z r.val
  have total : ∑ r, w r = 1 := by
    simpa [w] using TapeMix.sum_support μ Z hZ (fun _ => 1)
  -- Use the *same* tape for every input before choosing any tree.
  let P := fun i : I => ∃ p : Strategy Q Y, ∀ x,
    ∃ t, Runs p (bit x) [] t (i.1 x) ∧ seen t = i.2 x
  have hp : ∀ᵐ ω ∂μ, P (Z ω) := by
    filter_upwards [ae_all_iff.mpr hr] with ω hω
    exact ⟨s ω, hω⟩
  have compileOne (r : R) : ∃ C : Cut Q Y, ReadOnce C.tree ∅ ∧
      (∀ x, C.label (C.tree.run (bit x)) = r.val.1 x) ∧
      (∀ x (fee : Q → ℝ), C.tree.work (bit x) fee = ∑ q ∈ r.val.2 x, fee q) := by
    obtain ⟨p, run⟩ := TapeMix.on_support μ Z (P := P) hp r
    have halt (x : X) : Halts p (bit x) := by
      obtain ⟨t, ht, _⟩ := run x
      exact ⟨t, _, ht⟩
    obtain ⟨C, ok⟩ := HistoryCut.compile p bit halt
    refine ⟨C, ok.readOnce, ?_, ?_⟩
    · intro x
      obtain ⟨t, ht, _⟩ := run x
      exact (ok.result x ht).1
    · intro x fee
      obtain ⟨t, ht, bill⟩ := run x
      rw [ok.work x ht, bill]
  choose C ok using compileOne
  let A := Protocol.labelled w (fun r => r.property.le) total
    (fun r => (C r).tree) (fun r => (C r).label)
  refine ⟨R, inferInstance, A, fun r => r.property, fun r => (ok r).1, hf,
    (fun r => r.val.1), (fun r => r.val.2), ?_, fun r => (ok r).2.2, ?_⟩
  · intro r x y
    simp only [A, Protocol.labelled, (ok r).2.1 x]
  · intro g
    let G : I → ℝ := fun i => g i.1 i.2
    exact ⟨(TapeMix.integral_fibers μ Z hZ G).1, TapeMix.sum_support μ Z hZ G⟩

end Finite

section Strategy

variable [DecidableEq Q] [Nonempty Y]

def visited (p : Strategy Q Y) (a : Q → Bool) : Finset Q := seen (record p a).1

/-- Probability of an actual return. Divergence is never a successful return. -/
def probability (μ : Measure Ω) (s : Ω → Strategy Q Y) (a : Q → Bool) (y : Y) : ℝ :=
  (μ {ω | ∃ t, Runs (s ω) a [] t y}).toReal

/-- Expected number of different physical addresses on input a. -/
def cost (μ : Measure Ω) (s : Ω → Strategy Q Y) (a : Q → Bool) : ℝ :=
  ∫ ω, ((visited (s ω) a).card : ℝ) ∂μ

theorem probability_eq (μ : Measure Ω) (s : Ω → Strategy Q Y) (a : Q → Bool)
    (ha : ∀ᵐ ω ∂μ, Halts (s ω) a) (y : Y) :
    probability μ s a y = (μ {ω | (record (s ω) a).2 = y}).toReal := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ha] with ω h
  apply propext
  change (∃ t, Runs (s ω) a [] t y) ↔ (record (s ω) a).2 = y
  constructor
  · rintro ⟨t, r⟩
    rw [record_eq r]
  · intro eq
    exact ⟨(record (s ω) a).1, eq ▸ runs_record h⟩

variable [Fintype X] [Fintype Q] [Fintype Y]

/-- No assumption on the number of steps, its expectation, or on a
tape-to-tree map. All inputs use a single, input-independent protocol. -/
theorem finite_protocol (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bit : X → Q → Bool) (s : Ω → Strategy Q Y)
    (hs : MeasurableSteps s) (ha : ∀ x, ∀ᵐ ω ∂μ, Halts (s ω) (bit x)) :
    ∃ (R : Type) (_ : Fintype R) (A : Protocol R Q Y),
      Simulation μ bit (fun ω x => (record (s ω) (bit x)).2)
        (fun ω x => visited (s ω) (bit x)) A := by
  apply finite_protocol_of_runs μ bit s
  · exact fun x y => hs.test (bit x) (fun p => p.2 = y)
  · exact fun x z => hs.test (bit x) (fun p => seen p.1 = z)
  · intro x
    filter_upwards [ha x] with ω h
    exact ⟨_, runs_record h, rfl⟩

/-- Short interface for transporting lower bounds formulated for Protocol. -/
theorem toProtocol (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bit : X → Q → Bool) (s : Ω → Strategy Q Y)
    (hs : MeasurableSteps s) (ha : ∀ x, ∀ᵐ ω ∂μ, Halts (s ω) (bit x)) :
    ∃ (R : Type) (_ : Fintype R) (A : Protocol R Q Y),
      (∀ x y, A.channel bit x y = probability μ s (bit x) y) ∧
      (∀ x, A.expected (bit x) = cost μ s (bit x)) := by
  obtain ⟨R, iR, A, h⟩ := finite_protocol μ bit s hs ha
  exact ⟨R, iR, A, fun x y => (h.channel x y).trans (probability_eq μ s _ (ha x) y).symm,
    h.expected⟩

end Strategy

section Repetitions

open scoped ENNReal

variable [Fintype Q] [DecidableEq Q] [Nonempty Y] [Countable Y]

/-- Count every request, including cache hits, and charge infinity for
nontermination. A finite run almost surely may still have infinite mean. -/
def requests (p : Strategy Q Y) (a : Q → Bool) : ℝ≥0∞ :=
  if Halts p a then ((record p a).1.length : ℝ≥0∞) else ⊤

theorem MeasurableSteps.requests {s : Ω → Strategy Q Y} (hs : MeasurableSteps s)
    (a : Q → Bool) : Measurable (fun ω => requests (s ω) a) := by
  have ht : Measurable (fun ω => ((record (s ω) a).1.length : ℝ≥0∞)) :=
    fun B _ => hs.test a (fun p => (p.1.length : ℝ≥0∞) ∈ B)
  exact Measurable.ite (hs.halts a) ht measurable_const

def queries (μ : Measure Ω) (s : Ω → Strategy Q Y) (a : Q → Bool) : ℝ≥0∞ :=
  ∫⁻ ω, requests (s ω) a ∂μ

theorem cost_le_queries (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Ω → Strategy Q Y) (hs : MeasurableSteps s) (a : Q → Bool) :
    ENNReal.ofReal (cost μ s a) ≤ queries μ s a := by
  have hv (z : Finset Q) : MeasurableSet {ω | visited (s ω) a = z} :=
    hs.test a (fun p => seen p.1 = z)
  have hi := (TapeMix.integral_fibers μ (fun ω => visited (s ω) a) hv
    (fun z => (z.card : ℝ))).1
  have hn : ∀ᵐ ω ∂μ, 0 ≤ ((visited (s ω) a).card : ℝ) :=
    Filter.eventually_of_forall fun _ => Nat.cast_nonneg _
  unfold cost queries
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_mono
  intro ω
  simp only [ENNReal.ofReal_natCast, requests]
  split
  · exact Nat.cast_le.mpr (distinct_le_length _)
  · exact le_top

end Repetitions

section Majority

open M3Paid.Ternary

/-- Addresses are ternary paths. Keep this instance local to the reduction. -/
private def addresses : (h : ℕ) → Fintype (Address h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h+1 =>
    letI := addresses h
    inferInstanceAs (Fintype (J × Address h))

attribute [local instance] addresses

variable {h : ℕ} [DecidableEq (Address h)] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The balanced error and the balanced cost refer to the same input law. -/
theorem average (s : Ω → Strategy (Address h) Bool)
    (hs : MeasurableSteps s) (ha : ∀ x, ∀ᵐ ω ∂μ, Halts (s ω) (probe h x))
    {ε : ℝ} (ok : ∑ x, SevenCoins.blend (law h) x *
      probability μ s (probe h x) (!(value h x)) ≤ ε) :
    (2629/1000 : ℝ)^h * SevenCoins.prefactor ε ≤
      ∑ x, SevenCoins.blend (law h) x * cost μ s (probe h x) := by
  obtain ⟨R, iR, A, hc, he⟩ := toProtocol μ (probe h) s hs ha
  have err : ∑ x, SevenCoins.blend (law h) x *
      A.channel (probe h) x (!(value h x)) ≤ ε := by simpa only [hc] using ok
  simpa only [Protocol.average, he] using SevenLower.average A err

/-- Inputwise error forces a hard input in the support of the balanced law. -/
theorem pointwise (s : Ω → Strategy (Address h) Bool)
    (hs : MeasurableSteps s) (ha : ∀ x, ∀ᵐ ω ∂μ, Halts (s ω) (probe h x))
    {ε : ℝ} (ok : ∀ x, probability μ s (probe h x) (!(value h x)) ≤ ε) :
    ∃ x, 0 < SevenCoins.blend (law h) x ∧
      (2629/1000 : ℝ)^h * SevenCoins.prefactor ε ≤ cost μ s (probe h x) := by
  obtain ⟨R, iR, A, hc, he⟩ := toProtocol μ (probe h) s hs ha
  have err (x : Input h) : A.channel (probe h) x (!(value h x)) ≤ ε := by
    rw [hc]
    exact ok x
  simpa only [he] using SevenLower.pointwise A err

theorem zero_error (s : Ω → Strategy (Address h) Bool)
    (hs : MeasurableSteps s) (ha : ∀ x, ∀ᵐ ω ∂μ, Halts (s ω) (probe h x))
    (ok : ∀ x, probability μ s (probe h x) (!(value h x)) = 0) :
    ∃ x, 0 < SevenCoins.blend (law h) x ∧
      (2629/1000 : ℝ)^h ≤ cost μ s (probe h x) := by
  simpa only [SevenCoins.prefactor_zero, mul_one] using
    pointwise μ s hs ha (ε := 0) (fun x => (ok x).le)

theorem pointwise_queries (s : Ω → Strategy (Address h) Bool)
    (hs : MeasurableSteps s) (ha : ∀ x, ∀ᵐ ω ∂μ, Halts (s ω) (probe h x))
    {ε : ℝ} (ok : ∀ x, probability μ s (probe h x) (!(value h x)) ≤ ε) :
    ∃ x, 0 < SevenCoins.blend (law h) x ∧
      ENNReal.ofReal ((2629/1000 : ℝ)^h * SevenCoins.prefactor ε) ≤
        queries μ s (probe h x) := by
  obtain ⟨x, hx, lo⟩ := pointwise μ s hs ha ok
  exact ⟨x, hx, (ENNReal.ofReal_le_ofReal lo).trans (cost_le_queries μ s hs _)⟩

variable [Fintype Y] [Nonempty Y]

/-- A prescribed output law, averaged separately on each side of the root. -/
theorem exact_sampling (s : Ω → Strategy (Address h) Y)
    (hs : MeasurableSteps s) (ha : ∀ x, ∀ᵐ ω ∂μ, Halts (s ω) (probe h x))
    (K : Input h → Y → ℝ) (hk : ∀ x y, probability μ s (probe h x) y = K x y)
    (b : Bool) :
    (2629/1000 : ℝ)^h * ∑ y, SevenTerms.H (output (law h b) K y)
      (output (law h (!b)) K y) ≤ ∑ x, law h b x * cost μ s (probe h x) := by
  obtain ⟨R, iR, A, hc, he⟩ := toProtocol μ (probe h) s hs ha
  have kernel (x : Input h) : A.channel (probe h) x = K x :=
    funext fun y => (hc x y).trans (hk x y)
  simpa only [sideCost, Protocol.average, he] using SevenLower.exact_sampling A K kernel b

/-- The 35-entry certificate uses a different score on the very same channel. -/
theorem exact_sampling_262 (s : Ω → Strategy (Address h) Y)
    (hs : MeasurableSteps s) (ha : ∀ x, ∀ᵐ ω ∂μ, Halts (s ω) (probe h x))
    (K : Input h → Y → ℝ) (hk : ∀ x y, probability μ s (probe h x) y = K x y)
    (b : Bool) :
    (131/50 : ℝ)^h * divergence (output (law h b) K) (output (law h (!b)) K)
      ≤ ∑ x, law h b x * cost μ s (probe h x) := by
  obtain ⟨R, iR, A, hc, he⟩ := toProtocol μ (probe h) s hs ha
  have kernel (x : Input h) : A.channel (probe h) x = K x :=
    funext fun y => (hc x y).trans (hk x y)
  simpa only [sideCost, Protocol.average, he] using TernaryLower.exact_sampling A K kernel b

end Majority

section Complexity

open scoped ENNReal
open M3Paid.Ternary
attribute [local instance] addresses

/-- Infimum of worst-input expected query counts over all admissible
strategies and probability spaces in a given universe. -/
def queryComplexity.{u} (h : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  sInf {c | ∃ (W : Type u) (_ : MeasurableSpace W) (ν : Measure W)
    (_ : IsProbabilityMeasure ν) (s : W → Strategy (Address h) Bool),
    MeasurableSteps s ∧ (∀ x, ∀ᵐ ω ∂ν, Halts (s ω) (probe h x)) ∧
    (∀ x, probability ν s (probe h x) (!(value h x)) ≤ ε) ∧
    c = ⨆ x, queries ν s (probe h x)}

theorem minimax.{u} (h : ℕ) (ε : ℝ) :
    ENNReal.ofReal ((2629/1000 : ℝ)^h * SevenCoins.prefactor ε)
      ≤ queryComplexity.{u} h ε := by
  apply le_sInf
  rintro c ⟨W, m, ν, iν, s, hs, ha, ok, rfl⟩
  obtain ⟨x, _, lo⟩ := pointwise_queries ν s hs ha ok
  exact lo.trans (le_iSup (fun z => queries ν s (probe h z)) x)

/- Check that this infimum has a feasible, finite member at every
nonnegative error budget. The strategy only inspects the transcript. -/

def scan [DecidableEq Q] (f : (Q → Bool) → Y) : Strategy Q Y := fun t =>
  if m : ∃ q, q ∉ seen t then .inr m.choose
  else .inl (f (fun q => decide ((q,true) ∈ t)))

theorem scan_runs [Fintype Q] [DecidableEq Q] (f : (Q → Bool) → Y) (a : Q → Bool)
    (t : History Q) (ok : Consistent a t) :
    ∃ z, Runs (scan f) a t z (f a) ∧ z.length = Fintype.card Q - (seen t).card := by
  generalize hn : Fintype.card Q - (seen t).card = n
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases m : ∃ q, q ∉ seen t
    · let q := m.choose
      let u := t ++ [(q,a q)]
      have new : (seen u).card = (seen t).card + 1 := by
        rw [show u = t ++ [(q,a q)] from rfl, seen_snoc,
          Finset.card_insert_of_not_mem m.choose_spec]
      have bound := Finset.card_le_univ (seen u)
      have lt : Fintype.card Q - (seen u).card < n := by omega
      obtain ⟨z, run, len⟩ := ih _ lt u (ok.snoc q) rfl
      refine ⟨(q,a q) :: z, .ask (by simp only [scan, dif_pos m, q]) run, ?_⟩
      rw [List.length_cons]
      omega
    · have all (q : Q) : q ∈ seen t := Classical.byContradiction fun no => m ⟨q, no⟩
      have full : seen t = Finset.univ := Finset.eq_univ_of_forall all
      have same : (fun q => decide ((q,true) ∈ t)) = a := funext fun q => ok.recall (all q)
      refine ⟨[], .done (by simp only [scan, dif_neg m, same]), ?_⟩
      rw [← hn, full, Finset.card_univ, Nat.sub_self]
      rfl

private theorem address_count (h : ℕ) : Fintype.card (Address h) = 3 ^ h := by
  induction h with
  | zero => change Fintype.card Unit = _; simp
  | succ h ih =>
    change Fintype.card (J × Address h) = _
    rw [Fintype.card_prod, ih, pow_succ, mul_comm]
    simp [J]

theorem feasible.{u} (h : ℕ) {ε : ℝ} (he : 0 ≤ ε) :
    queryComplexity.{u} h ε ≤ 3 ^ h := by
  let W := PUnit.{u+1}
  letI : MeasurableSpace W := ⊤
  let ν : Measure W := Measure.dirac PUnit.unit
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let f := fun a => value h (pack h a)
  let s : W → Strategy (Address h) Bool := fun _ => scan f
  have actual (x : Input h) : ∃ t, Runs (scan f) (probe h x) [] t (value h x) ∧
      t.length = 3 ^ h := by
    simpa [f, pack_probe, seen, address_count] using
      scan_runs f (probe h x) [] (by simp [Consistent])
  unfold queryComplexity
  refine sInf_le_of_le (b := ⨆ x, queries ν s (probe h x)) ?_ ?_
  · refine ⟨W, inferInstance, ν, inferInstance, s, ?_, ?_, ?_, rfl⟩
    · intro t d
      by_cases e : scan f t = d <;> simp [s, e]
    · intro x
      obtain ⟨t, r, _⟩ := actual x
      exact Filter.eventually_of_forall fun _ => ⟨t, _, r⟩
    · intro x
      obtain ⟨t, r, _⟩ := actual x
      have no : {ω | ∃ z, Runs (s ω) (probe h x) [] z (!(value h x))} = ∅ := by
        apply Set.eq_empty_of_forall_not_mem
        rintro ω ⟨z, wrong⟩
        have eq := (r.unique wrong).2
        cases v : value h x <;> simp [v] at eq
      simpa [probability, no] using he
  · apply iSup_le
    intro x
    obtain ⟨t, r, len⟩ := actual x
    have halt : Halts (scan f) (probe h x) := ⟨t, _, r⟩
    simp [queries, s, requests, halt, record_eq r, len, lintegral_const]

end Complexity

section Obstruction

open M3Paid M3Paid.Ternary

/-- Whether a deterministic tree pays for a first probe is independent of
the answers. Nonnegative weights carry this constraint to a mixture. -/
theorem zero_cost_all {R : Type} [Fintype R] [Fintype Y] (A : Protocol R Q Y)
    {a : Q → Bool} (h : A.expected a = 0) (b : Q → Bool) : A.expected b = 0 := by
  have z : ∀ r ∈ Finset.univ, A.weight r * (A.tree r).probes a = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      mul_nonneg (A.nonneg r) (probes_nonneg a (A.tree r))).mp h
  apply Finset.sum_eq_zero
  intro r hr
  rcases mul_eq_zero.mp (z r hr) with hw | ht
  · exact mul_eq_zero_of_left hw _
  have stop : A.tree r = .stop := by
    cases e : A.tree r with
    | stop => rfl
    | ask q l t =>
      rw [e, Tree.probes, Tree.work] at ht
      have pos : 0 < (1 : ℝ) + (if a q then t.probes a else l.probes a) :=
        add_pos_of_pos_of_nonneg zero_lt_one (by split <;> exact probes_nonneg _ _)
      exact (pos.ne' ht).elim
  simp [stop, Tree.probes, Tree.work]

/-- One common stop tree meets these two budgets, but no protocol can spend
both budgets exactly, even if it is free to change the output. -/
theorem weak_budget_not_exact :
    let bit : Bool → Unit → Bool := fun x _ => x
    let S : Bool → Finset Unit := fun x => if x then {()} else ∅
    TapeMix.Realizable bit (fun _ => true) S ∧
      ¬ ∃ (R : Type) (_ : Fintype R) (A : Protocol R Unit Bool),
        ∀ x, A.expected (bit x) = ((S x).card : ℝ) := by
  intro bit S
  constructor
  · refine ⟨Tree.stop, fun _ => true, fun x => ⟨rfl, ?_⟩⟩
    simp [Tree.probes, Tree.work]
  · rintro ⟨R, _, A, budget⟩
    have h : A.expected (bit false) = 0 := by simp [budget, S]
    have ht := zero_cost_all A h (bit true)
    simp [budget, S] at ht

end Obstruction

end TapeFinish

#print axioms TapeFinish.MeasurableSteps.runs
#print axioms TapeFinish.MeasurableSteps.returns
#print axioms TapeFinish.MeasurableSteps.halts
#print axioms TapeFinish.record_eq
#print axioms TapeFinish.runs_record
#print axioms TapeFinish.MeasurableSteps.test
#print axioms TapeFinish.Simulation.channel
#print axioms TapeFinish.Simulation.events
#print axioms TapeFinish.Simulation.work
#print axioms TapeFinish.Simulation.integrable
#print axioms TapeFinish.Simulation.expected
#print axioms TapeFinish.finite_protocol_of_runs
#print axioms TapeFinish.probability_eq
#print axioms TapeFinish.finite_protocol
#print axioms TapeFinish.toProtocol
#print axioms TapeFinish.MeasurableSteps.requests
#print axioms TapeFinish.cost_le_queries
#print axioms TapeFinish.average
#print axioms TapeFinish.pointwise
#print axioms TapeFinish.zero_error
#print axioms TapeFinish.pointwise_queries
#print axioms TapeFinish.exact_sampling
#print axioms TapeFinish.exact_sampling_262
#print axioms TapeFinish.minimax
#print axioms TapeFinish.scan_runs
#print axioms TapeFinish.feasible
#print axioms TapeFinish.zero_cost_all
#print axioms TapeFinish.weak_budget_not_exact
