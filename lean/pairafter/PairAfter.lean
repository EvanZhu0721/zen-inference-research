import PairBook
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The second half of the stopping argument in Chapter 2, (12)

Work on complete, discrete plays of one card, without conditioning on a
later decision. Count requests from the cut (opening or first word).
The signal on an opening-to-word request is *absent*. A fresh light at
the word will justify retrospective stratification of those requests.
-/

noncomputable section
open scoped Classical
namespace PairAfter

/-- Unnormalised discrete path law. Zero-weight plays are harmless. -/
structure Weights (Ω : Type*) where
  w : Ω → ℝ
  nn : ∀ ω, 0 ≤ w ω
  finite : Summable w

namespace Weights
variable {Ω H : Type*} (μ : Weights Ω)

def part (A : Ω → Prop) (ω : Ω) : ℝ := if A ω then μ.w ω else 0

def mass (A : Ω → Prop) : ℝ := ∑' ω, μ.part A ω

theorem part_nn (A : Ω → Prop) (ω : Ω) : 0 ≤ μ.part A ω :=
  ite_nonneg (μ.nn ω) le_rfl

theorem finite_part (A : Ω → Prop) : Summable (μ.part A) := by
  refine Summable.of_nonneg_of_le (μ.part_nn A) (fun ω => ?_) μ.finite
  unfold part
  split
  · exact le_rfl
  · exact μ.nn ω

theorem mass_nn (A : Ω → Prop) : 0 ≤ μ.mass A := tsum_nonneg (μ.part_nn A)

theorem congr {A B : Ω → Prop} (h : ∀ ω, A ω ↔ B ω) : μ.mass A = μ.mass B :=
  congrArg μ.mass (funext fun ω => propext (h ω))

theorem mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : μ.mass A ≤ μ.mass B := by
  refine tsum_le_tsum (fun ω => ?_) (μ.finite_part A) (μ.finite_part B)
  by_cases e : A ω
  · simp [part, e, h ω e]
  · simpa [part, e] using μ.part_nn B ω

theorem exclude {A : Ω → Prop} (h : μ.mass A = 0) {ω : Ω} (p : 0 < μ.w ω) :
    ¬ A ω := by
  intro e
  have hp := le_tsum (μ.finite_part A) ω (fun i _ => μ.part_nn A i)
  change μ.part A ω ≤ μ.mass A at hp
  rw [h, part, if_pos e] at hp
  exact p.not_le hp

/-- A convenient form of splitting an event on a yes/no question. -/
theorem split (A E : Ω → Prop) :
    μ.mass A = μ.mass (fun ω => A ω ∧ E ω) + μ.mass (fun ω => A ω ∧ ¬ E ω) := by
  unfold mass
  rw [← tsum_add (μ.finite_part _) (μ.finite_part _)]
  refine tsum_congr fun ω => ?_
  by_cases e : E ω <;> simp [part, e]

/-- Project a discrete event onto any history space. Each path belongs
to just one fiber, even if there are infinitely many possible histories. -/
theorem fibers (A : Ω → Prop) (Y : Ω → H) :
    μ.mass A = ∑' y, μ.mass (fun ω => A ω ∧ Y ω = y) := by
  let f := fun (ω : Ω) (y : H) => μ.part (fun i => A i ∧ Y i = y) ω
  have off : ∀ ω y, y ≠ Y ω → f ω y = 0 := by
    intro ω y h
    simp [f, part, Ne.symm h]
  have row (ω : Ω) : ∑' y, f ω y = μ.part A ω := by
    rw [tsum_eq_single (Y ω) (off ω)]
    simp [f, part]
  have joint : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry f) (fun i =>
      μ.part_nn (fun j => A j ∧ Y j = i.2) i.1)).mpr
    refine ⟨fun ω => ?_, (μ.finite_part A).congr fun ω => (row ω).symm⟩
    exact summable_of_ne_finset_zero (s := {Y ω}) fun y hy =>
      off ω y (by simpa using hy)
  change μ.mass A = ∑' y, ∑' ω, f ω y
  rw [tsum_comm joint]
  exact tsum_congr fun ω => (row ω).symm

/-- An atomwise conditional law may be tested against any decision
computed from the history. No division on null atoms. -/
theorem select {A B : Ω → Prop} {Y : Ω → H} {r : ℝ}
    (law : ∀ y, μ.mass (fun ω => A ω ∧ Y ω = y) =
      r * μ.mass (fun ω => B ω ∧ Y ω = y)) (F : H → Prop) :
    μ.mass (fun ω => A ω ∧ F (Y ω)) = r * μ.mass (fun ω => B ω ∧ F (Y ω)) := by
  rw [μ.fibers (fun ω => A ω ∧ F (Y ω)) Y, μ.fibers (fun ω => B ω ∧ F (Y ω)) Y,
    ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  have reduce (C : Ω → Prop) :
      μ.mass (fun ω => (C ω ∧ F (Y ω)) ∧ Y ω = y) =
      if F y then μ.mass (fun ω => C ω ∧ Y ω = y) else 0 := by
    by_cases e : F y
    · rw [if_pos e]
      exact μ.congr fun ω => ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2.symm ▸ e⟩, h.2⟩⟩
    · rw [if_neg e]
      have empty (ω : Ω) : ¬ ((C ω ∧ F (Y ω)) ∧ Y ω = y) :=
        fun h => e (h.2 ▸ h.1.2)
      simp [mass, part, empty]
  rw [reduce A, reduce B, law y]
  split <;> simp

/-- The only moment needed is the mean number of requests. -/
def Integrable (n : Ω → ℕ) : Prop := Summable fun ω => (n ω : ℝ) * μ.w ω

def cost (n : Ω → ℕ) (A : Ω → Prop) : ℝ :=
  ∑' ω, (n ω : ℝ) * μ.part A ω

/-- Fubini for an arbitrary integrable, unbounded request count. -/
theorem by_time {n : Ω → ℕ} (hn : μ.Integrable n) (A : Ω → Prop) :
    Summable (fun t => μ.mass (fun ω => A ω ∧ t < n ω)) ∧
    (∑' t, μ.mass (fun ω => A ω ∧ t < n ω)) = μ.cost n A := by
  let f := fun (ω : Ω) (t : ℕ) => μ.part (fun i => A i ∧ t < n i) ω
  have off (ω : Ω) (t : ℕ) (ht : t ∉ Finset.range (n ω)) : f ω t = 0 := by
    simp [f, part, show ¬ t < n ω by simpa using ht]
  have row (ω : Ω) : ∑' t, f ω t = (n ω : ℝ) * μ.part A ω := by
    rw [tsum_eq_sum (off ω)]
    calc
      _ = ∑ _t ∈ Finset.range (n ω), μ.part A ω := by
        exact Finset.sum_congr rfl fun t ht => by simp [f, part, Finset.mem_range.mp ht]
      _ = _ := by simp
  have joint : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry f) (fun i =>
      μ.part_nn (fun j => A j ∧ i.2 < n j) i.1)).mpr
    refine ⟨fun ω => summable_of_ne_finset_zero (off ω), ?_⟩
    change Summable fun ω => ∑' t, f ω t
    simp_rw [row]
    refine Summable.of_nonneg_of_le
      (fun ω => mul_nonneg (Nat.cast_nonneg _) (μ.part_nn A ω)) (fun ω => ?_) hn
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold part
    split
    · exact le_rfl
    · exact μ.nn ω
  have rev := joint.prod_symm
  constructor
  · exact ((summable_prod_of_nonneg (f := fun i : ℕ × Ω => f i.2 i.1)
      (fun i => μ.part_nn (fun j => A j ∧ i.1 < n j) i.2)).mp rev).2
  · change (∑' t, ∑' ω, f ω t) = _
    rw [tsum_comm joint]
    exact tsum_congr row

/-- Charge one delivered event to a cache event or an actual, witnessed
hit. The right side counts repeats. Integrability is used before summing. -/
theorem cover {O C : Ω → Prop} {F : ℕ → Ω → Prop}
    (hf : Summable fun t => μ.mass (F t))
    (witness : ∀ ω, 0 < μ.w ω → O ω → C ω ∨ ∃ t, F t ω) :
    μ.mass O ≤ μ.mass C + ∑' t, μ.mass (F t) := by
  let f := fun t ω => μ.part (F t) ω
  have joint : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun i => μ.part_nn (F i.1) i.2)).mpr
      ⟨fun t => μ.finite_part (F t), hf⟩
  have rev := joint.prod_symm
  have rows : Summable fun ω => ∑' t, f t ω :=
    ((summable_prod_of_nonneg (fun i => μ.part_nn (F i.2) i.1)).mp rev).2
  change μ.mass O ≤ μ.mass C + ∑' t, ∑' ω, f t ω
  rw [← tsum_comm joint]
  unfold mass
  rw [← tsum_add (μ.finite_part C) rows]
  refine tsum_le_tsum (fun ω => ?_) (μ.finite_part O) ((μ.finite_part C).add rows)
  have nn : 0 ≤ ∑' t, f t ω := tsum_nonneg fun t => μ.part_nn (F t) ω
  have rhs := add_nonneg (μ.part_nn C ω) nn
  by_cases ho : O ω
  · rw [part, if_pos ho]
    rcases (μ.nn ω).eq_or_lt with he | hp
    · rw [← he]
      exact rhs
    rcases witness ω hp ho with hc | ⟨t, ht⟩
    · rw [part, if_pos hc]
      exact le_add_of_nonneg_right nn
    · have h := le_tsum (rev.prod_factor ω) t (fun k _ => μ.part_nn (F k) ω)
      change μ.part (F t) ω ≤ ∑' k, f k ω at h
      rw [part, if_pos ht] at h
      exact h.trans (le_add_of_nonneg_left (μ.part_nn C ω))
  · rwa [part, if_neg ho]

end Weights


/-- The first word is coded relative to the prefix under study.
On the folded branch its value is already known at the cut. -/
inductive Cut
  | opened
  | folded (word : Bool)

def Cut.bright (c : Cut) (a b : ℝ) : ℝ :=
  match c with
  | .opened => b
  | .folded _ => a

def shade (α : ℝ) (z : Bool) : ℝ := if z then α else 1 - α

abbrev History (P : Type*) := (P → Prop) × (ℕ → Option P)

/-- A path gives the stock at the cut and all later proposals in order.
Only entries with index below n are real. The initial gap entries are
drawn between opening and speaking. first reads a pair's first word. -/
structure Run (Ω P : Type*) where
  μ : Weights Ω
  cut : Ω → Cut
  stock : Ω → P → Prop
  n : Ω → ℕ
  gap : Ω → ℕ
  draw : ℕ → Ω → P
  light : Ω → Bool
  answer : Ω → P
  first : P → Bool
  gap_le : ∀ ω, gap ω ≤ n ω
  folded : ∀ ω i, cut ω = .folded i → gap ω = 0 ∧ first (answer ω) = i

namespace Run
variable {Ω P : Type*} (s : Run Ω P)

/-- A projection of the past, not including the next suggestion or the
number of further requests. -/
def history (t : ℕ) (ω : Ω) : History P :=
  (s.stock ω, fun k => if k < t then some (s.draw k ω) else none)

def atWord (ω : Ω) : Bool × History P :=
  (s.first (s.answer ω), s.history (s.gap ω) ω)

def signal (t : ℕ) (ω : Ω) : Option Bool :=
  if t < s.gap ω then none else some (s.light ω)

def attempt (c : Cut) (t : ℕ) (z : Option Bool) (ω : Ω) : Prop :=
  s.cut ω = c ∧ t < s.n ω ∧ s.signal t ω = z

def onReport (c : Cut) (z : Bool) (ω : Ω) : Prop :=
  s.cut ω = c ∧ s.light ω = z

def request (c : Cut) (z : Bool) (t : ℕ) (ω : Ω) : Prop :=
  s.onReport c z ω ∧ t < s.n ω

/-- Machine law at the actual visible signal, an integrable length
and a pathwise source for the answer. -/
structure Base (π : P → ℝ) : Prop where
  machine : ∀ c t z p h,
    s.μ.mass (fun ω => (s.attempt c t z ω ∧ s.draw t ω = p) ∧ s.history t ω = h) =
      π p * s.μ.mass (fun ω => s.attempt c t z ω ∧ s.history t ω = h)
  mean : s.μ.Integrable s.n
  receipt : ∀ ω, 0 < s.μ.w ω → s.stock ω (s.answer ω) ∨
    ∃ t, t < s.n ω ∧ s.draw t ω = s.answer ω

/-- Add the conditional law just before the light. History projections
suffice, even with additional private random bits. -/
structure Local (π : P → ℝ) (a b : ℝ) extends s.Base π : Prop where
  fresh : ∀ c h,
    s.μ.mass (fun ω => (s.cut ω = c ∧ s.light ω = true) ∧ s.atWord ω = h) =
      c.bright a b * s.μ.mass (fun ω => s.cut ω = c ∧ s.atWord ω = h)

variable {s} {π : P → ℝ} {a b : ℝ}

/-- Marginalise the actual pre-request histories. -/
theorem Base.draw_at (L : s.Base π) (c : Cut) (t : ℕ) (z : Option Bool) (p : P) :
    s.μ.mass (fun ω => s.attempt c t z ω ∧ s.draw t ω = p) =
      π p * s.μ.mass (s.attempt c t z) := by
  rw [s.μ.fibers _ (s.history t), s.μ.fibers (s.attempt c t z) (s.history t),
    ← tsum_mul_left]
  exact tsum_congr (L.machine c t z p)

/-- The light can split *any* event readable at the first word. -/
theorem Local.split_light (L : s.Local π a b) (c : Cut) (z : Bool)
    (E : Ω → Prop) (F : Bool × History P → Prop)
    (known : ∀ ω, F (s.atWord ω) ↔ E ω) :
    s.μ.mass (fun ω => (s.cut ω = c ∧ E ω) ∧ s.light ω = z) =
      shade (c.bright a b) z * s.μ.mass (fun ω => s.cut ω = c ∧ E ω) := by
  have sel := s.μ.select (A := fun ω => s.cut ω = c ∧ s.light ω = true)
    (B := fun ω => s.cut ω = c) (Y := s.atWord) (L.fresh c) F
  have bright : s.μ.mass (fun ω => (s.cut ω = c ∧ E ω) ∧ s.light ω = true) =
      c.bright a b * s.μ.mass (fun ω => s.cut ω = c ∧ E ω) := by
    simpa only [known, and_assoc, and_left_comm, and_comm] using sel
  cases z with
  | true => exact bright
  | false =>
    have eq := s.μ.split (fun ω => s.cut ω = c ∧ E ω) (fun ω => s.light ω = true)
    rw [bright] at eq
    simp only [Bool.not_eq_true] at eq
    change _ = (1 - c.bright a b) * _
    linarith only [eq]

/-- Retrospectively split a request into a hidden and a visible part.
The test on a hidden request must already be known at the word. -/
theorem Local.separate (L : s.Local π a b) (c : Cut) (z : Bool) (t : ℕ)
    (E : Ω → Prop) (F : Bool × History P → Prop)
    (known : ∀ ω, F (s.atWord ω) ↔ t < s.gap ω ∧ E ω) :
    s.μ.mass (fun ω => s.request c z t ω ∧ E ω) =
      shade (c.bright a b) z * s.μ.mass (fun ω => s.attempt c t none ω ∧ E ω) +
      s.μ.mass (fun ω => s.attempt c t (some z) ω ∧ E ω) := by
  have hidden (ω : Ω) : (s.attempt c t none ω ∧ E ω) ↔
      (s.cut ω = c ∧ t < s.gap ω ∧ E ω) := by
    by_cases h : t < s.gap ω
    · simp [attempt, signal, h, lt_of_lt_of_le h (s.gap_le ω)]
    · simp [attempt, signal, h]
  rw [s.μ.split _ (fun ω => t < s.gap ω), s.μ.congr hidden, ← L.split_light c z _ F known]
  congr 1
  · apply s.μ.congr
    intro ω
    by_cases h : t < s.gap ω
    · simp [request, onReport, h, lt_of_lt_of_le h (s.gap_le ω),
        and_assoc, and_left_comm, and_comm]
    · simp [h]
  · apply s.μ.congr
    intro ω
    by_cases h : t < s.gap ω <;>
      simp [request, onReport, attempt, signal, h, and_assoc, and_left_comm, and_comm]

/-- Even for a request made before the first word, conditioning the
*count* on the eventual report retains the correct hit rate. -/
theorem Local.hit_at (L : s.Local π a b) (c : Cut) (z : Bool) (t : ℕ) (p : P) :
    s.μ.mass (fun ω => s.request c z t ω ∧ s.draw t ω = p) =
      π p * s.μ.mass (s.request c z t) := by
  have calls := L.separate c z t (fun _ => True) (fun k => (k.2.2 t).isSome)
    (by
      intro ω
      by_cases h : t < s.gap ω <;> simp [atWord, history, h])
  simp only [and_true] at calls
  have hits := L.separate c z t (fun ω => s.draw t ω = p) (fun k => k.2.2 t = some p)
    (by
      intro ω
      by_cases h : t < s.gap ω <;> simp [atWord, history, h])
  rw [hits, calls, L.toBase.draw_at, L.toBase.draw_at]
  ring


variable (s)

/-- All quantities are unconditional on the card. Cache and delivery
are event masses. Calls and fresh hits are counts, including repeats. -/
def seen (c : Cut) (p : P) : ℝ :=
  s.μ.mass fun ω => s.cut ω = c ∧ s.stock ω p

def cache (c : Cut) (z : Bool) (p : P) : ℝ :=
  s.μ.mass fun ω => (s.cut ω = c ∧ s.stock ω p) ∧ s.light ω = z

def out (c : Cut) (z : Bool) (p : P) : ℝ :=
  s.μ.mass fun ω => s.onReport c z ω ∧ s.answer ω = p

def count (c : Cut) (z : Bool) : ℝ := ∑' t, s.μ.mass (s.request c z t)

def freshHits (c : Cut) (z : Bool) (p : P) : ℝ :=
  ∑' t, s.μ.mass fun ω => s.request c z t ω ∧ s.draw t ω = p

def calls (c : Cut) : RepeatCost.Later where
  bright := s.count c true
  dim := s.count c false
  bright_nn := tsum_nonneg fun _ => s.μ.mass_nn _
  dim_nn := tsum_nonneg fun _ => s.μ.mass_nn _

def hits (c : Cut) (p : P) : PairBook.Hits where
  cached := ⟨s.cache c true p, s.cache c false p, s.μ.mass_nn _, s.μ.mass_nn _⟩
  fresh := ⟨s.freshHits c true p, s.freshHits c false p,
    tsum_nonneg fun _ => s.μ.mass_nn _, tsum_nonneg fun _ => s.μ.mass_nn _⟩

variable {s}

/-- Reading both report columns back as a single bill counts every
later suggestion exactly once, including the entire pre-word gap. -/
theorem Local.total (L : s.Local π a b) (c : Cut) :
    (s.calls c).total = s.μ.cost s.n (fun ω => s.cut ω = c) := by
  have h (z : Bool) : Summable fun t => s.μ.mass (s.request c z t) :=
    (s.μ.by_time L.mean (s.onReport c z)).1
  change s.count c true + s.count c false = _
  unfold count
  rw [← tsum_add (h true) (h false), ← (s.μ.by_time L.mean _).2]
  refine tsum_congr fun t => ?_
  rw [s.μ.split (fun ω => s.cut ω = c ∧ t < s.n ω) (fun ω => s.light ω = true)]
  unfold request onReport
  simp only [Bool.not_eq_true, and_assoc, and_left_comm, and_comm]

theorem Local.cache_split (L : s.Local π a b) (c : Cut) (z : Bool) (p : P) :
    s.cache c z p = shade (c.bright a b) z * s.seen c p :=
  L.split_light c z (fun ω => s.stock ω p) (fun k => k.2.1 p) (fun _ => Iff.rfl)

/-- Summability of the matching requests follows from that of all
requests. In particular the two real series below are genuine sums. -/
theorem Local.finite_hits (L : s.Local π a b) (c : Cut) (z : Bool) (p : P) :
    Summable fun t => s.μ.mass (fun ω => s.request c z t ω ∧ s.draw t ω = p) := by
  have h : Summable fun t => s.μ.mass (s.request c z t) :=
    (s.μ.by_time L.mean (s.onReport c z)).1
  exact Summable.of_nonneg_of_le (fun _ => s.μ.mass_nn _)
    (fun _ => s.μ.mono fun _ e => e.1) h

theorem Local.fresh_split (L : s.Local π a b) (c : Cut) (z : Bool) (p : P) :
    s.freshHits c z p = π p * s.count c z := by
  unfold freshHits count
  rw [← tsum_mul_left]
  exact tsum_congr fun t => L.hit_at c z t p

theorem Local.delivery (L : s.Local π a b) (c : Cut) (z : Bool) (p : P) :
    s.out c z p ≤ s.cache c z p + s.freshHits c z p := by
  apply s.μ.cover (F := fun t ω => s.request c z t ω ∧ s.draw t ω = p)
    (L.finite_hits c z p)
  intro ω hw e
  have source := L.receipt ω hw
  rw [e.2] at source
  rcases source with old | ⟨t, ht, hit⟩
  · exact Or.inl ⟨⟨e.1.1, old⟩, e.1.2⟩
  · exact Or.inr ⟨t, ⟨e.1, ht⟩, hit⟩

/-- The six fields of the frozen interface, with both columns built
from one process and the actual delivered pair. -/
theorem Local.supply (L : s.Local π a b) (c : Cut) (p : P) :
    PairBook.Supply (s.hits c p) (s.calls c) (π p) (c.bright a b) (s.seen c p)
      (s.out c true p) (s.out c false p) :=
  ⟨L.cache_split c true p, L.cache_split c false p,
   L.fresh_split c true p, L.fresh_split c false p,
   L.delivery c true p, L.delivery c false p⟩


/-! ## Connecting both cards to the early ledger -/

variable (s)

/-- Four disjoint stock events at one exit. No count of copies appears. -/
def cells (c : Cut) (D M : P) : RepeatCost.Cells where
  neither := s.μ.mass fun ω => (s.cut ω = c ∧ ¬ s.stock ω D) ∧ ¬ s.stock ω M
  onlyD := s.μ.mass fun ω => (s.cut ω = c ∧ s.stock ω D) ∧ ¬ s.stock ω M
  onlyM := s.μ.mass fun ω => (s.cut ω = c ∧ ¬ s.stock ω D) ∧ s.stock ω M
  both := s.μ.mass fun ω => (s.cut ω = c ∧ s.stock ω D) ∧ s.stock ω M
  neither_nn := s.μ.mass_nn _
  onlyD_nn := s.μ.mass_nn _
  onlyM_nn := s.μ.mass_nn _
  both_nn := s.μ.mass_nn _

theorem cells_D (c : Cut) (D M : P) : (s.cells c D M).hasD = s.seen c D := by
  unfold RepeatCost.Cells.hasD
  rw [add_comm]
  exact (s.μ.split (fun ω => s.cut ω = c ∧ s.stock ω D) (fun ω => s.stock ω M)).symm

theorem cells_M (c : Cut) (D M : P) : (s.cells c D M).hasM = s.seen c M := by
  have h := s.μ.split (fun ω => s.cut ω = c ∧ s.stock ω M) (fun ω => s.stock ω D)
  unfold RepeatCost.Cells.hasM
  rw [add_comm]
  simpa only [cells, seen, and_assoc, and_comm, and_left_comm] using h.symm

theorem cells_total (c : Cut) (D M : P) :
    (s.cells c D M).total = s.μ.mass (fun ω => s.cut ω = c) := by
  have hd := s.cells_D c D M
  have hn : (s.cells c D M).onlyM + (s.cells c D M).neither =
      s.μ.mass (fun ω => s.cut ω = c ∧ ¬ s.stock ω D) :=
    (s.μ.split (fun ω => s.cut ω = c ∧ ¬ s.stock ω D) (fun ω => s.stock ω M)).symm
  rw [s.μ.split (fun ω => s.cut ω = c) (fun ω => s.stock ω D), ← hn]
  unfold RepeatCost.Cells.hasD seen at hd
  unfold RepeatCost.Cells.total
  rw [← hd]
  ring

end Run

open PairBook (Prefix Exact)
open PairFloor (Model)

def row (u : Prefix) (z : Bool) : PairBook.Row := if z then u.bright else u.dim

variable {Ω Ξ P : Type*} {m : Model} {u v : Prefix}

/-- On the card favouring the target prefix, identify the wrong-word
read entries of the other prefix, report by report. The opening cap then
forces the first word on every positive-weight opened path. In particular
this also holds on paths making requests in the gap. -/
theorem opened_first (s : Run Ω P) (hm : m.Valid) (hu : Exact m u) (hv : Exact m v)
    (cap : PairBook.opening u v ≤ m.d + 2 * m.w)
    (align : ∀ z, s.μ.mass (fun ω => (s.cut ω = .opened ∧
      s.first (s.answer ω) = false) ∧ s.light ω = z) = (row v z).readA.total)
    {ω : Ω} (hw : 0 < s.μ.w ω) (hc : s.cut ω = .opened) : s.first (s.answer ω) = true := by
  have zero := (PairBook.opening_tickets hm hu hv cap).2.1
  have no : s.μ.mass (fun i => s.cut i = .opened ∧ s.first (s.answer i) = false) = 0 := by
    rw [s.μ.split _ (fun i => s.light i = true)]
    simp only [Bool.not_eq_true, align]
    exact zero
  exact Bool.eq_true_of_not_eq_false fun h => s.μ.exclude no hw ⟨hc, h⟩

/-- Gluing data only. The two path spaces may differ. Their folded
stock tables must agree. The four output fields identify individual
observed entries, before applying any demand or price theorem. -/
structure Match (home : Run Ω P) (away : Run Ξ P) (e : RepeatCost.Early)
    (u : Prefix) (D M : P) : Prop where
  read : home.cells .opened D M = e.read
  foldH : home.cells (.folded true) D M = e.fold
  foldA : away.cells (.folded true) D M = e.fold
  size : home.μ.mass (fun ω => home.cut ω = .folded true) = u.u
  readD : ∀ z, home.out .opened z D = (row u z).readH.D
  readM : ∀ z, home.out .opened z M = (row u z).readH.M
  homeD : ∀ z, home.out (.folded true) z D = (row u z).home.D
  awayM : ∀ z, away.out (.folded true) z M = (row u z).away.M

/-- Both read obligations use the very same request process. -/
def ledger (home : Run Ω P) (away : Run Ξ P) (e : RepeatCost.Early)
    (u : Prefix) (π : P → ℝ) (D M : P) : PairBook.Ledger where
  out := u
  x := π D
  y := π M
  plan := ⟨e, home.calls .opened, home.calls (.folded true), away.calls (.folded true)⟩
  readD := home.hits .opened D
  readM := home.hits .opened M
  homeD := home.hits (.folded true) D
  awayM := away.hits (.folded true) M

variable {home : Run Ω P} {away : Run Ξ P} {e : RepeatCost.Early} {π : P → ℝ} {D M : P}

theorem Match.counts (J : Match home away e u D M)
    (H : home.Local π m.a m.b) (A : away.Local π m.a m.b)
    (flow : RepeatCost.Flow e (π D) (π M)) :
    PairBook.Counts m (ledger home away e u π D M) := by
  refine ⟨flow, ?_, ?_, ?_, ?_, ?_⟩
  · change e.fold.total = u.u
    rw [← J.foldH, home.cells_total, J.size]
  · have h := H.supply .opened D
    rw [← home.cells_D .opened D M, J.read, J.readD, J.readD] at h
    exact h
  · have h := H.supply .opened M
    rw [← home.cells_M .opened D M, J.read, J.readM, J.readM] at h
    exact h
  · have h := H.supply (.folded true) D
    rw [← home.cells_D (.folded true) D M, J.foldH, J.homeD, J.homeD] at h
    exact h
  · have h := A.supply (.folded true) M
    rw [← away.cells_M (.folded true) D M, J.foldA, J.awayM, J.awayM] at h
    exact h

/-- Equation (12), with the three later charges written directly as
path expectations. Exactness and the early flow remain external. -/
theorem Match.bill (J : Match home away e u D M)
    (H : home.Local π m.a m.b) (A : away.Local π m.a m.b)
    (flow : RepeatCost.Flow e (π D) (π M))
    (hm : m.Valid) (hu : Exact m u) (hv : Exact m v)
    (cap : PairBook.opening u v ≤ m.d + 2 * m.w) :
    m.C (π D) (π M) (e.calls.total +
      home.μ.cost home.n (fun ω => home.cut ω = .opened) +
      (home.μ.cost home.n (fun ω => home.cut ω = .folded true) +
       away.μ.cost away.n (fun ω => away.cut ω = .folded true))) := by
  rw [← H.total .opened, ← H.total (.folded true), ← A.total (.folded true)]
  exact PairBook.Counts.charge hm (J.counts H A flow) (PairBook.forced_tables hm hu hv cap).1


/-! ## Why a marginally correct light is insufficient -/

namespace Counterexample

/-- A single gap request. Both possible pairs have the forced first
word. Deliver exactly what was drawn, and copy the draw into the light. -/
def copy (b : ℝ) (lo : 0 < b) (hi : b < 1) : Run Bool Bool where
  μ := ⟨shade b, by
    intro z
    cases z
    · exact sub_nonneg.mpr hi.le
    · exact lo.le, Summable.of_finite⟩
  cut := fun _ => .opened
  stock := fun _ _ => False
  n := fun _ => 1
  gap := fun _ => 1
  draw := fun _ ω => ω
  light := id
  answer := id
  first := fun _ => true
  gap_le := fun _ => le_rfl
  folded := by intro _ _ h; cases h

variable {b : ℝ} (lo : 0 < b) (hi : b < 1)

private theorem weigh (E : Bool → Prop) :
    (copy b lo hi).μ.mass E = (if E true then b else 0) +
      (if E false then 1 - b else 0) := by
  simp [Weights.mass, tsum_fintype, Fintype.sum_bool, Weights.part, copy, shade]

theorem machine : (copy b lo hi).Base (shade b) := by
  refine ⟨?_, Summable.of_finite, fun ω _ => Or.inr ⟨0, Nat.zero_lt_one, rfl⟩⟩
  intro c t z p h
  rw [weigh, weigh]
  cases t with
  | succ t => simp [Run.attempt, copy]
  | zero =>
    have same : (copy b lo hi).history 0 true = (copy b lo hi).history 0 false := by
      simp [Run.history, copy]
    rw [same]
    have eq : (copy b lo hi).attempt c 0 z true ↔ (copy b lo hi).attempt c 0 z false := by
      simp [Run.attempt, Run.signal, copy]
    simp only [eq]
    by_cases h₁ : (copy b lo hi).attempt c 0 z false
    · by_cases h₂ : (copy b lo hi).history 0 false = h
      · simp only [h₁, h₂, true_and, and_true, if_true]
        cases p <;> simp [copy, shade]
      · simp [h₂]
    · simp [h₁]

theorem marginal (a : ℝ) (c : Cut) :
    (copy b lo hi).μ.mass ((copy b lo hi).onReport c true) =
    c.bright a b * (copy b lo hi).μ.mass (fun ω => (copy b lo hi).cut ω = c) := by
  rw [weigh, weigh]
  cases c <;> simp [Run.onReport, Cut.bright, copy]

/-- No choice of bookkeeping can repair the bright column. The demand
is b but there is room for only b² under the purported conditional law. -/
theorem no_supply :
    let s := copy b lo hi
    ¬ ∃ hits, PairBook.Supply hits (s.calls .opened) (shade b true) b
      (s.seen .opened true) (s.out .opened true true) (s.out .opened false true) := by
  intro s
  rintro ⟨hits, h⟩
  have bound := h.covers.bright
  have calls : (s.calls .opened).bright = b := by
    change s.count .opened true = b
    unfold Run.count
    rw [tsum_eq_single 0]
    · rw [weigh]
      simp [s, Run.request, Run.onReport, copy]
    · intro t ht
      rw [weigh]
      simp [s, Run.request, copy, Nat.not_lt.mpr (Nat.one_le_iff_ne_zero.mpr ht)]
  have seen : s.seen .opened true = 0 := by
    unfold Run.seen
    rw [weigh]
    simp [s, copy]
  have out : s.out .opened true true = b := by
    unfold Run.out
    rw [weigh]
    simp [s, Run.onReport, copy]
  change s.out .opened true true ≤ b * s.seen .opened true + b * (s.calls .opened).bright at bound
  rw [calls, seen, out, mul_zero, zero_add] at bound
  exact (mul_lt_of_lt_one_right lo hi).not_le bound

end Counterexample


#print axioms Weights.by_time
#print axioms Weights.cover
#print axioms Run.Local.split_light
#print axioms Run.Local.hit_at
#print axioms Run.Local.total
#print axioms Run.Local.supply
#print axioms opened_first
#print axioms Match.counts
#print axioms Match.bill
#print axioms Counterexample.machine
#print axioms Counterexample.marginal
#print axioms Counterexample.no_supply

end PairAfter
end
