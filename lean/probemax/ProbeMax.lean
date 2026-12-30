import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Replacing a local probe during an interleaved computation

A strategy chooses a finite private tape, follows an adaptive tree and
may randomize its final answer. The simulation resamples just one bit
before traversal. Its expected surcharge is bounded on every fixed
physical input and original tape, even before averaging over inputs.
-/

noncomputable section
open scoped BigOperators Classical
namespace ProbeMax

structure Coin where
  p : ℝ
  lo : 0 ≤ p
  hi : p ≤ 1

def Coin.mix (c : Coin) (a b : ℝ) : ℝ := (1 - c.p) * a + c.p * b

theorem Coin.mix_self (c : Coin) (a : ℝ) : c.mix a a = a := by
  unfold mix
  ring

theorem Coin.mix_mono (c : Coin) {a b x y : ℝ} (ha : a ≤ x) (hb : b ≤ y) :
    c.mix a b ≤ c.mix x y :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr c.hi))
    (mul_le_mul_of_nonneg_left hb c.lo)

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  pos : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law
variable {Ω : Type} [Fintype Ω]

def avg (μ : Law Ω) (f : Ω → ℝ) := ∑ t, μ.mass t * f t

theorem avg_const (μ : Law Ω) (a : ℝ) : μ.avg (fun _ => a) = a := by
  unfold avg
  rw [← Finset.sum_mul, μ.total, one_mul]

theorem avg_mono (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) :
    μ.avg f ≤ μ.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)

theorem avg_add_const (μ : Law Ω) (f : Ω → ℝ) (a : ℝ) :
    μ.avg (fun t => f t + a) = μ.avg f + a := by
  simp only [avg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.total, one_mul]

/-- Use the new Boolean coordinate before consulting the original tree. -/
def toss (μ : Law Ω) (c : Coin) : Law (Bool × Ω) where
  mass t := (if t.1 then c.p else 1 - c.p) * μ.mass t.2
  pos t := mul_nonneg (by split; exact c.lo; exact sub_nonneg.mpr c.hi) (μ.pos t.2)
  total := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [← Finset.mul_sum, μ.total]

theorem avg_toss (μ : Law Ω) (c : Coin) (f : Bool × Ω → ℝ) :
    (μ.toss c).avg f = μ.avg (fun t => c.mix (f (false, t)) (f (true, t))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [toss, Bool.false_eq_true, if_false, if_true, Coin.mix]
  ring

end Law

inductive Probe | Q | T

/-- The index enforces the order of local moves and retains the first probe. -/
inductive Stage
  | fresh
  | seen (a : Probe)
  | done (a : Probe)

def Stage.rename (f : Probe → Probe) : Stage → Stage
  | .fresh => .fresh
  | .seen a => .seen (f a)
  | .done a => .done (f a)

structure Row (ι : Type) where
  x : Bool
  y : Bool
  i : Bool
  u : ι → Bool
  deriving Fintype

/-- The observable data of the reduced moves, with the order of all reads. -/
inductive Event (ι : Type)
  | outside (k : ι) (reply : Bool)
  | signal (a : Probe) (y : Bool)
  | label (x : Bool)

variable {ι α : Type} [Fintype α]

def Event.rename (f : Probe → Probe) : Event ι → Event ι
  | .outside k b => .outside k b
  | .signal a y => .signal (f a) y
  | .label x => .label x

structure Path (ι α : Type) [Fintype α] where
  last : Stage
  log : List (Event ι)
  answer : Law α

def Path.prepend (e : Event ι) (z : Path ι α) : Path ι α :=
  { z with log := e :: z.log }

def Path.rename (f : Probe → Probe) (z : Path ι α) : Path ι α :=
  ⟨z.last.rename f, z.log.map (Event.rename f), z.answer⟩

inductive Tree (ι α : Type) [Fintype α] : Stage → Type
  | stop {s} (out : Law α) : Tree ι α s
  | read {s} (k : ι) (next : Bool → Tree ι α s) : Tree ι α s
  | start (a : Probe) (next : Bool → Tree ι α (.seen a)) : Tree ι α .fresh
  | finish {a} (next : Bool → Tree ι α (.done a)) : Tree ι α (.seen a)

namespace Tree

def run (r : Row ι) : {s : Stage} → Tree ι α s → Path ι α
  | s, .stop out => ⟨s, [], out⟩
  | _, .read k next => (run r (next (r.u k))).prepend (.outside k (r.u k))
  | _, .start a next => (run r (next r.y)).prepend (.signal a r.y)
  | _, .finish next => (run r (next r.x)).prepend (.label r.x)

/-- A syntactic transformation. It receives neither the input nor the future. -/
def rename (f : Probe → Probe) : {s : Stage} → Tree ι α s → Tree ι α (s.rename f)
  | _, .stop out => .stop out
  | _, .read k next => .read k (fun b => rename f (next b))
  | _, .start a next => .start (f a) (fun b => rename f (next b))
  | _, .finish next => .finish (fun b => rename f (next b))

theorem run_rename (r : Row ι) (f : Probe → Probe) {s} (t : Tree ι α s) :
    run r (rename f t) = (run r t).rename f := by
  induction t with
  | stop => rfl
  | read k next ih => rw [rename, run, ih, run]; rfl
  | start a next ih => rw [rename, run, ih, run]; rfl
  | finish next ih => rw [rename, run, ih, run]; rfl

end Tree

/-! ## Charges on complete paths -/

structure Menu where
  start : Probe → ℝ
  finish : Probe → ℝ

def Menu.charge (M : Menu) : Stage → ℝ
  | .fresh => 0
  | .seen a => M.start a
  | .done a => M.start a + M.finish a

def Menu.scale (M : Menu) (s : ℝ) : Menu :=
  ⟨fun a => s * M.start a, fun a => s * M.finish a⟩

def A : Menu := ⟨fun | .Q => 15 | .T => 16, fun | .Q => 16 | .T => 8⟩
def B : Menu := ⟨fun | .Q => 15 | .T => 16, fun | .Q => 24 | .T => 8⟩

def external (w : ι → ℝ) : List (Event ι) → ℝ
  | [] => 0
  | .outside k _ :: es => w k + external w es
  | .signal _ _ :: es => external w es
  | .label _ :: es => external w es

theorem external_rename (w : ι → ℝ) (f : Probe → Probe) (es : List (Event ι)) :
    external w (es.map (Event.rename f)) = external w es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp only [List.map_cons, Event.rename, external, ih]

theorem external_nonneg {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (es : List (Event ι)) :
    0 ≤ external w es := by
  induction es with
  | nil => exact le_refl _
  | cons e es ih =>
    cases e with
    | outside k _ => exact add_nonneg (hw k) ih
    | signal | label => exact ih

def Path.bill (w : ι → ℝ) (M : Menu) (z : Path ι α) :=
  external w z.log + M.charge z.last

theorem Path.bill_rename (w : ι → ℝ) (M : Menu) (f : Probe → Probe) (z : Path ι α) :
    (z.rename f).bill w M = external w z.log + M.charge (z.last.rename f) := by
  simp only [bill, rename, external_rename]

/-- For a general pair of price schedules, check just the five terminal stages. -/
def Covers (src dst : Menu) (f : Probe → Probe) (c : Coin) (d : ℝ) : Prop :=
  ∀ v : Stage, c.mix (dst.charge v) (dst.charge (v.rename f)) ≤ src.charge v + d

theorem Path.bill_bound {src dst : Menu} {f : Probe → Probe} {c : Coin} {d : ℝ}
    (h : Covers src dst f c d) (w : ι → ℝ) (z : Path ι α) :
    c.mix (z.bill w dst) ((z.rename f).bill w dst) ≤ z.bill w src + d := by
  rw [bill_rename]
  calc
    _ = external w z.log + c.mix (dst.charge z.last) (dst.charge (z.last.rename f)) := by
      unfold bill Coin.mix
      ring
    _ ≤ _ := by rw [bill, add_assoc]; exact add_le_add_left (h z.last) _

/-! ## Private randomization and pointwise correctness -/

abbrev Channel (ι α : Type) [Fintype α] := Bool → (ι → Bool) → Law α

structure Strategy (ι α : Type) [Fintype α] where
  Tape : Type
  [finite : Fintype Tape]
  tape : Law Tape
  tree : Tape → Tree ι α .fresh

attribute [instance] Strategy.finite

namespace Strategy

def output (P : Strategy ι α) (r : Row ι) (a : α) :=
  P.tape.avg fun t => ((P.tree t).run r).answer.mass a

def Correct (P : Strategy ι α) (K : Channel ι α) : Prop :=
  ∀ r : Row ι, ∀ a, P.output r a = (K r.x r.u).mass a

def rowCost (P : Strategy ι α) (w : ι → ℝ) (M : Menu) (r : Row ι) :=
  P.tape.avg fun t => ((P.tree t).run r).bill w M

def simulate (P : Strategy ι α) (f : Probe → Probe) (c : Coin) : Strategy ι α where
  Tape := Bool × P.Tape
  tape := P.tape.toss c
  tree t := if t.1 then (P.tree t.2).rename f else P.tree t.2

theorem output_simulate (P : Strategy ι α) (f : Probe → Probe) (c : Coin)
    (r : Row ι) (a : α) : (P.simulate f c).output r a = P.output r a := by
  simp only [output, simulate, Law.avg_toss, Bool.false_eq_true, if_false, if_true,
    Tree.run_rename, Path.rename, Coin.mix_self]

theorem Correct.simulate {P : Strategy ι α} {K : Channel ι α} (hP : P.Correct K)
    (f : Probe → Probe) (c : Coin) : (P.simulate f c).Correct K :=
  fun r a => (P.output_simulate f c r a).trans (hP r a)

theorem rowCost_simulate (P : Strategy ι α) {src dst : Menu} {f : Probe → Probe}
    {c : Coin} {d : ℝ} (h : Covers src dst f c d) (w : ι → ℝ) (r : Row ι) :
    (P.simulate f c).rowCost w dst r ≤ P.rowCost w src r + d := by
  simp only [rowCost, simulate, Law.avg_toss, Bool.false_eq_true, if_false, if_true,
    Tree.run_rename]
  rw [← Law.avg_add_const]
  exact P.tape.avg_mono fun t => ((P.tree t).run r).bill_bound h w

variable [Fintype ι]

def cost (P : Strategy ι α) (μ : Law (Row ι)) (w : ι → ℝ) (M : Menu) :=
  μ.avg (P.rowCost w M)

theorem cost_simulate (P : Strategy ι α) {src dst : Menu} {f : Probe → Probe}
    {c : Coin} {d : ℝ} (h : Covers src dst f c d) (μ : Law (Row ι)) (w : ι → ℝ) :
    (P.simulate f c).cost μ w dst ≤ P.cost μ w src + d := by
  unfold cost
  rw [← Law.avg_add_const]
  exact μ.avg_mono fun r => P.rowCost_simulate h w r

theorem cost_nonneg (P : Strategy ι α) (μ : Law (Row ι)) {w : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) {M : Menu} (hM : ∀ v, 0 ≤ M.charge v) :
    0 ≤ P.cost μ w M := by
  unfold cost
  rw [← μ.avg_const 0]
  apply μ.avg_mono
  intro r
  unfold rowCost
  rw [← P.tape.avg_const 0]
  exact P.tape.avg_mono fun t => add_nonneg (external_nonneg hw _) (hM _)

end Strategy

/-! ## Feasibility and optimal costs

Read every outside bit after completing the label. This witnesses feasibility
of every channel, including its values on zero-mass physical rows.
-/

def collect (k : (ι → Bool) → Law α) :
    List ι → (ι → Bool) → Tree ι α (.done .T)
  | [], known => .stop (k known)
  | j :: js, known => .read j (fun b => collect k js (fun i => if i = j then b else known i))

theorem collect_answer (k : (ι → Bool) → Law α) (r : Row ι)
    (js : List ι) (known : ι → Bool) (h : ∀ i, i ∉ js → known i = r.u i) :
    ((collect k js known).run r).answer = k r.u := by
  induction js generalizing known with
  | nil =>
    have hk : known = r.u := funext fun i => h i (by simp)
    rw [hk]
    rfl
  | cons j js ih =>
    rw [collect, Tree.run]
    apply ih
    intro i hi
    by_cases e : i = j
    · simp [e]
    · rw [if_neg e]
      exact h i (by simp [e, hi])

variable [Fintype ι]

def full (K : Channel ι α) : Strategy ι α where
  Tape := Unit
  tape := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  tree _ := .start .T fun _ => .finish fun x =>
    collect (K x) Finset.univ.toList (fun _ => false)

theorem full_correct (K : Channel ι α) : (full K).Correct K := by
  intro r a
  have e := collect_answer (K r.x) r Finset.univ.toList (fun _ => false)
    (by simp)
  simp only [Strategy.output, full, Tree.run, Path.prepend, e, Law.avg_const]

def achievable (K : Channel ι α) (μ : Law (Row ι)) (w : ι → ℝ) (M : Menu) : Set ℝ :=
  {v | ∃ P : Strategy ι α, P.Correct K ∧ P.cost μ w M = v}

def optimal (K : Channel ι α) (μ : Law (Row ι)) (w : ι → ℝ) (M : Menu) :=
  sInf (achievable K μ w M)

theorem optimal_le {K : Channel ι α} {P : Strategy ι α} (hP : P.Correct K)
    (μ : Law (Row ι)) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {M : Menu}
    (hM : ∀ v, 0 ≤ M.charge v) : optimal K μ w M ≤ P.cost μ w M := by
  have hb : BddBelow (achievable K μ w M) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨R, _, rfl⟩
    exact R.cost_nonneg μ hw hM
  exact csInf_le hb ⟨P, hP, rfl⟩

/-- Lift a price comparison to all finite interfaces. No minimizing tree is needed. -/
theorem optimal_gap_of_covers {src dst : Menu} {f : Probe → Probe} {c : Coin} {d : ℝ}
    (h : Covers src dst f c d) (hd : ∀ v, 0 ≤ dst.charge v)
    (K : Channel ι α) (μ : Law (Row ι)) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) :
    optimal K μ w dst - optimal K μ w src ≤ d := by
  have hn : (achievable K μ w src).Nonempty :=
    ⟨_, full K, full_correct K, rfl⟩
  suffices hlow : optimal K μ w dst - d ≤ optimal K μ w src by linarith
  apply le_csInf hn
  rintro _ ⟨P, hP, rfl⟩
  exact sub_le_iff_le_add.mpr
    ((optimal_le (hP.simulate f c) μ hw hd).trans (P.cost_simulate h μ w))

/-! ## One advance coin for the three-probe schedules

If the scaled menu uses factor t, the two Q surcharges under a switch
probability p are 15 + p - 15t and 39 - 15p - 31t. Equalizing them gives
p = 3/2 - t. Freeze this rule once both surcharges reach zero.
-/

def gap (s : ℝ) := max 0 (1 / 2 - 16 * (s - 1))

def switchCoin (s : ℝ) (hs : 1 ≤ s) : Coin where
  p := 3 / 2 - min s (33 / 32)
  lo := by linarith [min_le_right s (33 / 32)]
  hi := by
    have h : (1 : ℝ) ≤ min s (33 / 32) := le_min hs (by norm_num)
    linarith

theorem gap_clip (s : ℝ) : gap s = 1 / 2 - 16 * (min s (33 / 32) - 1) := by
  unfold gap
  rcases le_total s (33 / 32) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]
    norm_num

def useT (_ : Probe) := Probe.T

theorem three_covers (s : ℝ) (hs : 1 ≤ s) :
    Covers (A.scale s) B useT (switchCoin s hs) (gap s) := by
  have h₀ : 0 ≤ gap s := le_max_left _ _
  have h₁ := min_le_left s (33 / 32)
  have h₂ := gap_clip s
  intro v
  cases v with
  | fresh => simpa only [Stage.rename, Menu.charge, Coin.mix_self, zero_add] using h₀
  | seen a =>
    cases a <;> simp only [Stage.rename, useT, Menu.charge, Menu.scale, A, B,
      Coin.mix, switchCoin] <;> linarith
  | done a =>
    cases a <;> simp only [Stage.rename, useT, Menu.charge, Menu.scale, A, B,
      Coin.mix, switchCoin] <;> linarith

theorem B_nonneg (v : Stage) : 0 ≤ B.charge v := by
  cases v with
  | fresh => exact le_rfl
  | seen a => cases a <;> norm_num [Menu.charge, B]
  | done a => cases a <;> norm_num [Menu.charge, B]

/-- The bound holds conditionally at every row, with a single policy for all rows. -/
theorem simulate_three (s : ℝ) (hs : 1 ≤ s) (P : Strategy ι α) (w : ι → ℝ) :
    ∃ R : Strategy ι α, (∀ r a, R.output r a = P.output r a) ∧
      ∀ r, R.rowCost w B r ≤ P.rowCost w (A.scale s) r + gap s := by
  exact ⟨P.simulate useT (switchCoin s hs), P.output_simulate _ _,
    P.rowCost_simulate (three_covers s hs) w⟩

/-- Upper half of (1) for reduced moves, arbitrary finite channels and pricing laws. -/
theorem optimal_gap (s : ℝ) (hs : 1 ≤ s) (K : Channel ι α)
    (μ : Law (Row ι)) {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) :
    optimal K μ w B - optimal K μ w (A.scale s) ≤ max 0 (1 / 2 - 16 * (s - 1)) :=
  optimal_gap_of_covers (three_covers s hs) B_nonneg K μ hw


/-- Vary the outside index type, answer type, task, pricing law and outside prices. -/
def taskGaps (s : ℝ) : Set ℝ :=
  {v | ∃ (I O : Type) (_ : Fintype I) (_ : Fintype O)
      (K : Channel I O) (μ : Law (Row I)) (w : I → ℝ),
      (∀ k, 0 ≤ w k) ∧ optimal K μ w B - optimal K μ w (A.scale s) = v}

theorem sup_gap (s : ℝ) (hs : 1 ≤ s) :
    sSup (taskGaps s) ≤ max 0 (1 / 2 - 16 * (s - 1)) := by
  refine Real.sSup_le ?_ (le_max_left _ _)
  rintro _ ⟨I, O, _, _, K, μ, w, hw, rfl⟩
  exact optimal_gap s hs K μ hw

/-! ## The scalar extremum and the limit of this simulation class

Here m is the completion fraction among Q starts and q their overall
frequency. We analyse the Q term alone. Neither statistic is an input
to the simulation. The lower certificate concerns this replacement
game only, independently of task realizability.
-/

/-- Expected local charge after starting at a, with completion probability m. -/
def demand (M : Menu) (a : Probe) (m : ℝ) : ℝ :=
  (1 - m) * M.charge (.seen a) + m * M.charge (.done a)

def qExcess (s m : ℝ) : ℝ :=
  min (demand B .Q m) (demand B .T m) - demand (A.scale s) .Q m

theorem qExcess_formula (s m : ℝ) :
    qExcess s m = min (8 * m) (1 - 8 * m) - (s - 1) * (15 + 16 * m) := by
  unfold qExcess
  simp only [demand, Menu.charge, Menu.scale, A, B]
  rcases le_total (8 * m) (1 - 8 * m) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_right (by linarith)]
    ring

/-- Averaging the two terminal-stage bounds gives a bound on the better
of the two *fixed* responses. The minimum is outside the completion average. -/
theorem demand_bound {src dst : Menu} {f : Probe → Probe} {c : Coin} {d : ℝ}
    (h : Covers src dst f c d) (a : Probe) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    min (demand dst a m) (demand dst (f a) m) ≤ demand src a m + d := by
  have h₀ := h (.seen a)
  have h₁ := h (.done a)
  simp only [Stage.rename] at h₀ h₁
  calc
    _ = c.mix (min (demand dst a m) (demand dst (f a) m))
        (min (demand dst a m) (demand dst (f a) m)) := (c.mix_self _).symm
    _ ≤ c.mix (demand dst a m) (demand dst (f a) m) :=
      c.mix_mono (min_le_left _ _) (min_le_right _ _)
    _ = (1 - m) * c.mix (dst.charge (.seen a)) (dst.charge (.seen (f a))) +
        m * c.mix (dst.charge (.done a)) (dst.charge (.done (f a))) := by
      unfold demand Coin.mix
      ring
    _ ≤ (1 - m) * (src.charge (.seen a) + d) + m * (src.charge (.done a) + d) :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hm.2))
        (mul_le_mul_of_nonneg_left h₁ hm.1)
    _ = _ := by unfold demand; ring

theorem qExcess_bound {s d q m : ℝ} {f : Probe → Probe} {c : Coin}
    (h : Covers (A.scale s) B f c d) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) : q * qExcess s m ≤ d := by
  have hd := h .fresh
  simp only [Stage.rename, Menu.charge, Coin.mix_self, zero_add] at hd
  have ha := demand_bound h .Q hm
  have he : qExcess s m ≤ d := by
    unfold qExcess
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    cases e : f .Q with
    | Q =>
      rw [e, min_self] at ha
      exact (min_le_left _ _).trans ha
    | T =>
      rw [e] at ha
      exact ha
  exact (mul_le_mul_of_nonneg_left he hq.1).trans (mul_le_of_le_one_left hd hq.2)

theorem q_extremum (s : ℝ) (hs : 1 ≤ s) :
    IsGreatest {v : ℝ | ∃ q m : ℝ, q ∈ Set.Icc (0 : ℝ) 1 ∧
        m ∈ Set.Icc (0 : ℝ) 1 ∧ q * qExcess s m = v} (gap s) := by
  constructor
  · unfold gap
    rcases le_total (1 / 2 - 16 * (s - 1)) 0 with h | h
    · rw [max_eq_left h]
      exact ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, zero_mul _⟩
    · rw [max_eq_right h]
      refine ⟨1, 1 / 16, ⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [qExcess_formula]
      norm_num
      ring
  · rintro _ ⟨q, m, hq, hm, rfl⟩
    exact qExcess_bound (three_covers s hs) hq hm

/-- Sharp for uniform expected bounds on all paths under an advance coin
and a fixed renaming. This does not lower-bound optimal task costs. -/
theorem least_cover (s : ℝ) (hs : 1 ≤ s) :
    IsLeast {d : ℝ | ∃ f c, Covers (A.scale s) B f c d} (gap s) := by
  refine ⟨⟨useT, switchCoin s hs, three_covers s hs⟩, ?_⟩
  rintro d ⟨f, c, h⟩
  obtain ⟨q, m, hq, hm, e⟩ := (q_extremum s hs).1
  rw [← e]
  exact qExcess_bound h hq hm

/-- Below the threshold a uniform bound of this size forces randomization.
At s = 1, for example, neither deterministic Q response works on all paths. -/
theorem switch_forced {s : ℝ} (hs : s ≤ 33 / 32) {f : Probe → Probe} {c : Coin}
    (h : Covers (A.scale s) B f c (gap s)) : f .Q = .T ∧ c.p = 3 / 2 - s := by
  have h₀ := h (.seen .Q)
  have h₁ := h (.done .Q)
  have hg := gap_clip s
  rw [min_eq_left hs] at hg
  cases e : f .Q with
  | Q =>
    simp only [Stage.rename, e, Menu.charge, Menu.scale, A, B, Coin.mix_self] at h₁
    linarith
  | T =>
    simp only [Stage.rename, e, Menu.charge, Menu.scale, A, B, Coin.mix] at h₀ h₁
    exact ⟨rfl, by linarith⟩

end ProbeMax

#print axioms ProbeMax.Tree.run_rename
#print axioms ProbeMax.Strategy.cost_simulate
#print axioms ProbeMax.simulate_three
#print axioms ProbeMax.optimal_gap
#print axioms ProbeMax.sup_gap
#print axioms ProbeMax.qExcess_formula
#print axioms ProbeMax.q_extremum
#print axioms ProbeMax.least_cover
#print axioms ProbeMax.switch_forced
