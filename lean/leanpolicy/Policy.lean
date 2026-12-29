import Variation
import Routing

/-!
# From public mass tables to one-read experiments and back

A public history is a list of (report, child) pairs. At the current report
an unread player draws either a child or a query. A query unlocks the input
index. The two paid draws may differ according to whether the query was fresh.
All kernels here are finite, with real entries. The dynamics below never call
the target law. Only the specification and the offline compiler use that law.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Switch.Game.Policy

variable {I V Z : Type} [Fintype Z] {G : Game I V Z}
  {t : ℝ} {n : ℕ} {v w : V} {p : I → ℝ} {π : Plan I V Z}

/-- We allow zero target leaves. Even null internal histories have a child
so that their unused transition kernels can be honest distributions. -/
def TreeOK (G : Game I V Z) (t : ℝ) : ℕ → V → Prop
  | 0, v => ∀ i, 0 ≤ G.P t i v
  | n+1, v => (G.kids v).Nonempty ∧ ∀ w ∈ G.kids v, TreeOK G t n w

lemma of_live (h : G.Live t n v) : TreeOK G t n v := by
  induction n generalizing v with
  | zero => exact fun i => (h i).le
  | succ _ ih => exact ⟨h.1, fun w hw => ih (h.2 w hw)⟩

lemma TreeOK.mass_nn (h : TreeOK G t n v) (i : I) : 0 ≤ G.law n v i t := by
  induction n generalizing v with
  | zero => exact h i
  | succ _ ih => exact sum_nonneg fun w hw => ih (h.2 w hw)

def Supported (G : Game I V Z) (t : ℝ) (n : ℕ) (v : V) (p : I → ℝ) :=
  ∀ i, G.law n v i t = 0 → p i = 0

lemma next_supported (G : Game I V Z) (t : ℝ) (n : ℕ) (v : V)
    (π : Plan I V Z) (p : I → ℝ) (z : Z) (w : V) :
    Supported G t n w (G.nextP t n v π p z w) := by
  intro i hi
  simp only [nextP, step, cond, hi, zero_div, mul_zero]

/-- Probability rows are indexed only by legal children. Values of f off K
are never evaluated by a draw. -/
structure On (K : Finset V) (f : V → ℝ) : Prop where
  nn : ∀ w ∈ K, 0 ≤ f w
  total : ∑ w ∈ K, f w = 1

def On.row {K : Finset V} {f : V → ℝ} (h : On K f) : Row ↥K where
  p w := f w
  nonneg w := h.nn w w.property
  total := (K.sum_attach f).trans h.total

/-- Conditional draw from a nonnegative subdistribution, with an explicit
uniform fallback when its entire source has zero mass. -/
def draw (K : Finset V) (d : ℝ) (f : V → ℝ) (w : V) :=
  if d = 0 then 1 / (K.card : ℝ) else f w / d

theorem draw_spec {K : Finset V} (hK : K.Nonempty) {d : ℝ} {f : V → ℝ}
    (hf : ∀ w ∈ K, 0 ≤ f w) (hs : ∑ w ∈ K, f w = d) :
    On K (draw K d f) ∧ ∀ w ∈ K, d * draw K d f w = f w := by
  have hd : 0 ≤ d := hs ▸ sum_nonneg hf
  by_cases h : d = 0
  · have hc : (0 : ℝ) < K.card := by exact_mod_cast card_pos.mpr hK
    refine ⟨⟨fun w _ => by simp only [draw, h, if_true]; exact div_nonneg zero_le_one hc.le,
      ?_⟩, fun w hw => ?_⟩
    · simp only [draw, h, if_true, sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel hc.ne'
    · rw [h, zero_mul]
      exact le_antisymm (hf w hw) ((single_le_sum hf hw).trans_eq (hs.trans h))
  · refine ⟨⟨fun w hw => ?_, ?_⟩, fun w _ => ?_⟩
    · simp only [draw, if_neg h]
      exact div_nonneg (hf w hw) hd
    · simp only [draw, if_neg h, ← sum_div, hs, div_self h]
    · simp only [draw, if_neg h, mul_div_cancel₀ _ h]

/-- The pre-query draw has no input argument. The paid draws do. -/
structure Move (I V : Type) where
  skip : V → ℝ
  ask : ℝ
  fresh : I → V → ℝ
  old : I → V → ℝ

structure ValidMove (K : Finset V) (a : Move I V) : Prop where
  skip_nn : ∀ w ∈ K, 0 ≤ a.skip w
  ask_nn : 0 ≤ a.ask
  norm : a.ask + ∑ w ∈ K, a.skip w = 1
  fresh : ∀ i, On K (a.fresh i)
  old : ∀ i, On K (a.old i)

variable {K : Finset V} {a : Move I V}

def ValidMove.before (h : ValidMove K a) : Row (Option ↥K) where
  p u := u.elim a.ask fun w => a.skip w
  nonneg u := by
    cases u with
    | none => exact h.ask_nn
    | some w => exact h.skip_nn w w.property
  total := by
    rw [Fintype.sum_option]
    exact (congrArg (a.ask + ·) (K.sum_attach a.skip)).trans h.norm

/-- The two disjoint paths to an emitted child from an unread state. The
left atom uses only the public draw. The right atom queries before using i. -/
def ValidMove.unreadJoint (h : ValidMove K a) (i : I) : Row (↥K ⊕ ↥K) where
  p := Sum.elim (fun w => h.before.p (some w))
    (fun w => h.before.p none * (h.fresh i).row.p w)
  nonneg u := by
    cases u with
    | inl w => exact h.before.nonneg (some w)
    | inr w => exact mul_nonneg (h.before.nonneg none) ((h.fresh i).row.nonneg w)
  total := by
    rw [Fintype.sum_sum_type]
    change (∑ w : ↥K, a.skip w) + (∑ w : ↥K, a.ask * (h.fresh i).row.p w) = 1
    rw [← mul_sum, (h.fresh i).row.total, mul_one, add_comm]
    exact (congrArg (a.ask + ·) (K.sum_attach a.skip)).trans h.norm

def unreadReport (G : Game I V Z) (v : V) : Row Z := ⟨G.a v, G.a0 v, G.a1 v⟩
def paidReport (G : Game I V Z) (v : V) : Row Z := ⟨G.b v, G.b0 v, G.b1 v⟩

/-- Absolute joint masses at a public history. The hidden input affects only
the paid coordinate. No prior over I is used. -/
structure State (I : Type) where
  free : ℝ
  paid : I → ℝ

namespace State
variable (x : State I)

def total (i : I) := x.free + x.paid i
def Good := 0 ≤ x.free ∧ ∀ i, 0 ≤ x.paid i
def offer (G : Game I V Z) (v : V) (z : Z) := x.free * G.a v z
def oldMass (G : Game I V Z) (v : V) (z : Z) (i : I) := x.paid i * G.b v z
def report (G : Game I V Z) (v : V) (z : Z) (i : I) :=
  x.offer G v z + x.oldMass G v z i

def after (G : Game I V Z) (v : V) (z : Z) (a : Move I V) (w : V) : State I where
  free := x.offer G v z * a.skip w
  paid i := x.offer G v z * a.ask * a.fresh i w + x.oldMass G v z i * a.old i w

/-- The forward recursion is the marginal of the actual finite report and
decision rows, keeping the query flag. -/
theorem after_rows (h : ValidMove (G.kids v) a) (z : Z) (w : ↥(G.kids v)) (i : I) :
    (x.after G v z a w).free =
      x.free * (unreadReport G v).p z * (h.unreadJoint i).p (.inl w) ∧
    (x.after G v z a w).paid i =
      x.free * (unreadReport G v).p z * (h.unreadJoint i).p (.inr w) +
      x.paid i * (paidReport G v).p z * (h.old i).row.p w := by
  refine ⟨rfl, ?_⟩
  simp only [after, offer, oldMass, unreadReport, paidReport, ValidMove.unreadJoint,
    ValidMove.before, On.row, Sum.elim_inr, Option.elim, mul_assoc]

lemma report_mix (G : Game I V Z) (v : V) (z : Z) (i : I) :
    x.report G v z i = G.mix v z (x.total i) x.free := by
  unfold report offer oldMass mix total
  ring

lemma report_sum (G : Game I V Z) (v : V) (i : I) :
    ∑ z, x.report G v z i = x.total i := by
  simp only [report_mix, mix_sum]

variable {x} {z : Z}

lemma Good.report_nn (hx : x.Good) (G : Game I V Z) (v : V) (z : Z) (i : I) :
    0 ≤ x.report G v z i :=
  add_nonneg (mul_nonneg hx.1 (G.a0 v z)) (mul_nonneg (hx.2 i) (G.b0 v z))

lemma Good.next (hx : x.Good) (ha : ValidMove (G.kids v) a) (z : Z) (hw : w ∈ G.kids v) :
    (x.after G v z a w).Good := by
  have hu : 0 ≤ x.offer G v z := mul_nonneg hx.1 (G.a0 v z)
  exact ⟨mul_nonneg hu (ha.skip_nn w hw), fun i =>
    add_nonneg (mul_nonneg (mul_nonneg hu ha.ask_nn) ((ha.fresh i).nn w hw))
      (mul_nonneg (mul_nonneg (hx.2 i) (G.b0 v z)) ((ha.old i).nn w hw))⟩

lemma split_free (x : State I) (ha : ValidMove (G.kids v) a) (z : Z) :
    x.offer G v z * a.ask + ∑ w ∈ G.kids v, (x.after G v z a w).free =
      x.offer G v z := by
  simp only [after, ← mul_sum, ← mul_add, ha.norm, mul_one]

lemma split_paid (x : State I) (ha : ValidMove (G.kids v) a) (z : Z) (i : I) :
    ∑ w ∈ G.kids v, (x.after G v z a w).paid i =
      x.offer G v z * a.ask + x.oldMass G v z i := by
  simp only [after, sum_add_distrib, ← mul_sum, (ha.fresh i).total, (ha.old i).total, mul_one]

theorem split_total (x : State I) (ha : ValidMove (G.kids v) a) (z : Z) (i : I) :
    ∑ w ∈ G.kids v, (x.after G v z a w).total i = x.report G v z i := by
  simp only [total, sum_add_distrib, split_paid x ha, report]
  linarith [split_free x ha z]

lemma Good.null_child (hx : x.Good) (ha : ValidMove (G.kids v) a) (hw : w ∈ G.kids v)
    (i : I) (hz : x.report G v z i = 0) : (x.after G v z a w).total i = 0 := by
  have h : ∀ u ∈ G.kids v, 0 ≤ (x.after G v z a u).total i :=
    fun u hu => add_nonneg (hx.next ha z hu).1 ((hx.next ha z hu).2 i)
  exact le_antisymm ((single_le_sum h hw).trans_eq ((x.split_total ha z i).trans hz)) (h w hw)

end State

/-- A machine is indexed by the public past and then by the current report.
There is no current input, true reach probability or private flag in the
arguments of the pre-query draw. -/
abbrev Machine (I V Z : Type) := List (Z × V) → Z → Move I V

def shift (M : Machine I V Z) (z : Z) (w : V) : Machine I V Z :=
  fun h => M ((z,w) :: h)

def start : State I := ⟨1, fun _ => 0⟩

lemma root_total : (start : State I).total = unitP := by
  funext _
  simp [State.total, start, unitP]

variable {x : State I} {M : Machine I V Z} {z : Z}

def child (G : Game I V Z) (v : V) (M : Machine I V Z) (x : State I) (z : Z) (w : V) :=
  x.after G v z (M [] z) w

/-- A specification on actual conditional probabilities. In particular, the
output test does not condition on the private read flag. There is no target
constraint on an impossible report. -/
def Exact (G : Game I V Z) (t : ℝ) : ℕ → V → Machine I V Z → State I → Prop
  | 0, _, _, x => x.Good
  | n+1, v, M, x =>
    x.Good ∧ (∀ z, ValidMove (G.kids v) (M [] z)) ∧
    (∀ z i, 0 < x.report G v z i → ∀ w ∈ G.kids v,
      (child G v M x z w).total i / x.report G v z i = G.cond n v w i t) ∧
    ∀ z, ∀ w ∈ G.kids v, Exact G t n w (shift M z w) (child G v M x z w)

/-- Relate the run to a proposed table at every public prefix, even off support.
The equality of both coordinates is proved by the compiler or the replay proof. -/
def Tracks (G : Game I V Z) (t : ℝ) :
    ℕ → V → Plan I V Z → (I → ℝ) → Machine I V Z → State I → Prop
  | 0, _, π, p, _, x => x.free = π [] p ∧ x.total = p
  | n+1, v, π, p, M, x =>
    (x.free = π [] p ∧ x.total = p) ∧
    ∀ z, ∀ w ∈ G.kids v,
      Tracks G t n w (tail π z w) (G.nextP t n v π p z w) (shift M z w) (child G v M x z w)

lemma Exact.good (e : Exact G t n v M x) : x.Good := by
  cases n
  · exact e
  · exact e.1

lemma Tracks.now (r : Tracks G t n v π p M x) : x.free = π [] p ∧ x.total = p := by
  cases n
  · exact r
  · exact r.1

/-- The queried and previously paid draws need not be the same for necessity. -/
theorem Exact.joint (e : Exact G t (n+1) v M x) (z : Z) (hw : w ∈ G.kids v) (i : I) :
    (child G v M x z w).total i = x.report G v z i * G.cond n v w i t := by
  rcases (e.good.report_nn G v z i).eq_or_lt with hz | hz
  · rw [← hz, zero_mul]
    exact e.good.null_child (e.2.1 z) hw i hz.symm
  · rw [mul_comm]
    exact (div_eq_iff hz.ne').mp (e.2.2.1 z i hz w hw)

/-- Reconstruct the unread probability from public history only. -/
def replay (G : Game I V Z) (v : V) (M : Machine I V Z) (u : ℝ) :
    List (Z × V) → ℝ
  | [] => u
  | (z,w) :: h => replay G w (shift M z w) (u * G.a v z * (M [] z).skip w) h

def table (f : List (Z × V) → ℝ) : Plan I V Z := fun h _ => f h

theorem Exact.replay_tracks (e : Exact G t n v M x) :
    Tracks G t n v (table (replay G v M x.free)) x.total M x := by
  induction n generalizing v M x with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨⟨rfl, rfl⟩, fun z w hw => ?_⟩
    have h : G.nextP t n v (table (replay G v M x.free)) x.total z w =
        (child G v M x z w).total := by
      funext i
      rw [e.joint z hw i, State.report_mix]
      rfl
    rw [h]
    exact ih (e.2.2.2 z w hw)

/-- Derive the bounds and the separate supply inequality for each report. -/
theorem Tracks.feasible (r : Tracks G t n v π p M x) (e : Exact G t n v M x) :
    G.Feasible t n v π p := by
  induction n generalizing v π p M x with
  | zero =>
    rw [Feasible, ← r.now.1, ← r.now.2]
    exact ⟨e.good.1, fun i => le_add_of_nonneg_right (e.good.2 i)⟩
  | succ n ih =>
    refine ⟨?_, fun z => ?_, fun z w hw => ih (r.2 z w hw) (e.2.2.2 z w hw)⟩
    · rw [← r.now.1, ← r.now.2]
      exact ⟨e.good.1, fun i => le_add_of_nonneg_right (e.good.2 i)⟩
    · calc
        _ = ∑ w ∈ G.kids v, (child G v M x z w).free :=
          sum_congr rfl fun w hw => (r.2 z w hw).now.1.symm
        _ ≤ x.offer G v z := by
          have hq := mul_nonneg (mul_nonneg e.good.1 (G.a0 v z)) (e.2.1 z).ask_nn
          exact (le_add_of_nonneg_left hq).trans_eq (x.split_free (e.2.1 z) z)
        _ = _ := by rw [State.offer, r.now.1, mul_comm]

theorem Exact.legal (e : Exact G t n v M start) :
    G.legal n v t (table (replay G v M 1)) := by
  have hr := e.replay_tracks
  rw [root_total] at hr
  exact ⟨rfl, hr.feasible e⟩

/-! ## Local synthesis

The pre-query denominator is the unread offer, *not* the mixed report mass.
All remaining child demand is pooled and sampled by either paid route.
-/

/-- The compulsory query remainder forms the last outcome of the unpaid draw. -/
def queryRate (d s : ℝ) := if d = 0 then 1 else (d - s) / d
def skipRate (d s : ℝ) := if d = 0 then 0 else s / d

theorem query_spec {d : ℝ} {s : V → ℝ} (hn : ∀ w ∈ K, 0 ≤ s w)
    (hb : ∑ w ∈ K, s w ≤ d) :
    (∀ w ∈ K, 0 ≤ skipRate d (s w)) ∧ 0 ≤ queryRate d (∑ w ∈ K, s w) ∧
    queryRate d (∑ w ∈ K, s w) + ∑ w ∈ K, skipRate d (s w) = 1 ∧
    d * queryRate d (∑ w ∈ K, s w) = d - ∑ w ∈ K, s w ∧
    ∀ w ∈ K, d * skipRate d (s w) = s w := by
  have hd := (sum_nonneg hn).trans hb
  by_cases hz : d = 0
  · have he := le_antisymm (hb.trans_eq hz) (sum_nonneg hn)
    refine ⟨fun w _ => by simp [skipRate, hz], by simp [queryRate, hz],
      by simp [skipRate, queryRate, hz], by simp [hz, he], fun w hw => ?_⟩
    rw [hz, zero_mul]
    exact le_antisymm (hn w hw) ((single_le_sum hn hw).trans_eq he)
  · simp only [skipRate, queryRate, if_neg hz, ← sum_div, ← add_div,
      sub_add_cancel, div_self hz, mul_div_cancel₀ _ hz]
    exact ⟨fun w hw => div_nonneg (hn w hw) hd, div_nonneg (sub_nonneg.mpr hb) hd,
      trivial, trivial, fun _ _ => trivial⟩

def residual (x : State I) (G : Game I V Z) (v : V) (z : Z)
    (s : V → ℝ) (y : V → I → ℝ) (i : I) : V → ℝ :=
  draw (G.kids v) (x.report G v z i - ∑ w ∈ G.kids v, s w) (fun w => y w i - s w)

/-- The pooled paid channel is a probability row. Its unconditional
contribution recovers the entire unpaid shortfall for each individual child. -/
theorem residual_law (hk : (G.kids v).Nonempty) {s : V → ℝ} {y : V → I → ℝ}
    (hl : ∀ w ∈ G.kids v, ∀ i, s w ≤ y w i)
    (hy : ∀ i, ∑ w ∈ G.kids v, y w i = x.report G v z i) (i : I) :
    On (G.kids v) (residual x G v z s y i) ∧
    ∀ w ∈ G.kids v, (x.report G v z i - ∑ u ∈ G.kids v, s u) *
      residual x G v z s y i w = y w i - s w :=
  draw_spec hk (f := fun w => y w i - s w)
    (fun w hw => sub_nonneg.mpr (hl w hw i)) (by rw [sum_sub_distrib, hy])

def makeMove (x : State I) (G : Game I V Z) (v : V) (z : Z)
    (s : V → ℝ) (y : V → I → ℝ) : Move I V where
  skip w := skipRate (x.offer G v z) (s w)
  ask := queryRate (x.offer G v z) (∑ w ∈ G.kids v, s w)
  fresh := residual x G v z s y
  old := residual x G v z s y

/-- A one-report transportation result. y is arbitrary demand, not assumed to
have been produced by the machine. The proof also covers both zero denominators. -/
theorem makeMove_spec (hk : (G.kids v).Nonempty) {s : V → ℝ} {y : V → I → ℝ}
    (hn : ∀ w ∈ G.kids v, 0 ≤ s w)
    (hb : ∑ w ∈ G.kids v, s w ≤ x.offer G v z)
    (hl : ∀ w ∈ G.kids v, ∀ i, s w ≤ y w i)
    (hy : ∀ i, ∑ w ∈ G.kids v, y w i = x.report G v z i) :
    ValidMove (G.kids v) (makeMove x G v z s y) ∧
    ∀ w ∈ G.kids v, (x.after G v z (makeMove x G v z s y) w).free = s w ∧
      ∀ i, (x.after G v z (makeMove x G v z s y) w).paid i = y w i - s w := by
  obtain ⟨hs, hq, ht, hmass, hskip⟩ := query_spec hn hb
  have paid := residual_law hk hl hy
  refine ⟨⟨hs, hq, ht, fun i => (paid i).1, fun i => (paid i).1⟩,
    fun w hw => ⟨hskip w hw, fun i => ?_⟩⟩
  simp only [State.after, makeMove, hmass, ← add_mul]
  rw [sub_add_eq_add_sub]
  exact (paid i).2 w hw

def splitState (p : I → ℝ) (s : ℝ) : State I := ⟨s, fun i => p i - s⟩

lemma split_total (p : I → ℝ) (s : ℝ) : (splitState p s).total = p := by
  funext i
  exact add_sub_cancel _ _

lemma split_good (f : G.Feasible t n v π p) : (splitState p (π [] p)).Good :=
  ⟨f.local_bounds.1, fun i => sub_nonneg.mpr (f.local_bounds.2 i)⟩

/-- At a null text prefix the mixed mass is zero on every report.
No division by a positive text mass can be inferred there. -/
lemma demand_sum (hp : Supported G t (n+1) v p)
    (f : G.Feasible t (n+1) v π p) (z : Z) (i : I) :
    ∑ w ∈ G.kids v, G.nextP t n v π p z w i =
      (splitState p (π [] p)).report G v z i := by
  rw [State.report_mix, split_total]
  by_cases hz : G.law (n+1) v i t = 0
  · have he := le_antisymm ((f.local_bounds.2 i).trans_eq (hp i hz)) f.local_bounds.1
    simp only [nextP, step, splitState, mix, he, hp i hz, mul_zero, add_zero,
      zero_mul, sum_const_zero]
  · have hc : ∑ w ∈ G.kids v, G.cond n v w i t = 1 := by
      simp only [cond, ← sum_div]
      exact div_self hz
    simp only [nextP, step, ← mul_sum, hc, mul_one, splitState]

def supply (G : Game I V Z) (t : ℝ) (n : ℕ) (v : V) (π : Plan I V Z)
    (p : I → ℝ) (z : Z) (w : V) := tail π z w [] (G.nextP t n v π p z w)

/-- Compilation is offline. Both the demand vector and every proposed unread
mass are functions of the full public instance and a history, never of i. -/
def compile (G : Game I V Z) (t : ℝ) : ℕ → V → Plan I V Z → (I → ℝ) → Machine I V Z
  | 0, _, _, _ => fun _ _ => ⟨fun _ => 0, 1, fun _ _ => 0, fun _ _ => 0⟩
  | n+1, v, π, p => fun h =>
    match h with
    | [] => fun z => makeMove (splitState p (π [] p)) G v z
        (supply G t n v π p z) (G.nextP t n v π p z)
    | (z,w) :: rest => compile G t n w (tail π z w) (G.nextP t n v π p z w) rest

lemma compile_step (h : TreeOK G t (n+1) v) (hp : Supported G t (n+1) v p)
    (f : G.Feasible t (n+1) v π p) (z : Z) :
    ValidMove (G.kids v) (compile G t (n+1) v π p [] z) ∧
    ∀ w ∈ G.kids v,
      child G v (compile G t (n+1) v π p) (splitState p (π [] p)) z w =
        splitState (G.nextP t n v π p z w) (supply G t n v π p z w) := by
  have hb : ∑ w ∈ G.kids v, supply G t n v π p z w ≤
      (splitState p (π [] p)).offer G v z := by
    rw [State.offer, mul_comm]
    exact f.2.1 z
  have r := makeMove_spec h.1 (fun w hw => (f.2.2 z w hw).local_bounds.1) hb
    (fun w hw => (f.2.2 z w hw).local_bounds.2) (demand_sum hp f z)
  refine ⟨r.1, fun w hw => ?_⟩
  exact congrArg₂ State.mk (r.2 w hw).1 (funext (r.2 w hw).2)

/-- Simultaneous, all-input realization on the full public tree. -/
theorem compile_correct (h : TreeOK G t n v) (hp : Supported G t n v p)
    (f : G.Feasible t n v π p) :
    Exact G t n v (compile G t n v π p) (splitState p (π [] p)) ∧
    Tracks G t n v π p (compile G t n v π p) (splitState p (π [] p)) := by
  induction n generalizing v π p with
  | zero => exact ⟨split_good f, rfl, split_total _ _⟩
  | succ n ih =>
    have stepOK := compile_step h hp f
    have sub (z : Z) (w : V) (hw : w ∈ G.kids v) :=
      ih (h.2 w hw) (next_supported G t n v π p z w) (f.2.2 z w hw)
    refine ⟨⟨split_good f, fun z => (stepOK z).1, ?_, ?_⟩,
      ⟨rfl, split_total _ _⟩, ?_⟩
    · intro z i hz w hw
      rw [(stepOK z).2 w hw, split_total, div_eq_iff hz.ne', mul_comm,
        State.report_mix, split_total]
      rfl
    · intro z w hw
      rw [(stepOK z).2 w hw]
      exact (sub z w hw).1
    · intro z w hw
      rw [(stepOK z).2 w hw]
      exact (sub z w hw).2

theorem feasible_iff (h : TreeOK G t n v) (hp : Supported G t n v p) :
    G.Feasible t n v π p ↔ ∃ M, Exact G t n v M (splitState p (π [] p)) ∧
      Tracks G t n v π p M (splitState p (π [] p)) := by
  constructor
  · intro f
    exact ⟨_, compile_correct h hp f⟩
  · rintro ⟨M, e, r⟩
    exact r.feasible e

/-! ## Reports, cost, and the public output law -/

/-- Conditional on reaching the current history, the report and child form a
joint distribution. No reachability hypothesis on any individual z is needed. -/
theorem Exact.joint_row (e : Exact G t (n+1) v M x) (i : I) (hi : 0 < x.total i) :
    (∀ z, ∀ w ∈ G.kids v, 0 ≤ (child G v M x z w).total i / x.total i) ∧
    (∑ z, ∑ w ∈ G.kids v, (child G v M x z w).total i / x.total i) = 1 ∧
    (∀ z, ∑ w ∈ G.kids v, (child G v M x z w).total i / x.total i =
      x.report G v z i / x.total i) ∧
    (∀ z, ∀ w ∈ G.kids v, (child G v M x z w).total i / x.total i =
      x.report G v z i / x.total i * G.cond n v w i t) := by
  have hm (z : Z) : ∑ w ∈ G.kids v, (child G v M x z w).total i / x.total i =
      x.report G v z i / x.total i := by
    rw [← sum_div, show ∑ w ∈ G.kids v, (child G v M x z w).total i =
      x.report G v z i from x.split_total (e.2.1 z) z i]
  refine ⟨fun z w hw => ?_, ?_, hm, fun z w hw => ?_⟩
  · have hc := (e.2.2.2 z w hw).good
    exact div_nonneg (add_nonneg hc.1 (hc.2 i)) hi.le
  · simp only [hm, ← sum_div, State.report_sum, div_self hi.ne']
  · rw [e.joint z hw i, div_mul_eq_mul_div]

/-- Sum the disjoint first-query events, charging at the decision itself.
Absolute incoming state masses already include the history probability. -/
def reads (G : Game I V Z) : ℕ → V → Machine I V Z → State I → ℝ
  | 0, _, _, _ => 0
  | n+1, v, M, x => ∑ z, (x.offer G v z * (M [] z).ask +
      ∑ w ∈ G.kids v, reads G n w (shift M z w) (child G v M x z w))

theorem Tracks.read_balance (r : Tracks G t n v π p M x) (e : Exact G t n v M x) :
    reads G n v M x + G.reward t n v π p = x.free := by
  induction n generalizing v π p M x with
  | zero => rw [reads, reward, zero_add, r.now.1]
  | succ n ih =>
    rw [reads, reward, ← sum_add_distrib]
    calc
      _ = ∑ z, x.offer G v z := by
        refine sum_congr rfl fun z _ => ?_
        rw [add_assoc, ← sum_add_distrib]
        have he (w : V) (hw : w ∈ G.kids v) := ih (r.2 z w hw) (e.2.2.2 z w hw)
        rw [sum_congr rfl he]
        exact x.split_free (e.2.1 z) z
      _ = _ := by simp only [State.offer, ← mul_sum, G.a1, mul_one]

theorem Tracks.read_cost (r : Tracks G t n v π unitP M start) (e : Exact G t n v M start) :
    reads G n v M start = G.cost n v π t :=
  eq_sub_of_add_eq (r.read_balance e)

lemma root_split (f : G.legal n v t π) : splitState unitP (π [] unitP) = (start : State I) := by
  rw [f.1]
  exact congrArg₂ State.mk rfl (funext fun _ => sub_self _)

theorem realize (h : TreeOK G t n v) (hp : Supported G t n v unitP)
    (f : G.legal n v t π) :
    Exact G t n v (compile G t n v π unitP) start ∧
    Tracks G t n v π unitP (compile G t n v π unitP) start ∧
    reads G n v (compile G t n v π unitP) start = G.cost n v π t := by
  have a := compile_correct h hp f.2
  rw [root_split f] at a
  exact ⟨a.1, a.2, a.2.read_cost a.1⟩

theorem Exact.replay_cost (e : Exact G t n v M start) :
    reads G n v M start = G.cost n v (table (replay G v M 1)) t := by
  have h := e.replay_tracks
  rw [root_total] at h
  exact h.read_cost e

theorem cost_set (h : TreeOK G t n v) (hp : Supported G t n v unitP) :
    G.costs n v t = {c | ∃ M, Exact G t n v M start ∧ reads G n v M start = c} := by
  ext c
  constructor
  · rintro ⟨π, f, rfl⟩
    obtain ⟨e, _, hr⟩ := realize h hp f
    exact ⟨_, e, hr⟩
  · rintro ⟨M, e, rfl⟩
    exact ⟨_, e.legal, e.replay_cost.symm⟩

/-- Test the full output path. The terminal vertex is also available for a
depth-zero experiment. Reusing a vertex name across prefixes loses no path. -/
abbrev Test (V : Type) := List V → V → ℝ

def follow (g : Test V) (w : V) : Test V := fun ws => g (w :: ws)

def output (G : Game I V Z) (i : I) :
    ℕ → V → Machine I V Z → State I → Test V → ℝ
  | 0, v, _, x, g => x.total i * g [] v
  | n+1, v, M, x, g => ∑ z, ∑ w ∈ G.kids v,
      output G i n w (shift M z w) (child G v M x z w) (follow g w)

def target (G : Game I V Z) (t : ℝ) (i : I) : ℕ → V → Test V → ℝ
  | 0, v, g => G.P t i v * g [] v
  | n+1, v, g => ∑ w ∈ G.kids v, target G t i n w (follow g w)

theorem Tracks.outcome (r : Tracks G t n v π p M x) (i : I) (g : V → ℝ) :
    output G i n v M x (fun _ => g) = G.outcome t i g n v π p := by
  induction n generalizing v π p M x with
  | zero => rw [output, Game.outcome, r.now.2]
  | succ n ih =>
    rw [output, Game.outcome]
    exact sum_congr rfl fun z _ => sum_congr rfl fun w hw => ih (r.2 z w hw)

lemma TreeOK.target_zero (h : TreeOK G t n v) (i : I) (hz : G.law n v i t = 0)
    (g : Test V) : target G t i n v g = 0 := by
  induction n generalizing v g with
  | zero =>
    change G.P t i v = 0 at hz
    rw [target, hz, zero_mul]
  | succ n ih =>
    rw [target]
    refine sum_eq_zero fun w hw => ih (h.2 w hw) ?_ _
    have hn : ∀ u ∈ G.kids v, 0 ≤ G.law n u i t := fun u hu => (h.2 u hu).mass_nn i
    exact le_antisymm ((single_le_sum hn hw).trans_eq hz) (hn w hw)

lemma Exact.child_supported (e : Exact G t (n+1) v M x) (z : Z) (hw : w ∈ G.kids v) :
    Supported G t n w (child G v M x z w).total := by
  intro i hi
  rw [e.joint z hw i, cond, hi, zero_div, mul_zero]

/-- At every prefix the entire output continuation has the conditional target
law, scaled by the actual incoming probability. -/
theorem Exact.path_law (e : Exact G t n v M x) (h : TreeOK G t n v)
    (hp : Supported G t n v x.total) (i : I) (g : Test V) :
    output G i n v M x g = (x.total i / G.law n v i t) * target G t i n v g := by
  induction n generalizing v M x g with
  | zero =>
    rw [output, target]
    change _ = x.total i / G.P t i v * _
    by_cases hz : G.P t i v = 0
    · rw [hp i hz, zero_div, zero_mul, zero_mul]
    · rw [← mul_assoc, div_mul_cancel₀ _ hz]
  | succ n ih =>
    rw [output]
    calc
      _ = ∑ z, (x.report G v z i / G.law (n+1) v i t) * target G t i (n+1) v g := by
        refine sum_congr rfl fun z _ => ?_
        rw [target, mul_sum]
        refine sum_congr rfl fun w hw => ?_
        rw [ih (e.2.2.2 z w hw) (h.2 w hw) (e.child_supported z hw), e.joint z hw i, cond]
        by_cases hz : G.law n w i t = 0
        · rw [(h.2 w hw).target_zero i hz, mul_zero, mul_zero]
        · congr 1
          apply (div_eq_iff hz).mpr
          ring
      _ = _ := by rw [← sum_mul, ← sum_div, State.report_sum]

theorem Exact.text (e : Exact G t n v M start) (h : TreeOK G t n v)
    (hn : ∀ i, G.law n v i t = 1) (i : I) (g : Test V) :
    output G i n v M start g = target G t i n v g := by
  have hp : Supported G t n v (start : State I).total :=
    fun j hz => False.elim (one_ne_zero ((hn j).symm.trans hz))
  rw [e.path_law h hp, hn, root_total, unitP, div_one, one_mul]

/-! ## Attainment

A Plan may be discontinuous in its vector argument. We first evaluate it
on its own tree, producing a history table with entries in [0,1]. The
compactness argument concerns those entries only. -/

lemma supply_le (f : G.Feasible t (n+1) v π p) (z : Z) (hw : w ∈ G.kids v) :
    supply G t n v π p z w ≤ π [] p := by
  have ha := single_le_sum (f := G.a v) (fun u _ => G.a0 v u) (mem_univ z)
  calc
    _ ≤ ∑ u ∈ G.kids v, supply G t n v π p z u :=
      single_le_sum (fun u hu => (f.2.2 z u hu).local_bounds.1) hw
    _ ≤ G.a v z * π [] p := f.2.1 z
    _ ≤ _ := mul_le_of_le_one_left f.local_bounds.1 (ha.trans_eq (G.a1 v))

def clip (s : ℝ) := max 0 (min 1 s)

def freeze (G : Game I V Z) (t : ℝ) :
    ℕ → V → Plan I V Z → (I → ℝ) → List (Z × V) → ℝ
  | 0, _, π, p => fun _ => clip (π [] p)
  | n+1, v, π, p => fun
    | [] => clip (π [] p)
    | (z,w) :: h => freeze G t n w (tail π z w) (G.nextP t n v π p z w) h

lemma freeze_bounds (G : Game I V Z) (t : ℝ) (n : ℕ) (v : V)
    (π : Plan I V Z) (p : I → ℝ) (h : List (Z × V)) :
    freeze G t n v π p h ∈ Set.Icc (0 : ℝ) 1 := by
  have hc (s : ℝ) : clip s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  induction n generalizing v π p h with
  | zero => exact hc _
  | succ n ih =>
    match h with
    | [] => exact hc _
    | (z,w) :: rest => exact ih w _ _ rest

lemma freeze_spec (f : G.Feasible t n v π p) (hu : π [] p ≤ 1) :
    table (freeze G t n v π p) [] p = π [] p ∧
    G.Feasible t n v (table (freeze G t n v π p)) p ∧
    G.reward t n v (table (freeze G t n v π p)) p = G.reward t n v π p := by
  induction n generalizing v π p with
  | zero =>
    have hc : table (freeze G t 0 v π p) [] p = π [] p :=
      (congrArg (max 0) (min_eq_right hu)).trans (max_eq_right f.local_bounds.1)
    exact ⟨hc, by rw [Feasible, hc]; exact f, hc⟩
  | succ n ih =>
    let ρ : Plan I V Z := table (freeze G t (n+1) v π p)
    have hc : ρ [] p = π [] p := by
      change max 0 (min 1 (π [] p)) = _
      rw [min_eq_right hu, max_eq_right f.local_bounds.1]
    have hn : G.nextP t n v ρ p = G.nextP t n v π p := by unfold nextP; rw [hc]
    have sub (z : Z) (w : V) (hw : w ∈ G.kids v) :=
      ih (f.2.2 z w hw) ((supply_le f z hw).trans hu)
    refine ⟨hc, ?_, ?_⟩
    · change G.Feasible t (n+1) v ρ p
      rw [Feasible, hn, hc]
      refine ⟨f.local_bounds, fun z => ?_, fun z w hw => (sub z w hw).2.1⟩
      exact le_of_eq_of_le (sum_congr rfl fun w hw => (sub z w hw).1) (f.2.1 z)
    · change G.reward t (n+1) v ρ p = _
      rw [reward, reward, hn]
      exact sum_congr rfl fun z _ => sum_congr rfl fun w hw => (sub z w hw).2.2

private lemma closed_all {D : Type} {A : Sort*} [TopologicalSpace D] {P : D → A → Prop}
    (h : ∀ a, IsClosed {x | P x a}) : IsClosed {x | ∀ a, P x a} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

/-- A parameterized closed-graph argument. Only table entries vary. The
possibly zero target denominators are constants with respect to this parameter. -/
theorem closed_tables {D : Type} [TopologicalSpace D]
    {F : D → List (Z × V) → ℝ} {q : D → I → ℝ}
    (G : Game I V Z) (t : ℝ) (n : ℕ) (v : V)
    (hf : ∀ h, Continuous fun d => F d h) (hq : ∀ i, Continuous fun d => q d i) :
    IsClosed {d | G.Feasible t n v (table (F d)) (q d)} ∧
    Continuous (fun d => G.reward t n v (table (F d)) (q d)) := by
  induction n generalizing v F q with
  | zero =>
    simp only [Feasible, reward, table]
    exact ⟨(isClosed_le continuous_const (hf [])).inter
      (closed_all fun i => isClosed_le (hf []) (hq i)), hf []⟩
  | succ n ih =>
    have sub (z : Z) (w : V) :=
      ih (F := fun d h => F d ((z,w)::h))
        (q := fun d => G.nextP t n v (table (F d)) (q d) z w)
        w (fun h => hf _) (fun i =>
          ((continuous_const.mul (hq i)).add (continuous_const.mul (hf []))).mul continuous_const)
    simp only [Feasible, reward]
    constructor
    · refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
      · exact (isClosed_le continuous_const (hf [])).inter
          (closed_all fun i => isClosed_le (hf []) (hq i))
      · exact closed_all fun z => isClosed_le
          (continuous_finset_sum _ fun w _ => hf [(z,w)]) (continuous_const.mul (hf []))
      · exact closed_all fun z => closed_all fun w => closed_all fun _ => (sub z w).1
    · exact continuous_finset_sum _ fun z _ => continuous_finset_sum _ fun w _ => (sub z w).2

def box (V Z : Type) := {a : List (Z × V) → ℝ | ∀ h, a h ∈ Set.Icc (0 : ℝ) 1}

theorem compact_costs (G : Game I V Z) (t : ℝ) (n : ℕ) (v : V) :
    IsCompact (G.costs n v t) := by
  have hb : IsCompact (box V Z) := isCompact_pi_infinite fun _ => isCompact_Icc
  have hc := closed_tables (F := id) (q := fun _ => unitP) G t n v
    continuous_apply (fun _ => continuous_const)
  have hl : IsClosed {a : List (Z × V) → ℝ | G.legal n v t (table a)} :=
    (isClosed_eq (continuous_apply []) continuous_const).inter hc.1
  have he : G.costs n v t = (fun a => G.cost n v (table a) t) ''
      (box V Z ∩ {a | G.legal n v t (table a)}) := by
    ext c
    constructor
    · rintro ⟨π, f, rfl⟩
      have hr := freeze_spec f.2 f.1.le
      exact ⟨_, ⟨freeze_bounds G t n v π unitP, hr.1.trans f.1, hr.2.1⟩,
        congrArg (1 - ·) hr.2.2⟩
    · rintro ⟨a, ⟨_, f⟩, rfl⟩
      exact ⟨table a, f, rfl⟩
  rw [he]
  exact (hb.inter_right hl).image (continuous_const.sub hc.2)

theorem attained (h : (G.costs n v t).Nonempty) :
    ∃ π, G.legal n v t π ∧ G.cost n v π t = G.optimum n v t :=
  (compact_costs G t n v).sInf_mem h

/-- Existence also holds with zero leaves. The witness reads at the first
decision, then has no unread mass. -/
lemma TreeOK.nonempty_costs (h : TreeOK G t n v) : (G.costs n v t).Nonempty := by
  have paid {k : ℕ} {u : V} (a : TreeOK G t k u) {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) :
      G.Feasible t k u Boundary.spent q := by
    induction k generalizing u q with
    | zero => exact ⟨le_rfl, hq⟩
    | succ k ih =>
      refine ⟨⟨le_rfl, hq⟩, ?_, fun z w hw => ih (a.2 w hw) (q := G.nextP t k u
        Boundary.spent q z w) (fun i => ?_)⟩
      · simp [Boundary.spent, tail]
      · simp only [nextP, step, mix, Boundary.spent, mul_zero, add_zero, cond]
        exact mul_nonneg (mul_nonneg (G.b0 u z) (hq i))
          (div_nonneg ((a.2 w hw).mass_nn i) (a.mass_nn i))
  refine ⟨_, Boundary.early, ⟨rfl, ?_⟩, rfl⟩
  cases n with
  | zero => exact ⟨zero_le_one, fun _ => le_rfl⟩
  | succ n =>
    refine ⟨⟨zero_le_one, fun _ => le_rfl⟩, ?_, fun z w hw =>
      paid (h.2 w hw) (q := G.nextP t n v Boundary.early unitP z w) (fun i => ?_)⟩
    · intro z
      simpa [Boundary.early, tail] using G.a0 v z
    · change 0 ≤ G.mix v z 1 1 * (G.law n w i t / G.law (n+1) v i t)
      rw [show G.mix v z 1 1 = G.a v z by unfold mix; ring]
      exact mul_nonneg (G.a0 v z) (div_nonneg ((h.2 w hw).mass_nn i) (h.mass_nn i))

/-- Refutation of the unqualified converse. On an all-zero input law,
Lean's totalized target ratios sum to zero. Real draws must sum to one. -/
theorem null_root_obstruction (h : TreeOK G t (n+1) v) (i : I)
    (hz : G.law (n+1) v i t = 0) :
    (G.costs (n+1) v t).Nonempty ∧ ¬ ∃ M, Exact G t (n+1) v M start := by
  refine ⟨h.nonempty_costs, ?_⟩
  rintro ⟨M, e⟩
  have hr (z : Z) : (start : State I).report G v z i = 0 := by
    rw [← State.split_total start (e.2.1 z) z i]
    refine sum_eq_zero fun w hw => ?_
    change (child G v M start z w).total i = 0
    rw [e.joint z hw i, cond, hz, div_zero, mul_zero]
  have ht := State.report_sum (start : State I) G v i
  simp only [hr, sum_const_zero, root_total, unitP] at ht
  exact zero_ne_one ht

theorem root_support (hn : ∀ i, G.law n v i t = 1) : Supported G t n v unitP :=
  fun i hz => False.elim (one_ne_zero ((hn i).symm.trans hz))

/-- A single public history table and a single machine attain the minimum.
All output tests and all hidden inputs share that same machine. -/
theorem optimal [Nonempty I] (h : TreeOK G t n v) (hn : ∀ i, G.law n v i t = 1) :
    ∃ f M, G.legal n v t (table f) ∧ Exact G t n v M start ∧
      Tracks G t n v (table f) unitP M start ∧
      (∀ i g, output G i n v M start g = target G t i n v g) ∧
      reads G n v M start = G.optimum n v t ∧
      ∀ N, Exact G t n v N start → reads G n v M start ≤ reads G n v N start := by
  obtain ⟨π, hf, hv⟩ := attained h.nonempty_costs
  obtain ⟨e, _, he⟩ := realize h (root_support hn) hf
  have r := e.replay_tracks
  rw [root_total] at r
  refine ⟨_, _, e.legal, e, r, e.text h hn, he.trans hv, fun N a => ?_⟩
  rw [he, hv, a.replay_cost]
  exact a.legal.opt_le

/-! ## Private randomness in the converse

A seed can select an entire history-dependent policy. Only the mixture must
be exact. The player can remember the seed and correlate decisions across
time. All sums below use absolute masses, including the seed probability.
-/

namespace Mixture
variable {S : Type} [Fintype S] {A : S → Machine I V Z} {X : S → State I}

def pool (X : S → State I) : State I :=
  ⟨∑ j, (X j).free, fun i => ∑ j, (X j).paid i⟩

def next (G : Game I V Z) (v : V) (A : S → Machine I V Z)
    (X : S → State I) (z : Z) (w : V) (j : S) :=
  child G v (A j) (X j) z w

def rest (A : S → Machine I V Z) (z : Z) (w : V) (j : S) := shift (A j) z w

lemma pool_total (X : S → State I) (i : I) : (pool X).total i = ∑ j, (X j).total i := by
  simp only [pool, State.total, sum_add_distrib]

lemma pool_offer (G : Game I V Z) (v : V) (X : S → State I) (z : Z) :
    (pool X).offer G v z = ∑ j, (X j).offer G v z := by
  simp only [pool, State.offer, sum_mul]

lemma pool_report (G : Game I V Z) (v : V) (X : S → State I) (z : Z) (i : I) :
    (pool X).report G v z i = ∑ j, (X j).report G v z i := by
  simp only [pool, State.report, State.offer, State.oldMass, sum_mul, sum_add_distrib]

lemma pool_good (h : ∀ j, (X j).Good) : (pool X).Good :=
  ⟨sum_nonneg fun j _ => (h j).1, fun i => sum_nonneg fun j _ => (h j).2 i⟩

/-- Exactness is conditioned on a public history and the new report only.
In particular, an individual seed need not produce the target law. -/
def Correct (G : Game I V Z) (t : ℝ) :
    ℕ → V → (S → Machine I V Z) → (S → State I) → Prop
  | 0, _, _, X => ∀ j, (X j).Good
  | n+1, v, A, X =>
    (∀ j, (X j).Good) ∧ (∀ j z, ValidMove (G.kids v) (A j [] z)) ∧
    (∀ z i, 0 < (pool X).report G v z i → ∀ w ∈ G.kids v,
      (pool (next G v A X z w)).total i / (pool X).report G v z i = G.cond n v w i t) ∧
    ∀ z, ∀ w ∈ G.kids v, Correct G t n w (rest A z w) (next G v A X z w)

lemma pool_free (h : ∀ j, ValidMove (G.kids v) (A j [] z)) (X : S → State I) :
    (∑ j, (X j).offer G v z * (A j [] z).ask) +
      ∑ w ∈ G.kids v, (pool (next G v A X z w)).free = (pool X).offer G v z := by
  rw [pool_offer]
  simp only [pool]
  rw [sum_comm (s := G.kids v), ← sum_add_distrib]
  exact sum_congr rfl fun j _ => (X j).split_free (h j) z

lemma pool_children (h : ∀ j, ValidMove (G.kids v) (A j [] z)) (X : S → State I) (i : I) :
    ∑ w ∈ G.kids v, (pool (next G v A X z w)).total i = (pool X).report G v z i := by
  simp only [pool_total, pool_report]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (X j).split_total (h j) z i

/-- Discard the seed, using only the ex ante distribution of the entire
family, and replay the pooled flows. No target conditional is consulted. -/
def erase (G : Game I V Z) :
    ℕ → V → (S → Machine I V Z) → (S → State I) → Machine I V Z
  | 0, _, _, _ => fun _ _ => ⟨fun _ => 0, 1, fun _ _ => 0, fun _ _ => 0⟩
  | n+1, v, A, X => fun h =>
    match h with
    | [] => fun z => makeMove (pool X) G v z
        (fun w => (pool (next G v A X z w)).free)
        (fun w => (pool (next G v A X z w)).total)
    | (z,w) :: past => erase G n w (rest A z w) (next G v A X z w) past

lemma erase_step (hk : (G.kids v).Nonempty) (hx : ∀ j, (X j).Good)
    (ha : ∀ j, ValidMove (G.kids v) (A j [] z)) (n : ℕ) :
    ValidMove (G.kids v) (erase G (n+1) v A X [] z) ∧
    (∀ w ∈ G.kids v, child G v (erase G (n+1) v A X) (pool X) z w =
      pool (next G v A X z w)) ∧
    (pool X).offer G v z * (erase G (n+1) v A X [] z).ask =
      ∑ j, (X j).offer G v z * (A j [] z).ask := by
  have hn (w : V) (hw : w ∈ G.kids v) : (pool (next G v A X z w)).Good :=
    pool_good fun j => (hx j).next (ha j) z hw
  have hq : 0 ≤ ∑ j, (X j).offer G v z * (A j [] z).ask :=
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hx j).1 (G.a0 v z)) (ha j).ask_nn
  have hb := (le_add_of_nonneg_left hq).trans_eq (pool_free ha X)
  have r := makeMove_spec hk (x := pool X) (z := z)
    (s := fun w => (pool (next G v A X z w)).free)
    (y := fun w => (pool (next G v A X z w)).total)
    (fun w hw => (hn w hw).1) hb
    (fun w hw i => le_add_of_nonneg_right ((hn w hw).2 i)) (pool_children ha X)
  have h : ValidMove (G.kids v) (erase G (n+1) v A X [] z) := r.1
  have he (w : V) (hw : w ∈ G.kids v) :
      child G v (erase G (n+1) v A X) (pool X) z w = pool (next G v A X z w) := by
    refine congrArg₂ State.mk (r.2 w hw).1 (funext fun i => ?_)
    exact ((r.2 w hw).2 i).trans (add_sub_cancel_left _ _)
  refine ⟨h, he, ?_⟩
  apply add_right_cancel (b := ∑ w ∈ G.kids v, (pool (next G v A X z w)).free)
  rw [pool_free ha X]
  have hr : ∑ w ∈ G.kids v, (child G v (erase G (n+1) v A X) (pool X) z w).free =
      ∑ w ∈ G.kids v, (pool (next G v A X z w)).free :=
    sum_congr rfl fun w hw => congrArg State.free (he w hw)
  rw [← hr]
  exact (pool X).split_free h z

theorem collapse (h : TreeOK G t n v) (e : Correct G t n v A X) :
    Exact G t n v (erase G n v A X) (pool X) ∧
    reads G n v (erase G n v A X) (pool X) = ∑ j, reads G n v (A j) (X j) ∧
    ∀ i g, output G i n v (erase G n v A X) (pool X) g =
      ∑ j, output G i n v (A j) (X j) g := by
  induction n generalizing v A X with
  | zero =>
    refine ⟨pool_good e, by simp only [reads, sum_const_zero], fun i g => ?_⟩
    simp only [output, pool_total, sum_mul]
  | succ n ih =>
    have hs (z : Z) := erase_step h.1 e.1 (fun j => e.2.1 j z) n
    have sub (z : Z) (w : V) (hw : w ∈ G.kids v) := ih (h.2 w hw) (e.2.2.2 z w hw)
    refine ⟨⟨pool_good e.1, fun z => (hs z).1, ?_, ?_⟩, ?_, fun i g => ?_⟩
    · intro z i hi w hw
      rw [(hs z).2.1 w hw]
      exact e.2.2.1 z i hi w hw
    · intro z w hw
      rw [(hs z).2.1 w hw]
      exact (sub z w hw).1
    · simp only [reads]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_add_distrib, (hs z).2.2]
      congr 1
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun w hw => ?_
      rw [(hs z).2.1 w hw]
      exact (sub z w hw).2.1
    · simp only [output]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun w hw => ?_
      rw [(hs z).2.1 w hw]
      exact (sub z w hw).2.2 i (follow g w)

/-- Sample a private seed independently of i before play. -/
def seed (μ : Row S) (j : S) : State I := ⟨μ.p j, fun _ => 0⟩

lemma pool_seed (μ : Row S) : pool (seed (I := I) μ) = start := by
  simp only [pool, seed, μ.total, sum_const_zero, start]

/-- Even when correctness holds only after averaging over a private seed, a
public history table realizes the same read price. -/
theorem necessary (μ : Row S) (h : TreeOK G t n v)
    (e : Correct G t n v A (seed μ)) :
    ∃ f, G.legal n v t (table f) ∧
      G.cost n v (table f) t = ∑ j, reads G n v (A j) (seed μ j) := by
  have r := collapse h e
  rw [pool_seed] at r
  exact ⟨_, r.1.legal, r.1.replay_cost.symm.trans r.2.1⟩

end Mixture

theorem Exact.read_probability (e : Exact G t n v M start) :
    reads G n v M start ∈ Set.Icc (0 : ℝ) 1 := by
  rw [e.replay_cost, cost]
  have b := e.legal.2.reward_bounds
  exact ⟨sub_nonneg.mpr (b.2.trans_eq e.legal.1), sub_le_self _ b.1⟩

open Filter
open scoped Topology

/-- Connect the right-hand neighborhood in the frozen first-variation theorem
directly to an attained operational minimum. -/
theorem near_root [Fintype I] [Nonempty I] {q : Bool} (r : G.Root q n v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      IsLeast {c | ∃ M, Exact G t n v M start ∧ reads G n v M start = c}
        (G.optimum n v t) ∧
      ∀ M, Exact G t n v M start → ∀ i g, output G i n v M start g = target G t i n v g := by
  filter_upwards [r.valid.live, r.law] with t hl hn
  have h := of_live hl
  rw [← cost_set h (root_support hn)]
  refine ⟨⟨attained h.nonempty_costs, ?_⟩, fun M e => e.text h hn⟩
  rintro c ⟨π, f, rfl⟩
  exact f.opt_le

/-! ## The distinction between text and feedback correctness -/

/-- Row validity alone, without any output test. -/
def Kernels (G : Game I V Z) : ℕ → V → Machine I V Z → Prop
  | 0, _, _ => True
  | n+1, v, M => (∀ z, ValidMove (G.kids v) (M [] z)) ∧
    ∀ z, ∀ w ∈ G.kids v, Kernels G n w (shift M z w)

theorem Tracks.exact (r : Tracks G t n v π p M x) (k : Kernels G n v M) (hx : x.Good) :
    Exact G t n v M x := by
  induction n generalizing v M x π p with
  | zero => exact hx
  | succ n ih =>
    refine ⟨hx, k.1, ?_, fun z w hw => ih (r.2 z w hw) (k.2 z w hw) (hx.next (k.1 z) z hw)⟩
    intro z i hz w hw
    rw [(r.2 z w hw).now.2, div_eq_iff hz.ne', mul_comm, State.report_mix, r.now.1, r.now.2]
    rfl

theorem exact_iff_tracks (k : Kernels G n v M) (hx : x.Good) :
    Exact G t n v M x ↔ ∃ π, Tracks G t n v π x.total M x := by
  constructor
  · exact fun e => ⟨_, e.replay_tracks⟩
  · rintro ⟨π, r⟩
    exact r.exact k hx

namespace Coin
open Switch.Boundary

/-- Query with probability one half before the deterministic first edge.
After the checkpoint simply echo the report. -/
def first : Move Bool Bool where
  skip _ := 1/2
  ask := 1/2
  fresh _ _ := 1
  old _ _ := 1

def echo (z : Bool) : Move Bool Bool where
  skip w := if z = w then 1 else 0
  ask := 0
  fresh _ w := if z = w then 1 else 0
  old _ w := if z = w then 1 else 0

def player : Machine Bool Bool Bool := fun h z => if h.isEmpty then first else echo z

lemma kernels : Kernels coin 2 false player := by
  have one : On (coin.kids false) (fun _ => 1) :=
    ⟨fun _ _ => zero_le_one, by simp [coin]⟩
  have point (z : Bool) : On (coin.kids true) (fun w => if z = w then 1 else 0) := by
    constructor
    · intro w _
      split <;> simp
    · simp [coin]
  refine ⟨fun _ => ?_, fun _ w hw => ?_⟩
  · change ValidMove (coin.kids false) first
    exact ⟨fun _ _ => by norm_num [first], by norm_num [first], by norm_num [first, coin],
      fun _ => one, fun _ => one⟩
  · simp [coin] at hw
    subst w
    exact ⟨fun z => ⟨(point z).nn, le_rfl, (zero_add _).trans (point z).total,
      fun _ => point z, fun _ => point z⟩, fun _ _ _ => trivial⟩

/-- Positive, normalized target at the fair coin. Every complete text test
passes. Conditioning on the unread report makes the last bit deterministic. -/
theorem text_alone :
    coin.Live 0 2 false ∧ (∀ i, coin.law 2 false i 0 = 1) ∧
    Kernels coin 2 false player ∧
    (∀ i g, output coin i 2 false player start g = target coin 0 i 2 false g) ∧
    ¬ Exact coin 0 2 false player start ∧
    ¬ ∃ π, Tracks coin 0 2 false π unitP player start := by
  have bad : ¬ Exact coin 0 2 false player start := by
    intro e
    have q := e.2.2.2 false true (by simp [coin])
    have hz : 0 < (child coin false player start false true).report coin true false false := by
      norm_num [child, State.after, State.offer, State.oldMass, State.report,
        start, coin, first, player]
    have badRow := q.2.2.1 false false hz true (by simp [coin])
    norm_num [child, State.after, State.offer, State.oldMass, State.report, State.total,
      start, coin, first, echo, player, shift, cond, law, mass] at badRow
  refine ⟨?_, ?_, kernels, ?_, bad, ?_⟩
  · norm_num [Live, coin]
  · intro i
    norm_num [law, mass, coin]
  · intro i g
    norm_num [output, target, follow, child, State.after, State.offer, State.oldMass,
      State.total, start, coin, first, echo, player, shift]
  · rintro ⟨π, r⟩
    exact bad (r.exact kernels ⟨zero_le_one, fun _ => le_rfl⟩)

end Coin

#print axioms exact_iff_tracks
#print axioms Coin.text_alone
#print axioms ValidMove.unreadJoint
#print axioms State.after_rows
#print axioms State.Good.null_child
#print axioms draw_spec
#print axioms query_spec
#print axioms residual_law
#print axioms makeMove_spec
#print axioms Exact.joint
#print axioms Exact.joint_row
#print axioms Exact.replay_tracks
#print axioms Tracks.feasible
#print axioms compile_correct
#print axioms feasible_iff
#print axioms Tracks.read_balance
#print axioms realize
#print axioms cost_set
#print axioms Tracks.outcome
#print axioms Exact.path_law
#print axioms Exact.text
#print axioms compact_costs
#print axioms attained
#print axioms null_root_obstruction
#print axioms optimal
#print axioms Mixture.collapse
#print axioms Mixture.necessary
#print axioms Exact.read_probability
#print axioms near_root

end Switch.Game.Policy
