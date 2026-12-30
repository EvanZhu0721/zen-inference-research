import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact simulation of adaptive draws without replacement

The hidden row is an argument of the evaluators. It is **not** an argument
of the compiler. A sign-dependent continuation is available only after
the revealing instruction. All expectations are finite sums.
-/

noncomputable section
open scoped BigOperators

namespace McRel

structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

structure Gate where
  prob : ℝ
  pos : 0 < prob
  lt_one : prob < 1

namespace Law

variable {A : Type} [Fintype A] (p : Law A)

def mean (f : A → ℝ) : ℝ := ∑ x, p.mass x * f x

@[simp] theorem mean_const (c : ℝ) : p.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, p.total, one_mul]

theorem mean_add (f g : A → ℝ) :
    p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_mul (a : ℝ) (f : A → ℝ) :
    p.mean (fun x => a * f x) = a * p.mean f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem mean_mono (f g : A → ℝ) (h : ∀ x, f x ≤ g x) :
    p.mean f ≤ p.mean g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem mean_mono_support (f g : A → ℝ) (h : ∀ x, 0 < p.mass x → f x ≤ g x) :
    p.mean f ≤ p.mean g := by
  apply Finset.sum_le_sum
  intro x _
  rcases (p.nonneg x).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x e) e.le

theorem mean_congr (f g : A → ℝ) (h : ∀ x, 0 < p.mass x → f x = g x) :
    p.mean f = p.mean g := by
  apply Finset.sum_congr rfl
  intro x _
  rcases (p.nonneg x).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_mul]
  · rw [h x e]

theorem mean_lower (f : A → ℝ) (c : ℝ) (h : ∀ x, c ≤ f x) : c ≤ p.mean f := by
  simpa only [mean_const] using p.mean_mono (fun _ => c) f h

variable (r : Law A) (g : Gate)

/-- The ordinary branch has a common, sign-independent weight. -/
def Covers : Prop := ∀ x, (1 - g.prob) * p.mass x ≤ r.mass x

def diff (x : A) : ℝ := (r.mass x - (1 - g.prob) * p.mass x) / g.prob

theorem diff_total : ∑ x, p.diff r g x = 1 := by
  unfold diff
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, p.total, r.total,
    div_eq_iff g.pos.ne']
  ring

/-- The fallback makes the program total on unreachable histories. -/
def residual : Law A := by
  classical
  exact if h : p.Covers r g then
    ⟨p.diff r g, fun x => div_nonneg (sub_nonneg.mpr (h x)) g.pos.le, p.diff_total r g⟩
  else p

theorem residual_mass (h : p.Covers r g) (x : A) :
    (p.residual r g).mass x = (r.mass x - (1 - g.prob) * p.mass x) / g.prob := by
  simp only [residual, dif_pos h, diff]

theorem exact_mass (h : p.Covers r g) (x : A) :
    (1 - g.prob) * p.mass x + g.prob * (p.residual r g).mass x = r.mass x := by
  rw [p.residual_mass r g h, mul_div_cancel₀ _ g.pos.ne']
  ring

theorem exact_mean (h : p.Covers r g) (f : A → ℝ) :
    (1 - g.prob) * p.mean f + g.prob * (p.residual r g).mean f = r.mean f := by
  simp only [mean, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_assoc, ← mul_assoc, ← add_mul, p.exact_mass r g h]

theorem support (h : p.Covers r g) (x : A) (hx : 0 < p.mass x) : 0 < r.mass x :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr g.lt_one) hx) (h x)

/-- Only ordinary continuations incur future charges. Domination transfers
their bound to the full remaining row, even when continuation costs depend
on the letter and the policy stops adaptively. -/
theorem weighted_le (h : p.Covers r g) (f v : A → ℝ) (hv : ∀ x, 0 ≤ v x)
    (hf : ∀ x, 0 < p.mass x → f x ≤ v x) :
    (1 - g.prob) * p.mean f ≤ r.mean v := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← mul_assoc]
  rcases (p.nonneg x).eq_or_lt with e | e
  · rw [← e, mul_zero, zero_mul]
    exact mul_nonneg (r.nonneg x) (hv x)
  · exact mul_le_mul_of_nonneg_left (hf x e) (mul_nonneg (sub_nonneg.mpr g.lt_one.le)
      (p.nonneg x)) |>.trans (mul_le_mul_of_nonneg_right (h x) (hv x))

end Law

/-! ## A single table, before imposing integrality -/

def load {A : Type} [Fintype A] (n : A → ℕ) := ∑ x, n x

theorem entry_le_load {A : Type} [Fintype A] (n : A → ℕ) (x : A) : n x ≤ load n :=
  Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

namespace Law

variable {A : Type} [Fintype A] (p : Law A) (P : ℕ) (n : A → ℕ)

def Fits : Prop := ∀ x, (n x : ℝ) ≤ (P : ℝ) * p.mass x

def Available : Prop := p.Fits P n ∧ load n < P

def fraction (x : A) : ℝ :=
  ((P : ℝ) * p.mass x - n x) / ((P : ℝ) - load n)

theorem denominator (h : p.Available P n) : 0 < (P : ℝ) - load n :=
  sub_pos.mpr (Nat.cast_lt.mpr h.2)

theorem fraction_total (h : p.Available P n) : ∑ x, p.fraction P n x = 1 := by
  unfold fraction
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, p.total, mul_one,
    ← Nat.cast_sum]
  exact div_self (p.denominator P n h).ne'

/-- The row is consulted only at a nonempty compatible history. -/
def remaining : Law A := by
  classical
  exact if h : p.Available P n then
    ⟨p.fraction P n, fun x => div_nonneg (sub_nonneg.mpr (h.1 x))
      (p.denominator P n h).le, p.fraction_total P n h⟩
  else p

theorem remaining_mass (h : p.Available P n) (x : A) :
    (p.remaining P n).mass x = ((P : ℝ) * p.mass x - n x) / ((P : ℝ) - load n) := by
  simp only [remaining, dif_pos h, fraction]

theorem remaining_pos (h : p.Available P n) (x : A)
    (hx : 0 < (p.remaining P n).mass x) : (n x : ℝ) < (P : ℝ) * p.mass x := by
  rw [p.remaining_mass P n h, lt_div_iff (p.denominator P n h), zero_mul] at hx
  exact sub_pos.mp hx

/-- Equivalent to the lower bound K / θ on every positive initial count. -/
def Thick (K : ℕ) (g : Gate) : Prop :=
  ∀ x, 0 < p.mass x → (K : ℝ) ≤ g.prob * ((P : ℝ) * p.mass x)

/-- Equation (3). No division by an atom, including at zero mass. -/
theorem remaining_covers (h : p.Available P n) {K : ℕ} {g : Gate}
    (big : p.Thick P K g) (early : load n < K) :
    p.Covers (p.remaining P n) g := by
  intro x
  have cap : (n x : ℝ) ≤ g.prob * ((P : ℝ) * p.mass x) := by
    rcases (p.nonneg x).eq_or_lt with e | e
    · have z := h.1 x
      simpa only [← e, mul_zero] using z
    · exact (Nat.cast_le.mpr ((entry_le_load n x).trans early.le)).trans (big x e)
  rw [p.remaining_mass P n h, le_div_iff (p.denominator P n h)]
  calc
    _ ≤ (1 - g.prob) * p.mass x * (P : ℝ) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _))
        (mul_nonneg (sub_nonneg.mpr g.lt_one.le) (p.nonneg x))
    _ = (P : ℝ) * p.mass x - g.prob * ((P : ℝ) * p.mass x) := by ring
    _ ≤ _ := sub_le_sub_left cap _

theorem table_mixture (h : p.Available P n) {K : ℕ} {g : Gate}
    (big : p.Thick P K g) (early : load n < K) (x : A) :
    (1 - g.prob) * p.mass x +
      g.prob * (p.residual (p.remaining P n) g).mass x =
        ((P : ℝ) * p.mass x - n x) / ((P : ℝ) - load n) :=
  (p.exact_mass _ g (p.remaining_covers P n h big early) x).trans
    (p.remaining_mass P n h x)

end Law

namespace Law

variable {A : Type} [Fintype A] (p r : Law A) (g : Gate)

/-- Domination is necessary as well as sufficient for this fixed gate. -/
theorem covers_iff_exists : p.Covers r g ↔
    ∃ q : Law A, ∀ x, (1 - g.prob) * p.mass x + g.prob * q.mass x = r.mass x := by
  constructor
  · exact fun h => ⟨_, p.exact_mass r g h⟩
  · rintro ⟨q, h⟩ x
    rw [← h x]
    exact le_add_of_nonneg_right (mul_nonneg g.pos.le (q.nonneg x))

/-- If a previously positive letter is gone, no such gate can be used. -/
theorem depleted_obstruction (P : ℕ) (n : A → ℕ) (h : p.Available P n) (x : A)
    (hx : 0 < p.mass x) (gone : (n x : ℝ) = (P : ℝ) * p.mass x) :
    ¬ ∃ q : Law A, ∀ y, (1 - g.prob) * p.mass y + g.prob * q.mass y =
      (p.remaining P n).mass y := by
  intro candidate
  have hc := (p.covers_iff_exists _ g).mpr candidate
  exact (p.remaining_pos P n h x (p.support _ g hc x hx)).ne gone

end Law

/-! ## Histories and the finite table menu -/

open scoped Classical

variable {I : Type} {A : I → Type} [∀ i, Fintype (A i)] {O : Type}

/-- Each action has its own alphabet, physical population and two rows.
The integer witness is used only to propagate compatibility after a draw. -/
structure Menu (I : Type) (A : I → Type) [∀ i, Fintype (A i)] where
  row : (i : I) → Bool → Law (A i)
  size : I → ℕ
  integral : ∀ i b x, ∃ n : ℕ, (size i : ℝ) * (row i b).mass x = n
  price : I → ℝ
  reveal : ℝ

abbrev Ledger (A : I → Type) := (i : I) → A i → ℕ

def empty : Ledger A := fun _ _ => 0

def addOne {X : Type} (n : X → ℕ) (x : X) (y : X) : ℕ := n y + if y = x then 1 else 0

def record (s : Ledger A) (i : I) (x : A i) : Ledger A :=
  Function.update s i (addOne (s i) x)

def Within (s : Ledger A) (d : ℕ) : Prop := ∀ i, load (s i) ≤ d

theorem within_empty : Within (empty : Ledger A) 0 := by
  intro i
  simp [load, empty]

theorem Within.recorded {s : Ledger A} {d : ℕ} (h : Within s d) (i : I) (x : A i) :
    Within (record s i x) (d + 1) := by
  intro j
  by_cases e : j = i
  · subst j
    simpa [record, load, addOne, Finset.sum_add_distrib] using h i
  · rw [record, Function.update_noteq e]
    exact (h j).trans (Nat.le_succ _)

namespace Menu

variable (m : Menu I A) (b : Bool)

def nextRow (s : Ledger A) (i : I) : Law (A i) :=
  (m.row i b).remaining (m.size i) (s i)

def Compatible (s : Ledger A) : Prop := ∀ i, (m.row i b).Fits (m.size i) (s i)

def Large (K : ℕ) (g : Gate) : Prop := ∀ i b, (m.row i b).Thick (m.size i) K g

theorem compatible_empty : m.Compatible b empty := by
  intro i x
  simp only [empty, Nat.cast_zero]
  exact mul_nonneg (Nat.cast_nonneg _) ((m.row i b).nonneg x)

theorem compatible_record {s : Ledger A} (h : m.Compatible b s) {i : I}
    (space : load (s i) < m.size i) {x : A i} (hx : 0 < (m.nextRow b s i).mass x) :
    m.Compatible b (record s i x) := by
  intro j
  by_cases e : j = i
  · subst j
    rw [record, Function.update_same]
    intro y
    by_cases eq : y = x
    · subst y
      have more := (m.row i b).remaining_pos (m.size i) (s i) ⟨h i, space⟩ x hx
      obtain ⟨a, ha⟩ := m.integral i b x
      rw [ha, Nat.cast_lt] at more
      simpa only [addOne, if_pos rfl, ha, Nat.cast_le] using (Nat.succ_le_of_lt more)
    · simpa [addOne, eq] using h i y
  · rw [record, Function.update_noteq e]
    exact h j

theorem cover_at {s : Ledger A} {d K : ℕ} {g : Gate}
    (big : m.Large K g) (h : m.Compatible b s) (w : Within s d)
    (early : d < K) {i : I} (space : load (s i) < m.size i) :
    (m.row i b).Covers (m.nextRow b s i) g :=
  (m.row i b).remaining_covers _ _ ⟨h i, space⟩ (big i b) ((w i).trans_lt early)

end Menu

/-! ## Two different instruction sets

A reader chooses tables adaptively. A program has access only to fresh
menu draws, paid revelation, and private finite randomness. In both
languages a lottery may occur anywhere, including at the root.
-/

inductive Reader (I : Type) (A : I → Type) (O : Type) : Type 1 where
  | stop (z : O)
  | draw (i : I) (k : A i → Reader I A O)
  | mix {X : Type} [Fintype X] (p : Law X) (k : X → Reader I A O)

inductive Program (I : Type) (A : I → Type) (O : Type) : Type 1 where
  | stop (z : O)
  | buy (i : I) (k : A i → Program I A O)
  | reveal (k : Bool → Program I A O)
  | gate (g : Gate) (ordinary paid : Program I A O)
  | mix {X : Type} [Fintype X] (p : Law X) (k : X → Program I A O)

namespace Program

variable (m : Menu I A) (b : Bool)

/-- A buy always uses the original row, regardless of history. -/
def eval (f : O → ℝ) : Program I A O → ℝ
  | .stop z => f z
  | .buy i k => (m.row i b).mean fun x => eval f (k x)
  | .reveal k => eval f (k b)
  | .gate g a c => (1 - g.prob) * eval f a + g.prob * eval f c
  | @Program.mix _ _ _ _ _ p k => p.mean fun x => eval f (k x)

/-- Expected charges. Unit revelation cost and free ordinary draws count
revelations. The posted prices give the actual expected bill. -/
def charge (u : I → ℝ) (B : ℝ) : Program I A O → ℝ
  | .stop _ => 0
  | .buy i k => u i + (m.row i b).mean fun x => charge u B (k x)
  | .reveal k => B + charge u B (k b)
  | .gate g a c => (1 - g.prob) * charge u B a + g.prob * charge u B c
  | @Program.mix _ _ _ _ _ p k => p.mean fun x => charge u B (k x)

def cost (p : Program I A O) : ℝ := p.charge m b m.price m.reveal

end Program

namespace Reader

variable (m : Menu I A) (b : Bool)

/-- Only require space at a requested table along supported histories.
No obligation is imposed on what a tree would do after an impossible reply. -/
def Legal : Reader I A O → Ledger A → Prop
  | .stop _, _ => True
  | .draw i k, s => load (s i) < m.size i ∧
      ∀ x, 0 < (m.nextRow b s i).mass x → Legal (k x) (record s i x)
  | @Reader.mix _ _ _ _ _ p k, s => ∀ x, 0 < p.mass x → Legal (k x) s

/-- Expected test of the output and the final number of requests.
An output can include a copy of the reader's own transcript. -/
def eval (f : O × ℕ → ℝ) : Reader I A O → Ledger A → ℕ → ℝ
  | .stop z, _, d => f (z, d)
  | .draw i k, s, d =>
      (m.nextRow b s i).mean fun x => eval f (k x) (record s i x) (d + 1)
  | @Reader.mix _ _ _ _ _ p k, s, d => p.mean fun x => eval f (k x) s d

/-- The expected sum of arbitrary per-request charges, e.g. one or price. -/
def toll (u : I → ℝ) : Reader I A O → Ledger A → ℝ
  | .stop _, _ => 0
  | .draw i k, s => u i + (m.nextRow b s i).mean fun x => toll u (k x) (record s i x)
  | @Reader.mix _ _ _ _ _ p k, s => p.mean fun x => toll u (k x) s

/-- Once the sign is known the rest can be sampled privately. -/
def known : Reader I A O → Ledger A → ℕ → Program I A (O × ℕ)
  | .stop z, _, d => .stop (z, d)
  | .draw i k, s, d => .mix (m.nextRow b s i) fun x =>
      known (k x) (record s i x) (d + 1)
  | @Reader.mix _ _ _ _ _ p k, s, d => .mix p fun x => known (k x) s d

/-- Compile without seeing the sign. At d = K we reveal only if a new draw
is requested. Each pre-cutoff gate uses exactly the same probability. -/
def compile (K : ℕ) (g : Gate) : Reader I A O → Ledger A → ℕ → Program I A (O × ℕ)
  | .stop z, _, d => .stop (z, d)
  | .draw i k, s, d =>
    if d < K then
      .gate g
        (.buy i fun x => compile K g (k x) (record s i x) (d + 1))
        (.reveal fun sign =>
          .mix ((m.row i sign).residual (m.nextRow sign s i) g) fun x =>
            known m sign (k x) (record s i x) (d + 1))
    else .reveal fun sign => known m sign (.draw i k) s d
  | @Reader.mix _ _ _ _ _ p k, s, d => .mix p fun x => compile K g (k x) s d

theorem known_eval (t : Reader I A O) (s : Ledger A) (d : ℕ) (f : O × ℕ → ℝ) :
    (t.known m b s d).eval m b f = t.eval m b f s d := by
  induction t generalizing s d with
  | stop => rfl
  | draw i k ih => simp only [known, Program.eval, eval, ih]
  | mix p k ih => simp only [known, Program.eval, eval, ih]

@[simp] theorem known_charge (t : Reader I A O) (s : Ledger A) (d : ℕ)
    (u : I → ℝ) (B : ℝ) : (t.known m b s d).charge m b u B = 0 := by
  induction t generalizing s d with
  | stop => rfl
  | draw i k ih => simp only [known, Program.charge, ih, Law.mean_const]
  | mix p k ih => simp only [known, Program.charge, ih, Law.mean_const]

variable {K : ℕ} {g : Gate}

/-- Exactness for all terminal tests, including indicators. This theorem
uses a separate legality premise for each hidden sign. -/
theorem compile_eval (big : m.Large K g) (t : Reader I A O) (s : Ledger A) (d : ℕ)
    (hc : m.Compatible b s) (hw : Within s d) (hl : t.Legal m b s) (f : O × ℕ → ℝ) :
    (t.compile m K g s d).eval m b f = t.eval m b f s d := by
  induction t generalizing s d with
  | stop => rfl
  | mix p k ih =>
    rw [compile, Program.eval, eval]
    exact p.mean_congr _ _ fun x hx => ih x s d hc hw (hl x hx)
  | draw i k ih =>
    rw [compile]
    split
    · rename_i early
      rw [Legal] at hl
      have cover := m.cover_at b big hc hw early hl.1
      have ordinary :
          (m.row i b).mean (fun x =>
            ((k x).compile m K g (record s i x) (d + 1)).eval m b f) =
          (m.row i b).mean (fun x => (k x).eval m b f (record s i x) (d + 1)) := by
        apply Law.mean_congr
        intro x hx
        have hr := (m.row i b).support _ g cover x hx
        exact ih x _ _ (m.compatible_record b hc hl.1 hr) (hw.recorded i x) (hl.2 x hr)
      simp only [Program.eval, known_eval, ordinary]
      rw [eval]
      exact (m.row i b).exact_mean _ g cover _
    · rw [Program.eval, known_eval]

/-! ## Accounting for a random, adaptive stopping time -/

def late (K : ℕ) (z : O × ℕ) : ℝ := if K < z.2 then 1 else 0

theorem eval_const (t : Reader I A O) (s : Ledger A) (d : ℕ) (a : ℝ) :
    t.eval m b (fun _ => a) s d = a := by
  induction t generalizing s d with
  | stop => rfl
  | draw i k ih => simp only [eval, ih, Law.mean_const]
  | mix p k ih => simp only [eval, ih, Law.mean_const]

theorem eval_mul (t : Reader I A O) (s : Ledger A) (d : ℕ) (a : ℝ)
    (f : O × ℕ → ℝ) :
    t.eval m b (fun z => a * f z) s d = a * t.eval m b f s d := by
  induction t generalizing s d with
  | stop => rfl
  | draw i k ih => simp only [eval, ih, Law.mean_mul]
  | mix p k ih => simp only [eval, ih, Law.mean_mul]

theorem eval_mono (t : Reader I A O) (s : Ledger A) (d : ℕ) {f v : O × ℕ → ℝ}
    (h : ∀ z, f z ≤ v z) :
    t.eval m b f s d ≤ t.eval m b v s d := by
  induction t generalizing s d with
  | stop z => exact h (z, d)
  | draw i k ih => exact Law.mean_mono _ _ _ fun x => ih x _ _
  | mix p k ih => exact Law.mean_mono _ _ _ fun x => ih x _ _

theorem late_nonneg (t : Reader I A O) (s : Ledger A) (d K : ℕ) :
    0 ≤ t.eval m b (late K) s d := by
  rw [← t.eval_const m b s d 0]
  apply eval_mono
  intro z
  unfold late
  split <;> simp

theorem late_certain (t : Reader I A O) (s : Ledger A) (d : ℕ) (hd : K < d) :
    t.eval m b (late K) s d = 1 := by
  induction t generalizing s d with
  | stop => exact if_pos hd
  | draw i k ih =>
    rw [eval]
    simp only [fun x => ih x (record s i x) (d + 1) (Nat.lt_succ_of_lt hd), Law.mean_const]
  | mix p k ih =>
    rw [eval]
    simp only [fun x => ih x s d hd, Law.mean_const]

theorem toll_nonneg (t : Reader I A O) (s : Ledger A) {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 ≤ t.toll m b u s := by
  induction t generalizing s with
  | stop => exact le_rfl
  | draw i k ih => exact add_nonneg (hu i) (Law.mean_lower _ _ _ fun x => ih x _)
  | mix p k ih => exact Law.mean_lower _ _ _ fun x => ih x _

theorem toll_zero (t : Reader I A O) (s : Ledger A) : t.toll m b (fun _ => 0) s = 0 := by
  induction t generalizing s with
  | stop => rfl
  | draw i k ih => simp only [toll, ih, Law.mean_const, add_zero]
  | mix p k ih => simp only [toll, ih, Law.mean_const]

theorem toll_mono (t : Reader I A O) (s : Ledger A) {u v : I → ℝ} (h : ∀ i, u i ≤ v i) :
    t.toll m b u s ≤ t.toll m b v s := by
  induction t generalizing s with
  | stop => exact le_rfl
  | draw i k ih => exact add_le_add (h i) (Law.mean_mono _ _ _ fun x => ih x _)
  | mix p k ih => exact Law.mean_mono _ _ _ fun x => ih x _

theorem toll_surcharge (t : Reader I A O) (s : Ledger A) (u : I → ℝ) (c : ℝ) :
    t.toll m b (fun i => u i + c) s =
    t.toll m b u s + c * t.toll m b (fun _ => 1) s := by
  induction t generalizing s with
  | stop => simp [toll]
  | draw i k ih =>
    simp only [toll, ih, Law.mean_add, Law.mean_mul]
    ring
  | mix p k ih => simp only [toll, ih, Law.mean_add, Law.mean_mul]

/-- The expected unit charge really is the expected number of future draws. -/
theorem eval_count (t : Reader I A O) (s : Ledger A) (d : ℕ) :
    t.eval m b (fun z => (z.2 : ℝ)) s d = (d : ℝ) + t.toll m b (fun _ => 1) s := by
  induction t generalizing s d with
  | stop => exact (add_zero _).symm
  | draw i k ih => simp only [eval, toll, ih, Law.mean_add, Law.mean_const, Nat.cast_add,
      Nat.cast_one, add_assoc]
  | mix p k ih => simp only [eval, toll, ih, Law.mean_add, Law.mean_const]

/-- The threshold can be K as in (4), or K+1 for the integer improvement. -/
theorem tail_bound (t : Reader I A O) (s : Ledger A) {L : ℕ} (pos : 0 < L) (cut : L ≤ K + 1) :
    t.eval m b (late K) s 0 ≤ (1 / (L : ℝ)) * t.toll m b (fun _ => 1) s := by
  have h : ∀ z : O × ℕ, late K z ≤ 1 / (L : ℝ) * (z.2 : ℝ) := by
    intro z
    have lp : 0 < (L : ℝ) := Nat.cast_pos.mpr pos
    unfold late
    split
    · rename_i e
      rw [one_div, ← div_eq_inv_mul, le_div_iff lp, one_mul]
      exact Nat.cast_le.mpr (cut.trans e)
    · exact mul_nonneg (div_nonneg zero_le_one lp.le) (Nat.cast_nonneg _)
  have bound := t.eval_mono m b s 0 h
  rw [eval_mul, eval_count, Nat.cast_zero, zero_add] at bound
  exact bound

/-- Reference-reader budget. It pays a surcharge on each request and
reserves one more revelation precisely on the event N > K. -/
def budget (K : ℕ) (g : Gate) (u : I → ℝ) (B : ℝ)
    (t : Reader I A O) (s : Ledger A) (d : ℕ) : ℝ :=
  t.toll m b (fun i => u i + B * g.prob) s + B * t.eval m b (late K) s d

variable {u : I → ℝ} {B : ℝ}

theorem budget_nonneg (hu : ∀ i, 0 ≤ u i) (hB : 0 ≤ B)
    (t : Reader I A O) (s : Ledger A) (d : ℕ) : 0 ≤ t.budget m b K g u B s d :=
  add_nonneg (t.toll_nonneg m b s fun i => add_nonneg (hu i) (mul_nonneg hB g.pos.le))
    (mul_nonneg hB (t.late_nonneg m b s d K))

theorem budget_draw (i : I) (k : A i → Reader I A O) (s : Ledger A) (d : ℕ) :
    (draw i k).budget m b K g u B s d = u i + B * g.prob +
      (m.nextRow b s i).mean (fun x => (k x).budget m b K g u B (record s i x) (d + 1)) := by
  simp only [budget, toll, eval, Law.mean_add, Law.mean_mul, add_assoc]

theorem budget_mix {X : Type} [Fintype X] (p : Law X) (k : X → Reader I A O)
    (s : Ledger A) (d : ℕ) :
    (mix p k).budget m b K g u B s d = p.mean (fun x => (k x).budget m b K g u B s d) := by
  simp only [budget, toll, eval, Law.mean_add, Law.mean_mul]

/-- At a request past the cutoff, every continuation has N > K. -/
theorem cutoff_paid (hu : ∀ i, 0 ≤ u i) (hB : 0 ≤ B) (i : I)
    (k : A i → Reader I A O) (s : Ledger A) (d : ℕ) (hd : K ≤ d) :
    B ≤ (draw i k).budget m b K g u B s d := by
  have certain : (draw i k).eval m b (late K) s d = 1 := by
    rw [eval]
    simp only [fun x => (k x).late_certain m b (record s i x) (d + 1)
      (Nat.lt_succ_of_le hd), Law.mean_const]
  rw [budget, certain, mul_one]
  exact le_add_of_nonneg_left ((draw i k).toll_nonneg m b s fun j =>
    add_nonneg (hu j) (mul_nonneg hB g.pos.le))

/-- The pre-cutoff induction step transports future costs using the same
domination that proves correctness. It never conditions N on a future coin. -/
theorem compile_budget (big : m.Large K g) (hu : ∀ i, 0 ≤ u i) (hB : 0 ≤ B)
    (t : Reader I A O) (s : Ledger A) (d : ℕ)
    (hc : m.Compatible b s) (hw : Within s d) (hl : t.Legal m b s) :
    (t.compile m K g s d).charge m b u B ≤ t.budget m b K g u B s d := by
  induction t generalizing s d with
  | stop z => exact budget_nonneg m b hu hB (stop z) s d
  | mix p k ih =>
    rw [compile, Program.charge, budget_mix]
    exact p.mean_mono_support _ _ fun x hx => ih x s d hc hw (hl x hx)
  | draw i k ih =>
    rw [compile]
    split
    · rename_i early
      rw [Legal] at hl
      have cover := m.cover_at b big hc hw early hl.1
      have future := (m.row i b).weighted_le _ g cover
        (fun x => ((k x).compile m K g (record s i x) (d + 1)).charge m b u B)
        (fun x => (k x).budget m b K g u B (record s i x) (d + 1))
        (fun x => budget_nonneg m b hu hB (k x) _ _)
        (fun x hx => by
          have hr := (m.row i b).support _ g cover x hx
          exact ih x _ _ (m.compatible_record b hc hl.1 hr) (hw.recorded i x) (hl.2 x hr))
      simp only [Program.charge, known_charge, Law.mean_const, add_zero, budget_draw]
      linarith only [future, mul_nonneg g.pos.le (hu i)]
    · rename_i past
      rw [Program.charge, known_charge, add_zero]
      exact cutoff_paid m b hu hB i k s d (le_of_not_gt past)

/-! ## Statements at the root, for each fixed hidden row -/

def simulate (K : ℕ) (g : Gate) (t : Reader I A O) : Program I A (O × ℕ) :=
  t.compile m K g empty 0

def count (t : Reader I A O) : ℝ := t.toll m b (fun _ => 1) empty

def tail (K : ℕ) (t : Reader I A O) : ℝ := t.eval m b (late K) empty 0

def bill (t : Reader I A O) : ℝ := t.toll m b m.price empty

theorem exact_law (big : m.Large K g) (t : Reader I A O) (hl : t.Legal m b empty)
    (f : O × ℕ → ℝ) :
    (t.simulate m K g).eval m b f = t.eval m b f empty 0 :=
  t.compile_eval m b big empty 0 (m.compatible_empty b) within_empty hl f

theorem exact_event (big : m.Large K g) (t : Reader I A O) (hl : t.Legal m b empty)
    (E : Set (O × ℕ)) :
    (t.simulate m K g).eval m b (fun z => if z ∈ E then 1 else 0) =
      t.eval m b (fun z => if z ∈ E then 1 else 0) empty 0 :=
  t.exact_law m b big hl _

theorem count_eq (t : Reader I A O) :
    t.count m b = t.eval m b (fun z => (z.2 : ℝ)) empty 0 := by
  rw [eval_count, Nat.cast_zero, zero_add, count]

theorem charge_bound (big : m.Large K g) (hu : ∀ i, 0 ≤ u i) (hB : 0 ≤ B)
    (t : Reader I A O) (hl : t.Legal m b empty) :
    (t.simulate m K g).charge m b u B ≤
      t.toll m b u empty + (B * g.prob * t.count m b + B * t.tail m b K) := by
  have h := t.compile_budget m b big hu hB empty 0 (m.compatible_empty b) within_empty hl
  rw [budget, toll_surcharge, add_assoc] at h
  exact h

/-- The expected number of paid revelations, without conditioning on N. -/
theorem revelation_bound (big : m.Large K g) (t : Reader I A O) (hl : t.Legal m b empty) :
    (t.simulate m K g).charge m b (fun _ => 0) 1 ≤ g.prob * t.count m b + t.tail m b K := by
  have h := t.charge_bound m b big (u := fun _ => 0) (fun _ => le_rfl) zero_le_one hl
  rwa [toll_zero, zero_add, one_mul, one_mul] at h

/-- First inequality of (4). No lower bound of one on prices is needed yet. -/
theorem extra_cost (big : m.Large K g) (hu : ∀ i, 0 ≤ m.price i) (hB : 0 ≤ m.reveal)
    (t : Reader I A O) (hl : t.Legal m b empty) :
    (t.simulate m K g).cost m b - t.bill m b ≤
      m.reveal * g.prob * t.count m b + m.reveal * t.tail m b K := by
  rw [sub_le_iff_le_add, add_comm _ (t.bill m b)]
  exact t.charge_bound m b big hu hB hl

/-- Second inequality of (4), allowing the sharper divisor K+1. -/
theorem overhead (hB : 0 ≤ m.reveal) {L : ℕ} (pos : 0 < L) (cut : L ≤ K + 1)
    (g : Gate) (t : Reader I A O) :
    m.reveal * g.prob * t.count m b + m.reveal * t.tail m b K ≤
      m.reveal * (g.prob + 1 / (L : ℝ)) * t.count m b := by
  have h : t.tail m b K ≤ (1 / (L : ℝ)) * t.count m b := t.tail_bound m b empty pos cut
  exact (add_le_add_left (mul_le_mul_of_nonneg_left h hB) _).trans_eq (by ring)

theorem count_le_bill (floor : ∀ i, 1 ≤ m.price i) (t : Reader I A O) :
    t.count m b ≤ t.bill m b := t.toll_mono m b empty floor

theorem multiplicative (big : m.Large K g) (floor : ∀ i, 1 ≤ m.price i)
    (hB : 0 ≤ m.reveal) {L : ℕ} (pos : 0 < L) (cut : L ≤ K + 1)
    {η : ℝ} (small : m.reveal * (g.prob + 1 / (L : ℝ)) ≤ η)
    (t : Reader I A O) (hl : t.Legal m b empty) :
    (t.simulate m K g).cost m b ≤ (1 + η) * t.bill m b := by
  have nn : ∀ i, 0 ≤ m.price i := fun i => zero_le_one.trans (floor i)
  have extra := (t.extra_cost m b big nn hB hl).trans (t.overhead m b hB pos cut g)
  have acc := mul_le_mul_of_nonneg_right small (t.toll_nonneg m b empty nn)
  have coef := mul_nonneg hB (add_nonneg g.pos.le
    (div_nonneg zero_le_one (Nat.cast_nonneg L)))
  have gain := (mul_le_mul_of_nonneg_left (t.count_le_bill m b floor) coef).trans acc
  rw [add_mul, one_mul, add_comm, ← sub_le_iff_le_add]
  exact extra.trans gain

/-- One program works for both signs, for every terminal test and with
a separate conditional expected price bound. Here L = K as in the text. -/
theorem simultaneous (big : m.Large K g) (floor : ∀ i, 1 ≤ m.price i)
    (hB : 0 ≤ m.reveal) (pos : 0 < K)
    {η : ℝ} (small : m.reveal * (g.prob + 1 / (K : ℝ)) ≤ η)
    (t : Reader I A O) (hl : ∀ sign, t.Legal m sign empty) :
    ∃ p : Program I A (O × ℕ), ∀ sign,
      (∀ f, p.eval m sign f = t.eval m sign f empty 0) ∧
      p.cost m sign ≤ (1 + η) * t.bill m sign :=
  ⟨t.simulate m K g, fun sign =>
    ⟨t.exact_law m sign big (hl sign),
     t.multiplicative m sign big floor hB pos (Nat.le_succ K) small (hl sign)⟩⟩

theorem worst_case (big : m.Large K g) (floor : ∀ i, 1 ≤ m.price i)
    (hB : 0 ≤ m.reveal) (pos : 0 < K)
    {η : ℝ} (small : m.reveal * (g.prob + 1 / (K : ℝ)) ≤ η)
    (t : Reader I A O) (hl : ∀ sign, t.Legal m sign empty) :
    max ((t.simulate m K g).cost m false) ((t.simulate m K g).cost m true) ≤
      (1 + η) * max (t.bill m false) (t.bill m true) := by
  have hη := (mul_nonneg hB (add_nonneg g.pos.le
    (div_nonneg zero_le_one (Nat.cast_nonneg K)))).trans small
  have h := add_nonneg zero_le_one hη
  apply max_le
  · exact (t.multiplicative m false big floor hB pos (Nat.le_succ K) small (hl false)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h)
  · exact (t.multiplicative m true big floor hB pos (Nat.le_succ K) small (hl true)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h)

end Reader

/-! ## Choosing the parameters once, before choosing the reader

Take K > max(1, 2B/η), θ = 1/K and K² copies of every population.
This needs no search for the smallest positive mass in the menu.
-/

theorem choose_parameters (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℕ) (g : Gate), 0 < K ∧ g.prob = 1 / (K : ℝ) ∧
      B * (g.prob + 1 / (K : ℝ)) ≤ η := by
  obtain ⟨K, hk⟩ := exists_nat_gt (max 1 (2 * B / η))
  have one : (1 : ℝ) < K := (le_max_left _ _).trans_lt hk
  have pos := zero_lt_one.trans one
  have num := (div_lt_iff hη).mp ((le_max_right _ _).trans_lt hk)
  have lt : 1 / (K : ℝ) < 1 := (div_lt_iff pos).mpr (by rw [one_mul]; exact one)
  refine ⟨K, ⟨1 / K, div_pos zero_lt_one pos, lt⟩, Nat.cast_pos.mp pos, rfl, ?_⟩
  change B * (1 / (K : ℝ) + 1 / (K : ℝ)) ≤ η
  rw [← add_div, ← mul_div_assoc, div_le_iff pos]
  linarith only [num]

namespace Menu

variable (m : Menu I A)

/-- Replicate each population. Neither the independent experiments nor
their prices need to change. -/
def copies (c : ℕ) : Menu I A where
  row := m.row
  size i := c * m.size i
  integral := by
    intro i b x
    obtain ⟨a, ha⟩ := m.integral i b x
    exact ⟨c * a, by rw [Nat.cast_mul, mul_assoc, ha, Nat.cast_mul]⟩
  price := m.price
  reveal := m.reveal

theorem copies_large (sizes : ∀ i, 0 < m.size i) {K : ℕ} {g : Gate}
    (pos : 0 < K) (weight : g.prob = 1 / (K : ℝ)) : (m.copies (K * K)).Large K g := by
  intro i b x hx
  obtain ⟨a, ha⟩ := m.integral i b x
  have ap : (0 : ℝ) < a := ha ▸ mul_pos (Nat.cast_pos.mpr (sizes i)) hx
  have unit : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.cast_pos.mp ap)
  have kp : (0 : ℝ) < K := Nat.cast_pos.mpr pos
  change (K : ℝ) ≤ g.prob * (↑(K * K * m.size i) * (m.row i b).mass x)
  rw [weight, Nat.cast_mul, Nat.cast_mul, mul_assoc _ (m.size i : ℝ), ha,
    ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ kp.ne', one_mul]
  exact le_mul_of_one_le_right kp.le unit

end Menu

namespace Program

variable (m : Menu I A) (c : ℕ) (b : Bool)

theorem copies_eval (p : Program I A O) (f : O → ℝ) :
    p.eval (m.copies c) b f = p.eval m b f := by
  induction p with
  | stop => rfl
  | buy i k ih =>
    simp only [eval, ih]
    rfl
  | reveal _ ih => exact ih b
  | gate g a r iha ihr => simp only [eval, iha, ihr]
  | mix p k ih => simp only [eval, ih]

theorem copies_cost (p : Program I A O) :
    p.cost (m.copies c) b = p.cost m b := by
  unfold cost
  induction p with
  | stop => rfl
  | buy i k ih =>
    simp only [charge, ih]
    rfl
  | reveal k ih =>
    simp only [charge, ih]
    rfl
  | gate g a r iha ihr => simp only [charge, iha, ihr]
  | mix p k ih => simp only [charge, ih]

end Program

/-! ## Link to a literal finite table

A slot can have any name. Its label can be shared by many other slots.
The sampled set is removed from the original set before taking a uniform
average. This derives the count kernel directly from the slot labels.
-/

namespace Slots

variable {S X : Type} [Fintype X] (label : S → X)

def profile (a : Finset S) (x : X) : ℕ := (a.filter fun j => label j = x).card

theorem profile_load (a : Finset S) : load (profile label a) = a.card := by
  unfold load profile
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem profile_insert (a : Finset S) (j : S) (fresh : j ∉ a) :
    profile label (insert j a) = addOne (profile label a) (label j) := by
  funext x
  by_cases h : x = label j
  · subst x
    simp [profile, addOne, Finset.filter_insert, fresh]
  · simp [profile, addOne, Finset.filter_insert, h, Ne.symm h]

theorem profile_sum (a : Finset S) (f : X → ℝ) :
    ∑ x, (profile label a x : ℝ) * f x = ∑ j in a, f (label j) := by
  calc
    _ = ∑ x, ∑ j in a, if label j = x then f x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, profile]
    _ = _ := by rw [Finset.sum_comm]; simp

variable {all seen : Finset S}

theorem profile_split (sub : seen ⊆ all) (x : X) :
    profile label (all \ seen) x + profile label seen x = profile label all x := by
  have e : (all \ seen).filter (fun j => label j = x) =
      (all.filter fun j => label j = x) \ (seen.filter fun j => label j = x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, fun hz => h.1.2 hz.1⟩,
      fun h => ⟨⟨h.1.1, fun hz => h.2 ⟨hz, h.1.2⟩⟩, h.1.2⟩⟩
  unfold profile
  rw [e]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ sub)

theorem available (sub : seen ⊆ all) (p : Law X)
    (freq : ∀ x, (all.card : ℝ) * p.mass x = (profile label all x : ℝ))
    (space : seen.card < all.card) : p.Available all.card (profile label seen) := by
  constructor
  · intro x
    rw [freq, ← profile_split label sub x, Nat.cast_le]
    exact Nat.le_add_left _ _
  · rwa [profile_load]

theorem slot_mass (sub : seen ⊆ all) (p : Law X)
    (freq : ∀ x, (all.card : ℝ) * p.mass x = (profile label all x : ℝ))
    (space : seen.card < all.card) (x : X) :
    (p.remaining all.card (profile label seen)).mass x =
    (profile label (all \ seen) x : ℝ) / ((all \ seen).card : ℝ) := by
  rw [p.remaining_mass _ _ (available label sub p freq space), freq,
    ← profile_split label sub x, Nat.cast_add, add_sub_cancel_right, profile_load,
    Finset.card_sdiff sub, Nat.cast_sub space.le]

theorem uniform_draw (sub : seen ⊆ all) (p : Law X)
    (freq : ∀ x, (all.card : ℝ) * p.mass x = (profile label all x : ℝ))
    (space : seen.card < all.card) (f : X → ℝ) :
    (p.remaining all.card (profile label seen)).mean f =
    (∑ j in all \ seen, f (label j)) / ((all \ seen).card : ℝ) := by
  simp only [Law.mean, slot_mass label sub p freq space, div_mul_eq_mul_div]
  rw [← Finset.sum_div, profile_sum]

end Slots

/-! ## Pathwise limits, including branches of zero probability -/

namespace Program

/-- Bounds on the numbers of ordinary purchases and revelations along
every execution path. Private sampling consumes neither allowance. -/
def Capped : Program I A O → ℕ → ℕ → Prop
  | .stop _, _, _ => True
  | .buy _ k, a, r => 0 < a ∧ ∀ x, Capped (k x) (a - 1) r
  | .reveal k, a, r => 0 < r ∧ ∀ b, Capped (k b) a (r - 1)
  | .gate _ u v, a, r => Capped u a r ∧ Capped v a r
  | @Program.mix _ _ _ _ _ _ k, a, r => ∀ x, Capped (k x) a r

end Program

namespace Reader

variable (m : Menu I A)

theorem known_free (b : Bool) (t : Reader I A O) (s : Ledger A) (d a r : ℕ) :
    (t.known m b s d).Capped a r := by
  induction t generalizing s d with
  | stop => exact True.intro
  | draw _ _ ih => exact fun x => ih x _ _
  | mix _ _ ih => exact fun x => ih x _ _

theorem compile_capped (K : ℕ) (g : Gate) (t : Reader I A O) (s : Ledger A) (d : ℕ) :
    (t.compile m K g s d).Capped (K - d) 1 := by
  induction t generalizing s d with
  | stop => exact True.intro
  | mix _ _ ih => exact fun x => ih x _ _
  | draw i k ih =>
    rw [compile]
    split
    · rename_i early
      refine ⟨⟨Nat.sub_pos_of_lt early, fun x => ?_⟩,
        ⟨Nat.zero_lt_one, fun b x => (k x).known_free m b _ _ _ _⟩⟩
      rw [Nat.sub_sub]
      exact ih x _ _
    · exact ⟨Nat.zero_lt_one, fun b => (draw i k).known_free m b _ _ _ _⟩

theorem simulate_capped (K : ℕ) (g : Gate) (t : Reader I A O) :
    (t.simulate m K g).Capped K 1 := t.compile_capped m K g empty 0

end Reader

/-- Choose the population multiplier and the gate *before* the output type
and the adaptive reader. The explicit program runs against the original
independent menu, even though its reference reader uses enlarged tables. -/
theorem uniform_simulation (m : Menu I A) (sizes : ∀ i, 0 < m.size i)
    (floor : ∀ i, 1 ≤ m.price i) (hB : 0 ≤ m.reveal) {η : ℝ} (hη : 0 < η) :
    ∃ (K : ℕ) (g : Gate), 0 < K ∧ g.prob = 1 / (K : ℝ) ∧
      ∀ (Y : Type) (t : Reader I A Y),
        (∀ b, t.Legal (m.copies (K * K)) b empty) →
        let p := t.simulate (m.copies (K * K)) K g
        p.Capped K 1 ∧ ∀ b,
          (∀ f, p.eval m b f = t.eval (m.copies (K * K)) b f empty 0) ∧
          p.cost m b ≤ (1 + η) * t.bill (m.copies (K * K)) b := by
  obtain ⟨K, g, pos, weight, small⟩ := choose_parameters m.reveal hη
  refine ⟨K, g, pos, weight, ?_⟩
  intro Y t legal
  have big := m.copies_large sizes pos weight
  let p := t.simulate (m.copies (K * K)) K g
  refine ⟨t.simulate_capped _ K g, fun b => ⟨fun f => ?_, ?_⟩⟩
  · exact (p.copies_eval m (K * K) b f).symm.trans (t.exact_law _ b big (legal b) f)
  · exact (p.copies_cost m (K * K) b).symm.trans_le
      (t.multiplicative _ b big floor hB pos (Nat.le_succ K) small (legal b))

#print axioms Law.covers_iff_exists
#print axioms Law.depleted_obstruction
#print axioms Law.remaining_covers
#print axioms Law.table_mixture
#print axioms Slots.uniform_draw
#print axioms Slots.profile_insert
#print axioms Reader.exact_law
#print axioms Reader.exact_event
#print axioms Reader.count_eq
#print axioms Reader.revelation_bound
#print axioms Reader.extra_cost
#print axioms Reader.overhead
#print axioms Reader.multiplicative
#print axioms Reader.simultaneous
#print axioms Reader.worst_case
#print axioms Reader.simulate_capped
#print axioms uniform_simulation

end McRel
