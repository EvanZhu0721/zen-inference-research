import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card

/-!
# Reading a parity tree through independent majority triples

Each coordinate of a fixed seed indexes a uniform four-point fibre. We
construct a finite decision tree that can only toss coins and read individual
seed bits. Its result law includes the whole list of parity answers.
-/

namespace TripleRead
noncomputable section

open Function (update)

inductive Slot where
  | x | y | z
  deriving DecidableEq

abbrev Triple := Slot → Bool
abbrev World (I : Type) := I → Triple

def triple (x y z : Bool) : Triple
  | .x => x
  | .y => y
  | .z => z

theorem triple_eta (t : Triple) : triple (t .x) (t .y) (t .z) = t := by
  funext k
  cases k <;> rfl

def majority (t : Triple) : Bool :=
  (t .x && t .y) || (t .x && t .z) || (t .y && t .z)

def solid (b : Bool) : Triple := fun _ => b
def oddAt (b : Bool) (k : Slot) : Triple := update (solid b) k (!b)

/-- The four outcomes of two independent fair coins. -/
def draw (b : Bool) : Bool → Bool → Triple
  | false, false => solid b
  | false, true  => oddAt b .x
  | true,  false => oddAt b .y
  | true,  true  => oddAt b .z

def code (b : Bool) (t : Triple) : Bool × Bool :=
  ((t .y != b) || (t .z != b), (t .x != b) || (t .z != b))

theorem draw_majority (b c d : Bool) : majority (draw b c d) = b := by
  cases b <;> cases c <;> cases d <;> rfl

theorem code_draw (b c d : Bool) : code b (draw b c d) = (c, d) := by
  cases b <;> cases c <;> cases d <;> rfl

theorem draw_code (t : Triple) (b : Bool) (h : majority t = b) :
    draw b (code b t).1 (code b t).2 = t := by
  subst b
  rw [← triple_eta t]
  generalize t .x = x
  generalize t .y = y
  generalize t .z = z
  cases x <;> cases y <;> cases z <;> funext k <;> cases k <;> rfl

def half (a b : ℝ) : ℝ := (a + b) / 2
def fair (f : Bool → ℝ) : ℝ := half (f false) (f true)

theorem half_self (a : ℝ) : half a a = a := by unfold half; ring

theorem fair_congr {f g : Bool → ℝ} (h : ∀ b, f b = g b) : fair f = fair g :=
  congrArg fair (funext h)

theorem fair_swap (f : Bool → Bool → ℝ) :
    (fair fun a => fair fun b => f a b) = fair fun b => fair fun a => f a b := by
  unfold fair half
  ring

def fibre (b : Bool) (f : Triple → ℝ) : ℝ :=
  fair fun c => fair fun d => f (draw b c d)

/-- The selected slot is uniform, both other slots equal the seed. -/
def free (b : Bool) (k : Slot) (u : Bool) : Triple := update (solid b) k u

def other : Slot → Bool → Slot
  | .x, false => .y
  | .x, true  => .z
  | .y, false => .x
  | .y, true  => .z
  | .z, false => .x
  | .z, true  => .y

theorem other_ne (k : Slot) (d : Bool) : other k d ≠ k := by
  cases k <;> cases d <;> decide

/-- On a retry, one of the *other* two slots is the minority. -/
def retry (b : Bool) (k : Slot) (d : Bool) : Triple := oddAt b (other k d)

theorem retry_selected (b : Bool) (k : Slot) (d : Bool) : retry b k d k = b := by
  cases k <;> cases d <;> rfl

theorem free_eq (b u : Bool) (k : Slot) :
    free b k u = if u = b then solid b else oddAt b k := by
  cases b <;> cases u <;> cases k <;> funext l <;> cases l <;> rfl

theorem fibre_split (b : Bool) (k : Slot) (f : Triple → ℝ) :
    fibre b f = half (fair fun u => f (free b k u)) (fair fun d => f (retry b k d)) := by
  cases k <;> cases b <;> simp [fibre, fair, draw, free_eq, retry, other, half] <;> ring

variable {I : Type} [DecidableEq I]

/-- Independent fibres on the listed indices, with a zero background.
The main theorem lists every index exactly once. -/
def avg : List I → (I → Bool) → (World I → ℝ) → ℝ
  | [], _, f => f (fun _ => solid false)
  | i :: s, y, f => fibre (y i) fun t => avg s y fun w => f (update w i t)

theorem avg_const (s : List I) (y : I → Bool) (a : ℝ) :
    avg s y (fun _ => a) = a := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp only [avg, fibre, fair, ih, half_self]

theorem avg_fair (s : List I) (y : I → Bool) (f : Bool → World I → ℝ) :
    (fair fun a => avg s y (f a)) = avg s y (fun w => fair fun a => f a w) := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih =>
    simp only [avg, fibre]
    rw [fair_swap]
    apply fair_congr
    intro c
    rw [fair_swap]
    apply fair_congr
    intro d
    exact ih (fun a w => f a (update w i (draw (y i) c d)))

theorem fibre_swap (b c : Bool) (f : Triple → Triple → ℝ) :
    (fibre b fun t => fibre c fun u => f t u) = fibre c fun u => fibre b fun t => f t u := by
  unfold fibre fair half
  ring

theorem avg_perm {s t : List I} (h : s.Perm t) (y : I → Bool) (f : World I → ℝ) :
    avg s y f = avg t y f := by
  induction h generalizing f with
  | nil => rfl
  | cons i _ ih => simp only [avg, ih]
  | swap i j s =>
    by_cases e : i = j
    · subst j; rfl
    simp only [avg]
    rw [fibre_swap]
    simp only [Function.update_comm e]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem avg_fixed (s : List I) (y : I → Bool) (q : World I → Bool)
    (h : ∀ i ∈ s, ∀ w t, q (update w i t) = q w) (f : Bool → World I → ℝ) :
    avg s y (fun w => f (q w) w) = avg s y (f (q (fun _ => solid false))) := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih =>
    simp only [avg, fibre]
    apply fair_congr
    intro c
    apply fair_congr
    intro d
    simp only [h i (List.mem_cons_self _ _)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem i hj))
      (fun r w => f r (update w i (draw (y i) c d)))

/-! ## Affine syntax and the pivot lemma -/

/-- Constants and arbitrary finite XORs of input bits. Repetitions are allowed. -/
inductive Form (I : Type) where
  | lit (b : Bool)
  | bit (i : I) (k : Slot)
  | add (p q : Form I)

def Form.eval : Form I → World I → Bool
  | .lit b, _ => b
  | .bit i k, w => w i k
  | .add p q, w => xor (p.eval w) (q.eval w)

/-- A coefficient is the parity of the number of occurrences. -/
def Form.coeff (i : I) (k : Slot) : Form I → Bool
  | .lit _ => false
  | .bit j l => decide (j = i ∧ l = k)
  | .add p q => xor (p.coeff i k) (q.coeff i k)

private theorem xor_merge (a b c d u : Bool) :
    xor (xor a (c && u)) (xor b (d && u)) = xor (xor a b) (xor c d && u) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> rfl

theorem Form.eval_slot (p : Form I) (w : World I) (i : I) (k : Slot) (t : Triple) (u : Bool) :
    p.eval (update w i (update t k u)) =
    xor (p.eval (update w i (update t k false))) (p.coeff i k && u) := by
  induction p with
  | lit b => simp [eval, coeff]
  | bit j l =>
    by_cases e : j = i
    · subst j
      by_cases h : l = k
      · subst l; simp [eval, coeff]
      · simp [eval, coeff, h]
    · simp [eval, coeff, e]
  | add p q hp hq =>
    simp only [eval, coeff]
    rw [hp, hq, xor_merge]

private theorem update_current {A B : Type} [DecidableEq A] (f : A → B) (i : A) :
    update f i (f i) = f := by
  funext j
  by_cases h : j = i <;> simp [h]

theorem Form.ignore (p : Form I) (i : I) (h : ∀ k, p.coeff i k = false)
    (w : World I) (t : Triple) : p.eval (update w i t) = p.eval w := by
  have step (r : Triple) (k : Slot) (u : Bool) :
      p.eval (update w i (update r k u)) = p.eval (update w i r) := by
    have e := p.eval_slot w i k r (r k)
    rw [update_current, h, Bool.false_and, Bool.xor_false] at e
    rw [p.eval_slot, h, Bool.false_and, Bool.xor_false, e]
  have full :
      update (update (update t .x (w i .x)) .y (w i .y)) .z (w i .z) = w i := by
    funext k
    cases k <;> rfl
  have e : p.eval (update w i (update (update (update t .x (w i .x)) .y (w i .y))
      .z (w i .z))) = p.eval w := by rw [full, update_current]
  rwa [step, step, step] at e

/-- Simultaneous affine substitution, including in branches still far below the root. -/
abbrev Subst (I : Type) := I → Slot → Form I

def applySub (σ : Subst I) (w : World I) : World I := fun i k => (σ i k).eval w

def Form.subst (σ : Subst I) : Form I → Form I
  | .lit b => .lit b
  | .bit i k => σ i k
  | .add p q => .add (p.subst σ) (q.subst σ)

theorem Form.eval_subst (p : Form I) (σ : Subst I) (w : World I) :
    (p.subst σ).eval w = p.eval (applySub σ w) := by
  induction p with
  | lit => rfl
  | bit => rfl
  | add _ _ ih₁ ih₂ => simp only [eval, subst, ih₁, ih₂]

def pin (i : I) (t : Triple) : Subst I :=
  fun j k => if j = i then .lit (t k) else .bit j k

theorem apply_pin (i : I) (t : Triple) (w : World I) :
    applySub (pin i t) w = update w i t := by
  funext j l
  by_cases h : j = i <;> simp [applySub, pin, h, Form.eval]

/-- Solve for the selected bit via u = a XOR p(u := 0).
The other two bits at i have already been fixed to b in the right hand side. -/
def solve (p : Form I) (i : I) (k : Slot) (b a : Bool) : Subst I :=
  fun j l => if j = i then
    if l = k then .add (.lit a) (p.subst (pin i (free b k false))) else .lit b
  else .bit j l

theorem apply_solve (p : Form I) (i : I) (k : Slot) (b a : Bool) (w : World I) :
    applySub (solve p i k b a) w =
    update w i (free b k (xor a (p.eval (update w i (free b k false))))) := by
  funext j l
  by_cases h : j = i
  · subst j
    by_cases e : l = k
    · subst l; simp [applySub, solve, Form.eval, Form.eval_subst, apply_pin, free]
    · simp [applySub, solve, Form.eval, e, free, solid]
  · simp [applySub, solve, h, Form.eval]

theorem Form.eval_free (p : Form I) (i : I) (k : Slot) (hp : p.coeff i k = true)
    (w : World I) (b u : Bool) :
    p.eval (update w i (free b k u)) =
    xor (p.eval (update w i (free b k false))) u := by
  unfold free
  rw [p.eval_slot, hp, Bool.true_and]

theorem solve_correct (p : Form I) (i : I) (k : Slot) (hp : p.coeff i k = true)
    (w : World I) (b a : Bool) : p.eval (applySub (solve p i k b a) w) = a := by
  rw [apply_solve, p.eval_free i k hp, Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]

/-! ## One-step probability kernel -/

private theorem fair_xor (r : Bool) (f : Bool → Bool → ℝ) :
    (fair fun u => f (xor r u) u) = fair fun a => f a (xor a r) := by
  cases r <;> simp [fair, half]
  ring

/-- Joint identity on the free branch. The test sees the answer, the
untouched world and the reconstructed world simultaneously. -/
theorem free_transport (p : Form I) (i : I) (k : Slot) (hp : p.coeff i k = true)
    (b : Bool) (s : List I) (y : I → Bool) (f : Bool → World I → World I → ℝ) :
    (fair fun u => avg s y fun w =>
      f (p.eval (update w i (free b k u))) w (update w i (free b k u))) =
    fair fun a => avg s y fun w => f a w (applySub (solve p i k b a) w) := by
  rw [avg_fair, avg_fair]
  apply congrArg (avg s y)
  funext w
  let r := p.eval (update w i (free b k false))
  calc
    _ = fair (fun u => f (xor r u) w (update w i (free b k u))) := by
      apply fair_congr
      intro u
      rw [p.eval_free i k hp]
    _ = _ := by
      simp only [apply_solve]
      exact fair_xor r (fun a u => f a w (update w i (free b k u)))

/-- On the free branch P(answer = a, rest in E) = P(rest in E)/2,
and the same identity holds for every real test of the rest. -/
theorem free_conditional (p : Form I) (i : I) (k : Slot) (hp : p.coeff i k = true)
    (b a : Bool) (s : List I) (y : I → Bool) (f : World I → ℝ) :
    (fair fun u => avg s y fun w =>
      if p.eval (update w i (free b k u)) = a then f w else 0) = avg s y f / 2 := by
  have e := free_transport p i k hp b s y (fun c w _ => if c = a then f w else 0)
  rw [e]
  cases a <;> simp [fair, half, avg_const]

theorem query_split (p : Form I) (i : I) (k : Slot) (hp : p.coeff i k = true)
    (s : List I) (y : I → Bool) (f : Bool → World I → ℝ) :
    avg (i :: s) y (fun w => f (p.eval w) w) =
    half (fair fun a => avg s y fun w => f a (applySub (solve p i k (y i) a) w))
         (fair fun d => avg s y fun w =>
           let v := applySub (pin i (retry (y i) k d)) w
           f (p.eval v) v) := by
  rw [avg, fibre_split (y i) k]
  simp only [apply_pin]
  exact congrArg (fun x => half x _)
    (free_transport p i k hp (y i) s y (fun a _ w => f a w))

/-- The free event, as a predicate on the originally sampled triple. -/
def agreesOff (b : Bool) (k : Slot) (t : Triple) : Prop :=
  ∀ l, l ≠ k → t l = b

theorem agrees_free (b : Bool) (k : Slot) (u : Bool) :
    agreesOff b k (free b k u) := by
  intro l h
  simp [free, solid, h]

theorem disagrees_retry (b : Bool) (k : Slot) (d : Bool) :
    ¬ agreesOff b k (retry b k d) := by
  intro h
  simpa [retry, oddAt] using h (other k d) (other_ne k d)

theorem avg_clear (i : I) (s : List I) (hi : i ∉ s) (y : I → Bool) (f : World I → ℝ) :
    avg s y (fun w => f (update w i (solid false))) = avg s y f := by
  induction s generalizing f with
  | nil => exact congrArg f (update_current (fun _ => solid false) i)
  | cons j s ih =>
    simp only [List.mem_cons, not_or] at hi
    simp only [avg, fibre, Function.update_comm (Ne.symm hi.1)]
    apply fair_congr
    intro c
    apply fair_congr
    intro d
    exact ih hi.2 (fun w => f (update w j (draw (y j) c d)))

open scoped Classical in
/-- Joint mass in the original product law. Erasing the pivot before applying
f permits any test on all other triples. With f = 1 each answer has mass
1/4 jointly with the free event, so the conditioning denominator is positive. -/
theorem free_event (p : Form I) (i : I) (k : Slot) (hp : p.coeff i k = true)
    (s : List I) (hs : s.Nodup) (hi : i ∈ s) (y : I → Bool) (a : Bool)
    (f : World I → ℝ) :
    avg s y (fun w =>
      if agreesOff (y i) k (w i) ∧ p.eval w = a then f (update w i (solid false)) else 0) =
    avg (s.erase i) y f / 4 := by
  rw [avg_perm (List.perm_cons_erase hi), avg, fibre_split (y i) k]
  simp only [Function.update_same, Function.update_idem, agrees_free, disagrees_retry,
    true_and, false_and, if_false, avg_const]
  rw [free_conditional p i k hp (y i) a (s.erase i) y (fun w => f (update w i (solid false))),
      avg_clear i _ hs.not_mem_erase]
  unfold fair half
  ring

/-! ## Source trees and target machines -/

variable {α β : Type} {j : ℕ}

/-- A tree of at most j adaptive parity queries. Its leaves can stop early. -/
inductive Tree (I α : Type) : ℕ → Type where
  | done {j : ℕ} (v : α) : Tree I α j
  | ask {j : ℕ} (p : Form I) (next : Bool → Tree I α j) : Tree I α (j + 1)

abbrev Trace (α : Type) := List Bool × α

def prepend (a : Bool) (r : Trace α) : Trace α := (a :: r.1, r.2)

def Tree.run : {j : ℕ} → Tree I α j → World I → Trace α
  | _, .done v, _ => ([], v)
  | _, .ask p next, w =>
    let a := p.eval w
    prepend a ((next a).run w)

def Tree.subst (σ : Subst I) : {j : ℕ} → Tree I α j → Tree I α j
  | _, .done v => .done v
  | _, .ask p next => .ask (p.subst σ) (fun a => (next a).subst σ)

theorem Tree.run_subst (t : Tree I α j) (σ : Subst I) (w : World I) :
    (t.subst σ).run w = t.run (applySub σ w) := by
  induction t with
  | done => rfl
  | ask _ _ ih => simp only [subst, run, Form.eval_subst, ih]

/-- An ordinary decision tree. Its only input operation is a single seed read.
Each coin is fresh, including coins used to decide whether to retry. -/
inductive Sim (I β : Type) where
  | out (v : β)
  | coin (next : Bool → Sim I β)
  | read (i : I) (next : Bool → Sim I β)

def Sim.expect (y : I → Bool) (f : β → ℝ) : Sim I β → ℝ
  | .out v => f v
  | .coin next => fair fun a => (next a).expect y f
  | .read i next => (next (y i)).expect y f

def Sim.cost (y : I → Bool) : Sim I β → ℝ
  | .out _ => 0
  | .coin next => fair fun a => (next a).cost y
  | .read i next => 1 + (next (y i)).cost y

/-- Joint evaluation with the actual read indices recorded in reverse order. -/
def Sim.observe (y : I → Bool) (f : List I → β → ℝ) : Sim I β → List I → ℝ
  | .out v, log => f log v
  | .coin next, log => fair fun a => (next a).observe y f log
  | .read i next, log => (next (y i)).observe y f (i :: log)

theorem Sim.observe_output (a : Sim I β) (y : I → Bool) (f : β → ℝ) (log : List I) :
    a.observe y (fun _ => f) log = a.expect y f := by
  induction a generalizing log with
  | out => rfl
  | coin _ ih => simp only [observe, expect, ih]
  | read _ _ ih => simp only [observe, expect, ih]

theorem Sim.observe_length (a : Sim I β) (y : I → Bool) (log : List I) :
    a.observe y (fun xs _ => (xs.length : ℝ)) log = log.length + a.cost y := by
  induction a generalizing log with
  | out => simp [observe, cost]
  | coin _ ih => simp only [observe, cost, fair, half, ih]; ring
  | read _ _ ih =>
    simp only [observe, cost, ih, List.length_cons, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Every path reads only listed indices, removing each one on its first read. -/
def Sim.fresh (s : List I) : Sim I β → Prop
  | .out _ => True
  | .coin next => ∀ a, (next a).fresh s
  | .read i next => i ∈ s ∧ ∀ b, (next b).fresh (s.erase i)

theorem Sim.cost_le_length (a : Sim I β) (y : I → Bool) (s : List I) (h : a.fresh s) :
    a.cost y ≤ (s.length : ℝ) := by
  induction a generalizing s with
  | out => simp [cost]
  | coin next ih =>
    simp only [fresh] at h
    rw [cost, fair, half]
    linarith [ih false s (h false), ih true s (h true)]
  | read i next ih =>
    rw [fresh] at h
    have len := (List.perm_cons_erase h.1).length_eq
    rw [List.length_cons] at len
    rw [cost, len, Nat.cast_add, Nat.cast_one]
    linarith [ih (y i) _ (h.2 (y i))]

/-- This object has no seed argument. The continuation g lets the compiler
record earlier parity answers at the leaves of the output tree. -/
structure Plan (s : List I) (t : Tree I α j) (g : Trace α → β) where
  program : Sim I β
  fresh : program.fresh s
  law : ∀ (y : I → Bool) (f : β → ℝ),
    program.expect y f = avg s y fun w => f (g (t.run w))
  budget : ∀ y, program.cost y ≤ 2 * (j : ℝ)

def finish (s : List I) (v : α) (g : Trace α → β) :
    Plan s (Tree.done (j := j) v) g where
  program := .out (g ([], v))
  fresh := trivial
  law y f := by simp only [Sim.expect, Tree.run, avg_const]
  budget _ := by simp [Sim.cost]

/-- Zero coefficients on all live triples allow taking a child with no seed read. -/
def fixedPlan (s : List I) (p : Form I) (next : Bool → Tree I α j) (g : Trace α → β)
    (h : ∀ i ∈ s, ∀ k, p.coeff i k = false)
    (sub : let a := p.eval (fun _ => solid false)
           Plan s (next a) (fun r => g (prepend a r))) :
    Plan s (.ask p next) g where
  program := sub.program
  fresh := sub.fresh
  law y f := by
    rw [sub.law]
    exact (avg_fixed s y p.eval (fun i hi => p.ignore i (h i hi))
      (fun a w => f (g (prepend a ((next a).run w))))).symm
  budget y := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [sub.budget y]

/-- A read buys a fair mixture of two continuations. Only the retry
continuation retains its whole query budget. -/
theorem read_budget (j : ℕ) (a d : Bool → ℝ)
    (ha : ∀ u, a u ≤ 2 * (j : ℝ)) (hd : ∀ u, d u ≤ 2 * ((j + 1 : ℕ) : ℝ)) :
    1 + half (fair a) (fair d) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
  simp only [Nat.cast_add, Nat.cast_one, fair, half] at *
  linarith [ha false, ha true, hd false, hd true]

def pivotPlan (s : List I) (p : Form I) (next : Bool → Tree I α j) (g : Trace α → β)
    (i : I) (k : Slot) (hi : i ∈ s) (hp : p.coeff i k = true)
    (hit : ∀ b a, Plan (s.erase i) ((next a).subst (solve p i k b a))
      (fun r => g (prepend a r)))
    (miss : ∀ b d, Plan (s.erase i) ((Tree.ask p next).subst (pin i (retry b k d))) g) :
    Plan s (.ask p next) g where
  program := .read i fun b => .coin fun
    | false => .coin fun a => (hit b a).program
    | true  => .coin fun d => (miss b d).program
  fresh := by
    refine ⟨hi, fun b => ?_⟩
    rw [Sim.fresh]
    intro c
    cases c
    · exact fun a => (hit b a).fresh
    · exact fun d => (miss b d).fresh
  law y f := by
    rw [avg_perm (List.perm_cons_erase hi)]
    let test (a : Bool) (w : World I) := f (g (prepend a ((next a).run w)))
    change _ = avg _ y (fun w => test (p.eval w) w)
    rw [query_split p i k hp]
    rw [Sim.expect, Sim.expect, fair]
    apply congrArg₂ half
    · rw [Sim.expect]
      apply fair_congr
      intro a
      rw [(hit _ _).law]
      simp only [Tree.run_subst, test]
    · rw [Sim.expect]
      apply fair_congr
      intro d
      rw [(miss _ _).law]
      simp only [Tree.run_subst, Tree.run, Form.eval_subst, test]
  budget y := by
    rw [Sim.cost, Sim.cost, fair, Sim.cost, Sim.cost]
    exact read_budget j _ _ (fun a => (hit (y i) a).budget y)
      (fun d => (miss (y i) d).budget y)

/-! ## Compiler and main theorems -/

/-- The pivot search only inspects the current affine query and the live list. -/
inductive Search (p : Form I) (s : List I) where
  | fixed (h : ∀ i ∈ s, ∀ k, p.coeff i k = false)
  | found (i : I) (k : Slot) (hi : i ∈ s) (hp : p.coeff i k = true)

def search (p : Form I) : (s : List I) → Search p s
  | [] => .fixed (by simp)
  | i :: s =>
    if hx : p.coeff i .x = true then .found i .x (List.mem_cons_self _ _) hx
    else if hy : p.coeff i .y = true then .found i .y (List.mem_cons_self _ _) hy
    else if hz : p.coeff i .z = true then .found i .z (List.mem_cons_self _ _) hz
    else match search p s with
    | .found j k hj hp => .found j k (List.mem_cons_of_mem i hj) hp
    | .fixed h => .fixed (by
      intro j hj k
      rcases List.mem_cons.mp hj with e | rest
      · subst j
        cases k <;> simp_all
      · exact h j rest k)

/-- A fixed query decreases j. A pivot consumes one live index even on a
retry. These decreases do not require almost-sure termination arguments. -/
def compile {j : ℕ} (s : List I) (t : Tree I α j) (g : Trace α → β) : Plan s t g :=
  match t with
  | .done v => finish s v g
  | .ask p next =>
    match search p s with
    | .fixed h =>
      let a := p.eval (fun _ => solid false)
      fixedPlan s p next g h (compile s (next a) (fun r => g (prepend a r)))
    | .found i k hi hp =>
      pivotPlan s p next g i k hi hp
        (fun b a => compile (s.erase i) ((next a).subst (solve p i k b a))
          (fun r => g (prepend a r)))
        (fun b d => compile (s.erase i) ((Tree.ask p next).subst (pin i (retry b k d))) g)
termination_by s.length + j
decreasing_by
  all_goals simp_wf
  all_goals
    have e := (List.perm_cons_erase hi).length_eq
    rw [List.length_cons] at e
    rw [e]
    first
    | exact Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)
    | exact Nat.lt_succ_self _

/-- Exact distribution of the entire adaptive transcript for every fixed
seed, using the same finite read-once simulator for all seeds. -/
theorem simulate (s : List I) (t : Tree I α j) :
    ∃ a : Sim I (Trace α), a.fresh s ∧
      ∀ y, (∀ f, a.expect y f = avg s y (fun w => f (t.run w))) ∧
        a.cost y ≤ 2 * (j : ℝ) ∧ a.cost y ≤ (s.length : ℝ) := by
  let plan := compile s t id
  exact ⟨plan.program, plan.fresh, fun y =>
    ⟨plan.law y, plan.budget y, plan.program.cost_le_length y s plan.fresh⟩⟩

/-- The product law over every coordinate, each occurring once. -/
def productLaw [Fintype I] (y : I → Bool) (f : World I → ℝ) : ℝ :=
  avg Finset.univ.toList y f

theorem triple_read [Fintype I] (t : Tree I α j) :
    ∃ a : Sim I (Trace α), a.fresh Finset.univ.toList ∧
      ∀ y, (∀ f, a.expect y f = productLaw y (fun w => f (t.run w))) ∧
        a.cost y ≤ min (2 * (j : ℝ)) (Fintype.card I : ℝ) := by
  obtain ⟨a, ha, spec⟩ := simulate Finset.univ.toList t
  refine ⟨a, ha, fun y => ⟨(spec y).1, le_min (spec y).2.1 ?_⟩⟩
  simpa using (spec y).2.2

/-! ## Checking the reference measure against the majority constraint -/

section PointMass
open scoped Classical

theorem fibre_mass (b : Bool) (t : Triple) (v : ℝ) :
    fibre b (fun r => if r = t then v else 0) =
    if majority t = b then v / 4 else 0 := by
  by_cases h : majority t = b
  · have hits (c d : Bool) : draw b c d = t ↔ (c, d) = code b t := by
      constructor
      · intro e
        rw [← e, code_draw]
      · intro e
        rw [← draw_code t b h, ← e]
    rw [if_pos h]
    simp only [fibre, fair, hits]
    generalize code b t = pair
    obtain ⟨c, d⟩ := pair
    cases c <;> cases d <;> simp [half] <;> ring
  · have misses (c d : Bool) : draw b c d ≠ t := by
      intro e
      exact h (e ▸ draw_majority b c d)
    simp [fibre, fair, misses, h, half_self]

theorem avg_mass (s : List I) (hs : s.Nodup) (y : I → Bool) (z : World I) :
    avg s y (fun w => if ∀ i ∈ s, w i = z i then 1 else 0) =
      if ∀ i ∈ s, majority (z i) = y i then (1 / 4 : ℝ) ^ s.length else 0 := by
  induction s with
  | nil => simp [avg]
  | cons i s ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hs
    let test (w : World I) : ℝ := if ∀ j ∈ s, w j = z j then 1 else 0
    have step (t : Triple) : avg s y (fun w =>
        if ∀ j ∈ i :: s, update w i t j = z j then 1 else 0) =
        if t = z i then avg s y test else 0 := by
      have same (w : World I) : (∀ j ∈ i :: s, update w i t j = z j) ↔
          t = z i ∧ ∀ j ∈ s, w j = z j := by
        simp only [List.forall_mem_cons, Function.update_same]
        apply and_congr_right
        intro _
        exact forall_congr' (fun j => forall_congr' (fun hj => by
          rw [Function.update_noteq (show j ≠ i from fun e => hi (e ▸ hj))]))
      simp only [same]
      by_cases ht' : t = z i <;> simp [ht', test, avg_const]
    rw [avg]
    simp only [step]
    rw [fibre_mass, show avg s y test = _ from ih ht]
    simp only [List.forall_mem_cons, List.length_cons, pow_succ]
    by_cases hit : majority (z i) = y i <;> simp [hit]
    split <;> ring

/-- Point probabilities on the full cube. The exponent counts triples. -/
theorem productLaw_mass [Fintype I] (y : I → Bool) (z : World I) :
    productLaw y (fun w => if w = z then 1 else 0) =
      if ∀ i, majority (z i) = y i then (1 / 4 : ℝ) ^ Fintype.card I else 0 := by
  have point (w : World I) : w = z ↔ ∀ i, w i = z i := ⟨congrFun, funext⟩
  simpa [productLaw, point] using
    avg_mass Finset.univ.toList (Finset.nodup_toList _) y z

end PointMass

/-! ## Conditioning on just the answer can bias another triple -/

/-- Two independent majority-false triples. The parity is the XOR of their
first slots. Given a true answer, the probability that the first slot of
the second triple is true doubles. -/
theorem answer_only_bias :
    let y : Bool → Bool := fun _ => false
    let p : Form Bool := .add (.bit false .x) (.bit true .x)
    let e := avg [false, true] y
    e (fun w => if p.eval w then 1 else 0) = 3 / 8 ∧
    e (fun w => if w true .x then 1 else 0) = 1 / 4 ∧
    e (fun w => if p.eval w && w true .x then 1 else 0) = 3 / 16 ∧
    (3 / 16 : ℝ) ≠ (3 / 8) * (1 / 4) ∧ (3 / 16 : ℝ) / (3 / 8) = 1 / 2 := by
  dsimp only
  simp [avg, fibre, fair, draw, Form.eval, oddAt, solid, half]
  norm_num

#print axioms productLaw_mass
#print axioms fibre_split
#print axioms solve_correct
#print axioms free_transport
#print axioms free_conditional
#print axioms free_event
#print axioms query_split
#print axioms Tree.run_subst
#print axioms Sim.observe_output
#print axioms Sim.observe_length
#print axioms compile
#print axioms simulate
#print axioms triple_read
#print axioms answer_only_bias

end
end TripleRead
