import Mathlib.MeasureTheory.Integral.Lebesgue

/-!
# Three probes, from physical rows to a causal simulation

Histories store the most recent answer first. Orders sent to the reduced
oracle and their physical expansions are in chronological order.
-/

namespace ProbeRows

open MeasureTheory

variable {E O : Type}

/-- Outside bits are addressed by E. The physical mask is a separate argument. -/
structure Base (E : Type) where
  x : Bool
  y : Bool
  u : E → Bool

inductive Block | A | B
inductive Probe | Q | T | W

abbrev Ask (E : Type) := Sum Probe E
abbrev Reply := Bool × Option Bool
abbrev History (E : Type) := List (Ask E × Reply)
abbrev Policy (E O : Type) := History E → Sum (Ask E) O

def read (b : Block) (d : Base E) (i : Bool) : Ask E → Reply
  | .inl .Q => (d.y, match b with | .A => some i | .B => none)
  | .inl .T => (d.y, some (xor d.x i))
  | .inl .W => (i, none)
  | .inr e => (d.u e, none)

def tariff : Ask E → ℕ
  | .inl .Q => 15
  | .inl .T => 16
  | .inl .W => 8
  | .inr _ => 0

def outside : Ask E → Option E
  | .inl _ => none
  | .inr e => some e

def localBill (xs : List (Ask E)) := (xs.map tariff).sum
def externals (xs : List (Ask E)) := xs.filterMap outside

noncomputable def bill (s : ℝ) (c : E → ℝ) (xs : List (Ask E)) : ℝ :=
  s * localBill xs + ((externals xs).map c).sum

/-! ## Realizing reduced orders with physical probes -/

inductive Stage | initial | q | t | qx | tx
inductive Move | Q | T | finishQ | finishT
abbrev Order (E : Type) := Sum Move E

def transition : Stage → Order E → Option Stage
  | z, .inr _ => some z
  | .initial, .inl .Q => some .q
  | .initial, .inl .T => some .t
  | .q, .inl .finishQ => some .qx
  | .t, .inl .finishT => some .tx
  | _, _ => none

def walk (z : Stage) : List (Order E) → Option Stage
  | [] => some z
  | a :: as => (transition z a).bind fun z' => walk z' as

def reveal (d : Base E) : Order E → Bool
  | .inl .Q | .inl .T => d.y
  | .inl .finishQ | .inl .finishT => d.x
  | .inr e => d.u e

def expand (b : Block) : Order E → List (Ask E)
  | .inl .Q => [.inl .Q]
  | .inl .T => [.inl .T]
  | .inl .finishQ => match b with
    | .A => [.inl .T]
    | .B => [.inl .T, .inl .W]
  | .inl .finishT => [.inl .W]
  | .inr e => [.inr e]

def physical (b : Block) (as : List (Order E)) := (as.map (expand b)).join

/-- Return (private register, released bit). The register is inaccessible
to the requesting policy. The default cases are for malformed packets. -/
def decode (b : Block) (reg : Bool) : Order E → List Reply → Bool × Bool
  | .inl .Q, [(y, opt)] => (opt.getD false, y)
  | .inl .T, [(y, some j)] => (j, y)
  | .inl .finishQ, [(_, some j)] =>
    match b with
    | .A => (false, xor reg j)
    | .B => (false, false)
  | .inl .finishQ, [(_, some j), (i, none)] => (false, xor i j)
  | .inl .finishT, [(i, none)] => (false, xor i reg)
  | .inr _, [(v, none)] => (reg, v)
  | _, _ => (false, false)

def register (b : Block) (d : Base E) (i : Bool) : Stage → Bool
  | .q => match b with | .A => i | .B => false
  | .t => xor d.x i
  | _ => false

def hardware (b : Block) (d : Base E) (i : Bool) (reg : Bool) :
    List (Order E) → Bool × List Bool
  | [] => (reg, [])
  | a :: as =>
    let (r, v) := decode b reg a ((expand b a).map (read b d i))
    let (r', vs) := hardware b d i r as
    (r', v :: vs)

private theorem recover (x i : Bool) : xor i (xor x i) = x := by
  cases x <;> cases i <;> rfl

theorem decode_correct (b : Block) (d : Base E) (i : Bool) (z z' : Stage)
    (a : Order E) (h : transition z a = some z') :
    decode b (register b d i z) a ((expand b a).map (read b d i)) =
      (register b d i z', reveal d a) := by
  rcases a with (a | e)
  · cases z <;> cases a <;> simp [transition] at h <;> subst z' <;>
      cases b <;> simp [register, read, decode, expand, reveal, recover]
  · simp [transition] at h
    subst z'
    rfl

theorem hardware_correct (b : Block) (d : Base E) (i : Bool) (z z' : Stage)
    (as : List (Order E)) (h : walk z as = some z') :
    hardware b d i (register b d i z) as = (register b d i z', as.map (reveal d)) := by
  induction as generalizing z with
  | nil =>
    simp [walk] at h
    subst z'
    rfl
  | cons a as ih =>
    cases ha : transition z a with
    | none => simp [walk, ha] at h
    | some w =>
      simp [walk, ha] at h
      simp [hardware, decode_correct b d i z w a ha, ih w h]

theorem walk_append (z w : Stage) (as bs : List (Order E))
    (h : walk z as = some w) : walk z (as ++ bs) = walk w bs := by
  induction as generalizing z with
  | nil =>
    simp [walk] at h
    subst w
    rfl
  | cons a as ih =>
    cases ha : transition z a with
    | none => simp [walk, ha] at h
    | some v =>
      simp [walk, ha] at h
      simp [walk, ha, ih v h]


/-! ## Controller for virtual requests

The letter following q or t denotes the first mask encountered. Suffix X
means both masks have been requested. In particular qJ is possible in B.
Only first occurrences matter for the controller, but every request is billed.
-/

inductive Mode | empty | w | q | qI | qJ | tJ | qIX | qJX | tIX | tJX
inductive Side | I | J

def stage : Mode → Stage
  | .empty | .w => .initial
  | .q | .qI | .qJ => .q
  | .tJ => .t
  | .qIX | .qJX => .qx
  | .tIX | .tJX => .tx

def first : Mode → Option Side
  | .empty | .q => none
  | .w | .qI | .qIX | .tIX => some .I
  | .qJ | .tJ | .qJX | .tJX => some .J

def advance (b : Block) (m : Mode) : Ask E → Mode
  | .inr _ => m
  | .inl .Q => match m with
    | .empty | .q => match b with | .A => .qI | .B => .q
    | .w => .qI
    | .tJ => match b with | .A => .tJX | .B => .tJ
    | .qJ => match b with | .A => .qJX | .B => .qJ
    | _ => m
  | .inl .T => match m with
    | .empty => .tJ
    | .w => .tIX
    | .q => .qJ
    | .qI => .qIX
    | _ => m
  | .inl .W => match m with
    | .empty => .w
    | .q => .qI
    | .qJ => .qJX
    | .tJ => .tJX
    | _ => m

def orders : Stage → Stage → List (Order E)
  | .initial, .q => [.inl .Q]
  | .initial, .t => [.inl .T]
  | .initial, .tx => [.inl .T, .inl .finishT]
  | .q, .qx => [.inl .finishQ]
  | .t, .tx => [.inl .finishT]
  | _, _ => []

def plan (b : Block) (m : Mode) (a : Ask E) : List (Order E) :=
  match a with
  | .inr e => [.inr e]
  | .inl _ => orders (stage m) (stage (advance b m a))

/-- Unspent local charges sufficient to pay any outstanding obligation. -/
def credit (b : Block) : Mode → ℕ
  | .w => 8
  | .qI => match b with | .A => 0 | .B => 8
  | .qJ => 16
  | _ => 0

theorem legal_plan (b : Block) (m : Mode) (a : Ask E) :
    walk (stage m) (plan b m a) = some (stage (advance b m a)) := by
  rcases a with (p | e)
  · cases b <;> cases m <;> cases p <;> rfl
  · cases m <;> rfl

theorem outside_plan (b : Block) (m : Mode) (a : Ask E) :
    externals (physical b (plan b m a)) = externals [a] := by
  rcases a with (p | e)
  · cases b <;> cases m <;> cases p <;> rfl
  · rfl

theorem pay_plan (b : Block) (m : Mode) (a : Ask E) :
    localBill (physical b (plan b m a)) + credit b (advance b m a) ≤
      credit b m + tariff a := by
  rcases a with (p | _)
  · cases b <;> cases m <;> cases p <;> exact of_decide_eq_true rfl
  · change 0 + credit b m ≤ credit b m + 0
    simp

structure Cache where
  y : Bool
  x : Bool

def view (d : Base E) : Stage → Cache
  | .initial => ⟨false, false⟩
  | .q | .t => ⟨d.y, false⟩
  | .qx | .tx => ⟨d.y, d.x⟩

def store (c : Cache) : List (Order E) → List Bool → Cache
  | Sum.inl Move.Q :: as, y :: vs | Sum.inl Move.T :: as, y :: vs => store ⟨y, false⟩ as vs
  | Sum.inl Move.finishQ :: as, x :: vs | Sum.inl Move.finishT :: as, x :: vs => store ⟨c.y, x⟩ as vs
  | Sum.inr _ :: as, _ :: vs => store c as vs
  | _, _ => c

theorem store_plan (b : Block) (m : Mode) (a : Ask E) (d : Base E) :
    store (view d (stage m)) (plan b m a) ((plan b m a).map (reveal d)) =
      view d (stage (advance b m a)) := by
  rcases a with (p | e)
  · cases b <;> cases m <;> cases p <;> rfl
  · rfl

/-- The fresh coin r stands for the first mask seen. Only completion
makes the other mask recoverable. -/
def masks (side : Option Side) (x r : Bool) : Bool × Bool :=
  match side with
  | some .J => (xor x r, r)
  | _ => (r, xor x r)

def respond (b : Block) (m : Mode) (c : Cache) (r : Bool) (vs : List Bool) :
    Ask E → Reply
  | .inl .Q => (c.y, match b with
    | .A => some (masks (first m) c.x r).1
    | .B => none)
  | .inl .T => (c.y, some (masks (first m) c.x r).2)
  | .inl .W => ((masks (first m) c.x r).1, none)
  | .inr _ => (vs.headD false, none)

/-- If no mask has been requested, both physical rows still match. -/
def Fits (side : Option Side) (x r i : Bool) : Prop :=
  match side with
  | none => True
  | some .I => i = r
  | some .J => i = xor x r

def exposes (b : Block) : Ask E → Option Side
  | .inl .Q => match b with | .A => some .I | .B => none
  | .inl .T => some .J
  | .inl .W => some .I
  | .inr _ => none

def lock (s t : Option Side) : Option Side := s.orElse fun _ => t

theorem first_advance (b : Block) (m : Mode) (a : Ask E) :
    first (advance b m a) = lock (first m) (exposes b a) := by
  rcases a with (p | e)
  · cases b <;> cases m <;> cases p <;> rfl
  · cases m <;> rfl

private theorem cancel (x r : Bool) : xor x (xor x r) = r := by
  cases x <;> cases r <;> rfl

theorem respond_correct (b : Block) (d : Base E) (m : Mode) (a : Ask E) (r i : Bool)
    (h : Fits (first (advance b m a)) d.x r i) :
    respond b (advance b m a) (view d (stage (advance b m a))) r
      ((plan b m a).map (reveal d)) a = read b d i a := by
  rcases a with (p | e)
  · cases b <;> cases m <;> cases p <;>
      simp [advance, first, Fits] at h <;> try subst i
    all_goals first | rfl | simp [respond, read, masks, advance, first, view, stage, cancel]
  · rfl


/-! ## Adaptive policies, including unbounded stopping times

A policy already has its old tape fixed. A tick either stops, or executes
one whole virtual request, possibly with no purchase. Repeating ticks at
a stop leaves the record unchanged.
-/

def requests (h : History E) := (h.map Prod.fst).reverse

structure Record (E : Type) where
  h : History E
  m : Mode
  cache : Cache
  log : List (Order E)

def initial : Record E := ⟨[], .empty, ⟨false, false⟩, []⟩

def accept (b : Block) (r : Bool) (s : Record E) (a : Ask E) (vs : List Bool) :
    Record E :=
  let as := plan b s.m a
  let nextMode := advance b s.m a
  let c := store s.cache as vs
  ⟨(a, respond b nextMode c r vs a) :: s.h, nextMode, c, s.log ++ as⟩

/-- The only arguments available to the controller are the fixed policy,
the block, the private coin and the accumulated record. No row is passed. -/
def issue (b : Block) (P : Policy E O) (r : Bool) (s : Record E) :
    Sum (List (Order E) × (List Bool → Record E)) O :=
  match P s.h with
  | .inl a => .inl (plan b s.m a, accept b r s a)
  | .inr o => .inr o

def tick (b : Block) (P : Policy E O) (r : Bool) (s : Record E)
    (oracle : Order E → Bool) : Record E :=
  match issue b P r s with
  | .inl (as, k) => k (as.map oracle)
  | .inr _ => s

theorem causal_tick (b : Block) (P : Policy E O) (r : Bool) (s : Record E)
    (f g : Order E → Bool)
    (h : ∀ as k, issue b P r s = .inl (as, k) → ∀ a ∈ as, f a = g a) :
    tick b P r s f = tick b P r s g := by
  unfold tick
  cases he : issue b P r s with
  | inr => rfl
  | inl pkt =>
    rcases pkt with ⟨as, k⟩
    exact congrArg k (List.map_congr_left (h as k he))

def simulate (b : Block) (d : Base E) (P : Policy E O) (r : Bool) : ℕ → Record E
  | 0 => initial
  | n + 1 => tick b P r (simulate b d P r n) (reveal d)

def original (b : Block) (d : Base E) (P : Policy E O) (i : Bool) : ℕ → History E
  | 0 => []
  | n + 1 =>
    let h := original b d P i n
    match P h with
    | .inl a => (a, read b d i a) :: h
    | .inr _ => h

structure Invariant (b : Block) (d : Base E) (s : Record E) : Prop where
  cached : s.cache = view d (stage s.m)
  legal : walk .initial s.log = some (stage s.m)
  same : externals (physical b s.log) = externals (requests s.h)
  paid : localBill (physical b s.log) + credit b s.m ≤ localBill (requests s.h)

private theorem physical_append (b : Block) (as bs : List (Order E)) :
    physical b (as ++ bs) = physical b as ++ physical b bs := by
  simp [physical]

private theorem outside_append (xs ys : List (Ask E)) :
    externals (xs ++ ys) = externals xs ++ externals ys := by
  unfold externals
  induction xs with
  | nil => rfl
  | cons a xs ih => cases ha : outside a <;> simp [List.filterMap, ha, ih]

private theorem local_append (xs ys : List (Ask E)) :
    localBill (xs ++ ys) = localBill xs + localBill ys := by
  simp [localBill]

private theorem requests_cons (a : Ask E) (v : Reply) (h : History E) :
    requests ((a, v) :: h) = requests h ++ [a] := by
  simp [requests]

theorem accept_invariant (b : Block) (d : Base E) (r : Bool) (s : Record E)
    (a : Ask E) (h : Invariant b d s) :
    Invariant b d (accept b r s a ((plan b s.m a).map (reveal d))) := by
  constructor
  · simp only [accept, h.cached, store_plan]
  · simp only [accept, walk_append _ _ _ _ h.legal, legal_plan]
  · simp only [accept, physical_append, outside_append, requests_cons, h.same, outside_plan]
  · simp only [accept, physical_append, local_append, requests_cons]
    have h₁ := pay_plan b s.m a
    have h₂ := h.paid
    have h₃ : localBill [a] = tariff a := by simp [localBill]
    omega

theorem prefix_invariant (b : Block) (d : Base E) (P : Policy E O) (r : Bool) (n : ℕ) :
    Invariant b d (simulate b d P r n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, Nat.le_refl 0⟩
  | succ n ih =>
    rw [simulate, tick, issue]
    cases P (simulate b d P r n).h with
    | inr => exact ih
    | inl a => exact accept_invariant b d r _ a ih

theorem prefix_bill (b : Block) (d : Base E) (P : Policy E O) (r : Bool) (n : ℕ)
    (scale : ℝ) (hs : 0 ≤ scale) (c : E → ℝ) :
    bill scale c (physical b (simulate b d P r n).log) ≤
    bill scale c (requests (simulate b d P r n).h) := by
  have inv := prefix_invariant b d P r n
  unfold bill
  rw [inv.same]
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (le_trans (Nat.le_add_right _ _) inv.paid)) hs

/-- Hardware can execute the controller online, with one bit of private storage. -/
def machine (b : Block) (d : Base E) (P : Policy E O) (i r : Bool) :
    ℕ → Bool × Record E
  | 0 => (false, initial)
  | n + 1 =>
    let (reg, s) := machine b d P i r n
    match issue b P r s with
    | .inr _ => (reg, s)
    | .inl (as, k) =>
      let (reg', vs) := hardware b d i reg as
      (reg', k vs)

theorem machine_correct (b : Block) (d : Base E) (P : Policy E O) (i r : Bool) (n : ℕ) :
    machine b d P i r n =
      (register b d i (stage (simulate b d P r n).m), simulate b d P r n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [machine, ih, simulate, tick]
    generalize simulate b d P r n = s
    simp only [issue]
    cases P s.h with
    | inr => rfl
    | inl a =>
      simp only [hardware_correct b d i _ _ _ (legal_plan b s.m a)]
      rfl


private theorem tick_log (b : Block) (p : Policy E O) (r : Bool) (s : Record E)
    (f : Order E → Bool) :
    (tick b p r s f).log = s.log ++
      match issue b p r s with
      | .inl pkt => pkt.1
      | .inr _ => [] := by
  unfold tick issue
  cases p s.h with
  | inl => rfl
  | inr => exact (List.append_nil _).symm

/-- Agreement on just the orders actually issued up to n determines the
whole controller record, and hence its next instruction and continuation.
There is no agreement requirement on unrequested bits. -/
theorem replay_from_log (b : Block) (d d' : Base E) (p : Policy E O) (r : Bool) (n : ℕ)
    (h : ∀ a ∈ (simulate b d p r n).log, reveal d a = reveal d' a) :
    simulate b d p r n = simulate b d' p r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [simulate, tick_log] at h
    have prev := ih fun a ha => h a (List.mem_append.mpr (Or.inl ha))
    simp only [simulate, ← prev]
    apply causal_tick
    intro as k he a ha
    rw [he] at h
    exact h a (List.mem_append.mpr (Or.inr ha))

theorem next_from_log (b : Block) (d d' : Base E) (p : Policy E O) (i j r : Bool) (n : ℕ)
    (h : ∀ a ∈ (machine b d p i r n).2.log, reveal d a = reveal d' a) :
    issue b p r (machine b d p i r n).2 = issue b p r (machine b d' p j r n).2 := by
  simp only [machine_correct] at h ⊢
  exact congrArg (issue b p r) (replay_from_log b d d' p r n h)

/-! ## One fair coupling for the entire adaptive path -/

def exposure (b : Block) : Sum (Ask E) O → Option Side
  | .inl a => exposes b a
  | .inr _ => none

def orientation (b : Block) (d : Base E) (P : Policy E O) (r : Bool) (n : ℕ) :=
  first (simulate b d P r n).m

theorem orientation_step (b : Block) (d : Base E) (P : Policy E O) (r : Bool) (n : ℕ) :
    orientation b d P r (n+1) =
      lock (orientation b d P r n) (exposure b (P (simulate b d P r n).h)) := by
  unfold orientation
  rw [simulate, tick, issue]
  cases P (simulate b d P r n).h with
  | inl a => exact first_advance b _ a
  | inr o =>
    change first (simulate b d P r n).m = lock (first (simulate b d P r n).m) none
    cases first (simulate b d P r n).m <;> rfl

private theorem fits_before (s t : Option Side) (x r i : Bool)
    (h : Fits (lock s t) x r i) : Fits s x r i := by
  cases s with
  | none => trivial
  | some _ => exact h

/-- When the first mask has not yet appeared, this holds for both i. -/
theorem prefix_match (b : Block) (d : Base E) (P : Policy E O) (r i : Bool) (n : ℕ)
    (h : Fits (orientation b d P r n) d.x r i) :
    (simulate b d P r n).h = original b d P i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := h
    rw [orientation_step] at prev
    have eq := ih (fits_before _ _ _ _ _ prev)
    have hc := (prefix_invariant b d P r n).cached
    unfold orientation at h
    rw [simulate, tick, issue] at h
    rw [simulate, tick, issue, original, ← eq]
    dsimp only
    cases ha : P (simulate b d P r n).h with
    | inr => rfl
    | inl a =>
      rw [ha] at h
      simp only [accept, hc, store_plan]
      exact congrArg (fun v => (a, v) :: (simulate b d P r n).h)
        (respond_correct b d _ a r i h)

/-- Even the identity of the first exposed mask is independent of the coin.
The two histories need agree only until that first exposure. -/
theorem orientation_same (b : Block) (d : Base E) (P : Policy E O) (r t : Bool) (n : ℕ) :
    orientation b d P r n = orientation b d P t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orientation_step, orientation_step, ih]
    cases ht : orientation b d P t n with
    | some => rfl
    | none =>
      have hr := ih.trans ht
      have er := prefix_match b d P r false n (by rw [hr]; trivial)
      have et := prefix_match b d P t false n (by rw [ht]; trivial)
      rw [er, et]

private theorem locked (b : Block) (d : Base E) (P : Policy E O) (r : Bool)
    {n k : ℕ} (hn : n ≤ k) {v : Side} (h : orientation b d P r n = some v) :
    orientation b d P r k = some v := by
  induction k, hn using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [orientation_step, ih]; rfl

/-- The bit f is a witness in the proof, never an input to the controller.
For fixed (x,y,u) and old tape, the same permutation works at every time. -/
theorem path_coupling (b : Block) (d : Base E) (P : Policy E O) :
    ∃ f : Bool, ∀ (r : Bool) (n : ℕ),
      (simulate b d P r n).h = original b d P (xor f r) n := by
  by_cases seen : ∃ n v, orientation b d P false n = some v
  · obtain ⟨k, v, hv⟩ := seen
    refine ⟨match v with | .I => false | .J => d.x, ?_⟩
    intro r n
    apply prefix_match
    rw [orientation_same b d P r false n]
    cases hn : orientation b d P false n with
    | none => trivial
    | some u =>
      have hu := locked b d P false (le_max_left n k) hn
      have hw := locked b d P false (le_max_right n k) hv
      have huv := Option.some.inj (hu.symm.trans hw)
      subst u
      cases v <;> cases r <;> rfl
  · refine ⟨false, ?_⟩
    intro r n
    apply prefix_match
    rw [orientation_same b d P r false n]
    cases hn : orientation b d P false n with
    | none => trivial
    | some u => exact (seen ⟨n, u, hn⟩).elim


/-! ## Pathwise cost and arbitrary stopping -/

open scoped ENNReal
noncomputable section

/-- 'path' is what the old policy sees. 'spent' records actual reads. -/
structure Run (E : Type) where
  path : ℕ → History E
  spent : ℕ → List (Ask E)

def source (b : Block) (d : Base E) (P : Policy E O) (i : Bool) : Run E :=
  ⟨original b d P i, fun n => requests (original b d P i n)⟩

/-- The replacement runs on physical row i with fresh independent coin r. -/
def replacement (b : Block) (d : Base E) (P : Policy E O) (i r : Bool) : Run E :=
  ⟨fun n => (machine b d P i r n).2.h,
   fun n => physical b (machine b d P i r n).2.log⟩

structure Tracks (scale : ℝ) (c : E → ℝ) (new old : Run E) : Prop where
  path : new.path = old.path
  outside : ∀ n, externals (new.spent n) = externals (old.spent n)
  cost : ∀ n, bill scale c (new.spent n) ≤ bill scale c (old.spent n)

theorem priced_coupling (b : Block) (d : Base E) (P : Policy E O)
    (scale : ℝ) (hs : 0 ≤ scale) (c : E → ℝ) :
    ∃ f : Bool, ∀ i r, Tracks scale c (replacement b d P i r) (source b d P (xor f r)) := by
  obtain ⟨f, hf⟩ := path_coupling b d P
  refine ⟨f, ?_⟩
  intro i r
  constructor
  · funext n
    simp only [replacement, source, machine_correct, hf]
  · intro n
    simp only [replacement, source, machine_correct, ← hf r n]
    exact (prefix_invariant b d P r n).same
  · intro n
    simp only [replacement, source, machine_correct, ← hf r n]
    exact prefix_bill b d P r n scale hs c

def Halts (P : Policy E O) (path : ℕ → History E) : Prop :=
  ∃ n o, P (path n) = .inr o

private theorem time_exists (P : Policy E O) (path : ℕ → History E) :
    ∃ n, (∃ o, P (path n) = .inr o) ∨ ¬ Halts P path := by
  by_cases h : Halts P path
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
def stopTime (P : Policy E O) (path : ℕ → History E) : ℕ :=
  Nat.find (time_exists P path)

def outputOf : Sum (Ask E) O → Option O
  | .inl _ => none
  | .inr o => some o

def answer (P : Policy E O) (path : ℕ → History E) : Option O :=
  outputOf (P (path (stopTime P path)))

theorem first_stop (P : Policy E O) (path : ℕ → History E) (h : Halts P path) :
    (∃ o, P (path (stopTime P path)) = .inr o ∧ answer P path = some o) ∧
    ∀ k < stopTime P path, ¬ ∃ o, P (path k) = .inr o := by
  classical
  constructor
  · have spec : (∃ o, P (path (stopTime P path)) = .inr o) ∨ ¬ Halts P path :=
      Nat.find_spec (time_exists P path)
    obtain ⟨o, ho⟩ := spec.resolve_right (not_not.mpr h)
    exact ⟨o, ho, by simp [answer, ho, outputOf]⟩
  · exact fun _ hk ho => Nat.find_min (time_exists P path) hk (Or.inl ho)

theorem exact_stop (P : Policy E O) (path : ℕ → History E) (n : ℕ) (o : O)
    (at_n : P (path n) = .inr o) (before : ∀ k < n, ¬ ∃ v, P (path k) = .inr v) :
    stopTime P path = n ∧ answer P path = some o := by
  have ht : Halts P path := ⟨n, o, at_n⟩
  obtain ⟨⟨v, hv, _⟩, prev⟩ := first_stop P path ht
  have eq : stopTime P path = n := by
    apply le_antisymm
    · exact le_of_not_gt fun h => prev n h ⟨o, at_n⟩
    · exact le_of_not_gt fun h => before _ h ⟨v, hv⟩
  exact ⟨eq, by rw [answer, eq, at_n]; rfl⟩

theorem answer_none (P : Policy E O) (path : ℕ → History E) (h : ¬ Halts P path) :
    answer P path = none := by
  unfold answer
  cases he : P (path (stopTime P path)) with
  | inl => rfl
  | inr o => exact (h ⟨_, o, he⟩).elim

open Classical in
/-- Charge divergence infinity. On terminating paths of nonnegative
prices the conversion from reals is exact. -/
def charge (scale : ℝ) (c : E → ℝ) (P : Policy E O) (z : Run E) : ℝ≥0∞ :=
  if Halts P z.path then ENNReal.ofReal (bill scale c (z.spent (stopTime P z.path))) else ∞

theorem Tracks.charge_le {scale : ℝ} {c : E → ℝ} {new old : Run E}
    (h : Tracks scale c new old) (P : Policy E O) :
    charge scale c P new ≤ charge scale c P old := by
  unfold charge
  rw [h.path]
  split
  · exact ENNReal.ofReal_le_ofReal (h.cost _)
  · exact le_rfl

variable {Ω : Type} [MeasurableSpace Ω]

/-- The old random tape can have any law. A common full-measure set suffices
for both physical masks and both fresh coins, without a uniform time bound. -/
theorem ae_stopping_cost (μ : Measure Ω) (b : Block) (d : Base E) (P : Ω → Policy E O)
    (scale : ℝ) (hs : 0 ≤ scale) (c : E → ℝ)
    (ht : ∀ i, ∀ᵐ t ∂μ, Halts (P t) (source b d (P t) i).path) :
    ∀ᵐ t ∂μ, ∃ f : Bool, ∀ i r,
      Halts (P t) (replacement b d (P t) i r).path ∧
      answer (P t) (replacement b d (P t) i r).path =
        answer (P t) (source b d (P t) (xor f r)).path ∧
      charge scale c (P t) (replacement b d (P t) i r) ≤
        charge scale c (P t) (source b d (P t) (xor f r)) := by
  filter_upwards [ht false, ht true] with t hf ht'
  obtain ⟨f, h⟩ := priced_coupling b d (P t) scale hs c
  refine ⟨f, ?_⟩
  intro i r
  refine ⟨?_, congrArg (answer (P t)) (h i r).path, (h i r).charge_le _⟩
  rw [(h i r).path]
  cases xor f r
  · exact hf
  · exact ht'


/-! ## Measurability from one assumption on the original policy

Each query to the old policy at a fixed history has countable range and
measurable events. Policies can reuse the same tape at every step.
No measurability of the coupling witness or the replacement is assumed.
-/

structure Observable {α : Type} (f : Ω → α) : Prop where
  small : (Set.range f).Countable
  event : ∀ S : Set α, MeasurableSet {t | f t ∈ S}

variable {α β : Type}

theorem Observable.const (a : α) : Observable (fun _ : Ω => a) := by
  constructor
  · exact (Set.countable_singleton a).mono (by rintro _ ⟨_, rfl⟩; rfl)
  · intro S
    by_cases h : a ∈ S <;> simp [h]

theorem Observable.map {f : Ω → α} (hf : Observable f) (g : α → β) :
    Observable (fun t => g (f t)) := by
  constructor
  · exact (hf.small.image g).mono (by rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩)
  · exact fun S => hf.event (g ⁻¹' S)

theorem Observable.bind {f : Ω → α} (hf : Observable f)
    (g : α → Ω → β) (hg : ∀ a, Observable (g a)) : Observable (fun t => g (f t) t) := by
  constructor
  · refine (hf.small.biUnion (fun a _ => (hg a).small)).mono ?_
    rintro _ ⟨t, rfl⟩
    exact Set.mem_biUnion ⟨t, rfl⟩ ⟨t, rfl⟩
  · intro S
    have eq : {t | g (f t) t ∈ S} =
        ⋃ a ∈ Set.range f, {t | f t ∈ ({a} : Set α)} ∩ {t | g a t ∈ S} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h => ⟨f t, ⟨t, rfl⟩, rfl, h⟩
      · rintro ⟨a, _, ha, h⟩
        rwa [ha]
    rw [eq]
    exact MeasurableSet.biUnion hf.small fun a _ => (hf.event {a}).inter ((hg a).event S)

def RandomPolicy (P : Ω → Policy E O) := ∀ h, Observable (fun t => P t h)

/-- Each finite snapshot contains the decision and the full charged sequence. -/
def Sampled (P : Ω → Policy E O) (R : Ω → Run E) :=
  ∀ n : ℕ, Observable fun t => (P t ((R t).path n), (R t).spent n)

theorem source_sampled (b : Block) (d : Base E) {P : Ω → Policy E O}
    (hp : RandomPolicy P) (i : Bool) : Sampled P (fun t => source b d (P t) i) := by
  have obs (n : ℕ) : Observable (fun t => original b d (P t) i n) := by
    induction n with
    | zero => exact Observable.const []
    | succ n ih =>
      exact ih.bind (fun h t => match P t h with
        | .inl a => (a, read b d i a) :: h
        | .inr _ => h) fun h => (hp h).map fun act => match act with
        | .inl a => (a, read b d i a) :: h
        | .inr _ => h
  intro n
  exact (obs n).bind (fun h t => (P t h, requests h))
    (fun h => (hp h).map fun act => (act, requests h))

theorem replacement_sampled (b : Block) (d : Base E) {P : Ω → Policy E O}
    (hp : RandomPolicy P) (i r : Bool) :
    Sampled P (fun t => replacement b d (P t) i r) := by
  have obs (n : ℕ) : Observable (fun t => simulate b d (P t) r n) := by
    induction n with
    | zero => exact Observable.const initial
    | succ n ih =>
      apply ih.bind (fun s t => tick b (P t) r s (reveal d))
      intro s
      exact (hp s.h).map (fun act => tick b (fun _ => act) r s (reveal d))
  intro n
  simp only [replacement, machine_correct]
  exact (obs n).bind (fun s t => (P t s.h, physical b s.log))
    (fun s => (hp s.h).map fun act => (act, physical b s.log))

variable {P : Ω → Policy E O} {R : Ω → Run E}

theorem Sampled.stop_event (h : Sampled P R) (n : ℕ) :
    MeasurableSet {t | ∃ o, P t ((R t).path n) = .inr o} :=
  (h n).event {a | ∃ o, a.1 = .inr o}

theorem Sampled.halt_event (h : Sampled P R) :
    MeasurableSet {t | Halts (P t) (R t).path} := by
  simp only [Halts, Set.setOf_exists]
  exact MeasurableSet.iUnion fun n => by
    simpa only [Set.setOf_exists] using h.stop_event n

theorem Sampled.terminal (h : Sampled P R) :
    Observable (fun t =>
      (P t ((R t).path (stopTime (P t) (R t).path)),
       (R t).spent (stopTime (P t) (R t).path))) := by
  classical
  have hm : Measurable (fun t => stopTime (P t) (R t).path) :=
    measurable_find (fun t => time_exists (P t) (R t).path)
      (fun n => (h.stop_event n).union h.halt_event.compl)
  have ht : Observable (fun t => stopTime (P t) (R t).path) :=
    ⟨Set.to_countable _, fun S => hm (Set.to_countable S).measurableSet⟩
  exact ht.bind (fun n t => (P t ((R t).path n), (R t).spent n)) h

theorem Sampled.answer_event (h : Sampled P R) (S : Set (Option O)) :
    MeasurableSet {t | answer (P t) (R t).path ∈ S} :=
  h.terminal.event {a | outputOf a.1 ∈ S}

theorem Sampled.charge_measurable (h : Sampled P R) (scale : ℝ) (c : E → ℝ) :
    Measurable fun t => charge scale c (P t) (R t) := by
  classical
  unfold charge
  apply Measurable.ite h.halt_event _ measurable_const
  exact fun S _ => h.terminal.event {a | ENNReal.ofReal (bill scale c a.2) ∈ S}


/-! ## Fair mixing and conditional laws at fixed (x,y,u)

The two integrals are over the same old tape law. Their half-sum
introduces the independent fair coin. All expectations may be infinite.
-/

def fair (v : Bool → ℝ≥0∞) := (v false + v true) / 2

theorem fair_constant (v : ℝ≥0∞) : fair (fun _ => v) = v := by
  change (v + v) * (2 : ℝ≥0∞)⁻¹ = v
  rw [add_mul, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

theorem fair_xor (f : Bool) (v : Bool → ℝ≥0∞) : fair (fun r => v (xor f r)) = fair v := by
  cases f
  · rfl
  · exact congrArg (fun z : ℝ≥0∞ => z / 2) (add_comm (v true) (v false))

/-- Any nonnegative statistic of the entire virtual transcript has
the source's fair-row law, even before averaging over the old tape. -/
theorem fair_path (b : Block) (d : Base E) (p : Policy E O) (i : Bool)
    (test : (ℕ → History E) → ℝ≥0∞) :
    fair (fun r => test (replacement b d p i r).path) =
    fair (fun j => test (source b d p j).path) := by
  obtain ⟨f, hf⟩ := path_coupling b d p
  have eq (r : Bool) : (replacement b d p i r).path = original b d p (xor f r) := by
    funext n
    simp only [replacement, machine_correct, hf]
  simp only [eq]
  exact fair_xor f (fun j => test (source b d p j).path)

/-- Split a fair sum inside the integral without selecting a measurable flip. -/
private theorem sum_integral (μ : Measure Ω) (v : Bool → Ω → ℝ≥0∞)
    (hm : ∀ r, Measurable (v r)) :
    fair (fun r => ∫⁻ t, v r t ∂μ) = (∫⁻ t, v false t + v true t ∂μ) / 2 := by
  rw [lintegral_add_left (hm false)]
  rfl

theorem mean_charge (μ : Measure Ω) (b : Block) (d : Base E) (hp : RandomPolicy P)
    (i : Bool) (scale : ℝ) (hs : 0 ≤ scale) (c : E → ℝ) :
    fair (fun r => ∫⁻ t, charge scale c (P t) (replacement b d (P t) i r) ∂μ) ≤
    fair (fun j => ∫⁻ t, charge scale c (P t) (source b d (P t) j) ∂μ) := by
  rw [sum_integral μ (fun r t => charge scale c (P t) (replacement b d (P t) i r))
        (fun r => (replacement_sampled b d hp i r).charge_measurable scale c),
      sum_integral μ (fun j t => charge scale c (P t) (source b d (P t) j))
        (fun j => (source_sampled b d hp j).charge_measurable scale c)]
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro t
  obtain ⟨f, hf⟩ := priced_coupling b d (P t) scale hs c
  have hle := add_le_add ((hf i false).charge_le (P t)) ((hf i true).charge_le (P t))
  cases f
  · exact hle
  · exact hle.trans_eq (add_comm _ _)

def event (P : Ω → Policy E O) (R : Ω → Run E) (S : Set (Option O)) : Set Ω :=
  {t | answer (P t) (R t).path ∈ S}

private theorem event_sum (μ : Measure Ω) (P : Ω → Policy E O) (R : Bool → Ω → Run E)
    (h : ∀ j, Sampled P (R j)) (S : Set (Option O)) :
    fair (fun j => μ (event P (R j) S)) =
    (∫⁻ t, (event P (R false) S).indicator 1 t +
      (event P (R true) S).indicator 1 t ∂μ) / 2 := by
  have hm (j : Bool) : MeasurableSet (event P (R j) S) := (h j).answer_event S
  rw [lintegral_add_left (measurable_one.indicator (hm false)),
      lintegral_indicator_one (hm false), lintegral_indicator_one (hm true)]
  rfl

/-- For every actual physical mask i, the output law is the half-sum
over the two original rows. The option none also tests nontermination. -/
theorem output_law (μ : Measure Ω) (b : Block) (d : Base E) (hp : RandomPolicy P)
    (i : Bool) (S : Set (Option O)) :
    fair (fun r => μ (event P (fun t => replacement b d (P t) i r) S)) =
    fair (fun j => μ (event P (fun t => source b d (P t) j) S)) := by
  rw [event_sum μ P _ (replacement_sampled b d hp i),
      event_sum μ P _ (source_sampled b d hp)]
  congr 1
  apply lintegral_congr
  intro t
  obtain ⟨f, hf⟩ := path_coupling b d (P t)
  have eq (r : Bool) :
      (event P (fun u => replacement b d (P u) i r) S).indicator (1 : Ω → ℝ≥0∞) t =
      (event P (fun u => source b d (P u) (xor f r)) S).indicator 1 t := by
    have he : (replacement b d (P t) i r).path = (source b d (P t) (xor f r)).path := by
      funext n
      simp only [replacement, source, machine_correct, hf]
    simp only [Set.indicator, event, Set.mem_setOf_eq]
    by_cases hs : answer (P t) (replacement b d (P t) i r).path ∈ S
    · rw [if_pos hs, if_pos (he ▸ hs)]
    · rw [if_neg hs, if_neg (he ▸ hs)]
  rw [eq, eq]
  cases f
  · rfl
  · exact add_comm _ _

theorem row_correctness (μ : Measure Ω) (b : Block) (d : Base E) (hp : RandomPolicy P)
    (i : Bool) (S : Set (Option O)) (q : ℝ≥0∞)
    (hq : ∀ j, μ (event P (fun t => source b d (P t) j) S) = q) :
    fair (fun r => μ (event P (fun t => replacement b d (P t) i r) S)) = q := by
  rw [output_law μ b d hp i S]
  simp only [hq, fair_constant]


/-- Nonnegative prices make the extended-real representation exact. -/
theorem bill_nonneg (scale : ℝ) (hs : 0 ≤ scale) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (xs : List (Ask E)) : 0 ≤ bill scale c xs := by
  unfold bill
  refine add_nonneg (mul_nonneg hs (Nat.cast_nonneg _)) ?_
  apply List.sum_nonneg
  intro v hv
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
  exact hc e

theorem charge_real (scale : ℝ) (hs : 0 ≤ scale) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    (p : Policy E O) (z : Run E) (ht : Halts p z.path) :
    (charge scale c p z).toReal = bill scale c (z.spent (stopTime p z.path)) := by
  rw [charge, if_pos ht, ENNReal.toReal_ofReal (bill_nonneg scale hs c hc _)]

/-- This includes a cut inside a multi-probe packet. The virtual request
being serviced is counted in the source prefix n. -/
theorem Tracks.within_packet {scale : ℝ} {c : E → ℝ} {new old : Run E}
    (h : Tracks scale c new old) (hs : 0 ≤ scale) (hc : ∀ e, 0 ≤ c e)
    (n : ℕ) (xs ys : List (Ask E)) (he : new.spent n = xs ++ ys) :
    bill scale c xs ≤ bill scale c (old.spent n) := by
  apply le_trans _ (h.cost n)
  have add : bill scale c (xs ++ ys) = bill scale c xs + bill scale c ys := by
    simp only [bill, local_append, outside_append, Nat.cast_add, mul_add, List.map_append,
      List.sum_append]
    ac_rfl
  rw [he, add]
  exact le_add_of_nonneg_right (bill_nonneg scale hs c hc ys)

/-! ## A sharper assertion fails

Read W, then T only on a true reply. The output is constant. At i = false
the source pays 8, but the replacement pays 0 or 24 with equal chances.
Thus even rowwise correctness does not force rowwise cost domination.
-/
namespace Boundary

def policy : Policy Empty Unit
  | [] => .inl (.inl .W)
  | [(_, (true, _))] => .inl (.inl .T)
  | _ => .inr ()

def row : Base Empty := ⟨false, false, Empty.elim⟩

def cost (z : Run Empty) := localBill (z.spent (stopTime policy z.path))

private theorem check_run (z : Run Empty) (i : Bool) (k : ℕ)
    (h₀ : z.path 0 = []) (h₁ : z.path 1 = [(.inl .W, (i, none))])
    (h₂ : policy (z.path 2) = .inr ())
    (pay : localBill (z.spent (if i then 2 else 1)) = k) :
    answer policy z.path = some () ∧ cost z = k := by
  have result : stopTime policy z.path = (if i then 2 else 1) ∧
      answer policy z.path = some () := by
    apply exact_stop
    · cases i
      · change policy (z.path 1) = _
        rw [h₁]
        rfl
      · exact h₂
    · intro n hn
      cases i
      · have : n = 0 := by change n < 1 at hn; omega
        rw [this, h₀]
        simp [policy]
      · have : n = 0 ∨ n = 1 := by change n < 2 at hn; omega
        rcases this with rfl | rfl
        · rw [h₀]; simp [policy]
        · rw [h₁]; simp [policy]
  exact ⟨result.2, by rw [cost, result.1]; exact pay⟩

theorem source_example (b : Block) (i : Bool) :
    answer policy (source b row policy i).path = some () ∧
    cost (source b row policy i) = (if i then 24 else 8) := by
  apply check_run _ i <;> cases i <;> rfl

theorem replacement_example (b : Block) (i r : Bool) :
    answer policy (replacement b row policy i r).path = some () ∧
    cost (replacement b row policy i r) = (if r then 24 else 0) := by
  apply check_run _ r <;> simp only [replacement, machine_correct] <;>
    cases b <;> cases r <;> rfl

theorem row_cost_failure (b : Block) :
    2 * cost (source b row policy false) <
    cost (replacement b row policy false false) + cost (replacement b row policy false true) := by
  rw [(source_example b false).2, (replacement_example b false false).2,
    (replacement_example b false true).2]
  decide

end Boundary
end

#print axioms hardware_correct
#print axioms causal_tick
#print axioms next_from_log
#print axioms prefix_invariant
#print axioms machine_correct
#print axioms path_coupling
#print axioms priced_coupling
#print axioms Tracks.within_packet
#print axioms ae_stopping_cost
#print axioms fair_path
#print axioms output_law
#print axioms row_correctness
#print axioms mean_charge
#print axioms charge_real
#print axioms Boundary.row_cost_failure

end ProbeRows
