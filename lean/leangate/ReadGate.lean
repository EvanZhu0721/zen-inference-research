import Lean.Elab.Tactic.Omega

/-!
# What a private read must reveal

A deterministic policy sees a tape and its own previous queries and answers.
It may repeat addresses, change order, branch or stop. The oracle is the sole
input-dependent operation. Runs must be finite on the chosen domain of inputs
and tapes. We impose no common fuel bound and no finiteness on the types.

All probabilities below are integer masses on a list of equally likely tickets.
Repeated tickets represent multiplicity. Divide by the nonzero list length
only when interpreting a result probabilistically.
-/

namespace ReadGate

variable {X R A V Y : Type}

/-- The policy is evaluated with the most recent answer first. -/
inductive Action (A Y : Type) where
  | ask (address : A)
  | done (value : Y)

abbrev Transcript (A V : Type) := List (A × V)

/-- A derivation checks every choice, every answer and the actual final return.
The history argument is reversed. The remaining trace is chronological. -/
inductive Play (policy : Transcript A V → Action A Y) (oracle : A → V) :
    Transcript A V → Transcript A V → Y → Prop where
  | done {h y} (step : policy h = .done y) : Play policy oracle h [] y
  | ask {h a t y} (step : policy h = .ask a)
      (rest : Play policy oracle ((a, oracle a) :: h) t y) :
      Play policy oracle h ((a, oracle a) :: t) y

structure Machine (X R A V Y : Type) where
  oracle : X → A → V
  policy : R → Transcript A V → Action A Y
  trace : X → R → Transcript A V
  out : X → R → Y
  valid : ∀ x r, Play (policy r) (oracle x) [] (trace x r) (out x r)

/-- Record all preceding replies and the first request in S, or the return.
In particular the reply to the first request in S is excluded. -/
def stop (S : A → Bool) : Transcript A V → Y → Transcript A V × Action A Y
  | [], y => ([], .done y)
  | (a,v) :: t, y =>
    if S a then ([], .ask a)
    else ((a,v) :: (stop S t y).1, (stop S t y).2)

def touched (S : A → Bool) (t : Transcript A V) : Bool :=
  t.any fun av => S av.1

theorem Play.common {p : Transcript A V → Action A Y} {f g : A → V}
    {h t u : Transcript A V} {y z : Y} (S : A → Bool)
    (same : ∀ a, S a = false → f a = g a)
    (left : Play p f h t y) (right : Play p g h u z) :
    stop S t y = stop S u z := by
  induction left generalizing u z with
  | done step =>
    cases right with
    | done other => rw [step] at other; cases other; rfl
    | ask other _ => rw [step] at other; cases other
  | @ask h a t y step _ ih =>
    cases right with
    | done other => rw [step] at other; cases other
    | ask other rest =>
      rw [step] at other
      cases other
      cases ha : S a with
      | true => simp [stop, ha]
      | false =>
        rw [← same a ha] at rest
        simp [stop, ha, same a ha, ih rest]

theorem stop_flag (S : A → Bool) (t : Transcript A V) (y : Y) :
    (match (stop S t y).2 with | .ask _ => true | .done _ => false) = touched S t := by
  induction t with
  | nil => rfl
  | cons av t ih =>
    rcases av with ⟨a, v⟩
    cases ha : S a with
    | true => simp [stop, ha, touched]
    | false => simpa [stop, ha, touched] using ih

theorem stop_miss (S : A → Bool) (t : Transcript A V) (y : Y)
    (miss : touched S t = false) : stop S t y = (t, .done y) := by
  induction t with
  | nil => rfl
  | cons av t ih =>
    rcases av with ⟨a, v⟩
    cases ha : S a with
    | true => simp [touched, ha] at miss
    | false =>
      have ht : touched S t = false := by simpa [touched, ha] using miss
      simp [stop, ha, ih ht]

namespace Machine

variable (M : Machine X R A V Y) {x z : X} {S : A → Bool}

def agrees (S : A → Bool) (x z : X) : Prop :=
  ∀ a, S a = false → M.oracle x a = M.oracle z a

def hit (S : A → Bool) (x : X) (r : R) : Bool := touched S (M.trace x r)

theorem first (same : M.agrees S x z) (r : R) :
    stop S (M.trace x r) (M.out x r) = stop S (M.trace z r) (M.out z r) :=
  Play.common S same (M.valid x r) (M.valid z r)

theorem hit_eq (same : M.agrees S x z) (r : R) :
    M.hit S x r = M.hit S z r := by
  unfold hit
  rw [← stop_flag S _ (M.out x r), ← stop_flag S _ (M.out z r), M.first same r]

theorem replay (same : M.agrees S x z) {r : R} (miss : M.hit S x r = false) :
    M.trace x r = M.trace z r ∧ M.out x r = M.out z r := by
  have h := M.first same r
  rw [stop_miss _ _ _ miss, stop_miss _ _ _ ((M.hit_eq same r).symm.trans miss)] at h
  simpa using h

end Machine

/-! ## Finite counting and output laws -/

def total {α : Type} (xs : List α) (w : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | a :: rest => w a + total rest w

def bit (b : Bool) : Nat := if b then 1 else 0

section Sums
variable {α β : Type} {xs : List α} {f g : α → Nat}

theorem total_mono (h : ∀ a, a ∈ xs → f a ≤ g a) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (List.mem_cons_self _ _))
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

theorem total_congr (h : ∀ a, a ∈ xs → f a = g a) : total xs f = total xs g :=
  Nat.le_antisymm (total_mono fun a ha => by rw [h a ha]; exact Nat.le_refl _)
    (total_mono fun a ha => by rw [h a ha]; exact Nat.le_refl _)

@[simp] theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp [total, *]

@[simp] theorem total_one (xs : List α) : total xs (fun _ => 1) = xs.length := by
  induction xs <;> simp [total, *, Nat.add_comm]

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total, ih]; omega

theorem total_scale (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun a => c * f a) = c * total xs f := by
  induction xs <;> simp [total, *, Nat.mul_add]

theorem total_append (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs <;> simp [total, *, Nat.add_assoc]

theorem total_replicate (n : Nat) (a : α) (f : α → Nat) :
    total (List.replicate n a) f = n * f a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [List.replicate_succ, total, ih, Nat.succ_mul, Nat.add_comm]

theorem exchange (xs : List α) (ys : List β) (w : α → β → Nat) :
    total xs (fun a => total ys (w a)) = total ys (fun b => total xs (fun a => w a b)) := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total, ih, total_add]

end Sums

section Laws
variable [DecidableEq Y]

/-- List each observed value once, even when many tapes produce it. -/
def keys : List Y → List Y
  | [] => []
  | a :: t => if a ∈ t then keys t else a :: keys t

theorem sum_keys (ys : List Y) (y : Y) (n : Nat) :
    total (keys ys) (fun z => if y = z then n else 0) = if y ∈ ys then n else 0 := by
  induction ys with
  | nil => simp [keys, total]
  | cons a t ih =>
    by_cases ha : a ∈ t <;> by_cases h : y = a
    · subst y; simp [keys, ha, ih]
    · simp [keys, ha, ih, h]
    · subst y; simp [keys, ha, total, ih]
    · simp [keys, ha, total, ih, h]

def Covers (ts : List R) (f : R → Y) (ys : List Y) : Prop :=
  ∀ r, r ∈ ts → f r ∈ ys

def fiber (ts : List R) (f : R → Y) (w : R → Nat) (y : Y) : Nat :=
  total ts fun r => if f r = y then w r else 0

def mass (ts : List R) (f : R → Y) (y : Y) : Nat :=
  fiber ts f (fun _ => 1) y

theorem partition {ts : List R} {f : R → Y} {ys : List Y}
    (cov : Covers ts f ys) (w : R → Nat) :
    total (keys ys) (fiber ts f w) = total ts w := by
  unfold fiber
  rw [exchange]
  exact total_congr fun r hr => by rw [sum_keys, if_pos (cov r hr)]

theorem normalize {ts : List R} {f : R → Y} {ys : List Y} (cov : Covers ts f ys) :
    total (keys ys) (mass ts f) = ts.length := by
  unfold mass
  rw [partition cov, total_one]

def values (ts : List R) (f g : R → Y) := ts.map f ++ ts.map g

theorem covers_left (ts : List R) (f g : R → Y) : Covers ts f (values ts f g) :=
  fun r hr => List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, hr, rfl⟩))

theorem covers_right (ts : List R) (f g : R → Y) : Covers ts g (values ts f g) :=
  fun r hr => List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r, hr, rfl⟩))

def gap (p q : Nat) := (p - q) + (q - p)

/-- Total variation in ticket units. Subtraction of naturals takes the positive part. -/
def tv (ts : List R) (f g : R → Y) : Nat :=
  total (keys (values ts f g)) fun y => mass ts f y - mass ts g y

theorem tv_twice (ts : List R) (f g : R → Y) :
    2 * tv ts f g =
      total (keys (values ts f g)) (fun y => gap (mass ts f y) (mass ts g y)) := by
  have h := total_congr (xs := keys (values ts f g))
    (f := fun y => 2 * (mass ts f y - mass ts g y) + mass ts g y)
    (g := fun y => gap (mass ts f y) (mass ts g y) + mass ts f y)
    (fun y _ => by simp only [gap]; omega)
  rw [total_add, total_add, total_scale, normalize (covers_right ts f g),
    normalize (covers_left ts f g)] at h
  exact Nat.add_right_cancel h

end Laws

/-! ## The same tape, the returned path and the target law -/

namespace Machine
variable (M : Machine X R A V Y) {x z : X} {S : A → Bool}

def reads (ts : List R) (S : A → Bool) (x : X) : Nat :=
  total ts fun r => bit (M.hit S x r)

theorem reads_eq (ts : List R) (same : M.agrees S x z) :
    M.reads ts S x = M.reads ts S z :=
  total_congr fun r _ => by rw [M.hit_eq same]

/-- A prescribed delivery on each ticket forces a read on every differing
ticket. Correctness is only required on the tickets actually used. -/
theorem prescribed (ts : List R) (same : M.agrees S x z)
    (f g : R → Y) (hx : ∀ r, r ∈ ts → M.out x r = f r)
    (hz : ∀ r, r ∈ ts → M.out z r = g r)
    (r : R) (hr : r ∈ ts) (different : f r ≠ g r) : M.hit S x r = true := by
  cases h : M.hit S x r with
  | true => rfl
  | false =>
    exact False.elim (different ((hx r hr).symm.trans ((M.replay same h).2.trans (hz r hr))))

variable [DecidableEq Y]

def mismatches (ts : List R) (f g : R → Y) : Nat :=
  total ts fun r => if f r = g r then 0 else 1

theorem seed_bound (ts : List R) (same : M.agrees S x z)
    (f g : R → Y) (hx : ∀ r, r ∈ ts → M.out x r = f r)
    (hz : ∀ r, r ∈ ts → M.out z r = g r) :
    mismatches ts f g ≤ M.reads ts S x := by
  apply total_mono
  intro r hr
  by_cases h : f r = g r
  · simp [h]
  · simp [h, M.prescribed ts same f g hx hz r hr h, bit]

/-- A completion can lose only mass that was paid for on the actual input. -/
theorem paid_mass (ts : List R) (same : M.agrees S x z) (y : Y) :
    mass ts (M.out x) y - mass ts (M.out z) y ≤
      fiber ts (M.out x) (fun r => bit (M.hit S x r)) y := by
  apply Nat.sub_le_iff_le_add'.mpr
  unfold mass fiber
  rw [← total_add]
  apply total_mono
  intro r _
  cases h : M.hit S x r with
  | false => simp [bit, h, (M.replay same h).2]
  | true =>
    by_cases e : M.out x r = y <;> simp [bit, h, e] <;> omega

/-- The completion can be chosen separately for each output. The cover need
only include the actual support. No optimum or minimum is assumed. -/
theorem completion (ts : List R) (alt : Y → X)
    (same : ∀ y, M.agrees S x (alt y)) {ys : List Y} (cov : Covers ts (M.out x) ys) :
    total (keys ys) (fun y => mass ts (M.out x) y - mass ts (M.out (alt y)) y) ≤
      M.reads ts S x := by
  unfold reads
  rw [← partition cov]
  exact total_mono fun y _ => M.paid_mass ts (same y) y

theorem tv_bound (ts : List R) (same : M.agrees S x z) :
    tv ts (M.out x) (M.out z) ≤ M.reads ts S x :=
  M.completion ts (fun _ => z) (fun _ => same) (covers_left ts (M.out x) (M.out z))

/-- Compare two arbitrary completions and charge on a third input, all
sharing the same answers outside S. -/
theorem pair_bound (ts : List R) {u : X}
    (left : M.agrees S x u) (right : M.agrees S x z) :
    tv ts (M.out u) (M.out z) ≤ M.reads ts S x := by
  rw [M.reads_eq ts left]
  exact M.tv_bound ts fun a ha => (left a ha).symm.trans (right a ha)

end Machine

/-! ## Paying for distinct transactions -/

section Packing
variable {I : Type} [DecidableEq A]

def addresses (t : Transcript A V) := t.map Prod.fst

/-- A second read of the same address costs nothing. -/
def cost (price : A → Nat) (t : Transcript A V) :=
  total (keys (addresses t)) price

theorem cost_unit (t : Transcript A V) :
    cost (fun _ => 1) t = (keys (addresses t)).length :=
  total_one _

theorem hit_charge (S : A → Bool) (w : Nat) (t : Transcript A V) :
    w * bit (touched S t) ≤
      total (keys (addresses t)) (fun a => if S a then w else 0) := by
  cases h : touched S t with
  | false => simp [bit]
  | true =>
    obtain ⟨av, hav, hs⟩ := List.any_eq_true.mp h
    have mem : av.1 ∈ addresses t := List.mem_map.mpr ⟨av, hav, rfl⟩
    have e := sum_keys (addresses t) av.1 w
    rw [if_pos mem] at e
    simp only [bit, if_true, Nat.mul_one]
    apply Nat.le_trans (Nat.le_of_eq e.symm)
    apply total_mono
    intro a _
    by_cases ha : av.1 = a
    · subst a; simp [hs]
    · simp [ha]

/-- A transaction may serve several tests. Allocate only as much weight
to those tests as its price allows. The condition is static, per address. -/
theorem pack_trace (tests : List I) (S : I → A → Bool)
    (w : I → Nat) (price : A → Nat)
    (budget : ∀ a, total tests (fun i => if S i a then w i else 0) ≤ price a)
    (t : Transcript A V) :
    total tests (fun i => w i * bit (touched (S i) t)) ≤ cost price t := by
  apply Nat.le_trans (total_mono fun i _ => hit_charge (S i) (w i) t)
  rw [exchange]
  exact total_mono fun a _ => budget a

namespace Machine

variable (M : Machine X R A V Y)

def expense (ts : List R) (price : A → Nat) (x : X) :=
  total ts fun r => cost price (M.trace x r)

theorem pack (ts : List R) (x : X) (tests : List I) (S : I → A → Bool)
    (w : I → Nat) (price : A → Nat)
    (budget : ∀ a, total tests (fun i => if S i a then w i else 0) ≤ price a) :
    total tests (fun i => w i * M.reads ts (S i) x) ≤ M.expense ts price x := by
  have h := total_mono (xs := ts)
    (fun r _ => pack_trace tests S w price budget (M.trace x r))
  rw [exchange] at h
  simp only [total_scale] at h
  exact h

variable [DecidableEq Y]

theorem packed_tv (ts : List R) (x : X) (tests : List I) (S : I → A → Bool)
    (w : I → Nat) (price : A → Nat) (u z : I → X)
    (left : ∀ i, M.agrees (S i) x (u i)) (right : ∀ i, M.agrees (S i) x (z i))
    (budget : ∀ a, total tests (fun i => if S i a then w i else 0) ≤ price a) :
    total tests (fun i => w i * tv ts (M.out (u i)) (M.out (z i))) ≤
      M.expense ts price x :=
  Nat.le_trans (total_mono fun i _ =>
    Nat.mul_le_mul_left (w i) (M.pair_bound ts (left i) (right i)))
    (M.pack ts x tests S w price budget)

def single (a b : A) : Bool := decide (b = a)

/-- Each tested address may have its own pair of completions. All charges
are made on the same input x, even when x is neither member of the pair. -/
theorem additive (ts : List R) (x : X) (as : List A) (price : A → Nat)
    (u z : A → X) (left : ∀ a, M.agrees (single a) x (u a))
    (right : ∀ a, M.agrees (single a) x (z a)) :
    total (keys as) (fun a => price a * tv ts (M.out (u a)) (M.out (z a))) ≤
      M.expense ts price x := by
  apply M.packed_tv ts x (keys as) single price price u z left right
  intro a
  have h := total_congr (xs := keys as)
    (f := fun b => if single b a then price b else 0)
    (g := fun b => if a = b then price a else 0)
    (by intro b _; by_cases e : a = b <;> simp [single, e])
  rw [h, sum_keys]
  split <;> simp

theorem distinct (ts : List R) (x : X) (as : List A)
    (u z : A → X) (left : ∀ a, M.agrees (single a) x (u a))
    (right : ∀ a, M.agrees (single a) x (z a)) :
    total (keys as) (fun a => tv ts (M.out (u a)) (M.out (z a))) ≤
      total ts (fun r => (keys (addresses (M.trace x r))).length) := by
  simpa only [expense, cost_unit, Nat.one_mul] using
    M.additive ts x as (fun _ => 1) u z left right

end Machine
end Packing

/-! ## Interaction across several regions

Think of two lists of inputs as the even and odd corners of a cube. For
each region separately we can match the lists by changing only that region.
A tape missing any region then contributes equally on the two sides. The
matching need not be the same for different regions.
-/

namespace Machine
variable (M : Machine X R A V Y) {p q : List X} {S : A → Bool}

/-- A list of paired inputs with prescribed marginals, including multiplicity.
The projection equalities concern only input lists and do not involve runs. -/
def Matched (p q : List X) (S : A → Bool) : Prop :=
  ∃ pairs : List (X × X),
    (∀ e, e ∈ pairs → M.agrees S e.1 e.2) ∧
    (∀ w : X → Nat, total pairs (fun e => w e.1) = total p w) ∧
    (∀ w : X → Nat, total pairs (fun e => w e.2) = total q w)

def allHit (tests : List (A → Bool)) (t : Transcript A V) : Bool :=
  tests.all fun s => touched s t

def joint (ts : List R) (tests : List (A → Bool)) (x : X) : Nat :=
  total ts fun r => bit (allHit tests (M.trace x r))

/-- Among runs missing S, *every* function of the transcript and return
has identical mass on the paired lists, even at a fixed tape. -/
theorem missed_one (matchS : M.Matched p q S) (r : R)
    (w : Transcript A V → Y → Nat) :
    total p (fun x => if M.hit S x r then 0 else w (M.trace x r) (M.out x r)) =
    total q (fun x => if M.hit S x r then 0 else w (M.trace x r) (M.out x r)) := by
  obtain ⟨pairs, agree, left, right⟩ := matchS
  rw [← left, ← right]
  apply total_congr
  intro e he
  have same := agree e he
  rw [← M.hit_eq same r]
  cases h : M.hit S e.1 r with
  | true => rfl
  | false => rw [(M.replay same h).1, (M.replay same h).2]

/-- Split at the first missed region in list order. Earlier hit conditions
are themselves functions of the unchanged transcript. -/
theorem missed_any (tests : List (A → Bool))
    (matchesAll : ∀ s, s ∈ tests → M.Matched p q s) (r : R)
    (w : Transcript A V → Y → Nat) :
    total p (fun x => if allHit tests (M.trace x r) then 0 else w (M.trace x r) (M.out x r)) =
    total q (fun x => if allHit tests (M.trace x r) then 0 else w (M.trace x r) (M.out x r)) := by
  induction tests generalizing w with
  | nil => simp [allHit]
  | cons s rest ih =>
    let keep := fun (t : Transcript A V) (y : Y) => if touched s t then w t y else 0
    have splitMiss (xs : List X) :
        total xs (fun x => if allHit (s :: rest) (M.trace x r) then 0
          else w (M.trace x r) (M.out x r)) =
        total xs (fun x => if M.hit s x r then 0 else w (M.trace x r) (M.out x r)) +
        total xs (fun x => if allHit rest (M.trace x r) then 0
          else keep (M.trace x r) (M.out x r)) := by
      rw [← total_add]
      apply total_congr
      intro x _
      cases h : touched s (M.trace x r) <;> simp [allHit, hit, h, keep]
    rw [splitMiss, splitMiss, M.missed_one (matchesAll s (List.mem_cons_self _ _)) r w,
      ih (fun t ht => matchesAll t (List.mem_cons_of_mem s ht)) keep]

variable [DecidableEq Y]

def side (ts : List R) (xs : List X) (y : Y) : Nat :=
  total xs fun x => mass ts (M.out x) y

def jointSide (ts : List R) (tests : List (A → Bool)) (xs : List X) (y : Y) : Nat :=
  total xs fun x => fiber ts (M.out x) (fun r => bit (allHit tests (M.trace x r))) y

theorem side_split (ts : List R) (tests : List (A → Bool)) (xs : List X) (y : Y) :
    M.side ts xs y = M.jointSide ts tests xs y + total ts (fun r => total xs
      (fun x => if allHit tests (M.trace x r) then 0 else if M.out x r = y then 1 else 0)) := by
  unfold side jointSide mass fiber
  rw [exchange ts, ← total_add]
  apply total_congr
  intro x _
  rw [← total_add]
  apply total_congr
  intro r _
  cases h : allHit tests (M.trace x r) <;> simp [bit, h]

theorem interaction_atom (ts : List R) (tests : List (A → Bool))
    (matchesAll : ∀ s, s ∈ tests → M.Matched p q s) (y : Y) :
    gap (M.side ts p y) (M.side ts q y) ≤
      M.jointSide ts tests p y + M.jointSide ts tests q y := by
  have h := total_congr (xs := ts)
    (fun r _ => M.missed_any tests matchesAll r (fun _ z => if z = y then 1 else 0))
  rw [M.side_split ts tests p, M.side_split ts tests q, h]
  unfold gap
  omega

theorem jointSide_le (ts : List R) (tests : List (A → Bool)) (xs : List X) (ys : List Y) :
    total (keys ys) (M.jointSide ts tests xs) ≤ total xs (M.joint ts tests) := by
  unfold jointSide fiber joint
  rw [exchange]
  apply total_mono
  intro x _
  rw [exchange]
  apply total_mono
  intro r _
  rw [sum_keys]
  split <;> simp

/-- Full L1 contrast, with no factor of two on the right. Divide by the
number of input tickets on both sides combined and the number of tapes.
Any list of tested outputs suffices, including a strict subset. -/
theorem interaction (ts : List R) (tests : List (A → Bool))
    (matchesAll : ∀ s, s ∈ tests → M.Matched p q s) (ys : List Y) :
    total (keys ys) (fun y => gap (M.side ts p y) (M.side ts q y)) ≤
      total p (M.joint ts tests) + total q (M.joint ts tests) := by
  apply Nat.le_trans (total_mono fun y _ => M.interaction_atom ts tests matchesAll y)
  rw [total_add]
  exact Nat.add_le_add (M.jointSide_le ts tests p ys) (M.jointSide_le ts tests q ys)

/-- The rectangle p = [00,11], q = [10,01]. Regions can contain many
addresses. A repeated address in both regions counts for both hits. -/
theorem rectangle (ts : List R) (ys : List Y) (s t : A → Bool)
    (a b c d : X) (ab : M.agrees s a b) (dc : M.agrees s d c)
    (ac : M.agrees t a c) (db : M.agrees t d b) :
    total (keys ys) (fun y => gap (M.side ts [a,d] y) (M.side ts [b,c] y)) ≤
      total [a,d] (M.joint ts [s,t]) + total [b,c] (M.joint ts [s,t]) := by
  apply M.interaction
  intro u hu
  simp at hu
  rcases hu with h | h
  · subst u
    refine ⟨[(a,b), (d,c)], ?_, fun _ => rfl, fun _ => rfl⟩
    intro e he
    simp at he
    rcases he with rfl | rfl
    · exact ab
    · exact dc
  · subst u
    refine ⟨[(a,c), (d,b)], ?_, fun _ => rfl, ?_⟩
    · intro e he
      simp at he
      rcases he with rfl | rfl
      · exact ac
      · exact db
    · intro w; simp [total, Nat.add_comm]

end Machine

/-! ## A strict gap for summing singleton bounds

Two hidden bits form a corner of a square. Give each output b tickets
and each *different* corner m extra tickets. Distinct laws have TV m
in count units. The optimal cost is 4m per input in the worst case,
twice the sum of the singleton bounds, even for strictly positive laws.
-/

namespace Square

open Machine

abbrev Point := Bool × Bool

def corners : List Point := [(false,false), (true,true), (true,false), (false,true)]

def coord (x : Point) (a : Bool) := if a then x.2 else x.1

def demand (b m : Nat) (x y : Point) := b + if x = y then 0 else m

abbrev Sampler (R : Type) := Machine Point R Bool Bool Point

def Correct (M : Sampler R) (ts : List R) (b m : Nat) :=
  ∀ x y, mass ts (M.out x) y = demand b m x y

def Layout (M : Sampler R) := ∀ x a, M.oracle x a = coord x a

variable {M : Sampler R} {ts : List R} {b m : Nat}

theorem everywhere (y : Point) : y ∈ corners := by
  rcases y with ⟨_|_, _|_⟩ <;> decide

theorem tickets (law : Correct M ts b m) : ts.length = 4 * b + 3 * m := by
  unfold Correct at law
  have cov : Covers ts (M.out (false,false)) corners := fun _ _ => everywhere _
  have h := normalize cov
  rw [show keys corners = corners from rfl] at h
  simp [corners, total, law, demand] at h
  omega

theorem pair_tv (law : Correct M ts b m) {x z : Point} (ne : x ≠ z) :
    tv ts (M.out x) (M.out z) = m := by
  let ys := values ts (M.out x) (M.out z)
  have delta : ∀ y, mass ts (M.out x) y - mass ts (M.out z) y =
      if z = y then m else 0 := by
    intro y
    rw [law, law]
    by_cases e : z = y
    · subst y; simp [demand, ne]; omega
    · by_cases h : x = y <;> simp [demand, h, e] <;> omega
  unfold tv
  rw [total_congr (fun y _ => delta y), sum_keys]
  by_cases mem : z ∈ ys
  · exact if_pos mem
  · rw [if_neg mem]
    have hzero : mass ts (M.out x) z = 0 := by
      unfold mass fiber
      rw [← total_zero ts]
      apply total_congr
      intro r hr
      have h : M.out x r ≠ z :=
        fun e => mem (e ▸ covers_left ts (M.out x) (M.out z) r hr)
      simp [h]
    rw [law] at hzero
    simp [demand, ne] at hzero
    omega

theorem one_needed (law : Correct M ts b m) (x : Point) :
    3 * m ≤ M.reads ts (fun _ => true) x := by
  have cov : Covers ts (M.out x) corners := fun _ _ => everywhere _
  have h := M.completion ts (fun y => y) (S := fun _ => true)
    (x := x) (by intro y a ha; cases ha) cov
  unfold Correct at law
  rw [show keys corners = corners from rfl] at h
  rcases x with ⟨_|_, _|_⟩ <;> simp [corners, total, law, demand] at h <;> omega

def regions : List (Bool → Bool) := [single false, single true]

theorem both_needed (layout : Layout M) (law : Correct M ts b m) :
    4 * m ≤ total corners (M.joint ts regions) := by
  unfold Correct at law
  unfold Layout at layout
  have h := M.rectangle ts corners (single false) (single true)
    (false,false) (true,false) (false,true) (true,true)
    (by intro a ha; cases a <;> simp [single, layout, coord] at ha ⊢)
    (by intro a ha; cases a <;> simp [single, layout, coord] at ha ⊢)
    (by intro a ha; cases a <;> simp [single, layout, coord] at ha ⊢)
    (by intro a ha; cases a <;> simp [single, layout, coord] at ha ⊢)
  rw [show keys corners = corners from rfl] at h
  simp [corners, side, total, law, demand, gap] at h
  simp only [corners, total, regions]
  omega

theorem charge (t : Transcript Bool Bool) :
    bit (touched (fun _ => true) t) + bit (allHit regions t) ≤ cost (fun _ => 1) t := by
  have h := pack_trace [false,true] single (fun _ => 1) (fun _ => 1)
    (by intro a; cases a <;> decide) t
  apply Nat.le_trans _ h
  cases t with
  | nil => decide
  | cons av t =>
    rcases av with ⟨_|_, v⟩ <;>
      simp [regions, allHit, touched, single, total, bit, Nat.add_comm]

/-- At least 16m distinct reads over 4 inputs and 4b+3m tickets per input. -/
theorem lower (layout : Layout M) (law : Correct M ts b m) :
    16 * m ≤ total corners (M.expense ts (fun _ => 1)) := by
  have bound (x : Point) : 3 * m + M.joint ts regions x ≤ M.expense ts (fun _ => 1) x := by
    have h := total_mono (xs := ts) (fun r _ => charge (M.trace x r))
    rw [total_add] at h
    exact Nat.le_trans (Nat.add_le_add_right (one_needed law x) _) h
  apply Nat.le_trans _ (total_mono fun x _ => bound x)
  rw [total_add]
  have h := both_needed layout law
  change 3 * m + (3 * m + (3 * m + (3 * m + 0))) + total corners (M.joint ts regions) ≥ _
  omega

theorem worst (layout : Layout M) (law : Correct M ts b m) :
    ∃ x, 4 * m ≤ M.expense ts (fun _ => 1) x := by
  have h := lower layout law
  simp only [corners, total] at h
  let high := fun x => 4 * m ≤ M.expense ts (fun _ => 1) x
  by_cases h₁ : high (false,false)
  · exact ⟨_, h₁⟩
  by_cases h₂ : high (true,true)
  · exact ⟨_, h₂⟩
  by_cases h₃ : high (true,false)
  · exact ⟨_, h₃⟩
  refine ⟨(false,true), ?_⟩
  simp only [high] at h₁ h₂ h₃
  omega

def flipFirst (x : Point) : Point := (!x.1, x.2)
def flipSecond (x : Point) : Point := (x.1, !x.2)

/-- Even the two feasible single-coordinate tests at one input can
underestimate the cost by a factor of two. The witness below attains it. -/
theorem strict (layout : Layout M) (law : Correct M ts b m) (pos : 0 < m) :
    ∃ x, M.agrees (single false) x (flipFirst x) ∧
         M.agrees (single true) x (flipSecond x) ∧
         tv ts (M.out x) (M.out (flipFirst x)) +
           tv ts (M.out x) (M.out (flipSecond x)) = 2 * m ∧
         2 * m < 4 * m ∧ 4 * m ≤ M.expense ts (fun _ => 1) x := by
  obtain ⟨x, heavy⟩ := worst layout law
  refine ⟨x, ?_, ?_, ?_, by omega, heavy⟩
  · intro a ha
    rw [layout, layout]
    cases a <;> simp [single, coord, flipFirst] at ha ⊢
  · intro a ha
    rw [layout, layout]
    cases a <;> simp [single, coord, flipSecond] at ha ⊢
  · have h₁ : x ≠ flipFirst x := by rcases x with ⟨_|_, _|_⟩ <;> decide
    have h₂ : x ≠ flipSecond x := by rcases x with ⟨_|_, _|_⟩ <;> decide
    rw [pair_tv law h₁, pair_tv law h₂]
    omega

inductive Coin where
  | free (y : Point)
  | first
  | second
  | both

def freeCoins : List Coin := corners.map Coin.free
def paidCoins : List Coin := [.first, .second, .both]

/-- The first read alone selects an off-diagonal corner. The second
alone selects a diagonal corner. Both avoid the input and cannot collide.
The two-read branch returns the unique remaining eligible corner. -/
def witness : Sampler Coin where
  oracle := coord
  policy
    | .free y, _ => .done y
    | .first, [] => .ask false
    | .second, [] => .ask true
    | .both, [] => .ask false
    | .first, (_,a) :: _ => .done (!a,a)
    | .second, (_,c) :: _ => .done (!c,!c)
    | .both, [_] => .ask true
    | .both, (_,c) :: (_,a) :: _ => .done (if a = c then (a,!c) else (!a,c))
  trace x
    | .free _ => []
    | .first => [(false,x.1)]
    | .second => [(true,x.2)]
    | .both => [(false,x.1),(true,x.2)]
  out x
    | .free y => y
    | .first => (!x.1,x.1)
    | .second => (!x.2,!x.2)
    | .both => if x.1 = x.2 then (x.1,!x.2) else (!x.1,x.2)
  valid := by
    intro x r
    cases r with
    | free _ => exact .done rfl
    | first => exact .ask rfl (.done rfl)
    | second => exact .ask rfl (.done rfl)
    | both => exact .ask rfl (.ask rfl (.done rfl))

def repeats (xs : List Coin) : Nat → List Coin
  | 0 => []
  | n+1 => xs ++ repeats xs n

def pool (b m : Nat) := repeats freeCoins b ++ repeats paidCoins m

theorem pool_sum (b m : Nat) (f : Coin → Nat) :
    total (pool b m) f = b * total freeCoins f + m * total paidCoins f := by
  have h (xs : List Coin) (n : Nat) : total (repeats xs n) f = n * total xs f := by
    induction n with
    | zero => simp [repeats, total]
    | succ n ih => simp [repeats, total_append, ih, Nat.succ_mul, Nat.add_comm]
  rw [pool, total_append, h, h]

theorem achieved (b m : Nat) : Layout witness ∧ Correct witness (pool b m) b m ∧
    ∀ x, witness.expense (pool b m) (fun _ => 1) x = 4 * m := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro x y
    have base : mass freeCoins (witness.out x) y = 1 := by
      rcases y with ⟨_|_, _|_⟩ <;> rfl
    have extra : mass paidCoins (witness.out x) y = if x = y then 0 else 1 := by
      rcases x with ⟨_|_, _|_⟩ <;> rcases y with ⟨_|_, _|_⟩ <;> decide
    unfold mass fiber at *
    rw [pool_sum, base, extra]
    by_cases h : x = y <;> simp [demand, h]
  · intro x
    have base : witness.expense freeCoins (fun _ => 1) x = 0 := rfl
    have extra : witness.expense paidCoins (fun _ => 1) x = 4 := by
      rcases x with ⟨_|_, _|_⟩ <;> decide
    unfold expense at *
    rw [pool_sum, base, extra]
    simp [Nat.mul_comm]


end Square

/-! ## Page thresholds (the counting step of Tiles, equation 12)

A transaction belongs to one page. Returning an item from a page need
not imply reading that page. We deduct the possible cost of these pages
once per delivered item, including duplicates in the length allowance.
-/

namespace Tiles
variable {P : Type} [DecidableEq P] [DecidableEq A]

def countPage {B : Type} (owner : B → P) (xs : List B) (g : P) :=
  total xs (fun a => if owner a = g then 1 else 0)

theorem count_le {B : Type} (owner : B → P) (xs : List B) (pages : List P) :
    total (keys pages) (countPage owner xs) ≤ xs.length := by
  unfold countPage
  rw [exchange, ← total_one xs]
  apply total_mono
  intro a _
  rw [sum_keys]
  split <;> simp

theorem key_length (ys : List P) : (keys ys).length ≤ ys.length := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons a ys ih =>
    by_cases ha : a ∈ ys <;> simp [keys, ha] <;> omega

def queries (owner : A → P) (t : Transcript A V) (g : P) :=
  countPage owner (keys (addresses t)) g

/-- The paper uses Q ≤ m, including equality. -/
def miss (owner : A → P) (m : P → Nat) (t : Transcript A V) (out : List P) (g : P) :=
  if queries owner t g ≤ m g ∧ g ∉ out then 1 else 0

theorem per_page (owner : A → P) (m : P → Nat) (cap : Nat) (g : P)
    (hm : m g ≤ cap) (t : Transcript A V) (out : List P) :
    m g ≤ queries owner t g + cap * countPage id (keys out) g +
      m g * miss owner m t out g := by
  have h : countPage id (keys out) g = if g ∈ out then 1 else 0 := by
    simpa [countPage, eq_comm] using sum_keys out g 1
  rw [h]
  by_cases e : g ∈ out
  · simp [miss, e]; omega
  · by_cases q : queries owner t g ≤ m g <;> simp [miss, e, q] <;> omega

/-- Any finite list of (input,tape) pairs. To represent independent coins
under a reference table law use the product list. No shifted law or softmax
hypothesis enters this deterministic accounting inequality. -/
theorem thresholds (M : Machine X R A V Y) (worlds : List (X × R))
    (owner : A → P) (returned : Y → List P) (pages : List P)
    (m : P → Nat) (cap H : Nat) (hm : ∀ g, m g ≤ cap)
    (len : ∀ y, (returned y).length ≤ H) :
    total (keys pages) (fun g => m g * (worlds.length - total worlds (fun e =>
      miss owner m (M.trace e.1 e.2) (returned (M.out e.1 e.2)) g))) ≤
    total worlds (fun e => cost (fun _ => 1) (M.trace e.1 e.2)) +
      worlds.length * (cap * H) := by
  let tr := fun e : X × R => M.trace e.1 e.2
  let ret := fun e : X × R => returned (M.out e.1 e.2)
  let charge := fun g e => queries owner (tr e) g + cap * countPage id (keys (ret e)) g
  have localBound (g : P) :
      m g * (worlds.length - total worlds (fun e => miss owner m (tr e) (ret e) g)) ≤
        total worlds (charge g) := by
    have h := total_mono (xs := worlds) (fun e _ =>
      per_page owner m cap g (hm g) (tr e) (ret e))
    rw [total_add, total_scale] at h
    have constant : total worlds (fun _ => m g) = m g * worlds.length := by
      simpa using total_scale worlds (m g) (fun _ => 1)
    rw [constant] at h
    rw [Nat.mul_sub_left_distrib]
    exact Nat.sub_le_iff_le_add.mpr h
  apply Nat.le_trans (total_mono fun g _ => localBound g)
  rw [exchange]
  have constant : worlds.length * (cap * H) = total worlds (fun _ => cap * H) := by
    rw [Nat.mul_comm]
    simpa using (total_scale worlds (cap * H) (fun _ => 1)).symm
  rw [constant, ← total_add]
  apply total_mono
  intro e _
  simp only [charge]
  rw [total_add, total_scale, cost_unit]
  exact Nat.add_le_add (count_le owner _ pages) (Nat.mul_le_mul_left cap
    (Nat.le_trans (count_le id _ pages) (Nat.le_trans (key_length _) (len _))))

end Tiles

/-! ## Sharpness for a single private bit -/

namespace Binary

open Machine

/-- On a prescribed tape, compute the two possible returns for free.
There is one unknown bit at the sole address. -/
def choose [DecidableEq Y] (f g : R → Y) : Machine Bool R Unit Bool Y where
  oracle x _ := x
  policy r h := match h with
    | [] => if f r = g r then .done (f r) else .ask ()
    | (_,b) :: _ => .done (if b then g r else f r)
  trace x r := if f r = g r then [] else [((),x)]
  out x r := if x then g r else f r
  valid := by
    intro x r
    by_cases h : f r = g r
    · simp only [h, if_true, ite_self]
      exact .done (by simp [h])
    · simp only [if_neg h]
      exact .ask (by simp [h]) (.done rfl)

/-- Thus the bound for a prescribed tape coupling is attained exactly,
even when the prescribed return encodes an entire output sequence. -/
theorem optimal [DecidableEq Y] (ts : List R) (f g : R → Y) (x : Bool) :
    (choose f g).out false = f ∧ (choose f g).out true = g ∧
    (choose f g).reads ts (fun _ => true) x = mismatches ts f g := by
  refine ⟨rfl, rfl, ?_⟩
  apply total_congr
  intro r _
  by_cases h : f r = g r <;> simp [hit, choose, touched, bit, h]

/-- Flipping a fair seed preserves the law while changing every ticket.
The constant coupling returns the same laws with zero reads. -/
theorem separation :
    let ts := [false,true]
    let flip := fun b : Bool => !b
    tv ts id flip = 0 ∧ mismatches ts id flip = 2 ∧
    (∀ y, mass ts id y = mass ts flip y) ∧
    (∀ x, (choose id flip).reads ts (fun _ => true) x = 2) ∧
    (∀ x, (choose (Y := Bool) id id).reads ts (fun _ => true) x = 0) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro y; cases y <;> rfl
  · intro x; cases x <;> rfl
  · intro x; cases x <;> rfl

/-- A test on any returned output, without enumerating the output space. -/
theorem event_bound (M : Machine X R A V Y) (ts : List R) {x z : X}
    {S : A → Bool} (same : M.agrees S x z) (event : Y → Bool) :
    total ts (fun r => bit (event (M.out x r))) -
      total ts (fun r => bit (event (M.out z r))) ≤ M.reads ts S x := by
  apply Nat.sub_le_iff_le_add'.mpr
  unfold reads
  rw [← total_add]
  apply total_mono
  intro r _
  cases h : M.hit S x r with
  | false => simp [h, bit, (M.replay same h).2]
  | true => cases e : event (M.out x r) <;> simp [bit, h, e] <;> omega

inductive Ticket where
  | yes | no | check
  deriving DecidableEq

def tickets (yes no extra : Nat) : List Ticket :=
  List.replicate yes .yes ++ List.replicate no .no ++ List.replicate extra .check

def low (t : Ticket) := decide (t = .yes)
def high (t : Ticket) := decide (t ≠ .no)

theorem ticket_sum (a b k : Nat) (w : Ticket → Nat) :
    total (tickets a b k) w = a * w .yes + b * w .no + k * w .check := by
  simp [tickets, total_append, total_replicate, Nat.add_assoc]

/-- Two Bernoulli counts a and a+k on a+b+k tickets require k reads.
The lower bound only assumes the two laws, with any implementation. -/
theorem bernoulli_lower (M : Machine Bool R A V Bool) (ts : List R)
    (a k : Nat) (lo : total ts (fun r => bit (M.out false r)) = a)
    (hi : total ts (fun r => bit (M.out true r)) = a + k) (x : Bool) :
    k ≤ M.reads ts (fun _ => true) x := by
  have allSame (u v : Bool) : M.agrees (fun _ => true) u v := by intro _ h; cases h
  have h := event_bound M ts (allSame true false) id
  simp only [id_eq, hi, lo, M.reads_eq ts (allSame true x)] at h
  omega

theorem bernoulli_attained (a b k : Nat) (x : Bool) :
    let ts := tickets a b k
    let M := choose low high
    ts.length = a + b + k ∧
    total ts (fun r => bit (M.out false r)) = a ∧
    total ts (fun r => bit (M.out true r)) = a + k ∧
    M.reads ts (fun _ => true) x = k := by
  have h := (optimal (tickets a b k) low high x).2.2
  unfold mismatches at h
  refine ⟨by simp [tickets, Nat.add_assoc], ?_, ?_, h.trans ?_⟩
  · rw [ticket_sum]; simp [bit, choose, low]
  · rw [ticket_sum]; simp [bit, choose, high]
  · rw [ticket_sum]; simp [low, high]

end Binary

/- Kernel dependency audit for the main results. -/
#print axioms Play.common
#print axioms Machine.first
#print axioms Machine.hit_eq
#print axioms Machine.replay
#print axioms tv_twice
#print axioms Machine.reads_eq
#print axioms Machine.prescribed
#print axioms Machine.seed_bound
#print axioms Machine.paid_mass
#print axioms Machine.completion
#print axioms Machine.tv_bound
#print axioms Machine.pair_bound
#print axioms pack_trace
#print axioms Machine.pack
#print axioms Machine.packed_tv
#print axioms Machine.additive
#print axioms Machine.distinct
#print axioms Machine.missed_any
#print axioms Machine.interaction
#print axioms Machine.rectangle
#print axioms Square.tickets
#print axioms Square.pair_tv
#print axioms Square.one_needed
#print axioms Square.both_needed
#print axioms Square.lower
#print axioms Square.worst
#print axioms Square.strict
#print axioms Square.achieved
#print axioms Tiles.thresholds
#print axioms Binary.optimal
#print axioms Binary.separation
#print axioms Binary.event_bound
#print axioms Binary.bernoulli_lower
#print axioms Binary.bernoulli_attained

end ReadGate
