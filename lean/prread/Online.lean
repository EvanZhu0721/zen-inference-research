import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online simulation of a pair of input laws

The only oracle instruction is `fetch`. Its continuation receives the bit.
A public question is answered before control passes to either subtree.
All probabilities are field operations, so the same definitions run over ℚ.
-/

namespace OnlineRead

variable {K X Q A : Type} [LinearOrderedField K]

/-! ## A total binary lottery, including empty populations -/

abbrev Row (K : Type) := Bool → K

def size [Add K] (r : Row K) : K := r false + r true

def Lottery (r : Row K) : Prop := (∀ j, 0 ≤ r j) ∧ size r = 1

def norm (r : Row K) : Row K :=
  if size r = 0 then fun j => if j then 0 else 1 else fun j => r j / size r

theorem norm_lottery {r : Row K} (h : ∀ j, 0 ≤ r j) : Lottery (norm r) := by
  have hn : 0 ≤ size r := add_nonneg (h false) (h true)
  unfold norm
  split
  · constructor
    · intro j
      cases j <;> simp
    · simp [size]
  · rename_i hne
    refine ⟨fun j => div_nonneg (h j) hn, ?_⟩
    change r false / size r + r true / size r = 1
    rw [← add_div]
    exact div_self hne

theorem scale_norm {r : Row K} (h : ∀ j, 0 ≤ r j) (j : Bool) :
    size r * norm r j = r j := by
  by_cases hz : size r = 0
  · rw [hz, zero_mul]
    unfold size at hz
    cases j <;> linarith [h false, h true]
  · simp only [norm, if_neg hz]
    exact mul_div_cancel₀ _ hz

/-! ## Query semantics

`X` is the finite space of physical inputs. The same map `answer` answers
every occurrence of a question. Restriction keeps the original mass scale.
-/

inductive Tree (Q : Type) where
  | stop
  | ask (q : Q) (no yes : Tree Q)

def Tree.Leaf : Tree Q → Type
  | .stop => Unit
  | .ask _ l r => l.Leaf ⊕ r.Leaf

instance Tree.leaves : (t : Tree Q) → Fintype t.Leaf
  | .stop => inferInstanceAs (Fintype Unit)
  | .ask _ l r =>
    letI := leaves l
    letI := leaves r
    inferInstanceAs (Fintype (l.Leaf ⊕ r.Leaf))

instance Tree.leafEq : (t : Tree Q) → DecidableEq t.Leaf
  | .stop => inferInstanceAs (DecidableEq Unit)
  | .ask _ l r =>
    letI := leafEq l
    letI := leafEq r
    inferInstanceAs (DecidableEq (l.Leaf ⊕ r.Leaf))

variable (answer : Q → X → Bool)

def route (x : X) : (t : Tree Q) → t.Leaf
  | .stop => ()
  | .ask q l r => if answer q x then Sum.inr (route x r) else Sum.inl (route x l)

abbrev PairLaw (X K : Type) := Bool → X → K

def cut [Zero K] (p : PairLaw X K) (q : Q) (j : Bool) : PairLaw X K :=
  fun b x => if answer q x = j then p b x else 0

def Nonneg [Zero K] [LE K] (p : PairLaw X K) : Prop := ∀ b x, 0 ≤ p b x

theorem cut_nonneg {p : PairLaw X K} (hp : Nonneg p) (q : Q) (j : Bool) :
    Nonneg (cut answer p q j) := by
  intro b x
  unfold cut
  split
  · exact hp b x
  · exact le_rfl

variable [Fintype X]

def mass (p : PairLaw X K) (b : Bool) : K := ∑ x, p b x

def common (p : PairLaw X K) : K := min (mass p false) (mass p true)

def law (p : PairLaw X K) (t : Tree Q) (b : Bool) (a : t.Leaf) : K :=
  ∑ x, if route answer x t = a then p b x else 0

theorem mass_cut (p : PairLaw X K) (q : Q) (b : Bool) :
    mass (cut answer p q false) b + mass (cut answer p q true) b = mass p b := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hx : answer q x <;> simp [cut, hx]

theorem law_left (p : PairLaw X K) (q : Q) (l r : Tree Q) (b : Bool) (a : l.Leaf) :
    law answer p (.ask q l r) b (Sum.inl a) = law answer (cut answer p q false) l b a := by
  unfold law
  apply Finset.sum_congr rfl
  intro x _
  change (if (if answer q x then Sum.inr (route answer x r) else
    Sum.inl (route answer x l)) = _ then p b x else 0) = _
  cases hx : answer q x <;> simp [hx, cut]

theorem law_right (p : PairLaw X K) (q : Q) (l r : Tree Q) (b : Bool) (a : r.Leaf) :
    law answer p (.ask q l r) b (Sum.inr a) = law answer (cut answer p q true) r b a := by
  unfold law
  apply Finset.sum_congr rfl
  intro x _
  change (if (if answer q x then Sum.inr (route answer x r) else
    Sum.inl (route answer x l)) = _ then p b x else 0) = _
  cases hx : answer q x <;> simp [hx, cut]

theorem law_total (p : PairLaw X K) (t : Tree Q) (b : Bool) :
    ∑ a, law answer p t b a = mass p b := by
  unfold law
  rw [Finset.sum_comm]
  simp [mass]

theorem law_stop (p : PairLaw X K) (b : Bool) (a : (Tree.stop : Tree Q).Leaf) :
    law answer p .stop b a = mass p b := by
  have h : ∀ x, route answer x .stop = a := fun _ => Subsingleton.elim (α := Unit) _ _
  simp [law, h, mass]

/-! ## Online kernel

A gate outcome of false means stay unread. A true outcome requests the bit.
Only the informed lottery has a slot for the value of that bit.
-/

def kept (p : PairLaw X K) (q : Q) : Row K :=
  fun j => common (cut answer p q j)

def rest (p : PairLaw X K) (q : Q) (b : Bool) : Row K :=
  fun j => mass (cut answer p q j) b - kept answer p q j

def gate (p : PairLaw X K) (q : Q) : Row K :=
  let v := size (kept answer p q)
  fun buy => if buy then common p - v else v

theorem common_nonneg {p : PairLaw X K} (hp : Nonneg p) : 0 ≤ common p :=
  le_min (Finset.sum_nonneg fun x _ => hp false x) (Finset.sum_nonneg fun x _ => hp true x)

theorem common_le (p : PairLaw X K) (b : Bool) : common p ≤ mass p b := by
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem kept_nonneg {p : PairLaw X K} (hp : Nonneg p) (q : Q) (j : Bool) :
    0 ≤ kept answer p q j := common_nonneg (cut_nonneg answer hp q j)

theorem rest_nonneg (p : PairLaw X K) (q : Q) (b j : Bool) :
    0 ≤ rest answer p q b j := sub_nonneg.mpr (common_le _ b)

theorem kept_le (p : PairLaw X K) (q : Q) :
    size (kept answer p q) ≤ common p := by
  have h (b : Bool) : size (kept answer p q) ≤ mass p b :=
    (add_le_add (common_le (cut answer p q false) b)
      (common_le (cut answer p q true) b)).trans_eq (mass_cut answer p q b)
  exact le_min (h false) (h true)

theorem gate_nonneg {p : PairLaw X K} (hp : Nonneg p) (q : Q) (j : Bool) :
    0 ≤ gate answer p q j := by
  cases j
  · exact add_nonneg (kept_nonneg answer hp q false) (kept_nonneg answer hp q true)
  · exact sub_nonneg.mpr (kept_le answer p q)

theorem gate_size (p : PairLaw X K) (q : Q) : size (gate answer p q) = common p := by
  change size (kept answer p q) + (common p - size (kept answer p q)) = _
  exact add_sub_cancel _ _

theorem rest_size (p : PairLaw X K) (q : Q) (b : Bool) :
    size (rest answer p q b) = mass p b - size (kept answer p q) := by
  simp only [size, rest]
  rw [← mass_cut answer p q b]
  ring

theorem read_rule (p : PairLaw X K) (q : Q) (hu : common p ≠ 0) :
    norm (gate answer p q) true = 1 - size (kept answer p q) / common p := by
  simp only [norm, gate_size, if_neg hu]
  change (common p - size (kept answer p q)) / common p = _
  rw [sub_div, div_self hu]

def mix [Add K] [Mul K] (r f : Row K) : K := r false * f false + r true * f true

theorem norm_mix {r : Row K} (h : ∀ j, 0 ≤ r j) (f : Row K) :
    size r * mix (norm r) f = mix r f := by
  unfold mix
  rw [mul_add, ← mul_assoc, ← mul_assoc, scale_norm h, scale_norm h]

/-- One step against arbitrary continuation values. The two informed
populations use the same row. No positivity of any denominator is needed. -/
theorem transfer {p : PairLaw X K} (hp : Nonneg p) (q : Q) (b : Bool) (f g : Row K) :
    common p * mix (norm (gate answer p q)) (fun buy =>
      if buy then mix (norm (rest answer p q b)) g else mix (norm (kept answer p q)) f) +
    (mass p b - common p) * mix (norm (rest answer p q b)) g =
    mix (kept answer p q) f + mix (rest answer p q b) g := by
  have hg := norm_mix (gate_nonneg answer hp q) (fun buy =>
    if buy then mix (norm (rest answer p q b)) g else mix (norm (kept answer p q)) f)
  rw [gate_size] at hg
  rw [hg]
  change size (kept answer p q) * mix (norm (kept answer p q)) f +
    (common p - size (kept answer p q)) * mix (norm (rest answer p q b)) g +
    (mass p b - common p) * mix (norm (rest answer p q b)) g = _
  rw [norm_mix (kept_nonneg answer hp q), add_assoc, ← add_mul,
    sub_add_sub_cancel' (common p) (size (kept answer p q)) (mass p b),
    ← rest_size, norm_mix (rest_nonneg answer p q b)]


/-! ## Oracle programs

The public controller receives only `reply` events. Coin weights and outcomes
are private. A program has no bit parameter. The interpreter supplies a bit
only at a `fetch`. `Safe` checks every branch, even those of probability zero.
-/

inductive Program (K Q A : Type) where
  | done (a : A)
  | coin (w : Row K) (next : Bool → Program K Q A)
  | reply (q : Q) (j : Bool) (next : Program K Q A)
  | fetch (next : Bool → Program K Q A)

def Safe : Program K Q A → Bool → Prop
  | .done _, _ => True
  | .coin w k, credit => Lottery w ∧ ∀ j, Safe (k j) credit
  | .reply _ _ k, credit => Safe k credit
  | .fetch k, credit => credit = true ∧ ∀ b, Safe (k b) false

/-- The exact finite expectation of a test of the result and read count. -/
def expect (b : Bool) : Program K Q A → (A → ℕ → K) → K
  | .done a, f => f a 0
  | .coin w k, f => mix w (fun j => expect b (k j) f)
  | .reply _ _ k, f => expect b k f
  | .fetch k, f => expect b (k b) (fun a n => f a (n + 1))

/-- Full execution trace for a fixed tape of private draws. -/
inductive Log (K Q A : Type) where
  | done (a : A)
  | coin (w : Row K) (j : Bool) (next : Log K Q A)
  | reply (q : Q) (j : Bool) (next : Log K Q A)
  | fetch (b : Bool) (next : Log K Q A)

def play (b : Bool) (tape : ℕ → K) : Program K Q A → ℕ → Log K Q A
  | .done a, _ => .done a
  | .coin w k, i =>
    let j := if tape i < w false then false else true
    .coin w j (play b tape (k j) (i + 1))
  | .reply q j k, i => .reply q j (play b tape k i)
  | .fetch k, i => .fetch b (play b tape (k b) i)

/-- Keep all private and public events before the first request. A terminal
`none` means the request was made. A `some a` means the program stopped. -/
def Log.before : Log K Q A → Log K Q (Option A)
  | .done a => .done (some a)
  | .coin w j k => .coin w j k.before
  | .reply q j k => .reply q j k.before
  | .fetch _ _ => .done none

theorem before_same (s : Program K Q A) (b c : Bool) (tape : ℕ → K) (i : ℕ) :
    (play b tape s i).before = (play c tape s i).before := by
  induction s generalizing i with
  | done => rfl
  | coin w k ih => simp only [play, Log.before, ih]
  | reply q j k ih => simp only [play, Log.before, ih]
  | fetch => rfl

def Log.reads : Log K Q A → ℕ
  | .done _ => 0
  | .coin _ _ k | .reply _ _ k => k.reads
  | .fetch _ k => k.reads + 1

theorem budget {s : Program K Q A} {credit : Bool} (h : Safe s credit)
    (b : Bool) (tape : ℕ → K) (i : ℕ) :
    (play b tape s i).reads ≤ credit.toNat := by
  induction s generalizing credit i with
  | done => exact Nat.zero_le _
  | coin w k ih =>
    rw [Safe] at h
    exact ih _ (h.2 _) _
  | reply q j k ih => exact ih h i
  | fetch k ih =>
    rw [Safe] at h
    rw [h.1]
    exact Nat.succ_le_succ (ih b (h.2 b) i)

/-! ## The simulator

The next instruction depends only on both restricted laws, the current
question and the cache. No property of a future question enters the kernel.
-/

def step (p : PairLaw X K) (q : Q) (cache : Option Bool)
    (next : Option Bool → Bool → Program K Q A) : Program K Q A :=
  let send := fun s j => Program.reply q j (next s j)
  let informed := fun b => Program.coin (norm (rest answer p q b)) (send (some b))
  match cache with
  | some b => informed b
  | none => .coin (norm (gate answer p q)) fun
    | false => .coin (norm (kept answer p q)) (send none)
    | true => .fetch informed

theorem step_safe {p : PairLaw X K} (hp : Nonneg p) (q : Q) (cache : Option Bool)
    {next : Option Bool → Bool → Program K Q A}
    (hn : ∀ s j, Safe (next s j) s.isNone) :
    Safe (step answer p q cache next) cache.isNone := by
  have hi (b : Bool) : Safe (step answer p q (some b) next) false :=
    ⟨norm_lottery (rest_nonneg answer p q b), fun j => hn (some b) j⟩
  cases cache with
  | some b => exact hi b
  | none =>
    refine ⟨norm_lottery (gate_nonneg answer hp q), ?_⟩
    intro buy
    cases buy
    · exact ⟨norm_lottery (kept_nonneg answer hp q), fun j => hn none j⟩
    · exact ⟨rfl, hi⟩

/-- `tag` embeds a local leaf in the original leaf type. The controller can
choose any two subtrees, but cannot branch on the private cache or coins. -/
def simulate : (t : Tree Q) → PairLaw X K → Option Bool → (t.Leaf → A) → Program K Q A
  | .stop, _, _, tag => .done (tag ())
  | .ask q l r, p, cache, tag =>
    step answer p q cache fun s j =>
      if j then simulate r (cut answer p q true) s (fun a => tag (Sum.inr a))
      else simulate l (cut answer p q false) s (fun a => tag (Sum.inl a))

def start (p : PairLaw X K) (t : Tree Q) : Program K Q t.Leaf :=
  simulate answer t p none id

theorem simulate_safe (t : Tree Q) {p : PairLaw X K} (hp : Nonneg p)
    (cache : Option Bool) (tag : t.Leaf → A) :
    Safe (simulate answer t p cache tag) cache.isNone := by
  induction t generalizing p cache with
  | stop => trivial
  | ask q l r hl hr =>
    rw [simulate]
    apply step_safe answer hp
    intro s j
    cases j
    · exact hl (cut_nonneg answer hp q false) s _
    · exact hr (cut_nonneg answer hp q true) s _


/-! ## The inductive invariant, tested against arbitrary leaf and cost payoffs

A path entering with a populated cache has already made one read. We account
for that read in `incoming`, without inserting a second oracle instruction.
-/

def incoming (p : PairLaw X K) (b : Bool) (s : Option Bool → Program K Q A)
    (f : A → ℕ → K) : K :=
  common p * expect b (s none) f +
  (mass p b - common p) * expect b (s (some b)) (fun a n => f a (n + 1))

theorem incoming_step {p : PairLaw X K} (hp : Nonneg p) (q : Q) (b : Bool)
    (next : Option Bool → Bool → Program K Q A) (f : A → ℕ → K) :
    incoming p b (fun s => step answer p q s next) f =
    incoming (cut answer p q false) b (fun s => next s false) f +
    incoming (cut answer p q true) b (fun s => next s true) f := by
  have h := transfer answer hp q b (fun j => expect b (next none j) f)
    (fun j => expect b (next (some b) j) (fun a n => f a (n + 1)))
  apply h.trans
  unfold mix rest kept incoming
  ac_rfl

def overlap (p : PairLaw X K) (t : Tree Q) (a : t.Leaf) : K :=
  min (law answer p t false a) (law answer p t true a)

def target (p : PairLaw X K) (t : Tree Q) (b : Bool) (tag : t.Leaf → A)
    (f : A → ℕ → K) : K :=
  ∑ a, (overlap answer p t a * f (tag a) 0 +
    (law answer p t b a - overlap answer p t a) * f (tag a) 1)

theorem target_stop (p : PairLaw X K) (b : Bool) (tag : (Tree.stop : Tree Q).Leaf → A)
    (f : A → ℕ → K) :
    target answer p .stop b tag f =
    common p * f (tag ()) 0 + (mass p b - common p) * f (tag ()) 1 := by
  unfold target overlap
  simp only [law_stop, common]
  exact Fintype.sum_unique (α := Unit) _

theorem target_split (p : PairLaw X K) (q : Q) (l r : Tree Q) (b : Bool)
    (tag : (Tree.ask q l r).Leaf → A) (f : A → ℕ → K) :
    target answer p (.ask q l r) b tag f =
    target answer (cut answer p q false) l b (fun a => tag (Sum.inl a)) f +
    target answer (cut answer p q true) r b (fun a => tag (Sum.inr a)) f := by
  unfold target overlap
  refine (Fintype.sum_sum_type (α₁ := l.Leaf) (α₂ := r.Leaf) (M := K) _).trans ?_
  simp only [law_left, law_right]

theorem invariant (t : Tree Q) {p : PairLaw X K} (hp : Nonneg p) (b : Bool)
    (tag : t.Leaf → A) (f : A → ℕ → K) :
    incoming p b (fun s => simulate answer t p s tag) f = target answer p t b tag f := by
  induction t generalizing p with
  | stop =>
    rw [target_stop]
    rfl
  | ask q l r hl hr =>
    simp only [simulate]
    rw [incoming_step answer hp, target_split]
    exact congrArg₂ (· + ·) (hl (cut_nonneg answer hp q false) _)
      (hr (cut_nonneg answer hp q true) _)

/-- A single program simultaneously realizes both joint laws. -/
theorem joint {p : PairLaw X K} (hp : Nonneg p) (ht : ∀ b, mass p b = 1)
    (t : Tree Q) (b : Bool) (f : t.Leaf → ℕ → K) :
    expect b (start answer p t) f =
    ∑ a, (overlap answer p t a * f a 0 + (law answer p t b a - overlap answer p t a) * f a 1) := by
  have hc : common p = 1 := by simp [common, ht]
  simpa only [incoming, hc, ht, sub_self, zero_mul, one_mul, add_zero, start, target, id]
    using invariant answer t hp b id f

/-! ## Marginals and total variation -/

def output [DecidableEq A] (s : Program K Q A) (b : Bool) (a : A) : K :=
  expect b s (fun x _ => if x = a then 1 else 0)

def readProb (s : Program K Q A) (b : Bool) : K :=
  expect b s (fun _ n => if n = 0 then 0 else 1)

def tau (p : PairLaw X K) (t : Tree Q) : K :=
  (∑ a, |law answer p t false a - law answer p t true a|) / 2

theorem at_leaf {p : PairLaw X K} (hp : Nonneg p) (ht : ∀ b, mass p b = 1)
    (t : Tree Q) (b : Bool) (a : t.Leaf) (g : ℕ → K) :
    expect b (start answer p t) (fun x n => if x = a then g n else 0) =
    overlap answer p t a * g 0 + (law answer p t b a - overlap answer p t a) * g 1 := by
  rw [joint answer hp ht, Finset.sum_eq_single a]
  · simp
  · intro x _ h
    simp [h]
  · simp

theorem exact_leaf {p : PairLaw X K} (hp : Nonneg p) (ht : ∀ b, mass p b = 1)
    (t : Tree Q) (b : Bool) (a : t.Leaf) :
    output (start answer p t) b a = law answer p t b a := by
  simpa only [output, mul_one, add_sub_cancel] using
    at_leaf answer hp ht t b a (fun _ => 1)

theorem unread_leaf {p : PairLaw X K} (hp : Nonneg p) (ht : ∀ b, mass p b = 1)
    (t : Tree Q) (b : Bool) (a : t.Leaf) :
    expect b (start answer p t) (fun x n => if x = a then (if n = 0 then 1 else 0) else 0) =
    overlap answer p t a := by
  simpa using at_leaf answer hp ht t b a (fun n => if n = 0 then 1 else 0)

theorem abs_min (x y : K) : |x - y| = x + y - 2 * min x y := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring

theorem tau_overlap {p : PairLaw X K} (ht : ∀ b, mass p b = 1) (t : Tree Q) :
    tau answer p t = 1 - ∑ a, overlap answer p t a := by
  simp only [tau, abs_min, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    law_total, ht, ← Finset.mul_sum, overlap]
  ring

theorem exact_read {p : PairLaw X K} (hp : Nonneg p) (ht : ∀ b, mass p b = 1)
    (t : Tree Q) (b : Bool) :
    readProb (start answer p t) b = tau answer p t := by
  unfold readProb
  rw [joint answer hp ht, tau_overlap answer ht]
  simp [Finset.sum_sub_distrib, law_total, ht]

/-- Online simulation for an arbitrary finite adaptive binary query tree.
The same executable program works at both fixed values of the bit. -/
theorem online {p : PairLaw X K} (hp : Nonneg p) (ht : ∀ b, mass p b = 1)
    (t : Tree Q) :
    let s := start answer p t
    Safe s true ∧
    (∀ b c tape, (play b tape s 0).before = (play c tape s 0).before) ∧
    (∀ b tape, (play b tape s 0).reads ≤ 1) ∧
    (∀ b a, output s b a = law answer p t b a) ∧
    (∀ b, readProb s b = tau answer p t) := by
  have hs : Safe (start answer p t) true := simulate_safe answer t hp none id
  exact ⟨hs, fun b c tape => before_same _ b c tape 0,
    fun b tape => budget hs b tape 0, exact_leaf answer hp ht t, exact_read answer hp ht t⟩




/-! ## Audit of the public transcript

A return value alone could conceal an inconsistent series of replies. Check
all paths of the program, then connect the full log distribution to `joint`.
-/

def path : (t : Tree Q) → t.Leaf → List (Q × Bool)
  | .stop, _ => []
  | .ask q l r, a => Sum.elim
    (fun x => (q, false) :: path l x) (fun x => (q, true) :: path r x) a

def Log.publicPath : Log K Q A → List (Q × Bool)
  | .done _ => []
  | .coin _ _ k | .fetch _ k => k.publicPath
  | .reply q j k => (q, j) :: k.publicPath

def Log.result : Log K Q A → A
  | .done a => a
  | .coin _ _ k | .reply _ _ k | .fetch _ k => k.result

def Follows : Program K Q A → (List (Q × Bool) → A → Prop) → Prop
  | .done a, R => R [] a
  | .coin _ k, R | .fetch k, R => ∀ j, Follows (k j) R
  | .reply q j k, R => Follows k (fun xs a => R ((q, j) :: xs) a)

theorem step_follows (p : PairLaw X K) (q : Q) (cache : Option Bool)
    {next : Option Bool → Bool → Program K Q A} {R : List (Q × Bool) → A → Prop}
    (h : ∀ s j, Follows (next s j) (fun xs a => R ((q, j) :: xs) a)) :
    Follows (step answer p q cache next) R := by
  cases cache with
  | some b => exact fun j => h (some b) j
  | none =>
    intro buy
    cases buy
    · exact fun j => h none j
    · exact fun b j => h (some b) j

theorem simulate_follows (t : Tree Q) (p : PairLaw X K) (cache : Option Bool)
    (tag : t.Leaf → A) {R : List (Q × Bool) → A → Prop}
    (h : ∀ a, R (path t a) (tag a)) : Follows (simulate answer t p cache tag) R := by
  induction t generalizing p cache R with
  | stop => exact h ()
  | ask q l r hl hr =>
    rw [simulate]
    apply step_follows
    intro s j
    cases j
    · exact hl _ s _ (fun a => h (Sum.inl a))
    · exact hr _ s _ (fun a => h (Sum.inr a))

theorem play_follows {s : Program K Q A} {R : List (Q × Bool) → A → Prop}
    (h : Follows s R) (b : Bool) (tape : ℕ → K) (i : ℕ) :
    R (play b tape s i).publicPath (play b tape s i).result := by
  induction s generalizing i R with
  | done => exact h
  | coin w k ih => exact ih _ (h _) _
  | reply q j k ih => exact ih (R := fun xs a => R ((q, j) :: xs) a) h i
  | fetch k ih => exact ih b (h b) i

theorem transcript (p : PairLaw X K) (t : Tree Q) (b : Bool) (tape : ℕ → K) :
    let log := play b tape (start answer p t) 0
    log.publicPath = path t log.result := by
  exact play_follows (R := fun xs a => xs = path t a)
    (simulate_follows answer t p none id (fun _ => rfl)) b tape 0

/-- Branch on the very same instructions as `play`, weighting each full
trace by the product of the probabilities of its private coin outcomes. -/
def traceMean (b : Bool) : Program K Q A → (Log K Q A → K) → K
  | .done a, f => f (.done a)
  | .coin w k, f => mix w (fun j => traceMean b (k j) (fun z => f (.coin w j z)))
  | .reply q j k, f => traceMean b k (fun z => f (.reply q j z))
  | .fetch k, f => traceMean b (k b) (fun z => f (.fetch b z))

theorem traceMean_eq {s : Program K Q A} {R : List (Q × Bool) → A → Prop}
    (h : Follows s R) (b : Bool) (f : Log K Q A → K) (g : A → ℕ → K)
    (agree : ∀ z, R z.publicPath z.result → f z = g z.result z.reads) :
    traceMean b s f = expect b s g := by
  induction s generalizing R f g with
  | done a => exact agree (.done a) h
  | coin w k ih =>
    rw [traceMean, expect]
    apply congrArg (mix w)
    funext j
    exact ih j (h j) _ g (fun z hz => agree (.coin w j z) hz)
  | reply q j k ih =>
    exact ih (R := fun xs a => R ((q, j) :: xs) a) h
      (fun z => f (.reply q j z)) g (fun z hz => agree (.reply q j z) hz)
  | fetch k ih =>
    exact ih b (h b) (fun z => f (.fetch b z)) (fun a n => g a (n + 1))
      (fun z hz => agree (.fetch b z) hz)

/-- Any test of the complete public transcript, leaf and number of reads,
evaluated directly on full private traces. -/
theorem public_joint {p : PairLaw X K} (hp : Nonneg p) (ht : ∀ b, mass p b = 1)
    (t : Tree Q) (b : Bool) (f : List (Q × Bool) → t.Leaf → ℕ → K) :
    traceMean b (start answer p t) (fun z => f z.publicPath z.result z.reads) =
    ∑ a, (overlap answer p t a * f (path t a) a 0 +
      (law answer p t b a - overlap answer p t a) * f (path t a) a 1) := by
  refine Eq.trans ?_ (joint answer hp ht t b (fun a => f (path t a) a))
  apply traceMean_eq (R := fun xs a => xs = path t a)
    (simulate_follows answer t p none id fun _ => rfl)
  intro z hz
  rw [hz]

/-- Real-valued block laws on a finite Boolean cube, in the vocabulary of
the query problem. The hidden bit is distinct from a physical coordinate. -/
theorem real_bits [Fintype Q] [DecidableEq Q] (p : Bool → (Q → Bool) → ℝ)
    (hp : ∀ b x, 0 ≤ p b x) (ht : ∀ b, ∑ x, p b x = 1) (t : Tree Q) :
    let query := fun (q : Q) (x : Q → Bool) => x q
    let s := start query p t
    let μ := fun b (a : t.Leaf) => ∑ x, if route query x t = a then p b x else 0
    (∀ b a, output s b a = μ b a) ∧
    (∀ b, readProb s b = (∑ a, |μ false a - μ true a|) / 2) := by
  exact ⟨exact_leaf (fun q x => x q) (p := p) hp ht t,
    exact_read (fun q x => x q) (p := p) hp ht t⟩

/-! ## Why the TV distance is taken on leaves

One query distinguishes the two point masses. If both leaves print the
same label, the printed distributions are identical.
-/

def labelMass {B : Type} [DecidableEq B] (p : PairLaw X K) (t : Tree Q)
    (label : t.Leaf → B) (b : Bool) (y : B) : K :=
  ∑ a, if label a = y then law answer p t b a else 0

def labelTV {B : Type} [DecidableEq B] [Fintype B] (p : PairLaw X K) (t : Tree Q)
    (label : t.Leaf → B) : K :=
  (∑ y, |labelMass answer p t label false y - labelMass answer p t label true y|) / 2

namespace Collapse

def tree : Tree Unit := .ask () .stop .stop

def bit (_ : Unit) (x : Bool) := x

def atoms [Zero K] [One K] : PairLaw Bool K := fun b x => if x = b then 1 else 0

theorem merged_labels (K : Type) [LinearOrderedField K] :
    (∀ b, readProb (start bit (atoms (K := K)) tree) b = 1) ∧
    labelTV bit (atoms (K := K)) tree (fun _ => ()) = 0 := by
  have hp : Nonneg (atoms (K := K)) := by
    intro b x
    unfold atoms
    split <;> simp
  have ht (b) : mass (atoms (K := K)) b = 1 := by simp [mass, atoms]
  have hc (a : tree.Leaf) : overlap bit (atoms (K := K)) tree a = 0 := by
    change (Tree.stop : Tree Unit).Leaf ⊕ (Tree.stop : Tree Unit).Leaf at a
    cases a <;> simp only [overlap, tree, law_left, law_right, law_stop] <;>
      simp [mass, Fintype.sum_bool, cut, bit, atoms]
  constructor
  · intro b
    rw [exact_read bit hp ht, tau_overlap bit ht]
    simp [hc]
  · simp [labelTV, labelMass, law_total, ht]

end Collapse

/-! ## Executable check

An asymmetric rational example. The first two questions inspect distinct
coordinates. A repeated first question has an impossible branch, on which
the controller still asks another question. -/

namespace Demo

def question (q : Bool) (x : Bool × Bool) := if q then x.2 else x.1

def tree : Tree Bool :=
  .ask false (.ask true (.ask false .stop (.ask true .stop .stop)) .stop) .stop

def weights : PairLaw (Bool × Bool) ℚ
  | false, (false, false) => 5/8
  | false, (false, true) => 1/8
  | false, (true, false) => 1/4
  | false, (true, true) => 0
  | true, (false, false) => 0
  | true, (false, true) => 1/4
  | true, (true, false) => 1/4
  | true, (true, true) => 1/2

#eval (tau question weights tree, readProb (start question weights tree) false,
  readProb (start question weights tree) true)

end Demo

#print axioms OnlineRead.transfer
#print axioms OnlineRead.before_same
#print axioms OnlineRead.invariant
#print axioms OnlineRead.online
#print axioms OnlineRead.joint
#print axioms OnlineRead.unread_leaf
#print axioms OnlineRead.transcript
#print axioms OnlineRead.public_joint
#print axioms OnlineRead.real_bits
#print axioms OnlineRead.Collapse.merged_labels

end OnlineRead
