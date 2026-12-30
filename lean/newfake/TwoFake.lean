import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The independent fake hint

A physical tape selects one adaptive program. Its direct simulator selects one
additional independent bit before execution, then removes every hint node.
The pricing proof freezes the external input and tape only after the law
of the simulator has been established.
-/

noncomputable section
open scoped BigOperators
namespace TwoFake

variable {I Y T O : Type}

/-- A tape fixes all private randomness. The tree sees the external input
only through the indexed probes. -/
inductive Tree (I O : Type) where
  | done (o : O)
  | askX (k : Bool → Tree I O)
  | askZ (k : Bool → Tree I O)
  | aux (i : I) (k : Bool → Tree I O)

/-- Distinct purchases, including those made after both block replies.
A repeated lookup uses the cached answer. -/
structure Record (I O : Type) where
  out : O
  gotX : Bool
  gotZ : Bool
  paid : Finset I

def run [DecidableEq I] (a : I → Bool) (x z : Bool) : Tree I O → Record I O
  | .done o => ⟨o, false, false, ∅⟩
  | .askX k => { run a x z (k x) with gotX := true }
  | .askZ k => { run a x z (k z) with gotZ := true }
  | .aux i k =>
    let r := run a x z (k (a i))
    { r with paid := insert i r.paid }

/-- A direct tree cannot even syntactically request the hint. -/
def Direct : Tree I O → Prop
  | .done _ => True
  | .askX k | .aux _ k => ∀ b, Direct (k b)
  | .askZ _ => False

def compile (f : Bool) : Tree I O → Tree I O
  | .done o => .done o
  | .askX k => .askX fun b => compile f (k b)
  | .askZ k => compile f (k f)
  | .aux i k => .aux i fun b => compile f (k b)

theorem compile_direct (f : Bool) (t : Tree I O) : Direct (compile f t) := by
  induction t with
  | done => trivial
  | askX _ ih | aux _ _ ih => exact ih
  | askZ _ ih => exact ih f

variable [DecidableEq I]

/-- The last bit argument of the direct execution is arbitrary. -/
theorem run_compile (a : I → Bool) (x z f : Bool) (t : Tree I O) :
    run a x z (compile f t) = { run a x f t with gotZ := false } := by
  induction t with
  | done => rfl
  | askX k ih => simp only [compile, run, ih]
  | askZ _ ih => exact ih f
  | aux i k ih => simp only [compile, run, ih]

/-! ## Finite laws and the global mixture -/

structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ u, 0 ≤ mass u
  total : ∑ u, mass u = 1

variable {A : Type} [Fintype A]

def mean (p : Law A) (g : A → ℝ) : ℝ := ∑ u, p.mass u * g u

theorem mean_const (p : Law A) (b : ℝ) : mean p (fun _ => b) = b := by
  rw [mean, ← Finset.sum_mul, p.total, one_mul]

theorem mean_mono (p : Law A) {g k : A → ℝ} (h : ∀ u, g u ≤ k u) :
    mean p g ≤ mean p k :=
  Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (p.nonneg u)

theorem mean_sub (p : Law A) (g k : A → ℝ) :
    mean p (fun u => g u - k u) = mean p g - mean p k := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_add (p : Law A) (g k : A → ℝ) :
    mean p (fun u => g u + k u) = mean p g + mean p k := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_scale (p : Law A) (b : ℝ) (g : A → ℝ) :
    mean p (fun u => b * g u) = b * mean p g := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _

def fair (g : Bool → ℝ) : ℝ := (g false + g true) / 2

/-- Extend the *whole* tape space. Neither the input nor any branch of
the program occurs in the mass function. -/
def extend (p : Law A) : Law (Bool × A) where
  mass u := p.mass u.2 / 2
  nonneg u := div_nonneg (p.nonneg _) (by norm_num)
  total := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [← Finset.sum_div, p.total]
    norm_num

theorem mean_extend (p : Law A) (g : Bool × A → ℝ) :
    mean (extend p) g = mean p (fun u => fair fun b => g (b, u)) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  simp only [extend, fair]
  ring

variable [Fintype T] [Fintype O]

structure Machine (T I O : Type) [Fintype T] where
  tape : Law T
  tree : T → Tree I O

def fake (M : Machine T I O) : Machine (Bool × T) I O where
  tape := extend M.tape
  tree u := compile u.1 (M.tree u.2)

theorem fake_direct (M : Machine T I O) : ∀ u, Direct ((fake M).tree u) :=
  fun _ => compile_direct _ _

/-- The law at each legal triple. No prior enters this definition. -/
def outputMass [DecidableEq O] (M : Machine T I O) (a : I → Bool)
    (x z : Bool) (o : O) : ℝ :=
  mean M.tape fun t => if (run a x z (M.tree t)).out = o then 1 else 0

variable [DecidableEq O]

theorem output_mix (M : Machine T I O) (a : I → Bool) (x z : Bool) (o : O) :
    outputMass (fake M) a x z o = fair fun f => outputMass M a x f o := by
  unfold outputMass fake
  rw [mean_extend]
  simp only [run_compile, fair, mean, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_div_assoc', mul_add]

def Exact (M : Machine T I O) (read : Y → I → Bool) (K : Bool → Y → Law O) : Prop :=
  ∀ x z y o, outputMass M (read y) x z o = (K x y).mass o

theorem fake_exact {M : Machine T I O} {read : Y → I → Bool} {K : Bool → Y → Law O}
    (ok : Exact M read K) : Exact (fake M) read K := by
  intro x z y o
  rw [output_mix]
  rw [fair, ok x false y o, ok x true y o]
  ring

/-! ## The two stages of a frozen execution

At fixed external answers and tape, at most one order of first purchases
is possible. Pair a matching input with a mismatching input that has the
same first reply. If the other bit is never requested, the records coincide.
Otherwise the two suffixes are free to spend different amounts.
-/

/-- An execution is invariant under changes confined to unqueried bits. -/
theorem replay (a : I → Bool) (t : Tree I O) (x z x' z' : Bool)
    (hx : (run a x z t).gotX = true → x = x')
    (hz : (run a x z t).gotZ = true → z = z') :
    run a x z t = run a x' z' t := by
  induction t with
  | done => rfl
  | askX k ih =>
    have e := hx rfl
    subst x'
    simp only [run, ih x (fun _ => rfl) hz]
  | askZ k ih =>
    have e := hz rfl
    subst z'
    simp only [run, ih z hx (fun _ => rfl)]
  | aux i k ih => simp only [run, ih (a i) hx hz]

/-- The first block access, if any, depends only on the tape and auxiliary
answers. The implication is vacuous if no block access is made. -/
theorem first_stage (a : I → Bool) (t : Tree I O) :
    (∀ x z, (run a x z t).gotZ = true → (run a x z t).gotX = true) ∨
    (∀ x z, (run a x z t).gotX = true → (run a x z t).gotZ = true) := by
  induction t with
  | done => exact Or.inl fun _ _ h => h
  | askX => exact Or.inl fun _ _ _ => rfl
  | askZ => exact Or.inr fun _ _ _ => rfl
  | aux i _ ih => exact ih (a i)

def Full (u : Record I O) : Prop := u.gotX = true ∧ u.gotZ = true

def Paired (u v : Record I O) : Prop := u = v ∨ (Full u ∧ Full v)

theorem second_stage (a : I → Bool) (t : Tree I O) :
    let R := fun x z => run a x z t
    (∀ b d, Paired (R b b) (R b d)) ∨ (∀ b d, Paired (R b b) (R d b)) := by
  dsimp only
  rcases first_stage a t with h | h
  · left
    intro b d
    by_cases eq : run a b b t = run a b d t
    · exact Or.inl eq
    have hit : ∀ z z', run a b z t ≠ run a b z' t → Full (run a b z t) := by
      intro z z' ne
      have hz : (run a b z t).gotZ = true := by
        by_contra hn
        exact ne (replay a t b z b z' (fun _ => rfl) (fun e => (hn e).elim))
      exact ⟨h b z hz, hz⟩
    exact Or.inr ⟨hit b d eq, hit d b (Ne.symm eq)⟩
  · right
    intro b d
    by_cases eq : run a b b t = run a d b t
    · exact Or.inl eq
    have hit : ∀ x x', run a x b t ≠ run a x' b t → Full (run a x b t) := by
      intro x x' ne
      have hx : (run a x b t).gotX = true := by
        by_contra hn
        exact ne (replay a t x b x' b (fun e => (hn e).elim) (fun _ => rfl))
      exact ⟨hx, h x b hx⟩
    exact Or.inr ⟨hit b d eq, hit d b (Ne.symm eq)⟩

/-! ## Costs of a single frozen tree -/

def flag (b : Bool) : ℝ := if b then 1 else 0

def hitX (u : Record I O) : ℝ := flag u.gotX

def hitZ (u : Record I O) : ℝ := flag u.gotZ

def both (u : Record I O) : ℝ := hitX u * hitZ u

def auxBill (w : I → ℝ) (u : Record I O) : ℝ := ∑ i ∈ u.paid, w i

def directBill (c : ℝ) (w : I → ℝ) (u : Record I O) : ℝ :=
  auxBill w u + c * hitX u

def bill (c h : ℝ) (w : I → ℝ) (u : Record I O) : ℝ :=
  directBill c w u + h * hitZ u

theorem Paired.fixed {u v : Record I O} (p : Paired u v) :
    hitX v = hitX u ∧ hitZ v = hitZ u ∧ both v = both u := by
  rcases p with rfl | ⟨⟨ux, uz⟩, vx, vz⟩
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [both, hitX, hitZ, ux, uz, vx, vz, and_self]

variable [Fintype I] {W : ℝ} {w : I → ℝ}

structure Budget (w : I → ℝ) (W : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  cap : ∑ i, w i ≤ W

theorem Budget.range (B : Budget w W) (u : Record I O) :
    0 ≤ auxBill w u ∧ auxBill w u ≤ W := by
  constructor
  · exact Finset.sum_nonneg fun i _ => B.nonneg i
  · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => B.nonneg i)) B.cap

/-- The complete auxiliary bill can change by at most W on a branch
buying both bits. The common prefix contributes zero to the difference. -/
theorem Paired.charge (B : Budget w W) {u v : Record I O} (p : Paired u v) :
    auxBill w v - auxBill w u ≤ W * both u := by
  rcases p with rfl | ⟨⟨ux, uz⟩, _⟩
  · rw [sub_self]
    have hW := le_trans (B.range u).1 (B.range u).2
    have hn : ∀ b, 0 ≤ flag b := by intro b; cases b <;> simp [flag]
    exact mul_nonneg hW (mul_nonneg (hn _) (hn _))
  · simp only [both, hitX, hitZ, ux, uz, flag, if_true, mul_one]
    exact le_trans (sub_le_self _ (B.range u).1) (B.range v).2

/-- The two sums carry respectively the diagonal and off-diagonal weights
of the fair noisy block. At δ = 0 the two replies are independent. -/
def cells (δ : ℝ) (R : Bool → Bool → Record I O) (g : Record I O → ℝ) : ℝ :=
  ((1 + δ) * (g (R false false) + g (R true true)) +
   (1 - δ) * (g (R false true) + g (R true false))) / 4

/-- Twice the change of the auxiliary bill per unit of correlation removed. -/
def shift (w : I → ℝ) (R : Bool → Bool → Record I O) : ℝ :=
  (auxBill w (R false true) + auxBill w (R true false) -
   (auxBill w (R false false) + auxBill w (R true true))) / 2

theorem frozen_identity (δ c h : ℝ) (w : I → ℝ) (a : I → Bool) (t : Tree I O) :
    let R := fun x z => run a x z t
    cells 0 R (directBill c w) - cells δ R (bill c h w) =
      -h * cells δ R hitZ + δ * shift w R / 2 := by
  dsimp only
  unfold cells shift bill directBill
  rcases second_stage a t with rows | cols
  · rw [(rows false true).fixed.1, (rows true false).fixed.1]
    ring
  · rw [(cols false true).fixed.1, (cols true false).fixed.1]
    ring

theorem shift_bound (δ : ℝ) (B : Budget w W) (a : I → Bool) (t : Tree I O) :
    let R := fun x z => run a x z t
    shift w R ≤ W * cells δ R both := by
  dsimp only
  unfold shift cells
  rcases second_stage a t with rows | cols
  · have p := rows false true
    have q := rows true false
    rw [p.fixed.2.2, q.fixed.2.2]
    linarith only [p.charge B, q.charge B]
  · have p := cols false true
    have q := cols true false
    rw [p.fixed.2.2, q.fixed.2.2]
    linarith only [p.charge B, q.charge B]

/-! ## Actual pricing distributions and total costs -/

structure Noise where
  δ : ℝ
  lo : 0 ≤ δ
  hi : δ ≤ 1

def Noise.block (d : Noise) : Law (Bool × Bool) where
  mass u := if u.1 = u.2 then (1 + d.δ) / 4 else (1 - d.δ) / 4
  nonneg u := by
    dsimp only
    split
    · exact div_nonneg (add_nonneg zero_le_one d.lo) (by norm_num)
    · exact div_nonneg (sub_nonneg.mpr d.hi) (by norm_num)
  total := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool]
    ring

theorem Noise.conditional (d : Noise) (g : Bool × Bool → ℝ) :
    mean d.block g = fair fun x =>
      (1 + d.δ) / 2 * g (x, x) + (1 - d.δ) / 2 * g (x, !x) := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool, fair, Noise.block]
  ring

theorem Noise.cells_eq (d : Noise) (R : Bool → Bool → Record I O)
    (g : Record I O → ℝ) :
    mean d.block (fun b => g (R b.1 b.2)) = cells d.δ R g := by
  rw [d.conditional]
  simp only [fair, cells, Bool.not_true, Bool.not_false]
  ring

variable [Fintype Y]

/-- The outer product law on external inputs and tapes. -/
def outer (p : Law Y) (M : Machine T I O) (g : Y → T → ℝ) : ℝ :=
  mean p fun y => mean M.tape (g y)

def records (read : Y → I → Bool) (M : Machine T I O) (y : Y) (t : T)
    (x z : Bool) : Record I O := run (read y) x z (M.tree t)

/-- Physical expectation. This same functional prices the two events
and the complete bill, including all post-query auxiliary reads. -/
def physical (d : Noise) (p : Law Y) (read : Y → I → Bool)
    (M : Machine T I O) (g : Record I O → ℝ) : ℝ :=
  outer p M fun y t => mean d.block fun b => g (records read M y t b.1 b.2)

/-- Used for machines with direct trees. The dummy Z reply is unreachable. -/
def directCost (p : Law Y) (read : Y → I → Bool) (M : Machine T I O)
    (c : ℝ) (w : I → ℝ) : ℝ :=
  outer p M fun y t => fair fun x => directBill c w (records read M y t x false)

/-- The actual simulated cost averages the original records over the
independent fair pair. The physical tape is preserved. -/
theorem cost_mix (p : Law Y) (read : Y → I → Bool) (M : Machine T I O)
    (c : ℝ) (w : I → ℝ) :
    directCost p read (fake M) c w =
      outer p M fun y t => cells 0 (records read M y t) (directBill c w) := by
  unfold directCost outer
  congr 1
  funext y
  unfold fake
  rw [mean_extend]
  congr 1
  funext t
  simp only [cells, fair, records, run_compile, directBill, auxBill, hitX]
  ring

/-- An exact signed difference, before applying the budget bound. -/
theorem total_identity (d : Noise) (p : Law Y) (read : Y → I → Bool)
    (M : Machine T I O) (c h : ℝ) (w : I → ℝ) :
    directCost p read (fake M) c w - physical d p read M (bill c h w) =
      -h * physical d p read M hitZ +
      d.δ / 2 * outer p M (fun y t => shift w (records read M y t)) := by
  rw [cost_mix]
  simp only [physical, d.cells_eq, outer, ← mean_sub, ← mean_scale, ← mean_add]
  congr 1
  funext y
  congr 1
  funext t
  unfold records
  rw [frozen_identity d.δ c h w (read y) (M.tree t)]
  ring

theorem total_bound (d : Noise) (p : Law Y) (read : Y → I → Bool)
    (M : Machine T I O) (c h : ℝ) (B : Budget w W) :
    directCost p read (fake M) c w - physical d p read M (bill c h w) ≤
      -h * physical d p read M hitZ + d.δ * W * physical d p read M both / 2 := by
  rw [total_identity]
  have hs : outer p M (fun y t => shift w (records read M y t)) ≤
      W * physical d p read M both := by
    simp only [physical, d.cells_eq, outer, ← mean_scale]
    exact mean_mono p fun y => mean_mono M.tape fun t =>
      shift_bound d.δ B (read y) (M.tree t)
  apply add_le_add_left
  exact (mul_le_mul_of_nonneg_left hs (div_nonneg d.lo (by norm_num : (0 : ℝ) ≤ 2))).trans
    (le_of_eq (by ring))

/-- One and the same direct simulator satisfies the pointwise channel
constraint and the total bound for the given physical machine. -/
theorem simulation (d : Noise) (p : Law Y) (read : Y → I → Bool)
    (K : Bool → Y → Law O) (M : Machine T I O) (ok : Exact M read K)
    (c h : ℝ) (B : Budget w W) :
    (∀ u, Direct ((fake M).tree u)) ∧ Exact (fake M) read K ∧
    directCost p read (fake M) c w - physical d p read M (bill c h w) ≤
      -h * physical d p read M hitZ + d.δ * W * physical d p read M both / 2 :=
  ⟨fake_direct M, fake_exact ok, total_bound d p read M c h B⟩

/-! ## Comparison to the direct optimum -/

def directCosts (p : Law Y) (read : Y → I → Bool) (K : Bool → Y → Law O)
    (c : ℝ) (w : I → ℝ) : Set ℝ :=
  {v | ∃ (U : Type) (_ : Fintype U) (N : Machine U I O),
    (∀ t, Direct (N.tree t)) ∧ Exact N read K ∧ v = directCost p read N c w}

/-- No existence of minimizers is needed for the comparison. -/
theorem optimum_gap (d : Noise) (p : Law Y) (read : Y → I → Bool)
    (K : Bool → Y → Law O) (M : Machine T I O) (ok : Exact M read K)
    {c : ℝ} (hc : 0 ≤ c) (h : ℝ) (B : Budget w W) :
    sInf (directCosts p read K c w) - physical d p read M (bill c h w) ≤
      -h * physical d p read M hitZ + d.δ * W * physical d p read M both / 2 := by
  obtain ⟨hd, he, hu⟩ := simulation d p read K M ok c h B
  have feasible : directCost p read (fake M) c w ∈ directCosts p read K c w :=
    ⟨Bool × T, inferInstance, fake M, hd, he, rfl⟩
  have lower : BddBelow (directCosts p read K c w) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨U, inst, N, _, _, rfl⟩
    have nonneg : ∀ u : Record I O, 0 ≤ directBill c w u := by
      intro u
      have hx : 0 ≤ hitX u := by
        unfold hitX flag
        split <;> norm_num
      exact add_nonneg (B.range u).1 (mul_nonneg hc hx)
    exact Finset.sum_nonneg fun y _ => mul_nonneg (p.nonneg y)
      (Finset.sum_nonneg fun t _ => mul_nonneg (N.tape.nonneg t)
        (div_nonneg (add_nonneg (nonneg _) (nonneg _)) (by norm_num)))
  exact (sub_le_sub_right (csInf_le lower feasible) _).trans hu

/-! ## Checks on the role of independence and suffix charges -/

namespace Test

def coin : Law Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by rw [Fintype.sum_bool]; norm_num

def probes (y : Bool) (_ : Unit) : Bool := y

def channel (_ _ : Bool) := coin

/-- Start from the hint/tape agreement bit. When the block replies disagree,
spend the whole budget to flip the answer according to the auxiliary bit. -/
def exampleTree (t : Bool) : Tree Unit Bool :=
  .askZ fun z => .askX fun x =>
    let b := z == t
    if x = z then .done b else .aux () fun y => .done (if y then !b else b)

def exampleMachine : Machine Bool Unit Bool := ⟨coin, exampleTree⟩

theorem example_exact : Exact exampleMachine probes channel := by
  intro x z y o
  cases x <;> cases z <;> cases y <;> cases o <;>
    norm_num [outputMass, mean, exampleMachine, exampleTree, run,
      probes, channel, coin, Fintype.sum_bool]

/-- Using the original fair tape itself as the fake bit has a fair
marginal and destroys the channel. -/
def coupled : Machine Bool Unit Bool :=
  ⟨coin, fun t => compile t (exampleTree t)⟩

theorem coupled_fails :
    Exact (fake exampleMachine) probes channel ∧
    (∀ t, Direct (coupled.tree t)) ∧
    outputMass coupled (probes false) false false true = 1 ∧
    ¬ Exact coupled probes channel := by
  have bad : outputMass coupled (probes false) false false true = 1 := by
    norm_num [outputMass, mean, coupled, exampleTree, compile, run,
      probes, coin, Fintype.sum_bool]
  refine ⟨fake_exact example_exact, fun _ => compile_direct _ _, bad, ?_⟩
  intro h
  have impossible := h false false false true
  rw [bad] at impossible
  norm_num [channel, coin] at impossible

/-- For the specified simulator the residual coefficient is attained,
even with a non-deterministic, pointwise exact channel and one probe. -/
theorem example_saturates (d : Noise) (p : Law Bool) (c h W : ℝ) (hW : 0 ≤ W) :
    let w : Unit → ℝ := fun _ => W
    Budget w W ∧
    physical d p probes exampleMachine hitZ = 1 ∧
    physical d p probes exampleMachine both = 1 ∧
    directCost p probes (fake exampleMachine) c w -
      physical d p probes exampleMachine (bill c h w) = -h + d.δ * W / 2 := by
  dsimp only
  refine ⟨⟨fun _ => hW, by simp⟩, ?_⟩
  rw [total_identity]
  have hz : ∀ y t x z, hitZ (records probes exampleMachine y t x z) = 1 := by
    intros
    rfl
  have hb : ∀ y t x z, both (records probes exampleMachine y t x z) = 1 := by
    intros
    exact one_mul 1
  have hs : ∀ y t, shift (fun _ => W) (records probes exampleMachine y t) = W := by
    intro y t
    simp [shift, auxBill, records, exampleMachine, exampleTree, run]
  simp only [physical, outer, hz, hb, hs, mean_const, mul_one, true_and]
  ring

end Test

#print axioms fake_exact
#print axioms second_stage
#print axioms total_bound
#print axioms simulation
#print axioms optimum_gap
#print axioms total_identity
#print axioms Test.coupled_fails
#print axioms Test.example_saturates

end TwoFake
