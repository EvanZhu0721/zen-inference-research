import Online
import Composition

/-!
# A common finite simulator for interleaved physical queries

A randomized plan samples a labelled outer tree before seeing its input.
Our invariant tracks the complete vector of outer reads together with the
physical leaf. All intermediate weights are unnormalized. A cut updates
only one factor, even when the choice of the next factor is adaptive.
-/

noncomputable section
open Finset
namespace PrSim.Multi

variable {I K A : Type} [DecidableEq I]

/-! ## Finite random plans

A coin may sample just its chosen continuation. A query must prepare both
continuations, since the tape law cannot depend on the outer input.
-/

structure Plan (I A : Type) where
  R : Type
  [finite : Fintype R]
  tape : Law R
  tree : R → Tree I
  label : ∀ r, (tree r).Leaf → A

attribute [instance] Plan.finite

namespace Plan

/-- Flags after running the tree, including any incoming reads. -/
def finish (d : Tree I) (y a : Bits I) : Bits I :=
  fun i => if d.hit i y = 1 then true else a i

theorem finish_ask (i : I) (k : Bool → Tree I) (y a : Bits I) :
    finish (.ask i k) y a = finish (k (y i)) y (Function.update a i true) := by
  funext j
  by_cases h : i = j
  · subst j
    simp [finish, Tree.hit]
  · simp [finish, Tree.hit, h, Ne.symm h]

def eval (s : Plan I A) (y a : Bits I) (f : A → Bits I → ℝ) : ℝ :=
  s.tape.mean fun r => f (s.label r ((s.tree r).run y)) (finish (s.tree r) y a)

def ret (v : A) : Plan I A where
  R := Unit
  tape := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  tree _ := .stop
  label _ _ := v

theorem eval_ret (v : A) (y a : Bits I) (f : A → Bits I → ℝ) :
    (ret v).eval y a f = f v a := by
  have h : finish .stop y a = a := by funext i; simp [finish, Tree.hit]
  simp [eval, ret, Law.mean, h]

def lottery (w : Bool → ℝ) (hw : ∀ b, 0 ≤ w b) : Law Bool where
  mass := OnlineRead.norm w
  nonneg := (OnlineRead.norm_lottery hw).1
  total := by
    rw [Fintype.sum_bool, add_comm]
    exact (OnlineRead.norm_lottery hw).2

def coin (w : Bool → ℝ) (hw : ∀ b, 0 ≤ w b) (k : Bool → Plan I A) : Plan I A where
  R := (b : Bool) × (k b).R
  tape := (lottery w hw).joint (D := fun b => (k b).R) fun b => (k b).tape
  tree r := (k r.1).tree r.2
  label r := (k r.1).label r.2

theorem eval_coin (w : Bool → ℝ) (hw : ∀ b, 0 ≤ w b) (k : Bool → Plan I A)
    (y a : Bits I) (f : A → Bits I → ℝ) :
    (coin w hw k).eval y a f =
      OnlineRead.mix (OnlineRead.norm w) (fun b => (k b).eval y a f) := by
  unfold eval
  simp only [coin, Law.mean_joint]
  rw [Law.mean, Fintype.sum_bool, add_comm]
  rfl

abbrev Both (k : Bool → Plan I A) := (_ : (k false).R) × (k true).R

def pick (k : Bool → Plan I A) (r : Both k) : (b : Bool) → (k b).R
  | false => r.1
  | true => r.2

def query (i : I) (k : Bool → Plan I A) : Plan I A where
  R := Both k
  tape := (k false).tape.joint (D := fun _ => (k true).R) fun _ => (k true).tape
  tree r := .ask i (fun b => (k b).tree (pick k r b))
  label r v := (k v.1).label (pick k r v.1) v.2

theorem eval_query (i : I) (k : Bool → Plan I A) (y a : Bits I) (f : A → Bits I → ℝ) :
    (query i k).eval y a f = (k (y i)).eval y (Function.update a i true) f := by
  unfold eval
  simp only [query, Law.mean_joint, finish_ask, Tree.run]
  cases y i <;> simp only [pick, Law.mean_const]

/-- Syntactic disjointness on every branch, including zero-mass tapes. -/
def Fresh : Tree I → Bits I → Prop
  | .stop, _ => True
  | .ask i k, a => a i = false ∧ ∀ b, Fresh (k b) (Function.update a i true)

def Once (s : Plan I A) (a : Bits I) := ∀ r, Fresh (s.tree r) a

theorem once_coin {w : Bool → ℝ} {hw : ∀ b, 0 ≤ w b} {k : Bool → Plan I A}
    {a : Bits I} (h : ∀ b, (k b).Once a) : (coin w hw k).Once a :=
  fun r => h r.1 r.2

theorem once_query {i : I} {k : Bool → Plan I A} {a : Bits I}
    (hi : a i = false) (h : ∀ b, (k b).Once (Function.update a i true)) :
    (query i k).Once a :=
  fun r => ⟨hi, fun b => h b (pick k r b)⟩

end Plan

/-! ## Local populations and a cached step -/

/-- A pair of subdistributions at one physical prefix. -/
structure Source (K : Type) where
  w : OnlineRead.PairLaw (Bits K) ℝ
  ok : OnlineRead.Nonneg w

def answer (k : K) (x : Bits K) := x k

namespace Source

def cut (s : Source K) (k : K) (j : Bool) : Source K where
  w := OnlineRead.cut answer s.w k j
  ok := OnlineRead.cut_nonneg answer s.ok k j

variable [DecidableEq K] [Fintype K]

def start (μ : Bool → Law (Bits K)) : Source K where
  w b := (μ b).mass
  ok b := (μ b).nonneg

/-- False is the unread population, true the informed population. -/
def pop (s : Source K) (b : Bool) : Bool → ℝ
  | false => OnlineRead.common s.w
  | true => OnlineRead.mass s.w b - OnlineRead.common s.w

theorem pop_sum (s : Source K) (b : Bool) :
    ∑ a, s.pop b a = OnlineRead.mass s.w b := by
  rw [Fintype.sum_bool, pop, pop, sub_add_cancel]

open OnlineRead (kept rest gate_nonneg kept_nonneg rest_nonneg)

def informed (s : Source K) (k : K) (next : Option Bool → Bool → Plan I A)
    (b : Bool) : Plan I A :=
  Plan.coin (rest answer s.w k b) (rest_nonneg answer s.w k b) (next (some b))

def step (s : Source K) (i : I) (k : K) (next : Option Bool → Bool → Plan I A) :
    Option Bool → Plan I A
  | some b => s.informed k next b
  | none => Plan.coin (OnlineRead.gate answer s.w k) (gate_nonneg answer s.ok k) fun buy =>
      if buy then Plan.query i (s.informed k next)
      else Plan.coin (kept answer s.w k) (kept_nonneg answer s.ok k) (next none)

end Source

def store (y a : Bits I) (i : I) : Option Bool := if a i then some (y i) else none
def known (c : I → Option Bool) : Bits I := fun i => (c i).isSome

def offStore (y : Bits I) (i : I) (u : Others i Bool) : I → Option Bool :=
  plug i (fun j => if u j then some (y j) else none) none

theorem store_plug (y : Bits I) (i : I) (u : Others i Bool) (a : Bool) :
    store y (plug i u a) =
      Function.update (offStore y i u) i (if a then some (y i) else none) := by
  funext j
  by_cases h : j = i
  · subst j; simp [store]
  · simp [store, h, offStore, off_plug i _ _ h]

theorem mark_plug (i : I) (u : Others i Bool) (a : Bool) :
    Function.update (plug i u a) i true = plug i u true := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h, off_plug i u _ h]

theorem known_update (c : I → Option Bool) (i : I) (b : Option Bool) :
    known (Function.update c i b) = Function.update (known c) i b.isSome := by
  funext j
  by_cases h : j = i
  · subst j; simp [known]
  · simp [known, h]

variable [DecidableEq K] [Fintype K]

theorem Source.step_once (s : Source K) (i : I) (k : K)
    (next : Option Bool → Bool → Plan I A) (c : I → Option Bool)
    (hn : ∀ b j, (next b j).Once (known (Function.update c i b))) :
    (s.step i k next (c i)).Once (known c) := by
  simp only [known_update] at hn
  have same : Function.update (known c) i (c i).isSome = known c := by
    exact Function.update_eq_self i (known c)
  cases hc : c i with
  | some b =>
    rw [hc] at same
    apply Plan.once_coin
    intro j
    rw [← same]
    exact hn (some b) j
  | none =>
    rw [hc] at same
    apply Plan.once_coin
    intro buy
    cases buy
    · apply Plan.once_coin
      intro j
      rw [← same]
      exact hn none j
    · apply Plan.once_query (by simp [known, hc])
      intro b
      exact Plan.once_coin (hn (some b))

/-- One-dimensional balance tested against arbitrary future plans.
The incoming read mask and the cached value change together. -/
theorem Source.balance (s : Source K) (i : I) (k : K)
    (next : Option Bool → Bool → Plan I A) (y : Bits I) (u : Others i Bool)
    (f : A → Bits I → ℝ) :
    (∑ a : Bool, s.pop (y i) a *
      (s.step i k next (if a then some (y i) else none)).eval y (plug i u a) f) =
    ∑ j : Bool, ∑ a : Bool, (s.cut k j).pop (y i) a *
      (next (if a then some (y i) else none) j).eval y (plug i u a) f := by
  let g := fun j => (next none j).eval y (plug i u false) f
  let h := fun j => (next (some (y i)) j).eval y (plug i u true) f
  have tr := OnlineRead.transfer answer s.ok k (y i) g h
  simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, step,
    Plan.eval_coin, informed, Plan.eval_query, mark_plug, pop, OnlineRead.mix]
  simp only [OnlineRead.mix, Bool.false_eq_true, if_false, if_true] at tr
  rw [add_comm]
  refine tr.trans ?_
  simp only [OnlineRead.rest, OnlineRead.kept, g, h, cut]
  ring

abbrev Bank (I K : Type) := I → Source K

def splitAt (P : Bank I K) (i : I) (k : K) (j : Bool) : Bank I K :=
  Function.update P i ((P i).cut k j)

def build : (t : Tree (I × K)) → Bank I K → (I → Option Bool) → (t.Leaf → A) → Plan I A
  | .stop, _, _, tag => Plan.ret (tag ())
  | .ask (i,k) n, P, c, tag =>
    (P i).step i k (fun b j =>
      build (n j) (splitAt P i k j) (Function.update c i b)
        (fun l => tag ⟨j,l⟩)) (c i)

theorem build_once (t : Tree (I × K)) (P : Bank I K) (c : I → Option Bool)
    (tag : t.Leaf → A) : (build t P c tag).Once (known c) := by
  induction t generalizing P c with
  | stop => exact fun _ => trivial
  | ask q n ih =>
    rcases q with ⟨i,k⟩
    rw [build]
    exact Source.step_once _ _ _ _ _ fun _ j => ih j _ _ _

/-! ## Tensoring the one-coordinate balance -/

variable [Fintype I]

def weightAt (P : Bank I K) (y a : Bits I) :=
  ∏ i, (P i).pop (y i) (a i)

def weigh (P : Bank I K) (y : Bits I) (f : Bits I → ℝ) :=
  ∑ a, weightAt P y a * f a

theorem weigh_split (P : Bank I K) (y : Bits I) (i : I) (f : Bits I → ℝ) :
    weigh P y f =
      ∑ u : Others i Bool, (∏ j : {j : I // j ≠ i}, (P j).pop (y j) (u j)) *
        ∑ a : Bool, (P i).pop (y i) a * f (plug i u a) := by
  unfold weigh
  rw [sum_plug i]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [weightAt, prod_split i, self_plug, mul_comm ((P i).pop _ _), mul_assoc]
  congr 2
  funext j
  rw [off_plug _ _ _ j.property]

/-- Cutting block i leaves the weight of every other flag unchanged. -/
theorem balance (P : Bank I K) (i : I) (k : K) (y : Bits I)
    (next : (I → Option Bool) → Bool → Plan I A) (f : A → Bits I → ℝ) :
    weigh P y (fun a => ((P i).step i k
        (fun b => next (Function.update (store y a) i b)) (store y a i)).eval y a f) =
    ∑ j : Bool, weigh (splitAt P i k j) y
      (fun a => (next (store y a) j).eval y a f) := by
  rw [weigh_split _ _ i]
  simp_rw [weigh_split _ _ i]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have off (j : Bool) (h : {j : I // j ≠ i}) : splitAt P i k j h = P h :=
    Function.update_noteq h.property _ _
  have at_i (j : Bool) : splitAt P i k j i = (P i).cut k j := Function.update_same _ _ _
  simp only [off, at_i, ← mul_sum, store_plug y i u, Function.update_same,
    Function.update_idem]
  exact congrArg (fun r => (∏ h : {h : I // h ≠ i}, (P h).pop (y h) (u h)) * r)
    ((P i).balance i k (fun b => next (Function.update (offStore y i u) i b))
      y u f)

/-- Each physical leaf imposes one sequence of cuts on each source. -/
def terminal : (t : Tree (I × K)) → Bank I K → t.Leaf → Bank I K
  | .stop, P, _ => P
  | .ask (i,k) n, P, l => terminal (n l.1) (splitAt P i k l.1) l.2

theorem sum_ask {Q : Type} (q : Q) (n : Bool → Tree Q) (g : (Tree.ask q n).Leaf → ℝ) :
    ∑ l, g l = ∑ b, ∑ l : (n b).Leaf, g ⟨b,l⟩ :=
  Law.sum_fibers (D := fun b => (n b).Leaf) g

theorem sum_stop {Q : Type} (g : (Tree.stop : Tree Q).Leaf → ℝ) : ∑ l, g l = g () := by
  change (∑ l : Unit, g l) = g ()
  simp

/-- Joint identity, with no reachability or positive-mass hypothesis. -/
theorem invariant (t : Tree (I × K)) (P : Bank I K) (y : Bits I)
    (tag : t.Leaf → A) (f : A → Bits I → ℝ) :
    weigh P y (fun a => (build t P (store y a) tag).eval y a f) =
      ∑ l, weigh (terminal t P l) y (f (tag l)) := by
  induction t generalizing P with
  | stop =>
    rw [sum_stop]
    simp only [build, Plan.eval_ret, terminal]
  | ask q n ih =>
    rcases q with ⟨i,k⟩
    let next := fun (c : I → Option Bool) j =>
      build (n j) (splitAt P i k j) c (fun l => tag ⟨j,l⟩)
    simp only [build]
    refine (balance P i k y next f).trans ?_
    rw [sum_ask]
    exact sum_congr rfl fun j _ => ih j _ _

def initial (μ : Bool → Law (Bits K)) : Bank I K := fun _ => Source.start μ

def emptyMask (I : Type) : Bits I := fun _ => false

theorem weigh_initial (μ : Bool → Law (Bits K)) (y : Bits I) (f : Bits I → ℝ) :
    weigh (initial μ) y f = f (emptyMask I) := by
  unfold weigh
  rw [sum_eq_single (emptyMask I)]
  · simp [weightAt, initial, emptyMask, Source.pop, OnlineRead.common,
      OnlineRead.mass, Source.start, Law.total]
  · intro a _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have ht : a i = true := by simpa [emptyMask] using hi
    unfold weightAt
    rw [prod_eq_zero (mem_univ i) (by
      simp [ht, initial, Source.pop, OnlineRead.common, OnlineRead.mass,
        Source.start, Law.total]), zero_mul]
  · simp

def plan (μ : Bool → Law (Bits K)) (t : Tree (I × K)) : Plan I t.Leaf :=
  build t (initial μ) (fun _ => none) id

theorem plan_once (μ : Bool → Law (Bits K)) (t : Tree (I × K)) :
    (plan μ t).Once (emptyMask I) :=
  build_once _ _ _ _

theorem joint (μ : Bool → Law (Bits K)) (t : Tree (I × K)) (y : Bits I)
    (f : t.Leaf → Bits I → ℝ) :
    (plan μ t).eval y (emptyMask I) f =
      ∑ l, weigh (terminal t (initial μ) l) y (f l) := by
  have h := invariant t (initial μ) y id f
  rw [weigh_initial] at h
  exact h

/-! ## Physical leaf marginal -/

def density (P : Bank I K) (y : Bits I) (x : I → Bits K) :=
  ∏ i, (P i).w (y i) (x i)

theorem density_split (P : Bank I K) (y : Bits I) (x : I → Bits K) (i : I)
    (k : K) (j : Bool) :
    density (splitAt P i k j) y x = if x i k = j then density P y x else 0 := by
  have off (h : {j : I // j ≠ i}) : splitAt P i k j h = P h :=
    Function.update_noteq h.property _ _
  have at_i : splitAt P i k j i = (P i).cut k j := Function.update_same _ _ _
  unfold density
  rw [prod_split i, prod_split i (fun l => (P l).w (y l) (x l))]
  simp only [off, at_i, Source.cut, OnlineRead.cut, answer, ite_mul, zero_mul]

theorem marginal (P : Bank I K) (y : Bits I) (c : ℝ) :
    weigh P y (fun _ => c) = ∑ x, density P y x * c := by
  simp only [weigh, weightAt, density, ← sum_mul,
    ← Fintype.prod_sum (fun i => (P i).pop (y i)),
    ← Fintype.prod_sum (fun i => (P i).w (y i)), Source.pop_sum]
  rfl

/-- A fixed physical input contributes to precisely its own path. -/
theorem route_density (t : Tree (I × K)) (P : Bank I K) (y : Bits I)
    (x : I → Bits K) (f : t.Leaf → ℝ) :
    (∑ l, density (terminal t P l) y x * f l) =
      density P y x * f (t.run (Function.uncurry x)) := by
  induction t generalizing P with
  | stop => rw [sum_stop]; rfl
  | ask q n ih =>
    rcases q with ⟨i,k⟩
    rw [sum_ask]
    have branch (j : Bool) :
        (∑ l : (n j).Leaf, density (terminal (.ask (i,k) n) P ⟨j,l⟩) y x * f ⟨j,l⟩) =
          density (splitAt P i k j) y x * f ⟨j, (n j).run (Function.uncurry x)⟩ :=
      ih j (splitAt P i k j) (fun l => f ⟨j,l⟩)
    simp only [branch, density_split, ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_univ _)]
    rfl

theorem leaf (μ : Bool → Law (Bits K)) (t : Tree (I × K)) (y : Bits I) :
    (draws μ y).map t.run =
      (plan μ t).tape.map (fun r => (plan μ t).label r (((plan μ t).tree r).run y)) := by
  apply Law.by_test
  intro f
  rw [Law.mean_map, Law.mean_map, draws, Law.mean_map]
  symm
  refine (joint μ t y (fun l _ => f l)).trans ?_
  simp_rw [marginal]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => route_density t (initial μ) y x f

/-! ## One distinguished flag and the restricted tree

Fix the other physical strings in advance. Their likelihood is zero on
every branch inconsistent with them. The remaining leaves contribute
exactly the populations of the hardwired tree.
-/

def outside (P : Bank I K) (i : I) (z : Others i Bool) (x : Others i (Bits K)) :=
  ∏ j : {j : I // j ≠ i}, (P j).w (z j) (x j)

theorem outside_self (P : Bank I K) (i : I) (z : Others i Bool)
    (x : Others i (Bits K)) (k : K) (a : Bool) :
    outside (splitAt P i k a) i z x = outside P i z x := by
  exact prod_congr rfl fun h _ => by rw [splitAt, Function.update_noteq h.property]

theorem outside_other (P : Bank I K) (i : I) (z : Others i Bool)
    (x : Others i (Bits K)) {j : I} (hj : j ≠ i) (k : K) (a : Bool) :
    outside (splitAt P j k a) i z x =
      if x ⟨j,hj⟩ k = a then outside P i z x else 0 := by
  let Q : Bank {j : I // j ≠ i} K := fun h => P h
  have eq : (fun h : {j : I // j ≠ i} => splitAt P j k a h) =
      splitAt Q ⟨j,hj⟩ k a := by
    funext h
    by_cases e : h.val = j
    · have he : h = ⟨j,hj⟩ := Subtype.ext e
      subst h
      simp [splitAt, Q]
    · have he : h ≠ ⟨j,hj⟩ := fun he => e (congrArg Subtype.val he)
      simp [splitAt, Q, he, e]
  change density (fun h : {j : I // j ≠ i} => splitAt P j k a h) z x = _
  rw [eq]
  exact density_split Q z x ⟨j,hj⟩ k a

theorem one_flag (P : Bank I K) (i : I) (z : Others i Bool) (b : Bool)
    (g : Bool → ℝ) :
    weigh P (plug i z b) (fun a => g (a i)) =
      ∑ x, outside P i z x * ∑ a, (P i).pop b a * g a := by
  rw [weigh_split _ _ i]
  have off (h : {j : I // j ≠ i}) : plug i z b h = z h := off_plug _ _ _ h.property
  simp only [off, self_plug, outside, ← sum_mul,
    ← Fintype.prod_sum (fun h : {j : I // j ≠ i} => (P h).pop (z h)),
    ← Fintype.prod_sum (fun h : {j : I // j ≠ i} => (P h).w (z h)), Source.pop_sum]
  rfl

def single : (d : Tree K) → Source K → d.Leaf → Source K
  | .stop, s, _ => s
  | .ask k n, s, l => single (n l.1) (s.cut k l.1) l.2

def score (d : Tree K) (s : Source K) (g : Source K → ℝ) :=
  ∑ l, g (single d s l)

theorem score_ask (k : K) (n : Bool → Tree K) (s : Source K) (g : Source K → ℝ) :
    score (.ask k n) s g = ∑ a, score (n a) (s.cut k a) g := by
  rw [score, sum_ask]
  rfl

/-- Run one copy of the imported online kernel on block i. Every other
answer comes from x. The final tag retains the entire physical path. -/
def replay (i : I) (x : Others i (Bits K)) :
    (t : Tree (I × K)) → Source K → Option Bool → (t.Leaf → A) → OnlineRead.Program ℝ K A
  | .stop, _, _, tag => .done (tag ())
  | .ask (j,k) n, s, c, tag =>
    if h : j = i then
      OnlineRead.step answer s.w k c fun cache a =>
        replay i x (n a) (s.cut k a) cache (fun l => tag ⟨a,l⟩)
    else
      let a := x ⟨j,h⟩ k
      replay i x (n a) s c (fun l => tag ⟨a,l⟩)

theorem replay_safe (i : I) (x : Others i (Bits K)) (t : Tree (I × K))
    (s : Source K) (c : Option Bool) (tag : t.Leaf → A) :
    OnlineRead.Safe (replay i x t s c tag) c.isNone := by
  induction t generalizing s c with
  | stop => exact trivial
  | ask q n ih =>
    rcases q with ⟨j,k⟩
    rw [replay]
    split
    · exact OnlineRead.step_safe answer s.ok k c fun _ a => ih a _ _ _
    · exact ih _ _ _ _

def count (a : Bool) : ℕ := if a then 1 else 0

def reward (s : Source K) (b : Bool) (g : ℕ → ℝ) :=
  ∑ a, s.pop b a * g (count a)

theorem reward_eq (s : Source K) (b : Bool) (g : ℕ → ℝ) :
    reward s b g =
      OnlineRead.common s.w * g 0 + (OnlineRead.mass s.w b - OnlineRead.common s.w) * g 1 := by
  rw [reward, Fintype.sum_bool, add_comm]
  rfl

/-- For fixed off-block strings only their consistent answers survive.
The distinguished steps obey the single-program incoming-mass identity. -/
theorem hardwire (t : Tree (I × K)) (P : Bank I K) (i : I) (z : Others i Bool)
    (x : Others i (Bits K)) (b : Bool) (tag : t.Leaf → A) (f : A → ℕ → ℝ) :
    (∑ l, outside (terminal t P l) i z x * reward (terminal t P l i) b (f (tag l))) =
      outside P i z x * OnlineRead.incoming (P i).w b
        (fun c => replay i x t (P i) c tag) f := by
  induction t generalizing P with
  | stop => rw [sum_stop, reward_eq]; rfl
  | ask q n ih =>
    rcases q with ⟨j,k⟩
    rw [sum_ask]
    have branch (a : Bool) :
        (∑ l : (n a).Leaf, outside (terminal (.ask (j,k) n) P ⟨a,l⟩) i z x *
          reward (terminal (.ask (j,k) n) P ⟨a,l⟩ i) b (f (tag ⟨a,l⟩))) =
        outside (splitAt P j k a) i z x *
          OnlineRead.incoming (splitAt P j k a i).w b
            (fun c => replay i x (n a) (splitAt P j k a i) c (fun l => tag ⟨a,l⟩)) f :=
      ih a (splitAt P j k a) (fun l => tag ⟨a,l⟩)
    simp only [branch]
    by_cases h : j = i
    · subst j
      simp only [outside_self, replay, dif_pos True.intro]
      rw [OnlineRead.incoming_step answer (P i).ok, Fintype.sum_bool, add_comm, mul_add]
      simp only [splitAt, Function.update_same]
      rfl
    · have at_i (a : Bool) : splitAt P j k a i = P i := Function.update_noteq (Ne.symm h) _ _
      simp only [outside_other P i z x h, at_i, ite_mul, zero_mul, replay, dif_neg h]
      rw [sum_ite_eq, if_pos (mem_univ _)]

/-- Joint replacement for any test of the full physical leaf and the
read count of i. This uses the actual one-bit program on the right. -/
theorem hybrid_joint (μ : Bool → Law (Bits K)) (t : Tree (I × K)) (i : I)
    (z : Others i Bool) (b : Bool) (f : t.Leaf → ℕ → ℝ) :
    (plan μ t).eval (plug i z b) (emptyMask I) (fun l a => f l (count (a i))) =
      (blocks μ z).mean fun x =>
        OnlineRead.expect b (replay i x t (Source.start μ) none id) f := by
  rw [joint]
  have flag (P : Bank I K) (l : t.Leaf) :
      weigh P (plug i z b) (fun a => f l (count (a i))) =
        ∑ x, outside P i z x * reward (P i) b (f l) :=
    one_flag P i z b (fun a => f l (count a))
  simp_rw [flag]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => (hardwire t (initial μ) i z x b id f).trans ?_
  have ht (a : Bool) : OnlineRead.mass ((initial μ : Bank I K) i).w a = 1 := (μ a).total
  simp only [OnlineRead.incoming, OnlineRead.common, ht, min_self, one_mul, sub_self,
    zero_mul, add_zero]
  rfl

theorem replay_score (i : I) (x : Others i (Bits K)) (t : Tree (I × K))
    (s : Source K) (b : Bool) (tag : t.Leaf → A) (g : ℕ → ℝ) :
    OnlineRead.incoming s.w b (fun c => replay i x t s c tag) (fun _ => g) =
      score (restrictTree i x t) s (fun p => reward p b g) := by
  induction t generalizing s with
  | stop => rw [restrictTree, score, sum_stop, reward_eq]; rfl
  | ask q n ih =>
    rcases q with ⟨j,k⟩
    by_cases h : j = i
    · subst j
      simp only [replay, dif_pos True.intro]
      rw [OnlineRead.incoming_step answer s.ok, restrictTree, dif_pos rfl, score_ask,
        Fintype.sum_bool, add_comm]
      exact congrArg₂ (· + ·)
        (ih true (s.cut k true) (fun l => tag ⟨true,l⟩))
        (ih false (s.cut k false) (fun l => tag ⟨false,l⟩))
    · simp only [replay, dif_neg h, restrictTree]
      exact ih (x ⟨j,h⟩ k) s (fun l => tag ⟨x ⟨j,h⟩ k,l⟩)

theorem hybrid (μ : Bool → Law (Bits K)) (t : Tree (I × K)) (i : I)
    (z : Others i Bool) (b : Bool) (g : Bool → ℝ) :
    (plan μ t).eval (plug i z b) (emptyMask I) (fun _ a => g (a i)) =
      (blocks μ z).mean fun x =>
        score (restrictTree i x t) (Source.start μ) (fun s => ∑ a, s.pop b a * g a) := by
  let test := fun n : ℕ => g (decide (n ≠ 0))
  have eq (a : Bool) : test (count a) = g a := by cases a <;> rfl
  have h := hybrid_joint μ t i z b (fun _ => test)
  simp only [eq] at h
  refine h.trans (congrArg (blocks μ z).mean (funext fun x => ?_))
  have ht (a : Bool) : OnlineRead.mass (Source.start μ).w a = 1 := (μ a).total
  have hs := replay_score i x t (Source.start μ) b id test
  simp only [OnlineRead.incoming, OnlineRead.common, ht, min_self, one_mul, sub_self,
    zero_mul, add_zero, reward, eq] at hs
  exact hs

/-! ## Read probability and composition -/

open scoped Classical in
theorem single_apply (d : Tree K) (s : Source K) (l : d.Leaf) (b : Bool) (x : Bits K) :
    (single d s l).w b x = if d.run x = l then s.w b x else 0 := by
  induction d generalizing s with
  | stop =>
    change Unit at l
    cases l
    simp [Tree.run, single]
  | ask k n ih =>
    change (a : Bool) × (n a).Leaf at l
    rcases l with ⟨a,l⟩
    rw [single, ih a]
    by_cases h : x k = a
    · subst a
      have eq : (Tree.ask k n).run x = ⟨x k,l⟩ ↔ (n (x k)).run x = l := by
        constructor
        · intro he
          change (⟨x k,(n (x k)).run x⟩ : (a : Bool) × (n a).Leaf) = ⟨x k,l⟩ at he
          cases he
          rfl
        · exact fun he => congrArg (fun v => Sigma.mk (x k) v) he
      simp [Source.cut, OnlineRead.cut, answer, eq]
    · have hn : (Tree.ask k n).run x ≠ ⟨a,l⟩ := fun he => h (congrArg Sigma.fst he)
      simp [Source.cut, OnlineRead.cut, answer, hn, h]

theorem single_mass (μ : Bool → Law (Bits K)) (d : Tree K) (l : d.Leaf) (b : Bool) :
    OnlineRead.mass (single d (Source.start μ) l).w b = ((μ b).map d.run).mass l := by
  classical
  unfold OnlineRead.mass
  simp only [single_apply, Law.map, Source.start]

def indicator (b : Bool) : ℝ := if b then 1 else 0

theorem score_read (μ : Bool → Law (Bits K)) (d : Tree K) (b : Bool) :
    score d (Source.start μ) (fun s => ∑ a, s.pop b a * indicator a) = d.tau μ := by
  simp only [score, Fintype.sum_bool, indicator, Bool.false_eq_true, if_true, if_false,
    mul_one, mul_zero, add_zero, Source.pop, OnlineRead.common, single_mass,
    sum_sub_distrib, Law.total, Tree.tau, Law.tv_overlap]

theorem hit_indicator (d : Tree I) (y : Bits I) (i : I) :
    indicator (Plan.finish d y (emptyMask I) i) = d.hit i y := by
  unfold indicator Plan.finish emptyMask
  induction d with
  | stop => simp [Tree.hit]
  | ask j n ih =>
    by_cases h : j = i
    · simp [Tree.hit, h]
    · rw [Tree.hit, if_neg h]
      exact ih (y j)

theorem read (μ : Bool → Law (Bits K)) (t : Tree (I × K)) (i : I)
    (z : Others i Bool) (b : Bool) :
    (plan μ t).tape.mean (fun r => ((plan μ t).tree r).hit i (plug i z b)) =
      (blocks μ z).mean fun x => (restrictTree i x t).tau μ := by
  have h := hybrid μ t i z b indicator
  simp only [Plan.eval, hit_indicator, score_read] at h
  exact h

/-- One finite tape law, tree and renderer simultaneously serve every input. -/
def simulator (μ : Bool → Law (Bits K)) (t : Tree (I × K)) :
    Simulator μ t (plan μ t).R where
  tape := (plan μ t).tape
  outer := (plan μ t).tree
  render := (plan μ t).label
  leaf := leaf μ t
  read i z := read μ t i z false

theorem exists_simulator (μ : Bool → Law (Bits K)) (t : Tree (I × K)) :
    ∃ (R : Type) (_ : Fintype R), Nonempty (Simulator μ t R) :=
  ⟨(plan μ t).R, (plan μ t).finite, ⟨simulator μ t⟩⟩

/-- The simulator premise of PrSim.composition is discharged. -/
theorem composition (ν : Bool → Law (Bits I)) (μ : Bool → Law (Bits K))
    {F : ℝ → ℝ} {C L : ℝ} (hC : 0 ≤ C) (inner : Priced μ F C)
    (outer : OuterBound ν F L) : Priced (compose ν μ) F (C * L) :=
  PrSim.composition ν μ hC inner (exists_simulator μ) outer

/-! ## Sharpness for physical positions -/

def volume (P : Bank I K) (y : Bits I) :=
  ∏ i, OnlineRead.mass (P i).w (y i)

/-- Independent check of the physical likelihood, without the plan. -/
theorem physical_mass (μ : Bool → Law (Bits K)) (t : Tree (I × K))
    (y : Bits I) (l : t.Leaf) :
    ((draws μ y).map t.run).mass l = volume (terminal t (initial μ) l) y := by
  classical
  let e := fun a : t.Leaf => if a = l then (1 : ℝ) else 0
  have delta (u : Law t.Leaf) : u.mass l = u.mean e := by
    simp [Law.mean, e, mul_ite]
  rw [delta, Law.mean_map, draws, Law.mean_map]
  unfold volume OnlineRead.mass
  rw [Fintype.prod_sum (fun i => (terminal t (initial μ) l i).w (y i))]
  refine sum_congr rfl fun x _ => ?_
  have h := route_density t (initial μ) y x e
  simp only [e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at h
  simp only [e, mul_ite, mul_one, mul_zero]
  exact h.symm

theorem scale_min (c u v : ℝ) (hc : 0 ≤ c) :
    min (u * c) (v * c) = min u v * c := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h hc)]

/-- At each leaf, changing the distinguished bit keeps every other
likelihood factor fixed. Hence unread mass is the entire common part. -/
theorem excess (P : Bank I K) (i : I) (z : Others i Bool) :
    weigh P (plug i z false) (fun a => indicator (a i)) =
      volume P (plug i z false) -
        min (volume P (plug i z false)) (volume P (plug i z true)) := by
  let c := ∏ j : {j : I // j ≠ i}, OnlineRead.mass (P j).w (z j)
  have hc : 0 ≤ c := prod_nonneg fun j _ => sum_nonneg fun x _ => (P j).ok (z j) x
  have fac (b : Bool) :
      volume P (plug i z b) = OnlineRead.mass (P i).w b * c := by
    rw [volume, prod_split i, self_plug]
    congr 2
    funext j
    rw [off_plug _ _ _ j.property]
  rw [one_flag P i z false indicator, fac, fac, scale_min _ _ _ hc, ← sub_mul, ← sum_mul]
  simp only [outside, ← Fintype.prod_sum (fun h : {j : I // j ≠ i} => (P h).w (z h)),
    Fintype.sum_bool, indicator, Bool.false_eq_true, if_false, if_true, mul_one, mul_zero,
    add_zero, Source.pop, OnlineRead.common]
  rw [mul_comm]
  rfl

/-- A second formula for the mean restricted TV uses just the two
unconditional physical leaf laws. -/
theorem global_tv (μ : Bool → Law (Bits K)) (t : Tree (I × K))
    (i : I) (z : Others i Bool) :
    (blocks μ z).mean (fun x => (restrictTree i x t).tau μ) =
      Law.tv ((draws μ (plug i z false)).map t.run)
        ((draws μ (plug i z true)).map t.run) := by
  have h := joint μ t (plug i z false) (fun _ a => indicator (a i))
  simp only [Plan.eval, hit_indicator, read, excess] at h
  rw [h, Law.tv_overlap, ← ((draws μ (plug i z false)).map t.run).total,
    ← sum_sub_distrib]
  simp only [physical_mass]

theorem same_or_hit (d : Tree I) (i : I) (y w : Bits I) (h : ∀ j, j ≠ i → y j = w j) :
    d.run y = d.run w ∨ d.hit i y = 1 := by
  induction d with
  | stop => exact Or.inl rfl
  | ask j k ih =>
    by_cases e : j = i
    · exact Or.inr (by simp [Tree.hit, e])
    rcases ih (y j) with he | hit
    · exact Or.inl ((branch_eq j k y w (y j) rfl (h j e).symm).mpr he)
    · exact Or.inr (by rw [Tree.hit, if_neg e, hit])

section Competitor

variable {R : Type} [Fintype R] [Fintype A]

/-- Retaining the shared tape and then forgetting it gives the usual
coupling bound, stated for any two deterministic observations per tape. -/
theorem shared_tape (ρ : Law R) (g h : R → A) :
    Law.tv (ρ.map g) (ρ.map h) ≤
      ρ.mean fun r => Law.tv (Sign.point (g r)) (Sign.point (h r)) := by
  let forget : ((_ : R) × A) → A := fun p => p.2
  have project (f : R → A) :
      (ρ.joint (D := fun _ => A) (fun r => Sign.point (f r))).map forget = ρ.map f := by
    apply Law.by_test
    intro test
    rw [Law.mean_map, Law.mean_joint, Law.mean_map]
    simp only [Sign.at_point, forget]
  rw [← project g, ← project h, ← Law.tv_joint (D := fun _ => A)]
  exact Law.tv_map _ _ _

/-- Every competitor needs enough reads to cover the variation of any
decoded observation. No correctness or cost identity is assumed. -/
theorem testing (ρ : Law R) (d : R → Tree I) (decode : ∀ r, (d r).Leaf → A)
    (i : I) (z : Others i Bool) (b : Bool) :
    Law.tv (ρ.map fun r => decode r ((d r).run (plug i z false)))
      (ρ.map fun r => decode r ((d r).run (plug i z true))) ≤
      ρ.mean fun r => (d r).hit i (plug i z b) := by
  refine (shared_tape _ _ _).trans (ρ.mono ?_)
  intro r
  rw [hit_pair _ i z b false]
  rcases same_or_hit (d r) i (plug i z false) (plug i z true)
    (fun j hj => by rw [off_plug _ _ _ hj, off_plug _ _ _ hj]) with e | hit
  · rw [e]
    simpa [Law.tv] using (d r).hit_nonneg i (plug i z false)
  · rw [hit, Law.tv_overlap]
    exact sub_le_self _ (sum_nonneg fun _ _ => le_min (Law.nonneg _ _) (Law.nonneg _ _))

/-- Sharp simultaneously for all coordinates and all settings of the
other bits. The competitor need only match this pair of leaf laws. -/
theorem optimal (μ : Bool → Law (Bits K)) (t : Tree (I × K))
    (i : I) (z : Others i Bool) (b : Bool) (ρ : Law R) (d : R → Tree I)
    (decode : ∀ r, (d r).Leaf → t.Leaf)
    (correct : ∀ c : Bool, (draws μ (plug i z c)).map t.run =
      ρ.map fun r => decode r ((d r).run (plug i z c))) :
    (plan μ t).tape.mean (fun r => ((plan μ t).tree r).hit i (plug i z b)) ≤
      ρ.mean fun r => (d r).hit i (plug i z b) := by
  rw [read, global_tv, correct, correct]
  exact testing ρ d decode i z b

end Competitor

/-! ## Why replacing leaves by output labels fails

The two one-coordinate TVs of the AND output both vanish at 00.
Every correct randomized tree must nevertheless start by reading a bit.
-/
namespace Merged

def physical : Tree (Bool × Unit) :=
  .ask (false, ()) fun _ => .ask (true, ()) fun _ => .stop

def label (l : physical.Leaf) := l.1 && l.2.1

def observed (y : Bits Bool) : Law Bool :=
  (draws Sign.idLaw y).map fun w => label (physical.run w)

theorem observed_eq (y : Bits Bool) : observed y = Sign.point (y false && y true) := by
  apply Law.by_test
  intro f
  rw [observed, Law.mean_map, draws, Law.mean_map, Sign.at_point]
  have point (x : Bool → Bits Unit) (hx : (blocks Sign.idLaw y).mass x ≠ 0) :
      label (physical.run (Function.uncurry x)) = (y false && y true) :=
    congrArg₂ and (good_blocks Sign.id_support hx false) (good_blocks Sign.id_support hx true)
  rw [← Law.mean_const (blocks Sign.idLaw y) (f _)]
  apply le_antisymm
  · exact Law.mono_on _ fun x hx => le_of_eq (by rw [point x hx])
  · exact Law.mono_on _ fun x hx => le_of_eq (by rw [point x hx])

theorem obstruction :
    (∀ i : Bool, Law.tv (observed (emptyMask Bool))
      (observed (Function.update (emptyMask Bool) i true)) = 0) ∧
    ∀ {R : Type} [Fintype R] (ρ : Law R) (d : R → Tree Bool)
      (out : ∀ r, (d r).Leaf → Bool),
      (∀ y, observed y = ρ.map fun r => out r ((d r).run y)) →
      1 ≤ ρ.mean fun r => (d r).cost (emptyMask Bool) := by
  constructor
  · intro i
    cases i <;> simp [observed_eq, emptyMask, Function.update, Law.tv]
  intro R _ ρ d out correct
  rw [← Law.mean_const ρ 1]
  apply Law.mono_on
  intro r hr
  have support (y : Bits Bool) : out r ((d r).run y) = (y false && y true) := by
    have h := Law.image (u := ρ) (fun s => out s ((d s).run y)) hr
    rw [← correct, observed_eq] at h
    by_contra hn
    simp [Sign.point, Ne.symm hn] at h
  have diff : (d r).run (emptyMask Bool) ≠ (d r).run (fun _ => true) := by
    intro he
    have bad := congrArg (out r) he
    rw [support, support] at bad
    cases bad
  generalize d r = u at diff ⊢
  cases u with
  | stop => exact (diff rfl).elim
  | ask j k =>
    unfold Tree.cost
    have h : (Tree.ask j k).hit j (emptyMask Bool) = 1 := by simp [Tree.hit]
    exact h.ge.trans (single_le_sum (f := fun i => (Tree.ask j k).hit i (emptyMask Bool))
      (fun i _ => Tree.hit_nonneg _ _ _) (mem_univ j))

end Merged

#print axioms invariant
#print axioms joint
#print axioms plan_once
#print axioms leaf
#print axioms replay_safe
#print axioms hybrid_joint
#print axioms hybrid
#print axioms read
#print axioms simulator
#print axioms exists_simulator
#print axioms composition
#print axioms global_tv
#print axioms optimal
#print axioms Merged.obstruction

end PrSim.Multi
