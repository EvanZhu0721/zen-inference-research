import RepeatCost
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Fin

/-!
# The stopped early requests in Chapter 2

A history stores observations newest first. A decision at h can depend on the
whole list, including its length. An edge (h,a) records a request at h and its
outcome a. Nothing about the eventual exit enters the law at this edge.

The only integrability condition is summability of the masses of requests.
We derive the exit law, identify edge sums with expectations on stopped lists,
and construct the six rows of RepeatCost.Early.
-/

noncomputable section
namespace PairPaths

open RepeatCost

variable {α : Type*}

/-- The first coordinate is known before the draw. -/
abbrev Edge (α : Type*) := List α × α

def child (e : Edge α) : List α := e.2 :: e.1

/-- Sum first over draws, then over parent histories. -/
private theorem byRows {ι κ : Type*} {f : ι × κ → ℝ} {g : ι → ℝ} {z : ℝ}
    (hn : ∀ e, 0 ≤ f e) (rows : ∀ i, HasSum (fun j => f (i,j)) (g i))
    (outer : HasSum g z) : HasSum f z := by
  have hs : Summable f := by
    refine (summable_prod_of_nonneg hn).2 ⟨fun i => (rows i).summable, ?_⟩
    exact outer.summable.congr (fun i => (rows i).tsum_eq.symm)
  have ht := hs.hasSum.prod_fiberwise rows
  rw [← ht.unique outer]
  exact hs.hasSum

/-- Split off the empty history. Each nonempty list has one parent. -/
private theorem withRoot {f : List α → ℝ} {z : ℝ}
    (hs : HasSum (fun e : Edge α => f (child e)) z) :
    HasSum f (f [] + z) := by
  classical
  let tail := fun h : List α => if h = [] then (0 : ℝ) else f h
  have inj : Function.Injective (child (α := α)) := by
    rintro ⟨h,a⟩ ⟨k,b⟩ eq
    simp [child] at eq
    exact Prod.ext eq.2 eq.1
  have ht : HasSum tail z := by
    refine (inj.hasSum_iff ?_).mp ?_
    · rintro (_ | ⟨a,h⟩) out
      · simp [tail]
      · exact (out ⟨(h,a), rfl⟩).elim
    · exact hs.congr_fun (fun e => by simp [Function.comp, tail, child])
  refine ((hasSum_ite_eq [] (f [])).add ht).congr_fun ?_
  rintro (_ | ⟨a,h⟩) <;> simp [tail]

inductive Move where
  | ask | read | fold | other

/-- The four weights choose between another request and the three exits.
The kernel includes any extra observable distinctions among draws. -/
structure Policy (α : Type*) where
  choose : List α → Move → ℝ
  choose_nn : ∀ h m, 0 ≤ choose h m
  partition : ∀ h, choose h .ask + choose h .read + choose h .fold + choose h .other = 1
  draw : List α → α → ℝ
  draw_nn : ∀ h a, 0 ≤ draw h a
  normalized : ∀ h, HasSum (draw h) 1

namespace Policy
variable (P : Policy α)

def reach : List α → ℝ
  | [] => 1
  | a :: h => reach h * P.choose h .ask * P.draw h a

def mass (m : Move) (h : List α) := P.reach h * P.choose h m

def stop (h : List α) := P.mass .read h + P.mass .fold h + P.mass .other h

def weight (e : Edge α) := P.reach (child e)

/-- The sum counts one unit per request, including every request on long plays. -/
def FiniteMean := Summable (P.mass .ask)

theorem reach_nn (h : List α) : 0 ≤ P.reach h := by
  induction h with
  | nil => exact zero_le_one
  | cons a h ih => exact mul_nonneg (mul_nonneg ih (P.choose_nn h .ask)) (P.draw_nn h a)

theorem mass_nn (m : Move) (h : List α) : 0 ≤ P.mass m h :=
  mul_nonneg (P.reach_nn h) (P.choose_nn h m)

theorem stop_nn (h : List α) : 0 ≤ P.stop h :=
  add_nonneg (add_nonneg (P.mass_nn .read h) (P.mass_nn .fold h)) (P.mass_nn .other h)

theorem weight_nn (e : Edge α) : 0 ≤ P.weight e := P.reach_nn _

theorem split (h : List α) : P.mass .ask h + P.stop h = P.reach h := by
  unfold stop mass
  rw [← mul_add, ← mul_add, ← mul_add, ← add_assoc, ← add_assoc, P.partition, mul_one]

theorem draws (h : List α) :
    HasSum (fun a => P.weight (h,a)) (P.mass .ask h) := by
  simpa only [mul_one] using (P.normalized h).mul_left (P.mass .ask h)

variable {P}

theorem FiniteMean.edges (hm : P.FiniteMean) :
    HasSum P.weight (∑' h, P.mass .ask h) :=
  byRows P.weight_nn P.draws (Summable.hasSum hm)

theorem FiniteMean.visits (hm : P.FiniteMean) : Summable P.reach :=
  (withRoot (f := P.reach) hm.edges).summable

theorem FiniteMean.moves (hm : P.FiniteMean) (m : Move) : Summable (P.mass m) := by
  refine Summable.of_nonneg_of_le (P.mass_nn m) (fun h => ?_) hm.visits
  rw [← P.split h]
  unfold stop
  cases m <;> linarith only [P.mass_nn .ask h, P.mass_nn .read h, P.mass_nn .fold h,
    P.mass_nn .other h]

/-- Every subtree returns all its incoming mass at finite exits. No
independent assumption of almost sure termination or tail balance. -/
theorem FiniteMean.subtree (hm : P.FiniteMean) (h : List α) :
    HasSum (fun u => P.stop (u ++ h)) (P.reach h) := by
  have sub : Summable (fun u => P.mass .ask (u ++ h)) :=
    (hm.moves .ask).comp_injective (i := fun u => u ++ h)
      (fun _ _ eq => List.append_cancel_right eq)
  have branches := byRows (f := fun e : Edge α => P.weight (e.1 ++ h, e.2))
    (fun _ => P.weight_nn _) (fun u => P.draws (u ++ h)) sub.hasSum
  have nodes := withRoot (f := fun u => P.reach (u ++ h)) branches
  have diff := nodes.sub sub.hasSum
  rw [add_sub_cancel_right] at diff
  exact diff.congr_fun (fun u => by rw [← P.split (u ++ h), add_sub_cancel_left])

theorem FiniteMean.terminates (hm : P.FiniteMean) : HasSum P.stop 1 := by
  simpa only [List.append_nil, reach] using hm.subtree []

end Policy

/-! ## Counting actual requests on stopped lists -/

/-- A marked request on a completed history. Index zero is the last request. -/
abbrev Marked (α : Type*) := Σ h : List α, Fin h.length

def atIndex (h : List α) (i : Fin h.length) : Edge α :=
  (h.drop (i.val + 1), h[i.val])

def pathSum (f : Edge α → ℝ) (h : List α) : ℝ := ∑ i, f (atIndex h i)

theorem pathSum_nil (f : Edge α → ℝ) : pathSum f [] = 0 := by
  simp [pathSum]

theorem pathSum_cons (f : Edge α → ℝ) (a : α) (h : List α) :
    pathSum f (a :: h) = f (h,a) + pathSum f h := by
  unfold pathSum
  exact (Fin.sum_univ_succ (n := h.length)
    (fun i => f (atIndex (a :: h) i))).trans (by simp [atIndex])

theorem pathSum_one (h : List α) : pathSum (fun _ => 1) h = h.length := by
  simp [pathSum]

private theorem marked_ext {p q : Marked α} (hist : p.1 = q.1)
    (pos : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨h,i⟩
  rcases q with ⟨k,j⟩
  change h = k at hist
  subst k
  exact congrArg (Sigma.mk h) (Fin.ext pos)

/-- Mark an edge by recording the observations strictly after it.
The reverse map reconstructs the stopped list and the position of the mark. -/
def splitMark : Marked α ≃ Edge α × List α where
  toFun p := (atIndex p.1 p.2, p.1.take p.2.val)
  invFun p := ⟨p.2 ++ child p.1, ⟨p.2.length, by simp [child]⟩⟩
  left_inv := by
    rintro ⟨h,⟨i,hi⟩⟩
    apply marked_ext
    · change h.take i ++ h[i] :: h.drop (i + 1) = h
      rw [List.getElem_cons_drop, List.take_append_drop]
    · exact List.length_take_of_le hi.le
  right_inv := by
    rintro ⟨⟨h,a⟩,u⟩
    change (((u ++ a :: h).drop (u.length + 1), (u ++ a :: h)[u.length]'(by simp)),
        (u ++ a :: h).take u.length) = ((h,a),u)
    rw [List.take_left, Nat.add_comm, ← List.drop_drop, List.drop_left,
        List.getElem_append_right u (a :: h) (lt_irrefl _)] <;> simp

namespace Policy

variable (P : Policy α)

/-- Edge rewards and their expectation with respect to request occurrences. -/
def bill (f : Edge α → ℝ) := ∑' e, P.weight e * f e

theorem bill_nn {f : Edge α → ℝ} (hf : ∀ e, 0 ≤ f e) : 0 ≤ P.bill f :=
  tsum_nonneg fun e => mul_nonneg (P.weight_nn e) (hf e)

variable {P}

/-- Discrete occupation identity. For each edge, sum over its possible futures
using subtree termination. Regroup marked requests by their terminal history. -/
theorem FiniteMean.reward (hm : P.FiniteMean) {f : Edge α → ℝ}
    (hn : ∀ e, 0 ≤ f e) (hb : ∀ e, f e ≤ 1) :
    HasSum (fun h => P.stop h * pathSum f h) (P.bill f) := by
  have bound : Summable (fun e => P.weight e * f e) :=
    Summable.of_nonneg_of_le (fun e => mul_nonneg (P.weight_nn e) (hn e))
      (fun e => mul_le_of_le_one_right (P.weight_nn e) (hb e)) hm.edges.summable
  let cost := fun p : Edge α × List α => P.stop (p.2 ++ child p.1) * f p.1
  have grouped : HasSum cost (P.bill f) :=
    byRows (fun p => mul_nonneg (P.stop_nn _) (hn p.1))
      (fun e => (hm.subtree (child e)).mul_right (f e)) bound.hasSum
  have marked := splitMark.hasSum_iff.mpr grouped
  refine marked.sigma (fun h => ?_)
  convert hasSum_fintype (fun i : Fin h.length => cost (splitMark ⟨h,i⟩)) using 1
  unfold pathSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change P.stop h * f (atIndex h i) =
    P.stop (h.take i.val ++ h[i.val] :: h.drop (i.val + 1)) * f (atIndex h i)
  rw [List.getElem_cons_drop, List.take_append_drop]

/-- The same mean as the terminal length expectation. -/
theorem FiniteMean.length (hm : P.FiniteMean) :
    HasSum (fun h => P.stop h * (h.length : ℝ)) (∑' h, P.mass .ask h) := by
  have h := hm.reward (f := fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  simpa only [pathSum_one, bill, mul_one, hm.edges.tsum_eq] using h

end Policy

/-! ## Conditioning at the request -/

namespace Policy
variable {P : Policy α}

/-- The conditional law is needed only at histories that actually request.
The reward v can depend on the new observation. The multiplier u cannot. -/
def LocalMean (P : Policy α) (v : Edge α → ℝ) (r : ℝ) :=
  ∀ h, 0 < P.mass .ask h → HasSum (fun a => P.draw h a * v (h,a)) r

theorem FiniteMean.predictable (hm : P.FiniteMean) {v : Edge α → ℝ} {r : ℝ}
    (vn : ∀ e, 0 ≤ v e) (law : P.LocalMean v r)
    {u : List α → ℝ} (un : ∀ h, 0 ≤ u h) (ub : ∀ h, u h ≤ 1) :
    HasSum (fun e => P.weight e * (u e.1 * v e)) (r * ∑' h, P.mass .ask h * u h) := by
  have hs : Summable (fun h => P.mass .ask h * u h) :=
    Summable.of_nonneg_of_le (fun h => mul_nonneg (P.mass_nn _ h) (un h))
      (fun h => mul_le_of_le_one_right (P.mass_nn _ h) (ub h)) hm
  refine byRows (fun e => mul_nonneg (P.weight_nn e) (mul_nonneg (un _) (vn _)))
    (fun h => ?_) (hs.hasSum.mul_left r)
  rcases (P.mass_nn .ask h).eq_or_lt with hz | hp
  · change HasSum (fun a => P.mass .ask h * P.draw h a * (u h * v (h,a)))
      (r * (P.mass .ask h * u h))
    simp only [← hz, zero_mul, mul_zero]
    exact hasSum_zero
  · refine ((law h hp).mul_right (P.mass .ask h * u h)).congr_fun ?_
    intro a
    change P.mass .ask h * P.draw h a * (u h * v (h,a)) = _
    ring

/-- The pre-request count is itself the expectation of a stopped count. -/
theorem FiniteMean.before (hm : P.FiniteMean) {u : List α → ℝ}
    (un : ∀ h, 0 ≤ u h) (ub : ∀ h, u h ≤ 1) :
    HasSum (fun h => P.stop h * pathSum (fun e => u e.1) h)
      (∑' h, P.mass .ask h * u h) := by
  have law : P.LocalMean (fun _ => 1) 1 :=
    fun h _ => by simpa only [mul_one] using P.normalized h
  have he := hm.predictable (fun _ => zero_le_one) law un ub
  simp only [mul_one, one_mul] at he
  simpa only [bill, he.tsum_eq] using
    hm.reward (f := fun e => u e.1) (fun e => un e.1) (fun e => ub e.1)

end Policy

/-! ## The four inventory states and the six ledger rows -/

inductive Kind where
  | D | M | miss
  deriving DecidableEq

inductive Stock where
  | empty | onlyD | onlyM | both
  deriving DecidableEq

def advance : Stock → Kind → Stock
  | .empty, .D => .onlyD
  | .empty, .M => .onlyM
  | .onlyD, .M => .both
  | .onlyM, .D => .both
  | s, _ => s

/-- The same tree can be viewed from either book prefix by changing tag. -/
def stock (tag : Edge α → Kind) : List α → Stock
  | [] => .empty
  | a :: h => advance (stock tag h) (tag (h,a))

def bit (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

theorem bit_nn (p : Prop) [Decidable p] : 0 ≤ bit p := by
  unfold bit
  split <;> simp

theorem bit_le (p : Prop) [Decidable p] : bit p ≤ 1 := by
  unfold bit
  split <;> simp

variable (tag : Edge α → Kind)

def inState (s : Stock) (h : List α) := bit (stock tag h = s)
def isHit (k : Kind) (e : Edge α) := bit (tag e = k)
def hitAt (s : Stock) (k : Kind) (e : Edge α) := inState tag s e.1 * isHit tag k e

theorem hitAt_nn (s : Stock) (k : Kind) (e : Edge α) : 0 ≤ hitAt tag s k e :=
  mul_nonneg (bit_nn _) (bit_nn _)

theorem hitAt_le (s : Stock) (k : Kind) (e : Edge α) : hitAt tag s k e ≤ 1 :=
  (mul_le_of_le_one_right (bit_nn _) (bit_le _)).trans (bit_le _)

def row (v : Stock → ℝ) (hn : ∀ s, 0 ≤ v s) : Cells :=
  ⟨v .empty, v .onlyD, v .onlyM, v .both, hn _, hn _, hn _, hn _⟩

namespace Policy
variable (P : Policy α)

def count (m : Move) (s : Stock) :=
  ∑' h, P.mass m h * inState tag s h

def acts (m : Move) : Cells :=
  row (P.count tag m) (fun _ => tsum_nonneg fun h => mul_nonneg (P.mass_nn m h) (bit_nn _))

def hits (k : Kind) : Cells :=
  row (fun s => P.bill (hitAt tag s k)) (fun s => P.bill_nn (hitAt_nn tag s k))

def early : Early where
  calls := P.acts tag .ask
  hitD := P.hits tag .D
  hitM := P.hits tag .M
  read := P.acts tag .read
  fold := P.acts tag .fold
  other := P.acts tag .other

variable {P} {tag}

theorem FiniteMean.count (hm : P.FiniteMean) (tag : Edge α → Kind) (m : Move) (s : Stock) :
    HasSum (fun h => P.mass m h * inState tag s h) (P.count tag m s) :=
  (Summable.of_nonneg_of_le (fun _ => mul_nonneg (P.mass_nn m _) (bit_nn _))
    (fun _ => mul_le_of_le_one_right (P.mass_nn m _) (bit_le _)) (hm.moves m)).hasSum

theorem FiniteMean.total (hm : P.FiniteMean) (tag : Edge α → Kind) (m : Move) :
    HasSum (P.mass m) (P.acts tag m).total := by
  have pieces := (((hm.count tag m .empty).add (hm.count tag m .onlyD)).add
    (hm.count tag m .onlyM)).add (hm.count tag m .both)
  refine pieces.congr_fun (fun h => ?_)
  unfold inState
  cases stock tag h <;> simp [bit]

theorem FiniteMean.calls (hm : P.FiniteMean) (tag : Edge α → Kind) :
    HasSum (fun h => P.stop h * (h.length : ℝ)) (P.early tag).calls.total := by
  simpa only [(hm.total tag .ask).tsum_eq] using hm.length

theorem FiniteMean.atRate (hm : P.FiniteMean) {k : Kind} {p : ℝ}
    (law : P.LocalMean (isHit tag k) p) :
    AtRate (P.acts tag .ask) (P.hits tag k) p := by
  have each (s : Stock) : P.bill (hitAt tag s k) = p * P.count tag .ask s :=
    (hm.predictable (u := inState tag s) (fun _ => bit_nn _) law
      (fun _ => bit_nn _) (fun _ => bit_le _)).tsum_eq
  exact ⟨each .empty, each .onlyD, each .onlyM, each .both⟩

end Policy

/-! ## Flow conservation holds on each path before taking expectations. -/

theorem pathSum_add (f g : Edge α → ℝ) (h : List α) :
    pathSum (fun e => f e + g e) h = pathSum f h + pathSum g h :=
  Finset.sum_add_distrib

theorem pathSum_sub (f g : Edge α → ℝ) (h : List α) :
    pathSum (fun e => f e - g e) h = pathSum f h - pathSum g h :=
  Finset.sum_sub_distrib

theorem telescope {f : Edge α → ℝ} {v : List α → ℝ}
    (init : v [] = 0) (step : ∀ e, v (child e) = v e.1 + f e)
    (h : List α) : pathSum f h = v h := by
  induction h with
  | nil => rw [pathSum_nil, init]
  | cons a h ih =>
    rw [pathSum_cons, ih, add_comm]
    exact (step (h,a)).symm

theorem stock_child (e : Edge α) :
    stock tag (child e) = advance (stock tag e.1) (tag e) := rfl

namespace Policy
variable {P : Policy α} {tag}

/-- The stock at the cut counts each stopped history once, split by exit. -/
theorem FiniteMean.cut (hm : P.FiniteMean) (tag : Edge α → Kind) (s : Stock) :
    HasSum (fun h => P.stop h * inState tag s h)
      (P.count tag .read s + P.count tag .fold s + P.count tag .other s) := by
  refine (((hm.count tag .read s).add (hm.count tag .fold s)).add
    (hm.count tag .other s)).congr_fun ?_
  intro h
  simp only [stop, add_mul]

/-- A net crossing with zero initial potential equals the cut inventory. -/
theorem FiniteMean.conserve (hm : P.FiniteMean) {s : Stock} {f : Edge α → ℝ} {z : ℝ}
    (init : inState tag s [] = 0)
    (step : ∀ e, inState tag s (child e) = inState tag s e.1 + f e)
    (amount : HasSum (fun h => P.stop h * pathSum f h) z) :
    z = P.count tag .read s + P.count tag .fold s + P.count tag .other s := by
  apply HasSum.unique amount
  exact (hm.cut tag s).congr_fun (fun h => by rw [telescope init step h])

theorem FiniteMean.hit (hm : P.FiniteMean) (tag : Edge α → Kind) (s : Stock) (k : Kind) :
    HasSum (fun h => P.stop h * pathSum (hitAt tag s k) h) (P.bill (hitAt tag s k)) :=
  hm.reward (hitAt_nn tag s k) (hitAt_le tag s k)

theorem FiniteMean.balance (hm : P.FiniteMean) (tag : Edge α → Kind) :
    Balance (P.early tag) := by
  have d := hm.hit tag .empty .D
  have m := hm.hit tag .empty .M
  have dm := hm.hit tag .onlyD .M
  have md := hm.hit tag .onlyM .D
  constructor
  · have net := hm.conserve (tag := tag) (s := .onlyD)
      (f := fun e => hitAt tag .empty .D e - hitAt tag .onlyD .M e)
      (by simp [inState, stock, bit]) (by
        intro e
        cases hs : stock tag e.1 <;> cases hk : tag e <;>
          simp [hitAt, inState, isHit, stock_child, hs, hk, advance, bit])
      ((d.sub dm).congr_fun (fun h => by rw [pathSum_sub, mul_sub]))
    change P.bill (hitAt tag .empty .D) = P.bill (hitAt tag .onlyD .M) +
      P.count tag .read .onlyD + P.count tag .fold .onlyD + P.count tag .other .onlyD
    linarith only [net]
  · have net := hm.conserve (tag := tag) (s := .onlyM)
      (f := fun e => hitAt tag .empty .M e - hitAt tag .onlyM .D e)
      (by simp [inState, stock, bit]) (by
        intro e
        cases hs : stock tag e.1 <;> cases hk : tag e <;>
          simp [hitAt, inState, isHit, stock_child, hs, hk, advance, bit])
      ((m.sub md).congr_fun (fun h => by rw [pathSum_sub, mul_sub]))
    change P.bill (hitAt tag .empty .M) = P.bill (hitAt tag .onlyM .D) +
      P.count tag .read .onlyM + P.count tag .fold .onlyM + P.count tag .other .onlyM
    linarith only [net]
  · refine hm.conserve (tag := tag) (s := .both)
      (f := fun e => hitAt tag .onlyD .M e + hitAt tag .onlyM .D e)
      (by simp [inState, stock, bit]) ?_
      ((dm.add md).congr_fun (fun h => by rw [pathSum_add, mul_add]))
    intro e
    cases hs : stock tag e.1 <;> cases hk : tag e <;>
      simp [hitAt, inState, isHit, stock_child, hs, hk, advance, bit]

/-- No balance, conditional-on-exit probability, or global hit law is an input. -/
theorem FiniteMean.flow (hm : P.FiniteMean) {x y : ℝ}
    (hd : P.LocalMean (isHit tag .D) x) (hmix : P.LocalMean (isHit tag .M) y) :
    Flow (P.early tag) x y :=
  ⟨hm.balance tag, hm.atRate hd, hm.atRate hmix⟩

theorem FiniteMean.repeat_bound (hm : P.FiniteMean) {x y r : ℝ}
    (hd : P.LocalMean (isHit tag .D) x) (hmix : P.LocalMean (isHit tag .M) y)
    (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (P.early tag).fold.both * min ((1 - r) / y) (r / x) ≤
      (1 - r) * (P.early tag).repeatsD / x + r * (P.early tag).repeatsM / y :=
  (hm.flow hd hmix).repeat_bound hx hy hr hr1

end Policy

/-! ## Match the pathwise meaning of the repeats in (12). -/

def copies (k : Kind) (h : List α) := pathSum (isHit tag k) h
def extras (k : Kind) (h : List α) := max (copies tag k h - 1) 0

/-- A type with its corresponding singleton state. -/
inductive Tracks : Kind → Stock → Prop where
  | D : Tracks .D .onlyD
  | M : Tracks .M .onlyM

def present (s : Stock) (h : List α) := inState tag s h + inState tag .both h

variable {tag} {k : Kind} {s : Stock}

/-- Every first copy raises the presence bit. An absent type has no copies. -/
private theorem Tracks.update (matchup : Tracks k s) (e : Edge α) :
    present tag s (child e) = present tag s e.1 +
      (isHit tag k e - (hitAt tag s k e + hitAt tag .both k e)) ∧
    (present tag s (child e) = 0 → present tag s e.1 = 0 ∧ isHit tag k e = 0) := by
  cases matchup <;> cases hs : stock tag e.1 <;> cases hk : tag e <;>
    simp [present, hitAt, inState, isHit, stock_child, hs, hk, advance, bit]

theorem Tracks.inventory (matchup : Tracks k s) (tag : Edge α → Kind) (h : List α) :
    copies tag k h - (pathSum (hitAt tag s k) h + pathSum (hitAt tag .both k) h) =
      present tag s h := by
  have init : present tag s [] = 0 := by
    cases matchup <;> simp [present, inState, stock, bit]
  have t := telescope (f := fun e => isHit tag k e -
    (hitAt tag s k e + hitAt tag .both k e)) init
    (fun e => (matchup.update (tag := tag) e).1) h
  rw [pathSum_sub, pathSum_add] at t
  exact t

theorem Tracks.absent (matchup : Tracks k s) (h : List α) (hz : present tag s h = 0) :
    copies tag k h = 0 := by
  unfold copies
  induction h with
  | nil => exact pathSum_nil _
  | cons a h ih =>
    have prev := (matchup.update (tag := tag) (h,a)).2 hz
    rw [pathSum_cons, ih prev.1, prev.2, zero_add]

theorem Tracks.binary (matchup : Tracks k s) (tag : Edge α → Kind) (h : List α) :
    present tag s h = 0 ∨ present tag s h = 1 := by
  cases matchup <;> cases hs : stock tag h <;> simp [present, inState, hs, bit]

theorem Tracks.seen_iff (matchup : Tracks k s) (tag : Edge α → Kind) (h : List α) :
    0 < copies tag k h ↔ present tag s h = 1 := by
  constructor
  · intro pos
    exact (matchup.binary tag h).resolve_left (fun absent =>
      pos.ne' (matchup.absent h absent))
  · intro full
    have nn (t : Stock) : 0 ≤ pathSum (hitAt tag t k) h :=
      Finset.sum_nonneg (fun _ _ => hitAt_nn _ _ _ _)
    linarith only [matchup.inventory tag h, nn s, nn .both, full]

theorem both_iff (tag : Edge α → Kind) (h : List α) :
    stock tag h = .both ↔ 0 < copies tag .D h ∧ 0 < copies tag .M h := by
  rw [Tracks.D.seen_iff, Tracks.M.seen_iff]
  cases hs : stock tag h <;> simp [present, inState, hs, bit]

theorem Tracks.beyondFirst (matchup : Tracks k s) (tag : Edge α → Kind) (h : List α) :
    extras tag k h = pathSum (hitAt tag s k) h + pathSum (hitAt tag .both k) h := by
  have total := matchup.inventory tag h
  unfold extras
  rcases matchup.binary tag h with empty | full
  · rw [matchup.absent h empty, max_eq_right (by linarith)]
    linarith only [total, matchup.absent h empty, empty]
  · have nn (t : Stock) : 0 ≤ pathSum (hitAt tag t k) h :=
      Finset.sum_nonneg (fun _ _ => hitAt_nn _ _ _ _)
    rw [max_eq_left (by linarith only [nn s, nn .both, total, full])]
    linarith only [total, full]

namespace Policy
variable {P : Policy α}

/-- The early availability events for e and f, or for any other exit. -/
theorem FiniteMean.seen (hm : P.FiniteMean) (tag : Edge α → Kind)
    (matchup : Tracks k s) (m : Move) :
    HasSum (fun h => P.mass m h * bit (0 < copies tag k h))
      (P.count tag m s + P.count tag m .both) := by
  refine ((hm.count tag m s).add (hm.count tag m .both)).congr_fun ?_
  intro h
  rw [← mul_add]
  apply congrArg (P.mass m h * ·)
  change bit _ = present tag s h
  rcases matchup.binary tag h with empty | full
  · rw [matchup.absent h empty, empty]
    simp [bit]
  · exact (if_pos ((matchup.seen_iff tag h).mpr full)).trans full.symm

/-- The mass g is a probability of having both types on folded plays. -/
theorem FiniteMean.foldedBoth (hm : P.FiniteMean) (tag : Edge α → Kind) :
    HasSum (fun h => P.mass .fold h * bit (0 < copies tag .D h ∧ 0 < copies tag .M h))
      (P.early tag).fold.both := by
  refine (hm.count tag .fold .both).congr_fun (fun h => ?_)
  simp only [inState, bit, both_iff]

theorem FiniteMean.extra (hm : P.FiniteMean) (tag : Edge α → Kind) (matchup : Tracks k s) :
    HasSum (fun h => P.stop h * extras tag k h)
      (P.bill (hitAt tag s k) + P.bill (hitAt tag .both k)) := by
  refine ((hm.hit tag s k).add (hm.hit tag .both k)).congr_fun ?_
  exact fun h => by rw [matchup.beyondFirst, mul_add]

/-- Equation (12)'s repeat charge written solely in terms of stopped histories.
The two right-hand sums range over all exits. Only the left sum requires U_i. -/
theorem FiniteMean.stopped_repeat_bound (hm : P.FiniteMean) {x y r : ℝ}
    (hd : P.LocalMean (isHit tag .D) x) (hmix : P.LocalMean (isHit tag .M) y)
    (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑' h, P.mass .fold h * bit (0 < copies tag .D h ∧ 0 < copies tag .M h)) *
        min ((1 - r) / y) (r / x) ≤
      (1 - r) * (∑' h, P.stop h * extras tag .D h) / x +
      r * (∑' h, P.stop h * extras tag .M h) / y := by
  rw [(hm.foldedBoth tag).tsum_eq, (hm.extra tag .D).tsum_eq, (hm.extra tag .M).tsum_eq]
  exact hm.repeat_bound hd hmix hx hy hr hr1

end Policy

/-! ## Equivalent integrability tests

This direction is useful for callers starting from an ordinary stopped-length
law instead of a sum of request probabilities. Keeping termination explicit
rules out the process that always asks and has zero finite exit mass.
-/

private theorem exchange {ι κ : Type*} (f : ι → κ → ℝ) {g : ι → ℝ} {q : κ → ℝ}
    (hn : ∀ i j, 0 ≤ f i j)
    (rows : ∀ i, HasSum (f i) (g i)) (cols : ∀ j, HasSum (fun i => f i j) (q j))
    (z : ℝ) : HasSum g z ↔ HasSum q z := by
  constructor
  · intro hg
    have joint := byRows (f := fun e : ι × κ => f e.1 e.2) (fun _ => hn _ _) rows hg
    exact ((Equiv.prodComm κ ι).hasSum_iff.mpr joint).prod_fiberwise cols
  · intro hq
    have joint := byRows (f := fun e : κ × ι => f e.2 e.1) (fun _ => hn _ _) cols hq
    exact ((Equiv.prodComm ι κ).hasSum_iff.mpr joint).prod_fiberwise rows

namespace Policy
variable (P : Policy α)

/-- Probability that request number n+1 is made. -/
def tail (n : ℕ) := ∑' h : List α, if n = h.length then P.mass .ask h else 0

private theorem rootLevel :
    HasSum (fun h : List α => if 0 = h.length then P.reach h else 0) 1 := by
  classical
  refine (hasSum_ite_eq [] (1 : ℝ)).congr_fun ?_
  rintro (_ | ⟨a,h⟩) <;> simp [reach]

/-- Requests at depth n and visits at depth n+1 have the same mass.
Neither assertion needs a finite mean. -/
theorem depth (n : ℕ) :
    HasSum (fun h : List α => if n = h.length then P.mass .ask h else 0) (P.tail n) ∧
    HasSum (fun h : List α => if n + 1 = h.length then P.reach h else 0) (P.tail n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have level : Summable (fun h : List α => if n = h.length then P.reach h else 0) := by
      cases n with
      | zero => exact P.rootLevel.summable
      | succ k => exact (ih k (Nat.lt_succ_self _)).2.summable
    have req : HasSum (fun h : List α => if n = h.length then P.mass .ask h else 0)
        (P.tail n) := by
      apply Summable.hasSum
      refine Summable.of_nonneg_of_le (fun h => ?_) (fun h => ?_) level
      · split
        · exact P.mass_nn _ _
        · exact le_rfl
      · split
        · exact (le_add_of_nonneg_right (P.stop_nn _)).trans_eq (P.split _)
        · exact le_rfl
    refine ⟨req, ?_⟩
    let f := fun h : List α => if n + 1 = h.length then P.reach h else 0
    have edges : HasSum (fun e : Edge α => f (child e)) (P.tail n) := by
      refine byRows (fun e => ?_) (fun h => ?_) req
      · dsimp only [f]
        split
        · exact P.reach_nn _
        · exact le_rfl
      · by_cases eq : n = h.length
        · simpa only [f, child, List.length_cons, Nat.succ.injEq, eq, if_true] using
            (show HasSum (fun a => P.reach (a :: h)) (P.mass .ask h) from P.draws h)
        · simp only [f, child, List.length_cons, Nat.succ.injEq, if_neg eq]
          exact hasSum_zero
    have root : f [] = 0 := by simp [f]
    simpa only [root, zero_add] using withRoot (f := f) edges

theorem timeSeries (z : ℝ) : HasSum (P.mass .ask) z ↔ HasSum P.tail z := by
  refine exchange (fun h : List α => fun n => if n = h.length then P.mass .ask h else 0)
    (fun h n => ?_) (fun h => hasSum_ite_eq h.length _) (fun n => (P.depth n).1) z
  dsimp only
  split
  · exact P.mass_nn _ _
  · exact le_rfl

variable {P}

/-- When all plays terminate, the tail can also be read from final lengths. -/
theorem tailAtExit (term : HasSum P.stop 1) (n : ℕ) :
    HasSum (fun h : List α => if n < h.length then P.stop h else 0) (P.tail n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨z, alive, future⟩ : ∃ z : ℝ,
        HasSum (fun h : List α => if n = h.length then P.reach h else 0) z ∧
        HasSum (fun h : List α => if n ≤ h.length then P.stop h else 0) z := by
      cases n with
      | zero => exact ⟨1, P.rootLevel, by simpa only [Nat.zero_le, if_true] using term⟩
      | succ k => exact ⟨P.tail k, (P.depth k).2, ih k (Nat.lt_succ_self _)⟩
    have hs := future.sub (alive.sub (P.depth n).1)
    rw [sub_sub_cancel] at hs
    refine hs.congr_fun (fun h => ?_)
    rcases lt_trichotomy n h.length with lt | eq | gt
    · simp [lt, lt.le, lt.ne]
    · simp only [eq, lt_self_iff_false, if_false, le_refl, if_true]
      rw [← P.split, add_sub_cancel_left, sub_self]
    · simp [not_le_of_gt gt, not_lt_of_ge gt.le, gt.ne']

theorem exitSeries (term : HasSum P.stop 1) (z : ℝ) :
    HasSum (fun h : List α => P.stop h * h.length) z ↔ HasSum P.tail z := by
  refine exchange (fun h : List α => fun n => if n < h.length then P.stop h else 0)
    (fun h n => ?_) (fun h => ?_) (tailAtExit term) z
  · dsimp only
    split
    · exact P.stop_nn _
    · exact le_rfl
  · have finite := hasSum_sum_of_ne_finset_zero
      (f := fun n => if n < h.length then P.stop h else 0) (s := Finset.range h.length)
      (fun n out => if_neg (by simpa using out))
    have total : (∑ n ∈ Finset.range h.length, if n < h.length then P.stop h else 0) =
        P.stop h * h.length := by
      rw [Finset.sum_congr rfl (fun n mem => if_pos (Finset.mem_range.mp mem))]
      simp [mul_comm]
    rw [total] at finite
    exact finite

theorem finiteMean_iff (P : Policy α) :
    P.FiniteMean ↔ HasSum P.stop 1 ∧ Summable (fun h => P.stop h * h.length) := by
  refine ⟨fun hm => ⟨hm.terminates, hm.length.summable⟩, ?_⟩
  rintro ⟨term, z, hz⟩
  exact ⟨z, (P.timeSeries z).mpr ((exitSeries term z).mp hz)⟩

end Policy

/-- A uniform bound on truncated means suffices. No limiting mean is supplied. -/
theorem Policy.FiniteMean.of_truncated {P : Policy α} {B : ℝ}
    (bound : ∀ n, ∑ i ∈ Finset.range n, P.tail i ≤ B) : P.FiniteMean := by
  have nn (i : ℕ) : 0 ≤ P.tail i := by
    refine tsum_nonneg (fun h => ?_)
    split
    · exact P.mass_nn _ _
    · exact le_rfl
  obtain ⟨z, hs⟩ := summable_of_sum_range_le nn bound
  exact ⟨z, (P.timeSeries z).mpr hs⟩

/-! ## Failure of conditioning on the exit, even for one request -/

namespace Selection

def choose : List Bool → Move → ℝ
  | [], .ask | true :: _, .fold | false :: _, .read => 1
  | _, _ => 0

def classify (e : Edge Bool) : Kind := if e.2 then .D else .M

variable {p : ℝ}

/-- Ask once. Fold precisely on D, and open otherwise. -/
def once (lo : 0 < p) (hi : p < 1) : Policy Bool where
  choose := choose
  choose_nn := by
    rintro (_ | ⟨(_ | _),h⟩) m <;> cases m <;> simp [choose]
  partition := by
    rintro (_ | ⟨(_ | _),h⟩) <;> simp [choose]
  draw := fun _ b => if b then p else 1 - p
  draw_nn := by
    intro _ b
    cases b
    · exact sub_nonneg.mpr hi.le
    · exact lo.le
  normalized := by
    intro _
    have hs := hasSum_fintype (fun b : Bool => if b then p else 1 - p)
    simpa [Fintype.sum_bool] using hs

/-- A false rate equation for calls selected by the future folded exit.
Both selected counts have expectation p. The proposed rate would give p². -/
theorem selection_bias (lo : 0 < p) (hi : p < 1) :
    let P := once lo hi
    P.FiniteMean ∧ P.LocalMean (isHit classify .D) p ∧
      P.LocalMean (isHit classify .M) (1 - p) ∧
      HasSum (fun h => P.mass .fold h * copies classify .D h) p ∧
      HasSum (fun h => P.mass .fold h * h.length) p ∧
      p * (∑' h, P.mass .fold h * h.length) <
        ∑' h, P.mass .fold h * copies classify .D h := by
  let P := once lo hi
  have finite : P.FiniteMean := by
    refine HasSum.summable (a := (1 : ℝ)) ((hasSum_ite_eq [] (1 : ℝ)).congr_fun ?_)
    rintro (_ | ⟨(_ | _),h⟩) <;> simp [P, once, Policy.mass, Policy.reach, choose]
  have d : P.LocalMean (isHit classify .D) p := by
    intro h _
    simpa [Fintype.sum_bool, isHit, classify, bit, P, once] using
      hasSum_fintype (fun a => P.draw h a * isHit classify .D (h,a))
  have m : P.LocalMean (isHit classify .M) (1 - p) := by
    intro h _
    simpa [Fintype.sum_bool, isHit, classify, bit, P, once] using
      hasSum_fintype (fun a => P.draw h a * isHit classify .M (h,a))
  have folded (h : List Bool) : P.mass .fold h = if h = [true] then p else 0 := by
    rcases h with _ | ⟨b,(_ | ⟨c,h⟩)⟩
    · simp [P, once, Policy.mass, Policy.reach, choose]
    · cases b <;> simp [P, once, Policy.mass, Policy.reach, choose]
    · cases c <;> simp [P, once, Policy.mass, Policy.reach, choose]
  have hits : HasSum (fun h => P.mass .fold h * copies classify .D h) p := by
    refine (hasSum_ite_eq [true] p).congr_fun (fun h => ?_)
    rw [folded]
    split
    · subst h
      simp [copies, pathSum_cons, pathSum_nil, isHit, classify, bit]
    · exact zero_mul _
  have calls : HasSum (fun h => P.mass .fold h * h.length) p := by
    refine (hasSum_ite_eq [true] p).congr_fun (fun h => ?_)
    rw [folded]
    split
    · subst h
      simp
    · exact zero_mul _
  refine ⟨finite, d, m, hits, calls, ?_⟩
  rw [calls.tsum_eq, hits.tsum_eq]
  exact mul_lt_of_lt_one_left lo hi

end Selection

namespace Nontermination

/-- A unit kernel with no exit. -/
def alwaysAsk : Policy Unit where
  choose := fun _ m => match m with
    | .ask => 1
    | _ => 0
  choose_nn := by
    intro _ m
    cases m <;> simp
  partition := by simp
  draw := fun _ _ => 1
  draw_nn := fun _ _ => zero_le_one
  normalized := fun _ => by simp

/-- Summing lengths over finite exits alone can assign zero to endless work. -/
theorem missing_mass :
    HasSum alwaysAsk.stop 0 ∧ HasSum (fun h => alwaysAsk.stop h * h.length) 0 ∧
      ¬ alwaysAsk.FiniteMean := by
  have zero (h : List Unit) : alwaysAsk.stop h = 0 := by
    simp [Policy.stop, Policy.mass, alwaysAsk]
  have exit : HasSum alwaysAsk.stop 0 := hasSum_zero.congr_fun zero
  refine ⟨exit, hasSum_zero.congr_fun (fun h => by rw [zero, zero_mul]), ?_⟩
  exact fun hm => zero_ne_one (exit.unique hm.terminates)

end Nontermination

#print axioms Policy.FiniteMean.terminates
#print axioms Policy.FiniteMean.reward
#print axioms Policy.FiniteMean.calls
#print axioms Policy.FiniteMean.predictable
#print axioms Policy.FiniteMean.atRate
#print axioms Policy.FiniteMean.balance
#print axioms Policy.FiniteMean.flow
#print axioms Policy.FiniteMean.repeat_bound
#print axioms Policy.FiniteMean.seen
#print axioms Policy.FiniteMean.foldedBoth
#print axioms Policy.FiniteMean.extra
#print axioms Policy.FiniteMean.stopped_repeat_bound
#print axioms Policy.finiteMean_iff
#print axioms Policy.FiniteMean.of_truncated
#print axioms Selection.selection_bias
#print axioms Nontermination.missing_mass

end PairPaths
