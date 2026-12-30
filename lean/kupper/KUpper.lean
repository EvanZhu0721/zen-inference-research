import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A two-sided bound for two levels of recursive 4-MAJ.
The first part works over any finite set of bit addresses.
-/

noncomputable section
open Finset
namespace KUpper

structure Stat where
  cost : ℝ
  prob : ℝ

@[ext] theorem Stat.ext {s t : Stat} (hc : s.cost = t.cost) (hp : s.prob = t.prob) :
    s = t := by cases s; cases t; congr

def out (b : Bool) : Stat := ⟨0, if b then 1 else 0⟩
def tick (s : Stat) : Stat := ⟨1 + s.cost, s.prob⟩
def bit (b : Bool) := tick (out b)
def plus (s t : Stat) : Stat := ⟨s.cost + t.cost, s.prob + t.prob⟩
def scale (w : ℝ) (s : Stat) : Stat := ⟨w * s.cost, w * s.prob⟩
def mix (w : ℝ) (s t : Stat) := plus (scale w s) (scale (1-w) t)

/-- Request one report, then pay for the continuation selected by that report. -/
def step (q z o : Stat) : Stat :=
  ⟨q.cost + (1-q.prob)*z.cost + q.prob*o.cost, (1-q.prob)*z.prob + q.prob*o.prob⟩

theorem step_bit (b : Bool) (s t : Stat) :
    step (bit b) s t = tick (if b then t else s) := by
  cases b <;> simp [step, bit, tick, out]

variable {I : Type}
abbrev Input (I : Type) := I → Bool
abbrev Test (I : Type) := Input I → Stat
def bar (x : Input I) : Input I := fun i => !(x i)
@[simp] theorem bar_bar (x : Input I) : bar (bar x) = x := by funext i; simp [bar]

/-- Each stop carries an arbitrary event label. The two subtrees remain distinct
even if they have the same label or ask the same questions. -/
inductive Tree (I : Type) where
  | stop : Bool → Tree I
  | ask : I → (Bool → Tree I) → Tree I

def Tree.run : Tree I → Test I
  | .stop b, _ => out b
  | .ask i k, x => tick ((k (x i)).run x)

def Tree.mirror : Tree I → Tree I
  | .stop b => .stop b
  | .ask i k => .ask i (fun b => (k (!b)).mirror)

@[simp] theorem Tree.run_mirror (t : Tree I) (x : Input I) :
    t.mirror.run x = t.run (bar x) := by
  induction t with
  | stop => rfl
  | ask i k ih => simp only [mirror, run, ih, bar]

def Tree.graft (z o : Tree I) : Tree I → Tree I
  | .stop b => if b then o else z
  | .ask i k => .ask i (fun b => Tree.graft z o (k b))

theorem Tree.run_graft (q z o : Tree I) (x : Input I) :
    (Tree.graft z o q).run x = step (q.run x) (z.run x) (o.run x) := by
  induction q with
  | stop b => cases b <;> simp [graft, run, step, out]
  | ask i k ih =>
    simp only [graft, run, ih, tick, step]
    rw [add_assoc (1 : ℝ), add_assoc (1 : ℝ)]

/-- A randomized experiment is a finite convex mixture of ordinary trees. -/
inductive Legal : Test I → Prop where
  | det (t : Tree I) : Legal t.run
  | toss {p : ℝ} {s t : Test I} (lo : 0 ≤ p) (hi : p ≤ 1) (hs : Legal s) (ht : Legal t) :
      Legal (fun x => mix p (s x) (t x))

theorem Legal.outcome (b : Bool) : Legal (I := I) (fun _ => out b) :=
  .det (.stop b)

theorem Legal.read (i : I) : Legal (fun x => bit (x i)) :=
  .det (.ask i Tree.stop)

-- Pre-sample both continuations independently. No cost is charged for the unused one.
theorem Legal.branch {q z o : Test I} (hq : Legal q) (hz : Legal z) (ho : Legal o) :
    Legal (fun x => step (q x) (z x) (o x)) := by
  induction hq with
  | toss lo hi _ _ hs ht =>
    convert Legal.toss lo hi hs ht using 1
    funext x; ext <;> simp only [step, mix, plus, scale] <;> ring
  | det a =>
    induction hz with
    | toss lo hi _ _ hs ht =>
      convert Legal.toss lo hi hs ht using 1
      funext x; ext <;> simp only [step, mix, plus, scale] <;> ring
    | det b =>
      induction ho with
      | toss lo hi _ _ hs ht =>
        convert Legal.toss lo hi hs ht using 1
        funext x; ext <;> simp only [step, mix, plus, scale] <;> ring
      | det c =>
        convert Legal.det (Tree.graft b c a) using 1
        funext x; exact (Tree.run_graft a b c x).symm

/-- Unnormalised nonnegative sums are used only after assembling the trees. -/
inductive Cone : Test I → Prop where
  | tree (t : Tree I) : Cone t.run
  | add {s t : Test I} : Cone s → Cone t → Cone (fun x => plus (s x) (t x))
  | mul {s : Test I} {w : ℝ} : 0 ≤ w → Cone s → Cone (fun x => scale w (s x))

theorem Legal.cone {s : Test I} (h : Legal s) : Cone s := by
  induction h with
  | det t => exact .tree t
  | toss lo hi _ _ a b => exact .add (.mul lo a) (.mul (sub_nonneg.mpr hi) b)

/-- A deterministic tree either asks at least one question or has constant output. -/
theorem Tree.valid (t : Tree I) (x : Input I) :
    0 ≤ (t.run x).cost ∧ 0 ≤ (t.run x).prob ∧ (t.run x).prob ≤ 1 := by
  induction t with
  | stop b => cases b <;> simp [run, out]
  | ask i k ih =>
    exact ⟨add_nonneg zero_le_one (ih (x i)).1, (ih (x i)).2⟩

theorem Tree.charge (t : Tree I) (x y : Input I) :
    (t.run x).prob - (t.run y).prob ≤ (t.run x).cost := by
  cases t with
  | stop b => simp [run, out]
  | ask i k =>
    obtain ⟨hc, _, hp⟩ := (k (x i)).valid x
    have hq := ((k (y i)).valid y).2.1
    simp only [run, tick]
    linarith only [hc, hp, hq]

theorem Cone.charge {q : Test I} (hq : Cone q) (x y : Input I) :
    (q x).prob - (q y).prob ≤ (q x).cost := by
  induction hq with
  | tree t => exact t.charge x y
  | add _ _ a b =>
    simp only [plus]
    linarith only [a, b]
  | mul hw _ ih =>
    simp only [scale, ← mul_sub]
    exact mul_le_mul_of_nonneg_left ih hw

variable [Fintype I] [DecidableEq I]

structure Law (I : Type) [Fintype I] [DecidableEq I] where
  mass : Input I → ℝ
  pos : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

def mean (μ : Law I) (f : Input I → ℝ) := ∑ x, μ.mass x * f x

def restrictBit (w : Input I → ℝ) (i : I) (b : Bool) (x : Input I) : ℝ :=
  if x i = b then w x else 0

/-- Half the sum of absolute signed masses over transcript leaves. -/
def Tree.halfL1 (w : Input I → ℝ) : Tree I → ℝ
  | .stop _ => |(∑ x, w x) / 2|
  | .ask i k => (k false).halfL1 (restrictBit w i false) +
                (k true).halfL1 (restrictBit w i true)

def tv (μ ν : Law I) (t : Tree I) := t.halfL1 (fun x => μ.mass x - ν.mass x)

theorem Tree.centered (t : Tree I) (w : Input I → ℝ) :
    |∑ x, w x * ((t.run x).prob - 1/2)| ≤ t.halfL1 w := by
  induction t generalizing w with
  | stop b =>
    simp only [halfL1, run, out, ← sum_mul]
    cases b <;> norm_num <;> simp [div_eq_mul_inv]
  | ask i k ih =>
    rw [halfL1]
    refine le_trans ?_ (add_le_add (ih false _) (ih true _))
    refine le_trans ?_ (abs_add _ _)
    apply le_of_eq; congr 1
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro x _
    cases h : x i <;> simp [run, tick, restrictBit, h]

theorem event_tv (μ ν : Law I) (t : Tree I) :
    |mean μ (fun x => (t.run x).prob) - mean ν (fun x => (t.run x).prob)| ≤ tv μ ν t := by
  have h := t.centered (fun x => μ.mass x - ν.mass x)
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, μ.total, ν.total] at h
  simpa [mean, tv] using h

def OnClass (G : Input I → Bool) (i : Bool) (μ : Law I) : Prop :=
  ∀ x, μ.mass x ≠ 0 → G x = i

/-- The same two laws must work for every partial query tree, on both sides. -/
def Covers (μ ν : Law I) (u : ℝ) : Prop :=
  ∀ t : Tree I, u * tv μ ν t ≤ mean μ (fun x => (t.run x).cost) ∧
                u * tv μ ν t ≤ mean ν (fun x => (t.run x).cost)

def K (G : Input I → Bool) : ℝ :=
  sSup {u : ℝ | 0 ≤ u ∧ ∃ μ ν, OnClass G false μ ∧ OnClass G true ν ∧ Covers μ ν u}

def margin (u : ℝ) (q : Test I) (x : Input I) :=
  (q x).cost - u * ((q x).prob - (q (bar x)).prob)

def bill (μ ν : Law I) (u : ℝ) (q : Test I) :=
  mean μ (margin u q) + mean ν (fun x => margin u q (bar x))

theorem bill_det {μ ν : Law I} {u : ℝ} (hu : 0 ≤ u) (h : Covers μ ν u) (t : Tree I) :
    0 ≤ bill μ ν u t.run := by
  have a := le_trans (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (event_tv μ ν t)) hu)
    (h t).1
  have b := le_trans
    (mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) (event_tv μ ν t.mirror)) hu)
    (h t.mirror).2
  simp only [Tree.run_mirror] at b
  unfold bill mean margin
  simp only [bar_bar, mul_sub, mul_left_comm (μ.mass _) u, mul_left_comm (ν.mass _) u,
    sum_sub_distrib, ← mul_sum]
  unfold mean at a b
  linarith

theorem bill_cone {μ ν : Law I} {u : ℝ} (hu : 0 ≤ u) (h : Covers μ ν u)
    {q : Test I} (hq : Cone q) : 0 ≤ bill μ ν u q := by
  induction hq with
  | tree t => exact bill_det hu h t
  | @add s t _ _ a b =>
    have e (x : Input I) :
        margin u (fun y => plus (s y) (t y)) x = margin u s x + margin u t x := by
      simp only [margin, plus]; ring
    simpa only [bill, mean, e, mul_add, sum_add_distrib, add_add_add_comm] using add_nonneg a b
  | @mul s w hw _ a =>
    have e (x : Input I) :
        margin u (fun y => scale w (s y)) x = w * margin u s x := by
      simp only [margin, scale]; ring
    unfold bill mean
    simp only [e, mul_left_comm (μ.mass _) w, mul_left_comm (ν.mass _) w, ← mul_sum, ← mul_add]
    exact mul_nonneg hw a

theorem mean_neg (μ : Law I) {f : Input I → ℝ} (h : ∀ x, μ.mass x ≠ 0 → f x < 0) :
    mean μ f < 0 := by
  unfold mean
  rw [← show (∑ _x : Input I, (0:ℝ)) = 0 by simp]
  apply sum_lt_sum
  · intro x _
    by_cases hx : μ.mass x = 0
    · simp [hx]
    · exact mul_nonpos_of_nonneg_of_nonpos (μ.pos x) (h x hx).le
  · obtain ⟨x, hx, hn⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ y, μ.mass y) ≠ 0 by rw [μ.total]; norm_num)
    exact ⟨x, hx, mul_neg_of_pos_of_neg (lt_of_le_of_ne (μ.pos x) (Ne.symm hn)) (h x hn)⟩

/-- Only the cost at the zero input is used in the pointwise hypothesis. -/
theorem pointwise_to_laws {G : Input I → Bool} (sd : ∀ x, G (bar x) = !(G x))
    {q : Test I} (hq : Cone q) {β : ℝ}
    (cert : ∀ x, G x = false → 0 < (q x).prob - (q (bar x)).prob ∧ margin β q x ≤ 0)
    {μ ν : Law I} (h₀ : OnClass G false μ) (h₁ : OnClass G true ν)
    {u : ℝ} (hu : 0 ≤ u) (h : Covers μ ν u) : u ≤ β := by
  by_contra! hlt
  have neg (x : Input I) (hz : G x = false) : margin u q x < 0 := by
    obtain ⟨hd, hm⟩ := cert x hz
    unfold margin at *
    exact lt_of_lt_of_le (sub_lt_sub_left (mul_lt_mul_of_pos_right hlt hd) _) hm
  have a := mean_neg μ (fun x hx => neg x (h₀ x hx))
  have b := mean_neg ν (f := fun x => margin u q (bar x)) fun x hx =>
    neg (bar x) (by rw [sd, h₁ x hx]; rfl)
  exact (not_lt_of_ge (bill_cone hu h hq)) (add_neg a b)

theorem pointwise_to_K {G : Input I → Bool} (sd : ∀ x, G (bar x) = !(G x))
    {q : Test I} (hq : Cone q) {β : ℝ} (hβ : 0 ≤ β)
    (cert : ∀ x, G x = false → 0 < (q x).prob - (q (bar x)).prob ∧ margin β q x ≤ 0) :
    K G ≤ β := by
  apply Real.sSup_le _ hβ
  rintro u ⟨hu, μ, ν, h₀, h₁, h⟩
  exact pointwise_to_laws sd hq cert h₀ h₁ hu h

/-! ## Uniform tail orders and the physical bottom gates -/

def six (s t u v w z : Stat) : Stat :=
  ⟨(s.cost+t.cost+u.cost+v.cost+w.cost+z.cost)/6,
   (s.prob+t.prob+u.prob+v.prob+w.prob+z.prob)/6⟩

def orders {α : Type} (f : α → α → α → Stat) (b c d : α) : Stat :=
  six (f b c d) (f b d c) (f c b d) (f c d b) (f d b c) (f d c b)

theorem Legal.uniform {s t u v w z : Test I} (hs : Legal s) (ht : Legal t)
    (hu : Legal u) (hv : Legal v) (hw : Legal w) (hz : Legal z) :
    Legal (fun x => six (s x) (t x) (u x) (v x) (w x) (z x)) := by
  have half {a b : Test I} (ha : Legal a) (hb : Legal b) :=
    Legal.toss (p := 1/2) (by norm_num) (by norm_num) ha hb
  convert Legal.toss (p := 1/3) (by norm_num) (by norm_num)
    (half hs ht) (half (half hu hv) (half hw hz)) using 1
  funext x; ext <;> simp only [mix, plus, scale, six] <;> ring

abbrev Key := Fin 4 × Fin 4
abbrev Board := Input Key

def gate (h i j k : Bool) : Bool :=
  decide (3 ≤ 2*h.toNat + i.toNat + j.toNat + k.toNat)

def matchesHead (h i j k : Bool) : ℕ :=
  (i == h).toNat + (j == h).toNat + (k == h).toNat

theorem gate_bar (h i j k : Bool) :
    gate (!h) (!i) (!j) (!k) = !(gate h i j k) := by
  cases h <;> cases i <;> cases j <;> cases k <;> rfl

theorem matches_bar (h i j k : Bool) :
    matchesHead (!h) (!i) (!j) (!k) = matchesHead h i j k := by
  cases h <;> cases i <;> cases j <;> cases k <;> rfl

def value (x : Board) (a : Fin 4) :=
  gate (x (a,0)) (x (a,1)) (x (a,2)) (x (a,3))

def count (x : Board) (a : Fin 4) :=
  matchesHead (x (a,0)) (x (a,1)) (x (a,2)) (x (a,3))

def G (x : Board) := gate (value x 0) (value x 1) (value x 2) (value x 3)

@[simp] theorem value_bar (x : Board) (a : Fin 4) :
    value (bar x) a = !(value x a) := gate_bar _ _ _ _

@[simp] theorem count_bar (x : Board) (a : Fin 4) :
    count (bar x) a = count x a := matches_bar _ _ _ _

theorem G_bar (x : Board) : G (bar x) = !(G x) := by
  simp only [G, value_bar, gate_bar]

/-- H. The head is read before searching for the first matching tail. -/
def headFirst (h i j k : Bool) :=
  step (bit h)
    (step (bit i) (out false) (step (bit j) (out false) (bit k)))
    (step (bit i) (step (bit j) (bit k) (out true)) (out true))

/-- T, P, S. On i=j≠k the policy sees the common value of i,j and may guess k.
On a split pair, the head is read immediately. -/
def tailFirst (guess : Bool → Bool) (h i j k : Bool) :=
  step (bit i)
    (step (bit j)
      (step (bit k) (out false) (if guess false then out true else bit h)) (bit h))
    (step (bit j) (bit h)
      (step (bit k) (if guess true then out false else bit h) (out true)))

structure Menu where
  u : Stat
  p : Stat
  s : Stat

def bottom (h i j k : Bool) : Menu :=
  ⟨mix (1/4) (orders (headFirst h) i j k)
             (orders (tailFirst (fun _ => false) h) i j k),
   orders (tailFirst (fun _ => true) h) i j k,
   orders (tailFirst id h) i j k⟩

def block (x : Board) (a : Fin 4) :=
  bottom (x (a,0)) (x (a,1)) (x (a,2)) (x (a,3))

structure Available (m : Board → Menu) : Prop where
  u : Legal (fun x => (m x).u)
  p : Legal (fun x => (m x).p)
  s : Legal (fun x => (m x).s)

theorem legal_H (h i j k : Key) :
    Legal (fun x => headFirst (x h) (x i) (x j) (x k)) := by
  unfold headFirst
  repeat' first | apply Legal.branch | apply Legal.read | apply Legal.outcome

theorem legal_TPS (guess : Bool → Bool) (h i j k : Key) :
    Legal (fun x => tailFirst guess (x h) (x i) (x j) (x k)) := by
  unfold tailFirst
  cases h₀ : guess false <;> cases h₁ : guess true <;> simp only [h₀, h₁, Bool.false_eq_true,
    if_false, if_true] <;>
    repeat' first | apply Legal.branch | apply Legal.read | apply Legal.outcome

theorem block_available (a : Fin 4) : Available (fun x => block x a) := by
  constructor <;> simp only [block, bottom, orders]
  · apply Legal.toss (by norm_num) (by norm_num)
    · apply Legal.uniform <;> apply legal_H
    · apply Legal.uniform <;> apply legal_TPS
  · apply Legal.uniform <;> apply legal_TPS
  · apply Legal.uniform <;> apply legal_TPS

def flag (r : ℕ) : ℝ := if r = 2 then 1 else 0

/-- Section 2, with the two exceptional savings relative to r=1,2 displayed. -/
def table (v : Bool) (r : ℕ) : Menu :=
  let a := flag r
  ⟨⟨13/4 - a/6 - (if r = 3 then 1/2 else 0), if v then 1 else 0⟩,
   ⟨3, if v then 1-a/3 else a/3⟩,
   ⟨if v then 3 + (if r = 1 then 1/3 else 0) else 3+a/3, if v then 1-a/3 else 0⟩⟩

-- All 16 words, without assuming exchangeability of the input.
set_option maxHeartbeats 800000 in
theorem bottom_table (h i j k : Bool) :
    bottom h i j k = table (gate h i j k) (matchesHead h i j k) := by
  cases h <;> cases i <;> cases j <;> cases k <;>
    simp only [bottom, orders, headFirst, tailFirst, step_bit, id, Bool.false_eq_true, if_false,
      if_true] <;>
    norm_num [table, gate, matchesHead, flag, bit, tick, out, mix, scale, plus, six]

/-! ## The five root tests -/

def onZero (q : Stat) := step q (out true) (out false)

def first (a b c d : Menu) :=
  step b.u (out true) (step c.u (onZero a.u) (onZero d.u))

def second (guess : Bool) (a b c d : Menu) :=
  step b.u
    (step (if guess then c.p else c.u) (step d.u (out true) (onZero a.u)) (onZero a.u))
    (step c.u (onZero a.u) (onZero d.u))

def third (guess : Bool) (a b c d : Menu) :=
  step (if guess then a.s else a.u) (out true)
    (step b.u (step c.u (onZero d.u) (out false)) (out false))

def root (a b c d : Menu) : Stat :=
  plus (scale 161 (orders (first a) b c d))
  (plus (scale 48 (orders (second false a) b c d))
  (plus (scale 30 (orders (second true a) b c d))
  (plus (scale 82 (orders (third false a) b c d))
        (scale 8 (orders (third true a) b c d)))))

def experiment (x : Board) :=
  root (block x 0) (block x 1) (block x 2) (block x 3)

def Implements (t : Menu → Menu → Menu → Menu → Stat) : Prop :=
  ∀ {a b c d : Board → Menu}, Available a → Available b → Available c → Available d →
    Legal (fun x => t (a x) (b x) (c x) (d x))

theorem first_legal : Implements first := by
  intro a b c d ha hb hc hd
  unfold first onZero
  repeat' first | exact ha.u | exact hb.u | exact hc.u | exact hd.u
                | apply Legal.outcome | apply Legal.branch

theorem second_legal (g : Bool) : Implements (second g) := by
  intro a b c d ha hb hc hd
  cases g <;> simp only [second, onZero, Bool.false_eq_true, if_false, if_true] <;>
    repeat' first | exact ha.u | exact hb.u | exact hc.u | exact hc.p | exact hd.u
                  | apply Legal.outcome | apply Legal.branch

theorem third_legal (g : Bool) : Implements (third g) := by
  intro a b c d ha hb hc hd
  cases g <;> simp only [third, onZero, Bool.false_eq_true, if_false, if_true] <;>
    repeat' first | exact ha.u | exact ha.s | exact hb.u | exact hc.u | exact hd.u
                  | apply Legal.outcome | apply Legal.branch

theorem experiment_cone : Cone experiment := by
  have test {t : Menu → Menu → Menu → Menu → Stat} (ht : Implements t) :
      Cone (fun x => orders (t (block x 0)) (block x 1) (block x 2) (block x 3)) := by
    apply Legal.cone
    unfold orders
    apply Legal.uniform <;> apply ht <;> apply block_available
  exact .add (.mul (by norm_num) (test first_legal))
    (.add (.mul (by norm_num) (test (second_legal false)))
    (.add (.mul (by norm_num) (test (second_legal true)))
    (.add (.mul (by norm_num) (test (third_legal false)))
          (.mul (by norm_num) (test (third_legal true))))))

theorem orders_bc {α : Type} (f : α → α → α → Stat) (b c d : α) :
    orders f b c d = orders f c b d := by
  ext <;> simp only [orders, six] <;> ring

theorem orders_cd {α : Type} (f : α → α → α → Stat) (b c d : α) :
    orders f b c d = orders f b d c := by
  ext <;> simp only [orders, six] <;> ring

theorem root_bc (a b c d : Menu) : root a b c d = root a c b d := by
  unfold root
  simp only [orders_bc _ b c d]

theorem root_cd (a b c d : Menu) : root a b c d = root a b d c := by
  unfold root
  simp only [orders_cd _ b c d]

/-! ## The reduction to one real flag per child -/

/-- The cost envelope is exact for r=1,2. The report probabilities are always exact. -/
def cap (v : Bool) (a : ℝ) : Menu :=
  ⟨⟨13/4 - a/6, if v then 1 else 0⟩,
   ⟨3, if v then 1-a/3 else a/3⟩,
   ⟨if v then 10/3-a/3 else 3+a/3, if v then 1-a/3 else 0⟩⟩

structure Below (s t : Stat) : Prop where
  cost : s.cost ≤ t.cost
  prob : s.prob = t.prob

structure Report (s t : Stat) extends Below s t : Prop where
  lo : 0 ≤ s.prob
  hi : s.prob ≤ 1

structure Enclosed (m n : Menu) : Prop where
  u : Report m.u n.u
  p : Report m.p n.p
  s : Report m.s n.s

theorem table_cap (v : Bool) (r : ℕ) : Enclosed (table v r) (cap v (flag r)) := by
  cases v <;> by_cases a : r = 1 <;> by_cases b : r = 2 <;> by_cases c : r = 3 <;>
    first | omega | (constructor <;> constructor <;> (try apply Below.mk)) <;>
      norm_num [table, cap, flag, a, b, c]

theorem Below.same (s : Stat) : Below s s := ⟨le_rfl, rfl⟩

theorem Below.branch {q q' z z' o o' : Stat} (a : Report q q') (b : Below z z')
    (c : Below o o') : Below (step q z o) (step q' z' o') := by
  constructor
  · simp only [step, ← a.prob]
    exact add_le_add (add_le_add a.cost (mul_le_mul_of_nonneg_left b.cost
      (sub_nonneg.mpr a.hi))) (mul_le_mul_of_nonneg_left c.cost a.lo)
  · simp only [step, a.prob, b.prob, c.prob]

theorem Below.add {s s' t t' : Stat} (a : Below s s') (b : Below t t') :
    Below (plus s t) (plus s' t') := ⟨add_le_add a.cost b.cost, congrArg₂ (· + ·) a.prob b.prob⟩

theorem Below.mul {s s' : Stat} {w : ℝ} (h : 0 ≤ w) (a : Below s s') :
    Below (scale w s) (scale w s') :=
  ⟨mul_le_mul_of_nonneg_left a.cost h, congrArg (w * ·) a.prob⟩

theorem Below.six {a b c d e f a' b' c' d' e' f' : Stat} (ha : Below a a')
    (hb : Below b b') (hc : Below c c') (hd : Below d d') (he : Below e e') (hf : Below f f') :
    Below (six a b c d e f) (six a' b' c' d' e' f') := by
  constructor
  · apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 6)
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      ha.cost hb.cost) hc.cost) hd.cost) he.cost) hf.cost
  · simp only [KUpper.six, ha.prob, hb.prob, hc.prob, hd.prob, he.prob, hf.prob]

def Preserves (f : Menu → Menu → Menu → Menu → Stat) :=
  ∀ {a a' b b' c c' d d' : Menu}, Enclosed a a' → Enclosed b b' →
    Enclosed c c' → Enclosed d d' → Below (f a b c d) (f a' b' c' d')

theorem first_mono : Preserves first := by
  intro a a' b b' c c' d d' ha hb hc hd
  unfold first onZero
  repeat' first | apply Below.same | apply Below.branch | exact ha.u | exact hb.u
                | exact hc.u | exact hd.u

theorem second_mono (g : Bool) : Preserves (second g) := by
  intro a a' b b' c c' d d' ha hb hc hd
  cases g <;> simp only [second, onZero, Bool.false_eq_true, if_false, if_true] <;>
    repeat' first | apply Below.same | apply Below.branch | exact ha.u | exact hb.u
                  | exact hc.u | exact hc.p | exact hd.u

theorem third_mono (g : Bool) : Preserves (third g) := by
  intro a a' b b' c c' d d' ha hb hc hd
  cases g <;> simp only [third, onZero, Bool.false_eq_true, if_false, if_true] <;>
    repeat' first | apply Below.same | apply Below.branch | exact ha.u | exact ha.s
                  | exact hb.u | exact hc.u | exact hd.u

theorem root_mono : Preserves root := by
  intro a a' b b' c c' d d' ha hb hc hd
  have perm {f : Menu → Menu → Menu → Menu → Stat} (hf : Preserves f) :
      Below (orders (f a) b c d) (orders (f a') b' c' d') := by
    unfold orders
    apply Below.six <;> apply hf <;> assumption
  exact .add (.mul (by norm_num) (perm first_mono))
    (.add (.mul (by norm_num) (perm (second_mono false)))
    (.add (.mul (by norm_num) (perm (second_mono true)))
    (.add (.mul (by norm_num) (perm (third_mono false)))
          (.mul (by norm_num) (perm (third_mono true))))))

/-! ## Symbolic expansion of the four rows -/

def upper (h i j k : Bool) (a b c d : ℝ) :=
  root (cap h a) (cap i b) (cap j c) (cap k d)

def gap (s t : Stat) := s.prob - t.prob
def excess (s t : Stat) := 900 * (s.cost - 256/25 * gap s t)

def pairs (b c d : ℝ) := b*c + b*d + c*d
def tails (b c d : ℝ) := b+c+d

def poly1000 (a b c d : ℝ) :=
  -399 - 38100*a - 1030*tails b c d - 100*a*tails b c d + 500*pairs b c d
def poly0011 (a b c d : ℝ) :=
  -405 - 1174*a - 5130*b - 14250*(c+d) - 500*c*d
def poly0001 (a b c d : ℝ) :=
  -939 - 5074*a - 24000*(b+c) - 18250*d + 500*a*d
def poly0000 (a b c d : ℝ) :=
  -1621989 + 14676*a - 18250*tails b c d - 500*a*tails b c d + 500*pairs b c d

-- Both identities are symbolic over the reals, prior to any flag bounds.
local macro "expand_row" : tactic =>
  `(tactic| (
    simp only [upper, excess, gap, root, orders, six, plus, scale, first, second, third,
      onZero, cap, out, step, Bool.false_eq_true, if_true, if_false, sub_zero, sub_self,
      zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero, poly1000, poly0011, poly0001,
      poly0000, pairs, tails]
    constructor <;> ring))

set_option maxHeartbeats 800000 in
theorem row1000 (a b c d : ℝ) :
    let s := upper true false false false a b c d
    let t := upper false true true true a b c d
    excess s t = poly1000 a b c d ∧ gap s t = 239 - 10/3*tails b c d := by
  expand_row

set_option maxHeartbeats 800000 in
theorem row0011 (a b c d : ℝ) :
    let s := upper false false true true a b c d
    let t := upper true true false false a b c d
    excess s t = poly0011 a b c d ∧ gap s t = 665/3 - 8/3*a - 10/3*b := by
  expand_row

set_option maxHeartbeats 800000 in
theorem row0001 (a b c d : ℝ) :
    let s := upper false false false true a b c d
    let t := upper true true true false a b c d
    excess s t = poly0001 a b c d ∧ gap s t = 587/3 - 8/3*a := by
  expand_row

set_option maxHeartbeats 800000 in
theorem row0000 (a b c d : ℝ) :
    let s := upper false false false false a b c d
    let t := upper true true true true a b c d
    excess s t = poly0000 a b c d ∧ gap s t = 329 - 8/3*a := by
  expand_row

def UnitFlag (a : ℝ) := 0 ≤ a ∧ a ≤ 1

theorem flag_unit (r : ℕ) : UnitFlag (flag r) := by
  by_cases h : r = 2 <;> norm_num [UnitFlag, flag, h]

section
variable {a b c d : ℝ}

theorem pairs_bound (hb : UnitFlag b) (hc : UnitFlag c) (hd : UnitFlag d) :
    pairs b c d ≤ tails b c d := by
  unfold pairs tails
  linarith only [mul_le_mul_of_nonneg_left hc.2 hb.1,
    mul_le_mul_of_nonneg_right hb.2 hd.1, mul_le_mul_of_nonneg_left hd.2 hc.1]

theorem polynomial_bounds (ha : UnitFlag a) (hb : UnitFlag b)
    (hc : UnitFlag c) (hd : UnitFlag d) :
    poly1000 a b c d ≤ -399 ∧ poly0011 a b c d ≤ -405 ∧
    poly0001 a b c d ≤ -939 ∧ poly0000 a b c d ≤ -1607313 := by
  have hs : 0 ≤ tails b c d := add_nonneg (add_nonneg hb.1 hc.1) hd.1
  have ht := pairs_bound hb hc hd
  have hprod := mul_nonneg ha.1 hs
  unfold poly1000 poly0011 poly0001 poly0000
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [ht, ha.1, hs, hprod]
  · linarith only [ha.1, hb.1, hc.1, hd.1, mul_nonneg hc.1 hd.1]
  · linarith only [ha.1, hb.1, hc.1, hd.1, mul_le_mul_of_nonneg_right ha.2 hd.1]
  · linarith only [ht, ha.2, hs, hprod]

end

def beta : ℝ := 29363/2868
def Certified (s t : Stat) := 0 < gap s t ∧ s.cost ≤ beta * gap s t

theorem improve {s t : Stat} (delta : 0 < gap s t)
    (h : (excess s t ≤ -399 ∧ gap s t ≤ 239) ∨
         (excess s t ≤ -1607313 ∧ gap s t ≤ 329)) : Certified s t := by
  refine ⟨delta, ?_⟩
  unfold beta
  unfold excess at h
  rcases h with ⟨e, d⟩ | ⟨e, d⟩ <;> linarith only [e, d]

def rowOK (h i j k : Bool) (a b c d : ℝ) :=
  Certified (upper h i j k a b c d) (upper (!h) (!i) (!j) (!k) a b c d)

theorem canonical (a b c d : ℝ) (ha : UnitFlag a) (hb : UnitFlag b)
    (hc : UnitFlag c) (hd : UnitFlag d) :
    rowOK true false false false a b c d ∧ rowOK false false true true a b c d ∧
    rowOK false false false true a b c d ∧ rowOK false false false false a b c d := by
  simp only [rowOK, Bool.not_true, Bool.not_false]
  obtain ⟨p, q, r, s⟩ := polynomial_bounds ha hb hc hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨e, f⟩ := row1000 a b c d
    apply improve
    · rw [f]; unfold tails; linarith only [hb.2, hc.2, hd.2]
    · left; rw [e, f]; unfold tails
      exact ⟨p, by linarith only [hb.1, hc.1, hd.1]⟩
  · obtain ⟨e, f⟩ := row0011 a b c d
    apply improve
    · rw [f]; linarith only [ha.2, hb.2]
    · left; rw [e, f]; constructor
      · linarith only [q]
      · linarith only [ha.1, hb.1]
  · obtain ⟨e, f⟩ := row0001 a b c d
    apply improve
    · rw [f]; linarith only [ha.2]
    · left; rw [e, f]; constructor
      · linarith only [r]
      · linarith only [ha.1]
  · obtain ⟨e, f⟩ := row0000 a b c d
    apply improve
    · rw [f]; linarith only [ha.2]
    · right; rw [e, f]; exact ⟨s, by linarith only [ha.1]⟩

theorem row_bc (h i j k : Bool) (a b c d : ℝ) :
    rowOK h i j k a b c d ↔ rowOK h j i k a c b d := by
  unfold rowOK upper
  rw [root_bc (cap h a), root_bc (cap (!h) a)]

theorem row_cd (h i j k : Bool) (a b c d : ℝ) :
    rowOK h i j k a b c d ↔ rowOK h i k j a b d c := by
  unfold rowOK upper
  rw [root_cd (cap h a), root_cd (cap (!h) a)]

theorem every_row (h i j k : Bool) (a b c d : ℝ) (hz : gate h i j k = false)
    (ha : UnitFlag a) (hb : UnitFlag b) (hc : UnitFlag c) (hd : UnitFlag d) :
    rowOK h i j k a b c d := by
  cases h <;> cases i <;> cases j <;> cases k <;>
    first | (change true = false at hz; contradiction) | skip
  · exact (canonical a b c d ha hb hc hd).2.2.2
  · exact (canonical a b c d ha hb hc hd).2.2.1
  · rw [row_cd]; exact (canonical a b d c ha hb hd hc).2.2.1
  · exact (canonical a b c d ha hb hc hd).2.1
  · rw [row_bc, row_cd]; exact (canonical a c d b ha hc hd hb).2.2.1
  · rw [row_bc]; exact (canonical a c b d ha hc hb hd).2.1
  · rw [row_cd, row_bc]; exact (canonical a d b c ha hd hb hc).2.1
  · exact (canonical a b c d ha hb hc hd).1

/-! ## From a board to the two-sided constant -/

def envelope (x : Board) :=
  upper (value x 0) (value x 1) (value x 2) (value x 3)
    (flag (count x 0)) (flag (count x 1)) (flag (count x 2)) (flag (count x 3))

theorem block_table (x : Board) (a : Fin 4) :
    block x a = table (value x a) (count x a) := bottom_table _ _ _ _

theorem table_tight (v : Bool) {r : ℕ} (h : r = 1 ∨ r = 2) :
    table v r = cap v (flag r) := by
  rcases h with rfl | rfl <;> cases v <;> norm_num [table, cap, flag]

theorem envelope_tight (x : Board) (h : ∀ i, count x i = 1 ∨ count x i = 2) :
    experiment x = envelope x := by
  have atBlock (i : Fin 4) : block x i = cap (value x i) (flag (count x i)) :=
    (block_table x i).trans (table_tight _ (h i))
  simp only [experiment, envelope, upper, atBlock]

theorem dominated (x : Board) : Below (experiment x) (envelope x) := by
  simp only [experiment, envelope, upper, block_table]
  apply root_mono <;> apply table_cap

theorem board_certified (x : Board) (hz : G x = false) :
    Certified (experiment x) (experiment (bar x)) := by
  have h : Certified (envelope x) (envelope (bar x)) := by
    simp only [envelope, value_bar, count_bar]
    exact every_row _ _ _ _ _ _ _ _ hz (flag_unit _) (flag_unit _) (flag_unit _) (flag_unit _)
  unfold Certified gap at *
  rw [(dominated x).prob, (dominated (bar x)).prob]
  exact ⟨h.1, le_trans (dominated x).cost h.2⟩

theorem pointwise (x : Board) (hz : G x = false) :
    0 < (experiment x).cost ∧
    (experiment x).cost / gap (experiment x) (experiment (bar x)) ≤ 29363/2868 := by
  obtain ⟨hp, hc⟩ := board_certified x hz
  exact ⟨lt_of_lt_of_le hp (experiment_cone.charge x (bar x)), (div_le_iff hp).mpr hc⟩

theorem margin_bound (x : Board) (hz : G x = false) :
    0 < (experiment x).prob - (experiment (bar x)).prob ∧ margin beta experiment x ≤ 0 :=
  ⟨(board_certified x hz).1, sub_nonpos.mpr (board_certified x hz).2⟩

theorem all_laws {μ ν : Law Key} (hz : OnClass G false μ) (ho : OnClass G true ν)
    {u : ℝ} (hu : 0 ≤ u) (h : Covers μ ν u) : u ≤ 29363/2868 :=
  pointwise_to_laws G_bar experiment_cone margin_bound hz ho hu h

theorem K_upper : K G ≤ 29363/2868 :=
  pointwise_to_K (β := beta) G_bar experiment_cone (by unfold beta; norm_num) margin_bound

theorem K_strict : K G < 256/25 := lt_of_le_of_lt K_upper (by norm_num)

/-! ## Tightness for this particular mixture -/

-- Rows 1100, 0011, 0011, 0011 have values 1000 and all four counts equal to one.
def witness : Board := fun ij =>
  if ij.2 < 2 then decide (ij.1 = 0) else !(decide (ij.1 = 0))

theorem table_one (v : Bool) : table v 1 = cap v 0 := by
  simpa [flag] using table_tight v (r := 1) (Or.inl rfl)

theorem witness_stats :
    G witness = false ∧ (experiment witness).cost = 29363/12 ∧
      gap (experiment witness) (experiment (bar witness)) = 239 := by
  refine ⟨by rfl, ?_⟩
  have h : experiment witness = upper true false false false 0 0 0 0 := by
    simp only [experiment, block_table]
    change root (table true 1) (table false 1) (table false 1) (table false 1) = _
    simp only [table_one, upper]
  have hb : experiment (bar witness) = upper false true true true 0 0 0 0 := by
    simp only [experiment, block_table]
    change root (table false 1) (table true 1) (table true 1) (table true 1) = _
    simp only [table_one, upper]
  rw [h, hb]
  obtain ⟨e, d⟩ := row1000 0 0 0 0
  norm_num [poly1000, pairs, tails] at e d
  unfold excess at e
  exact ⟨by linarith only [e, d], d⟩

theorem attained :
    ∃ x : Board, G x = false ∧
      (experiment x).cost / gap (experiment x) (experiment (bar x)) = 29363/2868 := by
  obtain ⟨h, c, d⟩ := witness_stats
  exact ⟨witness, h, by rw [c, d]; norm_num⟩

#print axioms event_tv
#print axioms bottom_table
#print axioms experiment_cone
#print axioms dominated
#print axioms envelope_tight
#print axioms row1000
#print axioms row0011
#print axioms row0001
#print axioms row0000
#print axioms polynomial_bounds
#print axioms board_certified
#print axioms pointwise
#print axioms pointwise_to_laws
#print axioms all_laws
#print axioms K_upper
#print axioms K_strict
#print axioms attained

end KUpper
