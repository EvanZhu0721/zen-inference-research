import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Asymptotics
open scoped Topology BigOperators
noncomputable section
namespace Switch

/-! Chapter 3, Theorem 1. All limits are from the right.
The parameter q selects the error scale, false for o(t), true for O(t²). -/

local notation "F" => 𝓝[>] (0 : ℝ)
abbrev Lin (f : ℝ → ℝ) := f =O[F] (fun t => t)
def Rem (q : Bool) (f : ℝ → ℝ) : Prop :=
  if q then f =O[F] (fun t => t * t) else f =o[F] (fun t => t)

variable {q : Bool} {f g : ℝ → ℝ}

lemma posT : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
lemma tends : Tendsto (fun t : ℝ => t) F (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
lemma linT : Lin (fun t => t) := isBigO_refl _ _
lemma squareSmall : (fun t : ℝ => t * t) =o[F] (fun t => t) := by
  have h : (fun t : ℝ => t) =o[F] (fun _ => (1 : ℝ)) := (isLittleO_one_iff ℝ).mpr tends
  simpa using linT.mul_isLittleO h

lemma Rem.lin (h : Rem q f) : Lin f := by
  cases q
  · exact IsLittleO.isBigO h
  · exact (IsBigO.trans h squareSmall.isBigO)

lemma Rem.add (h : Rem q f) (j : Rem q g) : Rem q (fun t => f t + g t) := by
  cases q
  · exact IsLittleO.add h j
  · exact IsBigO.add h j

lemma Rem.sub (h : Rem q f) (j : Rem q g) : Rem q (fun t => f t - g t) := by
  cases q
  · exact IsLittleO.sub h j
  · exact IsBigO.sub h j

lemma Rem.scale (h : Rem q f) (c : ℝ) : Rem q (fun t => c * f t) := by
  cases q
  · exact IsLittleO.const_mul_left h c
  · exact IsBigO.const_mul_left h c

lemma Rem.boundedMul (h : Rem q f) (j : g =O[F] (fun _ => (1 : ℝ))) :
    Rem q (fun t => f t * g t) := by
  cases q
  · simpa [Rem] using IsLittleO.mul_isBigO (show f =o[F] (fun t => t) from h) j
  · simpa [Rem] using IsBigO.mul (show f =O[F] (fun t => t*t) from h) j

lemma prodRem (h : Lin f) (j : Lin g) : Rem q (fun t => f t * g t) := by
  cases q
  · exact (h.mul j).trans_isLittleO squareSmall
  · exact h.mul j

lemma Rem.mono (h : Rem q f) (e : ∀ᶠ t in F, |g t| ≤ |f t|) : Rem q g := by
  have hg : g =O[F] f := IsBigO.of_bound' (by simpa only [Real.norm_eq_abs] using e)
  cases q
  · exact hg.trans_isLittleO h
  · exact hg.trans h

lemma Rem.eq (h : Rem q f) (e : ∀ᶠ t in F, f t = g t) : Rem q g :=
  h.mono (e.mono fun _ he => le_of_eq (congrArg abs he.symm))

lemma Rem.absVal (h : Rem q f) : Rem q (fun t => |f t|) :=
  h.mono (eventually_of_forall fun _ => le_of_eq (abs_abs _))

lemma remZero : Rem q (fun _ => 0) :=
  (prodRem linT linT).mono (eventually_of_forall fun _ => by simp [mul_self_nonneg])

lemma sumRem {X : Type*} {s : Finset X} {u : X → ℝ → ℝ}
    (h : ∀ i ∈ s, Rem q (u i)) : Rem q (fun t => ∑ i ∈ s, u i t) := by
  cases q
  · exact IsLittleO.sum h
  · exact IsBigO.sum h

lemma linZero : Lin (fun _ => 0) := (remZero (q := false)).lin
lemma deviation {x d : ℝ} (h : Rem q (fun t => f t - x - t*d)) :
    Lin (fun t => f t - x) :=
  (h.lin.add (linT.const_mul_left d)).congr_left (fun t => by ring)

lemma tendsBase {x : ℝ} (h : Lin (fun t => f t - x)) : Tendsto f F (𝓝 x) := by
  simpa using (h.trans_tendsto tends).add (tendsto_const_nhds (x := x))

/-- A ratio expansion without differentiating, assuming only a nonzero base denominator. -/
theorem ratio {x y d e : ℝ} (hx : x ≠ 0)
    (h : Rem q (fun t => f t - x - t*d)) (j : Rem q (fun t => g t - y - t*e)) :
    Rem q (fun t => g t / f t - y/x - t*((e - (y/x)*d)/x)) := by
  have hf := deviation h
  have ht := tendsBase hf
  have hi := isBigO_const_of_tendsto (ht.inv₀ hx) (one_ne_zero : (1 : ℝ) ≠ 0)
  have he := ((j.sub (h.scale (y/x))).sub
    ((prodRem linT hf).scale ((e - (y/x)*d)/x))).boundedMul hi
  apply he.eq
  filter_upwards [ht.eventually_ne hx] with t hne
  field_simp
  ring

/-! Finite lower envelopes. The witness for the minimum can change at every t. -/
variable {I : Type} [Fintype I] [Nonempty I]

def low (u : I → ℝ) : ℝ :=
  u (Finset.exists_min_image Finset.univ u Finset.univ_nonempty).choose

lemma low_le (u : I → ℝ) (i : I) : low u ≤ u i :=
  (Finset.exists_min_image Finset.univ u Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ _)

lemma le_low {u : I → ℝ} {c : ℝ} (h : ∀ i, c ≤ u i) : c ≤ low u := h _

lemma low_const (x : ℝ) : low (fun _ : I => x) = x := rfl

lemma low_affine (u : I → ℝ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    low (fun i => x + t*u i) = x + t*low u := by
  apply le_antisymm
  · exact low_le _ (Finset.exists_min_image Finset.univ u Finset.univ_nonempty).choose
  · exact le_low fun i => add_le_add_left (mul_le_mul_of_nonneg_left (low_le u i) ht) x

theorem low_stability (u v : I → ℝ) :
    |low u - low v| ≤ ∑ i, |u i - v i| := by
  have e (i : I) : |u i - v i| ≤ ∑ j, |u j - v j| :=
    Finset.single_le_sum (f := fun j => |u j - v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  apply abs_sub_le_iff.mpr
  constructor
  · rw [sub_le_comm]
    apply le_low
    intro i
    linarith [(abs_le.mp (e i)).2, low_le u i]
  · rw [sub_le_comm]
    apply le_low
    intro i
    linarith [(abs_le.mp (e i)).1, low_le v i]

lemma lowLin {p : ℝ → I → ℝ} {x : ℝ}
    (h : ∀ i, Lin (fun t => p t i - x)) : Lin (fun t => low (p t) - x) := by
  have hs := IsBigO.sum (s := Finset.univ) (A := fun i t => |p t i - x|)
    (fun i _ => isBigO_abs_left.mpr (h i))
  apply IsBigO.trans _ hs
  apply IsBigO.of_bound'
  simp only [Real.norm_eq_abs]
  exact eventually_of_forall fun t =>
    (low_stability (p t) (fun _ => x)).trans (le_abs_self _)

theorem lowRem {p : ℝ → I → ℝ} {d : I → ℝ} {a : ℝ → ℝ}
    (h : ∀ i, Rem q (fun t => p t i - a t - t*d i)) :
    Rem q (fun t => low (p t) - a t - t*low d) := by
  have hs := sumRem (s := Finset.univ) (u := fun i t => |p t i - a t - t*d i|)
    (fun i _ => (h i).absVal)
  apply hs.mono
  filter_upwards [posT] with t ht
  have he := low_stability (p t) (fun i => a t + t*d i)
  rw [low_affine d _ ht.le] at he
  simp only [← sub_sub] at he
  exact he.trans (le_abs_self _)


/-! Unroll a finite tree for n edges. V may contain the entire text prefix.
Pad early leaves with deterministic continuations and put a dummy report at the root.
All descendants are summed from leaves, including the perturbations. -/

structure Game (I V Z : Type) [Fintype Z] where
  kids : V → Finset V
  a : V → Z → ℝ
  b : V → Z → ℝ
  a0 : ∀ v z, 0 ≤ a v z
  b0 : ∀ v z, 0 ≤ b v z
  a1 : ∀ v, ∑ z, a v z = 1
  b1 : ∀ v, ∑ z, b v z = 1
  B : V → ℝ
  H : I → V → ℝ
  P : ℝ → I → V → ℝ

variable {V Z : Type} [Fintype Z]

namespace Game
variable (G : Game I V Z)

def mass (u : V → ℝ) : ℕ → V → ℝ
  | 0, v => u v
  | n+1, v => ∑ w ∈ G.kids v, mass u n w

abbrev base (n : ℕ) (v : V) := G.mass G.B n v
abbrev dir (n : ℕ) (v : V) (i : I) := G.mass (G.H i) n v
abbrev law (n : ℕ) (v : V) (i : I) (t : ℝ) := G.mass (G.P t i) n v
def score (n : ℕ) (v : V) (i : I) := G.dir n v i / G.base n v

def Valid (q : Bool) : ℕ → V → Prop
  | 0, v => 0 < G.B v ∧ ∀ i, Rem q (fun t => G.P t i v - G.B v - t*G.H i v)
  | n+1, v => (G.kids v).Nonempty ∧ ∀ w ∈ G.kids v, Valid q n w

structure Root (q : Bool) (n : ℕ) (v : V) : Prop where
  valid : G.Valid q n v
  base : G.base n v = 1
  dir : ∀ i, G.dir n v i = 0
  law : ∀ᶠ t in F, ∀ i, G.law n v i t = 1

def Live (t : ℝ) : ℕ → V → Prop
  | 0, v => ∀ i, 0 < G.P t i v
  | n+1, v => (G.kids v).Nonempty ∧ ∀ w ∈ G.kids v, Live t n w

variable {G} {v w : V} {n : ℕ} {t : ℝ}

lemma Valid.pos (h : G.Valid q n v) : 0 < G.base n v := by
  induction n generalizing v with
  | zero => exact h.1
  | succ n ih =>
    exact Finset.sum_pos (fun w hw => ih (h.2 w hw)) h.1

lemma Valid.expand (h : G.Valid q n v) (i : I) :
    Rem q (fun t => G.law n v i t - G.base n v - t*G.dir n v i) := by
  induction n generalizing v with
  | zero => exact h.2 i
  | succ n ih =>
    have e := sumRem (s := G.kids v)
      (u := fun w t => G.law n w i t - G.base n w - t*G.dir n w i)
      (fun w hw => ih (h.2 w hw))
    apply e.eq
    exact eventually_of_forall fun t => by
      simp only [law, base, dir, mass, Finset.sum_sub_distrib, Finset.mul_sum]

lemma Valid.live (h : G.Valid q n v) : ∀ᶠ t in F, G.Live t n v := by
  induction n generalizing v with
  | zero =>
    simp only [Live, eventually_all]
    exact fun i => (tendsBase (deviation (h.2 i))).eventually (lt_mem_nhds h.1)
  | succ n ih =>
    have e : ∀ᶠ t in F, ∀ w ∈ G.kids v, G.Live t n w :=
      (eventually_all_finset _).mpr fun w hw => ih (h.2 w hw)
    exact e.mono fun _ ht => ⟨h.1, ht⟩

lemma Live.pos (h : G.Live t n v) (i : I) : 0 < G.law n v i t := by
  induction n generalizing v with
  | zero => exact h i
  | succ n ih =>
    exact Finset.sum_pos (fun w hw => ih (h.2 w hw)) h.1

variable (G)
def cond (n : ℕ) (v w : V) (i : I) (t : ℝ) :=
  G.law n w i t / G.law (n+1) v i t

def mix (v : V) (z : Z) (p s : ℝ) := G.b v z * p + (G.a v z - G.b v z) * s

def step (n : ℕ) (v : V) (t : ℝ) (p : I → ℝ) (s : ℝ) (z : Z) (w : V) (i : I) :=
  G.mix v z (p i) s * G.cond n v w i t

lemma mix_sum (v : V) (p s : ℝ) : ∑ z, G.mix v z p s = p := by
  simp only [mix, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    G.a1, G.b1]
  ring

variable {G}
lemma Live.cond_sum (h : G.Live t (n+1) v) (i : I) :
    ∑ w ∈ G.kids v, G.cond n v w i t = 1 := by
  simp only [cond, ← Finset.sum_div]
  exact div_self (h.pos i).ne'

lemma Live.row (h : G.Live t (n+1) v) (p : I → ℝ) (s : ℝ) (z : Z) (i : I) :
    ∑ w ∈ G.kids v, G.step n v t p s z w i = G.mix v z (p i) s := by
  simp only [step, ← Finset.mul_sum, h.cond_sum, mul_one]

lemma Live.step_pos (h : G.Live t (n+1) v) {p : I → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hp : ∀ i, s ≤ p i) (z : Z) (hw : w ∈ G.kids v) (i : I) :
    0 ≤ G.step n v t p s z w i := by
  apply mul_nonneg _ (div_nonneg ((h.2 w hw).pos i).le (h.pos i).le)
  unfold mix
  linarith [mul_nonneg (G.a0 v z) hs, mul_nonneg (G.b0 v z) (sub_nonneg.mpr (hp i))]

lemma Valid.cond_expand (h : G.Valid q (n+1) v) (hw : w ∈ G.kids v) (i : I) :
    Rem q (fun t => G.cond n v w i t - G.base n w / G.base (n+1) v -
      t*(G.base n w / G.base (n+1) v * (G.score n w i - G.score (n+1) v i))) := by
  apply (ratio h.pos.ne' (h.expand i) ((h.2 w hw).expand i)).eq
  exact eventually_of_forall fun t => by
    unfold cond score
    have hx := h.pos.ne'
    have hy := (h.2 w hw).pos.ne'
    field_simp
    ring


/-! A plan acts on the public history and the whole vector of predicted masses.
It has no access to the identity of the true input. The vector is computable
from the history and previous choices. Constant functions encode any LP table. -/

abbrev Plan (I V Z : Type) := List (Z × V) → (I → ℝ) → ℝ
def tail (π : Plan I V Z) (z : Z) (w : V) : Plan I V Z :=
  fun h => π ((z,w) :: h)
def greedy : Plan I V Z := fun _ => low

variable (G)
def nextP (t : ℝ) (n : ℕ) (v : V) (π : Plan I V Z) (p : I → ℝ) :=
  G.step n v t p (π [] p)

def Feasible (t : ℝ) : ℕ → V → Plan I V Z → (I → ℝ) → Prop
  | 0, _, π, p => 0 ≤ π [] p ∧ ∀ i, π [] p ≤ p i
  | n+1, v, π, p =>
    (0 ≤ π [] p ∧ ∀ i, π [] p ≤ p i) ∧
    (∀ z, ∑ w ∈ G.kids v, tail π z w [] (G.nextP t n v π p z w) ≤ G.a v z * π [] p) ∧
    ∀ z, ∀ w ∈ G.kids v, Feasible t n w (tail π z w) (G.nextP t n v π p z w)

def reward (t : ℝ) : ℕ → V → Plan I V Z → (I → ℝ) → ℝ
  | 0, _, π, p => π [] p
  | n+1, v, π, p =>
    ∑ z, ∑ w ∈ G.kids v, reward t n w (tail π z w) (G.nextP t n v π p z w)

variable {G} {π : Plan I V Z} {p : I → ℝ}

theorem Live.greedy_ok (h : G.Live t n v) (hp : ∀ i, 0 ≤ p i) :
    G.Feasible t n v greedy p := by
  induction n generalizing v p with
  | zero => exact ⟨le_low hp, low_le p⟩
  | succ n ih =>
    refine ⟨⟨le_low hp, low_le p⟩, fun z => ?_, fun z w hw => ?_⟩
    · let i := (Finset.exists_min_image Finset.univ p Finset.univ_nonempty).choose
      calc
        _ ≤ ∑ w ∈ G.kids v, G.step n v t p (low p) z w i :=
          Finset.sum_le_sum fun w _ => low_le (G.step n v t p (low p) z w) i
        _ = G.a v z * low p := by
          rw [h.row]
          change G.b v z * low p + (G.a v z - G.b v z) * low p = _
          ring
    · exact ih (h.2 w hw) (h.step_pos (le_low hp) (low_le p) z hw)

lemma Feasible.local_bounds (h : G.Feasible t n v π p) :
    0 ≤ π [] p ∧ ∀ i, π [] p ≤ p i := by
  cases n
  · exact h
  · exact h.1

lemma Feasible.reward_bounds (h : G.Feasible t n v π p) :
    0 ≤ G.reward t n v π p ∧ G.reward t n v π p ≤ π [] p := by
  induction n generalizing v π p with
  | zero => exact ⟨h.local_bounds.1, le_rfl⟩
  | succ n ih =>
    rw [reward]
    constructor
    · exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w hw =>
        (ih (h.2.2 z w hw)).1
    · calc
        _ ≤ ∑ z, G.a v z * π [] p := Finset.sum_le_sum fun z _ =>
          (Finset.sum_le_sum fun w hw => (ih (h.2.2 z w hw)).2).trans (h.2.1 z)
        _ = _ := by rw [← Finset.sum_mul, G.a1, one_mul]

lemma Feasible.loss_nonneg (h : G.Feasible t n v π p) (i : I) :
    0 ≤ p i - G.reward t n v π p :=
  sub_nonneg.mpr (h.reward_bounds.2.trans (h.local_bounds.2 i))

/-- The whole loss is a sum of nonnegative subtree losses, for each input. -/
theorem Feasible.branch_loss (h : G.Feasible t (n+1) v π p) (hl : G.Live t (n+1) v)
    (z : Z) (hw : w ∈ G.kids v) (i : I) :
    G.nextP t n v π p z w i -
      G.reward t n w (tail π z w) (G.nextP t n v π p z w) ≤ p i - G.reward t (n+1) v π p := by
  let d := fun z w => G.nextP t n v π p z w i -
    G.reward t n w (tail π z w) (G.nextP t n v π p z w)
  have hd : ∀ z, ∀ w ∈ G.kids v, 0 ≤ d z w :=
    fun z w hw => (h.2.2 z w hw).loss_nonneg i
  calc
    _ ≤ ∑ x ∈ G.kids v, d z x := Finset.single_le_sum (hd z) hw
    _ ≤ ∑ r, ∑ x ∈ G.kids v, d r x :=
      Finset.single_le_sum (f := fun r => ∑ x ∈ G.kids v, d r x)
        (fun r _ => Finset.sum_nonneg (hd r)) (Finset.mem_univ z)
    _ = _ := by simp only [d, Finset.sum_sub_distrib, nextP, hl.row, mix_sum, reward]


/-! A local identity isolates the policy effect in the common term g.
u is the actual mixed mass, u₀ its value at the common law, and r the
conditional probability. This holds for arbitrary perturbations. -/

def advance (a b c d x y : ℝ) := b*d + c*a*(y-x)

theorem edge_residual (a b c x y h k p s g d r t : ℝ) (hx : x ≠ 0) :
    (b*p + (a-b)*s)*r - (b*g + (a-b)*s)*(y/x) -
      t*(y*advance a b c d h k) =
    (b*(y/x))*(p-g-t*(x*d)) +
      (c*a*x)*(r-y/x-t*(y/x*(k-h))) +
      ((b*p+(a-b)*s)-c*a*x)*(r-y/x) := by
  unfold advance
  field_simp
  ring

lemma edge_deviation (a b c x y : ℝ) (hx : x ≠ 0) {p s r : ℝ → ℝ}
    (hp : Lin (fun t => p t - c*x)) (hs : Lin (fun t => s t - c*x))
    (hr : Lin (fun t => r t - y/x)) :
    Lin (fun t => (b*p t + (a-b)*s t)*r t - c*a*y) := by
  have hu : Lin (fun t => (b*p t + (a-b)*s t) - c*a*x) :=
    ((hp.const_mul_left b).add (hs.const_mul_left (a-b))).congr_left (fun t => by ring)
  apply (((hu.const_mul_left (y/x)).add (hr.const_mul_left (c*a*x))).add
    (prodRem (q := false) hu hr).lin).congr_left
  intro t
  field_simp
  ring

lemma edge_expand (a b c x y h k d : ℝ) (hx : x ≠ 0) {p s g r : ℝ → ℝ}
    (hp : Lin (fun t => p t - c*x)) (hs : Lin (fun t => s t - c*x))
    (he : Rem q (fun t => p t - g t - t*(x*d)))
    (hr : Rem q (fun t => r t - y/x - t*(y/x*(k-h)))) :
    Rem q (fun t => (b*p t + (a-b)*s t)*r t - (b*g t + (a-b)*s t)*(y/x) -
      t*(y*advance a b c d h k)) := by
  have hu : Lin (fun t => (b*p t + (a-b)*s t) - c*a*x) :=
    ((hp.const_mul_left b).add (hs.const_mul_left (a-b))).congr_left (fun t => by ring)
  apply (((he.scale (b*(y/x))).add (hr.scale (c*a*x))).add (prodRem hu (deviation hr))).eq
  exact eventually_of_forall fun t => (edge_residual a b c x y h k (p t) (s t) (g t) d (r t) t hx).symm

variable (G)
/-- Cap uses the policy's own leaf masses. It need not be jointly attainable. -/
def cap (t : ℝ) : ℕ → V → Plan I V Z → (I → ℝ) → ℝ
  | 0, _, _, p => low p
  | n+1, v, π, p =>
    ∑ z, ∑ w ∈ G.kids v, cap t n w (tail π z w) (G.nextP t n v π p z w)

def nextD (n : ℕ) (v : V) (c : ℝ) (d : I → ℝ) (z : Z) (w : V) (i : I) :=
  advance (G.a v z) (G.b v z) c (d i) (G.score (n+1) v i) (G.score n w i)

/-- c is the prefix product of unread channel probabilities.
d is the accumulated switch score before multiplication by the final B. -/
def aggregate (pay : (I → ℝ) → ℝ) : ℕ → V → ℝ → (I → ℝ) → ℝ
  | 0, v, _, d => pay (fun i => G.base 0 v * d i)
  | n+1, v, c, d =>
    ∑ z, ∑ w ∈ G.kids v, aggregate pay n w (c*G.a v z) (G.nextD n v c d z w)

abbrev gain := G.aggregate low

def common (n : ℕ) (v : V) (g s : ℝ) (z : Z) (w : V) :=
  G.mix v z g s * (G.base n w / G.base (n+1) v)

variable {G}
lemma Feasible.le_cap (h : G.Feasible t n v π p) :
    G.reward t n v π p ≤ G.cap t n v π p := by
  induction n generalizing v π p with
  | zero => exact le_low h.local_bounds.2
  | succ n ih =>
    rw [reward, cap]
    exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w hw => ih (h.2.2 z w hw)

lemma greedy_cap (G : Game I V Z) (t : ℝ) (n : ℕ) (v : V) (p : I → ℝ) :
    G.reward t n v greedy p = G.cap t n v greedy p := by
  induction n generalizing v p with
  | zero => rfl
  | succ n ih =>
    rw [reward, cap]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ih w _

theorem Valid.common_sum (h : G.Valid q (n+1) v) (g s : ℝ) :
    ∑ z, ∑ w ∈ G.kids v, G.common n v g s z w = g := by
  have hx : ∑ w ∈ G.kids v, G.base n w / G.base (n+1) v = 1 := by
    rw [← Finset.sum_div]
    exact div_self h.pos.ne'
  simp only [common, ← Finset.mul_sum, hx, mul_one, mix_sum]

/-- In the second case each subtree inherits a linear loss bound from its parent.
No regularity of the choices in t is assumed. -/
structure Track (G : Game I V Z) (q : Bool) (n : ℕ) (v : V)
    (π : ℝ → Plan I V Z) (p : ℝ → I → ℝ) (c : ℝ) : Prop where
  valid : G.Valid q n v
  feasible : ∀ᶠ t in F, G.Feasible t n v (π t) (p t)
  near : ∀ i, Lin (fun t => p t i - c*G.base n v)
  budget : (∀ t, π t = greedy) ∨ ∀ i, Lin (fun t => p t i - G.reward t n v (π t) (p t))

namespace Track
variable {σ : ℝ → Plan I V Z} {u : ℝ → I → ℝ} {c : ℝ}

lemma unread (h : G.Track q n v σ u c) :
    Lin (fun t => σ t [] (u t) - c*G.base n v) := by
  rcases h.budget with hg | hb
  · simp only [hg]
    exact lowLin h.near
  · let i : I := Classical.arbitrary I
    have loss : Lin (fun t => u t i - σ t [] (u t)) := by
      apply IsBigO.trans _ (hb i)
      apply IsBigO.of_bound'
      filter_upwards [h.feasible] with t ht
      simp only [Real.norm_eq_abs, abs_of_nonneg (ht.loss_nonneg i),
        abs_of_nonneg (sub_nonneg.mpr (ht.local_bounds.2 i))]
      exact sub_le_sub_left ht.reward_bounds.2 _
    exact ((h.near i).sub loss).congr_left fun t => by ring

lemma child (h : G.Track q (n+1) v σ u c) (z : Z) (hw : w ∈ G.kids v) :
    G.Track q n w (fun t => tail (σ t) z w) (fun t => G.nextP t n v (σ t) (u t) z w)
      (c*G.a v z) := by
  refine ⟨h.valid.2 w hw, h.feasible.mono fun _ ht => ht.2.2 z w hw, fun i => ?_, ?_⟩
  · exact edge_deviation (G.a v z) (G.b v z) c _ _ h.valid.pos.ne'
      (h.near i) h.unread (deviation (h.valid.cond_expand hw i))
  · rcases h.budget with hg | hb
    · exact Or.inl fun t => by rw [hg t]; rfl
    right
    intro i
    apply IsBigO.trans _ (hb i)
    apply IsBigO.of_bound'
    filter_upwards [h.feasible, h.valid.live] with t ht hl
    simp only [Real.norm_eq_abs, abs_of_nonneg (ht.loss_nonneg i),
      abs_of_nonneg ((ht.2.2 z w hw).loss_nonneg i)]
    exact ht.branch_loss hl z hw i


/-- The strategy-dependent common part is carried down unchanged in total.
At a leaf this uses the finite lower-envelope bound. -/
theorem expand (h : G.Track q n v σ u c) (g : ℝ → ℝ) (d : I → ℝ)
    (he : ∀ i, Rem q (fun t => u t i - g t - t*(G.base n v*d i))) :
    Rem q (fun t => G.cap t n v (σ t) (u t) - g t - t*G.gain n v c d) := by
  induction n generalizing v σ u c g d with
  | zero => exact lowRem (d := fun i => G.base 0 v*d i) he
  | succ n ih =>
    let r := fun (z : Z) (w : V) (t : ℝ) =>
      G.cap t n w (tail (σ t) z w) (G.nextP t n v (σ t) (u t) z w) -
      G.common n v (g t) (σ t [] (u t)) z w -
      t*G.gain n w (c*G.a v z) (G.nextD n v c d z w)
    have hr (z : Z) (w : V) (hw : w ∈ G.kids v) : Rem q (r z w) := by
      apply ih (h.child z hw) (fun t => G.common n v (g t) (σ t [] (u t)) z w)
        (G.nextD n v c d z w)
      intro i
      exact edge_expand (G.a v z) (G.b v z) c _ _ _ _ (d i) h.valid.pos.ne'
        (h.near i) h.unread (he i) (h.valid.cond_expand hw i)
    have hs := sumRem (s := Finset.univ)
      (u := fun z t => ∑ w ∈ G.kids v, r z w t)
      (fun z _ => sumRem (u := r z) (hr z))
    apply hs.eq
    exact eventually_of_forall fun t => by
      simp only [r, Finset.sum_sub_distrib, ← Finset.mul_sum, h.valid.common_sum, cap, gain, aggregate]

end Track

/-! Root values and the optimization. -/

variable (G)
def unitP : I → ℝ := fun _ => 1
def coefficient (n : ℕ) (v : V) := -G.gain n v 1 (fun _ => 0)
def cost (n : ℕ) (v : V) (π : Plan I V Z) (t : ℝ) :=
  1 - G.reward t n v π unitP

def legal (n : ℕ) (v : V) (t : ℝ) (π : Plan I V Z) :=
  π [] unitP = 1 ∧ G.Feasible t n v π unitP

def costs (n : ℕ) (v : V) (t : ℝ) :=
  {r : ℝ | ∃ π, G.legal n v t π ∧ G.cost n v π t = r}

def optimum (n : ℕ) (v : V) (t : ℝ) := sInf (G.costs n v t)

variable {G}
lemma legal.nonneg (h : G.legal n v t π) : 0 ≤ G.cost n v π t :=
  h.2.loss_nonneg (Classical.arbitrary I)

lemma live_greedy (h : G.Live t n v) : G.legal n v t greedy :=
  ⟨rfl, h.greedy_ok (fun _ => zero_le_one)⟩

lemma legal.opt_le (h : G.legal n v t π) : G.optimum n v t ≤ G.cost n v π t := by
  apply csInf_le _ (show G.cost n v π t ∈ G.costs n v t from ⟨π,h,rfl⟩)
  refine ⟨0, ?_⟩
  rintro r ⟨ρ,hr,rfl⟩
  exact hr.nonneg

lemma approx_opt (h : G.Live t n v) (ht : 0 < t) :
    ∃ π, G.legal n v t π ∧ G.cost n v π t < G.optimum n v t + t*t := by
  have hn : (G.costs n v t).Nonempty := ⟨_, greedy, live_greedy h, rfl⟩
  obtain ⟨_, ⟨π,hπ,rfl⟩, he⟩ := exists_lt_of_csInf_lt hn
    (lt_add_of_pos_right (G.optimum n v t) (mul_pos ht ht))
  exact ⟨π, hπ, he⟩

theorem Root.cap_expansion (h : G.Root q n v) (σ : ℝ → Plan I V Z)
    (hf : ∀ᶠ t in F, G.legal n v t (σ t))
    (hb : (∀ t, σ t = greedy) ∨ Lin (fun t => G.cost n v (σ t) t)) :
    Rem q (fun t => 1 - G.cap t n v (σ t) unitP - t*G.coefficient n v) := by
  have tr : G.Track q n v σ (fun _ => unitP) 1 := by
    refine ⟨h.valid, hf.mono fun _ ht => ht.2, ?_, hb.imp_right fun hl _ => hl⟩
    intro i
    simpa only [unitP, h.base, one_mul, sub_self] using linZero
  have ex := tr.expand (fun _ => 1) (fun _ => 0) (fun _ => by
    simp only [unitP, mul_zero, sub_self]; exact remZero)
  apply (ex.scale (-1)).eq
  exact eventually_of_forall fun t => by unfold coefficient; ring

theorem greedy_expansion (h : G.Root q n v) :
    Rem q (fun t => G.cost n v greedy t - t*G.coefficient n v) := by
  apply (h.cap_expansion (fun _ => greedy)
    (h.valid.live.mono fun _ ht => live_greedy ht) (Or.inl fun _ => rfl)).eq
  exact eventually_of_forall fun t => by rw [cost, greedy_cap]


/-- Even a discontinuous schedule is covered. Choose an approximate minimizer
to avoid any assumption of attainment or continuity of the optimization map. -/
theorem optimum_expansion (h : G.Root q n v) :
    Rem q (fun t => G.optimum n v t - t*G.coefficient n v) := by
  have he : ∀ t, ∃ π, (G.Live t n v ∧ 0 < t) →
      G.legal n v t π ∧ G.cost n v π t < G.optimum n v t + t*t := by
    intro t
    by_cases ht : G.Live t n v ∧ 0 < t
    · obtain ⟨π,hπ⟩ := approx_opt ht.1 ht.2
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨greedy, fun hf => (ht hf).elim⟩
  choose σ hσ using he
  have ha : ∀ᶠ t in F, G.legal n v t (σ t) ∧
      G.cost n v (σ t) t < G.optimum n v t + t*t := by
    filter_upwards [h.valid.live, posT] with t hl ht
    exact hσ t ⟨hl, ht⟩
  have hg := greedy_expansion h
  have ht2 : Rem q (fun t => t*t) := prodRem linT linT
  have hb : Lin (fun t => G.cost n v (σ t) t) := by
    have hb' : Lin (G.cost n v greedy) := by
      simpa only [sub_zero] using (deviation (x := 0) (d := G.coefficient n v)
        (f := G.cost n v greedy) (q := q) (by simpa only [sub_zero] using hg))
    apply IsBigO.trans _ (hb'.add ht2.lin)
    apply IsBigO.of_bound'
    filter_upwards [ha, h.valid.live] with t hm hl
    simp only [Real.norm_eq_abs, abs_of_nonneg hm.1.nonneg]
    exact (hm.2.le.trans (add_le_add_right (live_greedy hl).opt_le _)).trans (le_abs_self _)
  have hc := h.cap_expansion σ (ha.mono fun _ ht => ht.1) (Or.inr hb)
  apply ((hg.absVal.add hc.absVal).add ht2).mono
  filter_upwards [ha, h.valid.live] with t hm hl
  apply le_trans _ (le_abs_self _)
  apply abs_le.mpr
  have hc' : 1 - G.cap t n v (σ t) unitP ≤ G.cost n v (σ t) t :=
    sub_le_sub_left hm.1.2.le_cap 1
  have h1 := le_abs_self (G.cost n v greedy t - t*G.coefficient n v)
  have h2 := neg_le_abs (1 - G.cap t n v (σ t) unitP - t*G.coefficient n v)
  constructor
  · linarith [hm.2, abs_nonneg (G.cost n v greedy t - t*G.coefficient n v)]
  · linarith [(live_greedy hl).opt_le, mul_self_nonneg t,
      abs_nonneg (1 - G.cap t n v (σ t) unitP - t*G.coefficient n v)]




/-- Version of (5) with the two error scales exposed in mathlib notation. -/
theorem first_variation (h : G.Root false n v) :
    ((fun t => G.optimum n v t - t*G.coefficient n v) =o[F] (fun t => t)) ∧
    ((fun t => G.cost n v greedy t - t*G.coefficient n v) =o[F] (fun t => t)) :=
  ⟨optimum_expansion h, greedy_expansion h⟩

theorem quadratic (h : G.Root true n v) :
    ((fun t => G.optimum n v t - t*G.coefficient n v) =O[F] (fun t => t^2)) ∧
    ((fun t => G.cost n v greedy t - t*G.coefficient n v) =O[F] (fun t => t^2)) := by
  simp only [pow_two]
  exact ⟨optimum_expansion h, greedy_expansion h⟩

/-- A right-hand expansion does not specify the value assigned at zero. -/
lemma Valid.live_zero (h : G.Valid q n v) (h0 : ∀ i, G.P 0 i = G.B) :
    G.Live 0 n v := by
  induction n generalizing v with
  | zero =>
    intro i
    rw [h0]
    exact h.1
  | succ n ih => exact ⟨h.1, fun w hw => ih (h.2 w hw)⟩

lemma Valid.greedy_zero (h : G.Valid q n v) (h0 : ∀ i, G.P 0 i = G.B) (x : ℝ) :
    G.reward 0 n v greedy (fun _ => x) = x := by
  induction n generalizing v x with
  | zero => rfl
  | succ n ih =>
    rw [reward]
    conv_rhs => rw [← G.mix_sum v x x]
    apply Finset.sum_congr rfl
    intro z _
    let i : I := Classical.arbitrary I
    rw [← (h.live_zero h0).row (fun _ => x) x z i]
    apply Finset.sum_congr rfl
    intro w hw
    have eq : G.nextP 0 n v greedy (fun _ => x) z w =
        fun _ => G.step n v 0 (fun _ => x) x z w i := by
      funext j
      simp only [nextP, greedy, low_const, step, cond, law, h0]
    rw [eq]
    exact ih (h.2 w hw) _

theorem at_zero (h : G.Root q n v) (h0 : ∀ i, G.P 0 i = G.B) :
    G.optimum n v 0 = 0 ∧ G.cost n v greedy 0 = 0 := by
  have hg := live_greedy (h.valid.live_zero h0)
  have hc : G.cost n v greedy 0 = 0 := sub_eq_zero.mpr (h.valid.greedy_zero h0 1).symm
  refine ⟨le_antisymm (hg.opt_le.trans hc.le) ?_, hc⟩
  apply le_csInf (show (G.costs n v 0).Nonempty from ⟨_, greedy, hg, rfl⟩)
  rintro _ ⟨π,hπ,rfl⟩
  exact hπ.nonneg

lemma deriv_right {f : ℝ → ℝ} {d : ℝ} (h0 : f 0 = 0)
    (h : (fun t => f t - t*d) =o[F] (fun t => t)) :
    HasDerivWithinAt f d (Set.Ici 0) 0 := by
  apply HasDerivWithinAt.Ici_of_Ioi
  rw [hasDerivWithinAt_iff_isLittleO]
  simpa only [h0, sub_zero, smul_eq_mul] using h

theorem right_derivatives (h : G.Root false n v) (h0 : ∀ i, G.P 0 i = G.B) :
    HasDerivWithinAt (G.optimum n v) (G.coefficient n v) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (G.cost n v greedy) (G.coefficient n v) (Set.Ici 0) 0 :=
  ⟨deriv_right (at_zero h h0).1 (first_variation h).1,
   deriv_right (at_zero h h0).2 (first_variation h).2⟩

end Game


/-! Explicit path formula. Index k starts at zero. The row just before
edge k is included on the unread side. Row zero is a dummy report in (1). -/

namespace Path
open Finset

def prefixA (a : ℕ → ℝ) (n : ℕ) := ∏ j ∈ range n, a j
def suffixB (b : ℕ → ℝ) (n k : ℕ) := ∏ j ∈ Ico (k+1) n, b j
def weight (a b : ℕ → ℝ) (n k : ℕ) := prefixA a (k+1) * suffixB b n k
def value (a b delta : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range n, weight a b n k * delta k

lemma weight_last (a b : ℕ → ℝ) (n : ℕ) :
    weight a b (n+1) n = prefixA a n * a n := by
  simp [weight, prefixA, suffixB, prod_range_succ]

lemma weight_old (a b : ℕ → ℝ) {n k : ℕ} (h : k < n) :
    weight a b (n+1) k = b n * weight a b n k := by
  unfold weight suffixB
  rw [prod_Ico_succ_top (show k+1 ≤ n from h)]
  ring

lemma value_succ (a b delta : ℕ → ℝ) (n : ℕ) :
    value a b delta (n+1) = b n * value a b delta n + prefixA a n * a n * delta n := by
  unfold value
  rw [sum_range_succ, weight_last, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [weight_old a b (mem_range.mp hk), mul_assoc]

lemma value_congr {a b e a' b' e' : ℕ → ℝ} {n : ℕ}
    (h : ∀ j < n, a j = a' j ∧ b j = b' j ∧ e j = e' j) :
    value a b e n = value a' b' e' n := by
  unfold value
  apply sum_congr rfl
  intro k hk
  have hkn := mem_range.mp hk
  have ha : prefixA a (k+1) = prefixA a' (k+1) :=
    prod_congr rfl fun j hj => (h j (lt_of_lt_of_le (mem_range.mp hj) hkn)).1
  have hb : suffixB b n k = suffixB b' n k :=
    prod_congr rfl fun j hj => (h j (mem_Ico.mp hj).2).2.1
  rw [weight, weight, ha, hb, (h k hkn).2.2]

/-- Summation by parts for arbitrary weights and scores, including ties. -/
theorem telescope (L x : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), L k * (x (k+1) - x k)) =
      L 0 * (x (n+1) - x 0) +
      ∑ j ∈ range n, (L (j+1) - L j) * (x (n+1) - x (j+1)) := by
  have he : ∀ k, L k * (x (k+1) - x k) =
      (L (k+1) - L k) * (x (n+1) - x (k+1)) -
      (L (k+1) * (x (n+1) - x (k+1)) - L k * (x (n+1) - x k)) := by
    intro k
    ring
  simp_rw [he]
  rw [sum_sub_distrib, sum_range_sub (fun k => L k * (x (n+1) - x k)), sum_range_succ]
  ring

theorem weight_diff (a b : ℕ → ℝ) {j n : ℕ} (hj : j+1 < n) :
    weight a b n (j+1) - weight a b n j =
      prefixA a (j+1) * (a (j+1) - b (j+1)) * suffixB b n (j+1) := by
  unfold weight prefixA suffixB
  rw [prod_range_succ a (j+1), prod_eq_prod_Ico_succ_bot hj b]
  ring

/-- Exact division and iteration of (2) along a path. Here s k is the
absolute unread mass just before report k. No report probability is divided out. -/
theorem unroll (a b P p s : ℕ → ℝ)
    (n : ℕ) (root : p 0 = P 0) (hP : ∀ k < n, P k ≠ 0)
    (step : ∀ k < n, p (k+1) = (b k * p k + (a k - b k)*s k) * (P (k+1)/P k)) :
    p n = P n * (∏ j ∈ range n, b j) +
      ∑ k ∈ range n, (a k - b k) * s k * (P n / P k) * suffixB b n k := by
  induction n with
  | zero => simp [root]
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    specialize ih (fun k hk => hP k (Nat.lt_succ_of_lt hk))
      (fun k hk => step k (Nat.lt_succ_of_lt hk))
    rw [step n hn, ih, prod_range_succ, sum_range_succ]
    have e : (a n - b n) * s n * (P (n+1) / P n) * suffixB b (n+1) n =
        (a n - b n) * s n * (P (n+1) / P n) := by simp [suffixB]
    rw [e]
    have hs : (∑ k ∈ range n, (a k - b k) * s k * (P (n+1) / P k) * suffixB b (n+1) k) =
        b n * (∑ k ∈ range n, (a k - b k) * s k * (P n / P k) * suffixB b n k) *
        (P (n+1) / P n) := by
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro k hk
      unfold suffixB
      rw [prod_Ico_succ_top (show k+1 ≤ n from mem_range.mp hk)]
      have hp := hP n hn
      have hk' := hP k (Nat.lt_succ_of_lt (mem_range.mp hk))
      field_simp
      ring
    rw [hs]
    have hp := hP n hn
    field_simp
    ring

end Path


/-! A second, explicit enumeration of (4). Histories carry report rows and
score increments only. The terminal computation uses products and finite sums. -/
structure History (I : Type) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  delta : ℕ → I → ℝ

namespace History
def empty : History I := ⟨fun _ => 0, fun _ => 0, fun _ _ => 0⟩

def push (r : History I) (m : ℕ) (a b : ℝ) (δ : I → ℝ) : History I :=
  ⟨Function.update r.a m a, Function.update r.b m b, Function.update r.delta m δ⟩

def total (r : History I) (m : ℕ) (i : I) :=
  Path.value r.a r.b (fun k => r.delta k i) m

lemma pushedA (r : History I) (m : ℕ) (a b : ℝ) (δ : I → ℝ) :
    Path.prefixA (r.push m a b δ).a m = Path.prefixA r.a m :=
  Finset.prod_congr rfl fun j hj => by simp [push, (Finset.mem_range.mp hj).ne]

lemma advanceA (r : History I) (m : ℕ) (a b : ℝ) (δ : I → ℝ) :
    Path.prefixA (r.push m a b δ).a (m+1) = Path.prefixA r.a m * a := by
  have e := pushedA r m a b δ
  unfold Path.prefixA at *
  rw [Finset.prod_range_succ, e]
  simp [push]

lemma advanceD (r : History I) (m : ℕ) (a b : ℝ) (δ : I → ℝ) (i : I) :
    (r.push m a b δ).total (m+1) i =
      b * r.total m i + Path.prefixA r.a m * a * δ i := by
  have e : (r.push m a b δ).total m i = r.total m i := by
    apply Path.value_congr
    intro j hj
    simp [push, hj.ne]
  unfold total at *
  rw [Path.value_succ, e, pushedA]
  simp [push]

end History

namespace Game
variable (G : Game I V Z)

def record (n : ℕ) (v : V) (z : Z) (w : V) (m : ℕ) (r : History I) :=
  r.push m (G.a v z) (G.b v z) (fun i => G.score n w i - G.score (n+1) v i)

/-- Sum pay(D) over all texts and records, starting after m previous edges. -/
def enumerate (pay : (I → ℝ) → ℝ) : ℕ → V → ℕ → History I → ℝ
  | 0, v, m, r => pay (fun i => G.B v * r.total m i)
  | n+1, v, m, r =>
    ∑ z, ∑ w ∈ G.kids v, enumerate pay n w (m+1) (G.record n v z w m r)

theorem aggregate_eq (pay : (I → ℝ) → ℝ) (n : ℕ) (v : V) (m : ℕ) (r : History I) :
    G.aggregate pay n v (Path.prefixA r.a m) (r.total m) = G.enumerate pay n v m r := by
  induction n generalizing v m r with
  | zero => rfl
  | succ n ih =>
    rw [aggregate, enumerate]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro w _
    rw [← ih, record, History.advanceA]
    have hd : G.nextD n v (Path.prefixA r.a m) (r.total m) z w =
        (G.record n v z w m r).total (m+1) := by
      funext i
      rw [record, History.advanceD]
      rfl
    rw [hd, record]

def sumRecords (pay : (I → ℝ) → ℝ) (n : ℕ) (v : V) :=
  G.enumerate pay n v 0 History.empty

lemma at_root (pay : (I → ℝ) → ℝ) (n : ℕ) (v : V) :
    G.aggregate pay n v 1 (fun _ => 0) = G.sumRecords pay n v := by
  unfold sumRecords
  rw [← aggregate_eq]
  have e : (History.empty (I := I)).total 0 = fun _ => 0 := by
    funext i
    simp [History.total, Path.value]
  rw [e]
  simp [Path.prefixA]

theorem coefficient_formula (n : ℕ) (v : V) :
    G.coefficient n v = -G.sumRecords low n v := by
  rw [coefficient, gain, at_root]


variable {G} {n : ℕ} {v : V}

/-- Cancellation of the conditional mean of the score increment. -/
lemma Valid.mean (h : G.Valid q (n+1) v) (i : I) (z : Z) (c : ℝ) (d : I → ℝ) :
    ∑ w ∈ G.kids v, G.base n w * G.nextD n v c d z w i =
      G.b v z * (G.base (n+1) v * d i) := by
  have he (w : V) (hw : w ∈ G.kids v) :
      G.base n w * G.nextD n v c d z w i =
        G.base n w * (G.b v z * d i - c * G.a v z * G.score (n+1) v i) +
        G.dir n w i * (c * G.a v z) := by
    unfold nextD advance
    rw [show G.score n w i = G.dir n w i / G.base n w from rfl]
    have hp := (h.2 w hw).pos.ne'
    field_simp
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  change G.base (n+1) v * _ + G.dir (n+1) v i * _ = _
  unfold score
  have hp := h.pos.ne'
  field_simp
  ring

lemma Valid.total (h : G.Valid q n v) (i : I) (c : ℝ) (d : I → ℝ) :
    G.aggregate (fun x => x i) n v c d = G.base n v * d i := by
  induction n generalizing v c d with
  | zero => rfl
  | succ n ih =>
    rw [aggregate]
    calc
      _ = ∑ z, G.b v z * (G.base (n+1) v * d i) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [← h.mean i z c d]
        exact Finset.sum_congr rfl fun w hw => ih (h.2 w hw) _ _
      _ = _ := by rw [← Finset.sum_mul, G.b1, one_mul]

theorem sumD_zero (h : G.Valid q n v) (i : I) :
    G.sumRecords (fun x => x i) n v = 0 := by
  rw [← at_root, h.total, mul_zero]

lemma low_pair (x : Bool → ℝ) :
    2*low x + |x false - x true| = x false + x true := by
  rcases le_total (x false) (x true) with h | h
  · have hl : low x = x false := le_antisymm (low_le _ _)
      (le_low fun i => by cases i; exact le_rfl; exact h)
    rw [hl, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have hl : low x = x true := le_antisymm (low_le _ _)
      (le_low fun i => by cases i; exact h; exact le_rfl)
    rw [hl, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma pair_sum (G : Game Bool V Z) (n : ℕ) (v : V) (m : ℕ) (r : History Bool) :
    2*G.enumerate low n v m r +
      G.enumerate (fun x => |x false - x true|) n v m r =
      G.enumerate (fun x => x false) n v m r + G.enumerate (fun x => x true) n v m r := by
  induction n generalizing v m r with
  | zero => exact low_pair (fun i => G.B v * r.total m i)
  | succ n ih =>
    simp only [enumerate, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ih w _ _

theorem two_inputs {G : Game Bool V Z} (h : G.Valid q n v) :
    G.coefficient n v = G.sumRecords (fun x => |x false - x true|) n v / 2 := by
  have he : 2*G.sumRecords low n v + G.sumRecords (fun x => |x false - x true|) n v =
      G.sumRecords (fun x => x false) n v + G.sumRecords (fun x => x true) n v :=
    pair_sum G n v 0 History.empty
  rw [sumD_zero h false, sumD_zero h true] at he
  rw [coefficient_formula]
  linarith

/-- Theorem 1, using only the explicit sum of products as the coefficient. -/
theorem theorem_one (h : G.Root false n v) :
    ((fun t => G.optimum n v t - t*(-G.sumRecords low n v)) =o[F] (fun t => t)) ∧
    ((fun t => G.cost n v greedy t - t*(-G.sumRecords low n v)) =o[F] (fun t => t)) := by
  rw [← coefficient_formula]
  exact first_variation h

theorem theorem_one_quadratic (h : G.Root true n v) :
    ((fun t => G.optimum n v t - t*(-G.sumRecords low n v)) =O[F] (fun t => t^2)) ∧
    ((fun t => G.cost n v greedy t - t*(-G.sumRecords low n v)) =O[F] (fun t => t^2)) := by
  rw [← coefficient_formula]
  exact quadratic h
end Game


/-! A boundary test. One deterministic edge followed by a biased coin.
The checkpoint perfectly reports a read. If the policy reads before the
deterministic edge, the record reporting "unread" has zero mass, even though
the switch formula puts a nonzero score contrast on it. -/
namespace Boundary
open Game

def spent : Plan I V Z := fun _ _ => 0
def early : Plan I V Z := fun h _ => if h.isEmpty then 1 else 0

lemma spent_ok {G : Game I V Z} {t : ℝ} {n : ℕ} {v : V} {p : I → ℝ}
    (h : G.Live t n v) (hp : ∀ i, 0 ≤ p i) : G.Feasible t n v spent p := by
  induction n generalizing v p with
  | zero => exact ⟨le_rfl, hp⟩
  | succ n ih =>
    refine ⟨⟨le_rfl,hp⟩, ?_, fun z w hw => ?_⟩
    · simp [tail, spent]
    · exact ih (h.2 w hw) (h.step_pos le_rfl hp z hw)

lemma early_ok {G : Game I V Z} {t : ℝ} {n : ℕ} {v : V} (h : G.Live t (n+1) v) :
    G.legal (n+1) v t early ∧ G.cost (n+1) v early t = 1 := by
  have hs (z : Z) (w : V) (hw : w ∈ G.kids v) :
      G.Feasible t n w (tail early z w) (G.nextP t n v early unitP z w) :=
    spent_ok (h.2 w hw) (h.step_pos zero_le_one (p := unitP) (fun _ => le_rfl) z hw)
  refine ⟨⟨rfl, ⟨zero_le_one, fun _ => le_rfl⟩, ?_, hs⟩, ?_⟩
  · intro z
    simpa [tail, early] using G.a0 v z
  · rw [cost, reward, sub_eq_self]
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro w hw
    have e := (hs z w hw).reward_bounds
    exact le_antisymm e.2 e.1

def coin : Game Bool Bool Bool where
  kids v := if v then Finset.univ else {true}
  a _ z := if z then 0 else 1
  b v z := if v = z then 1 else 0
  a0 _ z := by cases z <;> simp
  b0 v z := by cases v <;> cases z <;> simp
  a1 _ := by simp
  b1 v := by cases v <;> simp
  B _ := 1/2
  H i w := if i = w then 1 else -1
  P t i w := 1/2 + t * (if i = w then 1 else -1)

theorem coin_root : coin.Root false 2 false := by
  constructor
  · have leaf (w : Bool) : coin.Valid false 0 w := by
      rw [Valid]
      refine ⟨by simp [coin], fun i => ?_⟩
      apply remZero.eq
      exact eventually_of_forall fun t => by simp [coin]
    have branch : coin.Valid false 1 true :=
      ⟨by simp [coin], fun w _ => leaf w⟩
    refine ⟨by simp [coin], fun w hw => ?_⟩
    simp [coin] at hw
    exact hw.symm ▸ branch
  · norm_num [base, mass, coin]
  · intro i
    cases i <;> norm_num [dir, mass, coin]
  · exact eventually_of_forall fun t i => by
      cases i <;> simp [law, mass, coin] <;> ring

def unpaidRecord : History Bool :=
  coin.record 0 true false true 1 (coin.record 1 false false true 0 History.empty)

def predicted (i : Bool) := coin.B true * unpaidRecord.total 2 i
def actual (t : ℝ) :=
  let p := coin.nextP t 1 false early unitP false true
  coin.nextP t 0 true (tail early false true) p false true

lemma actual_zero (t : ℝ) (i : Bool) : actual t i = 0 := by
  simp [actual, nextP, step, mix, tail, early, coin]

lemma contrast : predicted true - predicted false = 2 := by
  norm_num [predicted, unpaidRecord, record, History.advanceD, History.advanceA,
    History.total, Path.value, Path.weight, Path.prefixA, Path.suffixB,
    Finset.sum_range_succ, Finset.prod_range_succ,
    History.push, score, dir, base, mass, coin, Function.update]

/-- Removing the cost hypothesis breaks the per-record first variation,
even after taking differences to eliminate every possible common term. -/
theorem expensive_policy :
    (∀ᶠ t in F, coin.legal 2 false t early ∧ coin.cost 2 false early t = 1) ∧
    ¬ ((fun t => actual t true - actual t false - t*(predicted true - predicted false))
      =o[F] (fun t => t)) := by
  refine ⟨coin_root.valid.live.mono fun _ ht => early_ok ht, ?_⟩
  intro h
  obtain ⟨t, ht, he⟩ := (posT.and (h.bound (show (0 : ℝ) < 1 from zero_lt_one))).exists
  simp only [actual_zero, contrast, sub_self, zero_sub, Real.norm_eq_abs, abs_neg,
    abs_mul, abs_of_pos ht, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at he
  linarith

end Boundary


namespace Game
variable {G : Game I V Z} {n : ℕ} {v : V} {t : ℝ}

lemma Live.cap_le (h : G.Live t n v) (π : Plan I V Z) (p : I → ℝ) (i : I) :
    G.cap t n v π p ≤ p i := by
  induction n generalizing v π p with
  | zero => exact low_le p i
  | succ n ih =>
    rw [cap]
    calc
      _ ≤ ∑ z, ∑ w ∈ G.kids v, G.nextP t n v π p z w i :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w hw => ih (h.2 w hw) _ _
      _ = _ := by simp only [nextP, h.row, mix_sum]

/-- Demand a single remainder envelope that works simultaneously for
all schedules whose read probability is at most C t. -/
theorem uniform_cap (h : G.Root q n v) (C : ℝ) :
    ∃ E : ℝ → ℝ, Rem q E ∧ ∀ᶠ t in F, ∀ π, G.legal n v t π → G.cost n v π t ≤ C*t →
      |1 - G.cap t n v π unitP - t*G.coefficient n v| ≤ E t := by
  let eligible := fun t π => G.legal n v t π ∧ (π = greedy ∨ G.cost n v π t ≤ C*t)
  let err := fun t π => 1 - G.cap t n v π unitP - t*G.coefficient n v
  let vals := fun t => {r : ℝ | ∃ π, eligible t π ∧ |err t π| = r}
  have select : ∀ t, ∃ π, G.Live t n v ∧ 0 < t →
      eligible t π ∧ ∀ ρ, eligible t ρ → |err t ρ| ≤ |err t π| + t*t := by
    intro t
    by_cases ht : G.Live t n v ∧ 0 < t
    · have hn : (vals t).Nonempty := ⟨_, greedy, ⟨live_greedy ht.1, Or.inl rfl⟩, rfl⟩
      have hb : BddAbove (vals t) := by
        refine ⟨1 + |t*G.coefficient n v|, ?_⟩
        rintro r ⟨π,hπ,rfl⟩
        have h0 := hπ.1.2.reward_bounds.1.trans hπ.1.2.le_cap
        have h1 : G.cap t n v π unitP ≤ 1 :=
          ht.1.cap_le π unitP (Classical.arbitrary I)
        dsimp only [err]
        exact (abs_sub _ _).trans (add_le_add_right
          ((abs_of_nonneg (sub_nonneg.mpr h1)).le.trans (sub_le_self _ h0)) _)
      obtain ⟨_,⟨π,hπ,rfl⟩,he⟩ :=
        exists_lt_of_lt_csSup hn (sub_lt_self (sSup (vals t)) (mul_pos ht.2 ht.2))
      refine ⟨π, fun _ => ⟨hπ, fun ρ hρ => ?_⟩⟩
      exact (le_csSup hb (show |err t ρ| ∈ vals t from ⟨ρ,hρ,rfl⟩)).trans
        (sub_lt_iff_lt_add.mp he).le
    · exact ⟨greedy, fun h' => (ht h').elim⟩
  choose σ hσ using select
  have hs : ∀ᶠ t in F, eligible t (σ t) ∧ ∀ ρ, eligible t ρ →
      |err t ρ| ≤ |err t (σ t)| + t*t := by
    filter_upwards [h.valid.live, posT] with t hl ht
    exact hσ t ⟨hl,ht⟩
  have hg : Lin (G.cost n v greedy) := by
    apply ((greedy_expansion h).lin.add (linT.const_mul_left (G.coefficient n v))).congr_left
    intro t
    ring
  have hb : Lin (fun t => G.cost n v (σ t) t) := by
    apply IsBigO.trans _ ((isBigO_abs_left.mpr hg).add
      (isBigO_abs_left.mpr (linT.const_mul_left C)))
    apply IsBigO.of_bound'
    filter_upwards [hs] with t hm
    simp only [Real.norm_eq_abs, abs_of_nonneg hm.1.1.nonneg]
    apply le_trans _ (le_abs_self _)
    rcases hm.1.2 with hgreedy | hcheap
    · rw [hgreedy]
      exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (hcheap.trans (le_abs_self _)).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hr := h.cap_expansion σ (hs.mono fun _ hm => hm.1.1) (Or.inr hb)
  refine ⟨fun t => |err t (σ t)| + t*t, hr.absVal.add (prodRem linT linT), ?_⟩
  exact hs.mono fun _ hm π hπ hc => hm.2 π ⟨hπ, Or.inr hc⟩

end Game


namespace Path
open Finset

theorem blank (a x : ℕ → ℝ) (n : ℕ) :
    value a a (fun k => x (k+1) - x k) n = prefixA a n * (x n - x 0) := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value_succ, ih]
    unfold prefixA
    rw [prod_range_succ]
    ring

theorem disjoint (a b : ℕ → ℝ) {n : ℕ} (hp : ∀ j, 0 < j → j < n → a j * b j = 0)
    {k l : ℕ} (hkl : k < l) (hl : l < n) :
    weight a b n k * weight a b n l = 0 := by
  rcases mul_eq_zero.mp (hp l (lt_of_le_of_lt (Nat.zero_le k) hkl) hl) with ha | hb
  · have h : prefixA a (l+1) = 0 :=
      prod_eq_zero (mem_range.mpr (Nat.lt_succ_self l)) ha
    simp [weight, h]
  · have h : suffixB b n k = 0 :=
      prod_eq_zero (mem_Ico.mpr ⟨hkl,hl⟩) hb
    simp [weight, h]

theorem perfect (a b x : ℕ → ℝ) (n : ℕ) (hp : ∀ j, 0 < j → j < n → a j * b j = 0) :
    |value a b x n| = ∑ k ∈ range n, |weight a b n k * x k| := by
  unfold value
  by_cases ex : ∃ k ∈ range n, weight a b n k ≠ 0
  · obtain ⟨k,hk,hn⟩ := ex
    have hz (j : ℕ) (hj : j ∈ range n) (hj' : j ≠ k) : weight a b n j = 0 := by
      rcases lt_or_gt_of_ne hj' with hlt | hgt
      · exact (mul_eq_zero.mp (disjoint a b hp hlt (mem_range.mp hk))).resolve_right hn
      · exact (mul_eq_zero.mp (disjoint a b hp hgt (mem_range.mp hj))).resolve_left hn
    rw [sum_eq_single_of_mem k hk (fun j hj hj' => by rw [hz j hj hj', zero_mul]),
        sum_eq_single_of_mem k hk (fun j hj hj' => by rw [hz j hj hj', zero_mul, abs_zero])]
  · push_neg at ex
    rw [sum_eq_zero (fun j hj => by rw [ex j hj, zero_mul]), abs_zero,
        sum_eq_zero (fun j hj => by rw [ex j hj, zero_mul, abs_zero])]

end Path

namespace Game
variable (G : Game I V Z)

/-- Marginalize the entire feedback history against a leaf payoff. -/
def outcome (t : ℝ) (i : I) (pay : V → ℝ) : ℕ → V → Plan I V Z → (I → ℝ) → ℝ
  | 0, v, _, p => p i * pay v
  | n+1, v, π, p =>
    ∑ z, ∑ w ∈ G.kids v, outcome t i pay n w (tail π z w) (G.nextP t n v π p z w)

variable {G} {n : ℕ} {v : V} {t : ℝ}

theorem Live.marginal (h : G.Live t n v) (i : I) (pay : V → ℝ)
    (π : Plan I V Z) (p : I → ℝ) :
    G.outcome t i pay n v π p =
      (p i / G.law n v i t) * G.mass (fun w => G.P t i w * pay w) n v := by
  induction n generalizing v π p with
  | zero =>
    have hp := h i
    simp only [outcome, law, mass]
    field_simp
    ring
  | succ n ih =>
    rw [outcome]
    let u := fun w => G.P t i w * pay w
    calc
      _ = ∑ z, G.mix v z (p i) (π [] p) / G.law (n+1) v i t * G.mass u (n+1) v := by
        apply Finset.sum_congr rfl
        intro z _
        rw [mass, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w hw
        rw [ih (h.2 w hw), nextP, step, cond]
        have hw' := ((h.2 w hw).pos i).ne'
        have hv' := (h.pos i).ne'
        dsimp only [u]
        field_simp
        ring
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, mix_sum]

theorem Root.text_exact (h : G.Root q n v) (π : ℝ → Plan I V Z) (i : I) (pay : V → ℝ) :
    ∀ᶠ t in F, G.outcome t i pay n v (π t) unitP =
      G.mass (fun w => G.P t i w * pay w) n v := by
  filter_upwards [h.valid.live, h.law] with t ht hl
  rw [ht.marginal, hl i, unitP, div_one, one_mul]

lemma Root.score_zero (h : G.Root q n v) (i : I) : G.score n v i = 0 := by
  rw [score, h.dir, zero_div]

end Game


/-! Dependency audit of the public results and the independent checks. -/
#print axioms Game.theorem_one
#print axioms Game.theorem_one_quadratic
#print axioms Game.right_derivatives
#print axioms Game.uniform_cap
#print axioms Game.two_inputs
#print axioms Game.sumD_zero
#print axioms Game.Root.text_exact
#print axioms Game.edge_residual
#print axioms low_stability
#print axioms Path.unroll
#print axioms Path.telescope
#print axioms Path.weight_diff
#print axioms Path.blank
#print axioms Path.perfect
#print axioms Boundary.expensive_policy

end Switch
