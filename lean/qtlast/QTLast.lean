import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A strict price bound from a missing answer

Finite private words, fresh random choices and unit coordinate probes. All costs
on uncompiled readers count logical probes, even repeats. The output contract
is wordwise. The price takes the infimum over cached trees only.

* `strict_cap` proves a local-to-global improvement without separation.
* `Purchases.strict` proves the strict five-term bound at the actual prices.
* `alphabet_necessary` specializes to the marginal entries in §1.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace QTLast

variable {I S X Y H R : Type}

structure Law (R : Type) [Fintype R] where
  p : R → ℝ
  nn : ∀ r, 0 ≤ p r
  total : ∑ r, p r = 1

/-- A finite tree with private lotteries. A branch cannot inspect the word
except by asking for a coordinate. -/
inductive Reader (I S X : Type) : Type 1 where
  | ret (x : X)
  | ask (i : I) (k : S → Reader I S X)
  | draw {R : Type} [Fintype R] (d : Law R) (k : R → Reader I S X)

abbrev Word (I S : Type) := I → S

/-- Test function of one event. -/
def ind (P : Prop) : ℝ := if P then 1 else 0

namespace Reader

def ev (t : Reader I S X) (w : Word I S) (f : X → ℝ) : ℝ :=
  match t with
  | .ret a => f a
  | .ask i k => (k (w i)).ev w f
  | @Reader.draw _ _ _ _R _inst d k => ∑ r, d.p r * (k r).ev w f

def cost (t : Reader I S X) (w : Word I S) : ℝ :=
  match t with
  | .ret _ => 0
  | .ask i k => 1 + (k (w i)).cost w
  | @Reader.draw _ _ _ _R _inst d k => ∑ r, d.p r * (k r).cost w

def seq (t : Reader I S X) (g : X → Reader I S Y) : Reader I S Y :=
  match t with
  | .ret a => g a
  | .ask i k => .ask i (fun s => (k s).seq g)
  | @Reader.draw _ _ _ _R _inst d k => .draw d (fun r => (k r).seq g)

variable (t : Reader I S X) (w : Word I S)

@[simp] theorem ev_seq (g : X → Reader I S Y) (f : Y → ℝ) :
    (t.seq g).ev w f = t.ev w (fun x => (g x).ev w f) := by
  induction t <;> simp [seq, ev, *]

theorem cost_seq (g : X → Reader I S Y) :
    (t.seq g).cost w = t.cost w + t.ev w (fun x => (g x).cost w) := by
  induction t <;> simp [seq, cost, ev, *, add_assoc, mul_add, sum_add_distrib]

theorem ev_const (c : ℝ) : t.ev w (fun _ => c) = c := by
  induction t with
  | ret => rfl
  | ask _ _ ih => simp [ev, ih]
  | draw d _ ih => simp [ev, ih, ← sum_mul, d.total]

theorem ev_add (f g : X → ℝ) :
    t.ev w (fun a => f a + g a) = t.ev w f + t.ev w g := by
  induction t <;> simp [ev, *, mul_add, sum_add_distrib]

theorem ev_mul (c : ℝ) (f : X → ℝ) :
    t.ev w (fun a => f a * c) = t.ev w f * c := by
  induction t <;> simp [ev, *, sum_mul, mul_assoc]

theorem ev_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : t.ev w f ≤ t.ev w g := by
  induction t with
  | ret x => exact h x
  | ask i _ ih => exact ih (w i)
  | draw d _ ih => exact sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (ih r) (d.nn r))

theorem cost_nn : 0 ≤ t.cost w := by
  induction t with
  | ret => exact le_rfl
  | ask i _ ih => exact add_nonneg zero_le_one (ih (w i))
  | draw d _ ih => exact sum_nonneg (fun r _ => mul_nonneg (d.nn r) (ih r))

def prob (P : X → Prop) := t.ev w (fun x => ind (P x))

theorem prob_bounds (P : X → Prop) : 0 ≤ t.prob w P ∧ t.prob w P ≤ 1 := by
  constructor
  · rw [← t.ev_const w 0]
    exact t.ev_mono w (fun x => by by_cases h : P x <;> simp [ind, h])
  · rw [← t.ev_const w 1]
    exact t.ev_mono w (fun x => by by_cases h : P x <;> simp [ind, h])

theorem ev_ite (P : X → Prop) (u v : ℝ) :
    t.ev w (fun x => if P x then u else v) =
      t.prob w P * u + (1 - t.prob w P) * v := by
  have h : (fun x => if P x then u else v) =
      (fun x => ind (P x) * (u - v) + v) := by
    funext x
    by_cases hx : P x <;> simp [ind, hx]
  rw [h, ev_add, ev_mul, ev_const, prob]
  ring

def mix (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (a b : Reader I S X) : Reader I S X :=
  .draw (R := Bool)
    ⟨fun r => if r then p else 1 - p,
     by intro r; cases r <;> simp [hp, hp'],
     by simp [Fintype.sum_bool]⟩ (fun r => if r then a else b)

@[simp] theorem ev_mix (p hp hp') (a b : Reader I S X) (f : X → ℝ) :
    (mix p hp hp' a b).ev w f = p * a.ev w f + (1-p) * b.ev w f := by
  simp [mix, ev, Fintype.sum_bool]

theorem cost_mix (p hp hp') (a b : Reader I S X) :
    (mix p hp hp' a b).cost w = p * a.cost w + (1-p) * b.cost w := by
  simp [mix, cost, Fintype.sum_bool]

theorem ev_sum [Fintype R] (g : R → X → ℝ) :
    t.ev w (fun x => ∑ r, g r x) = ∑ r, t.ev w (g r) := by
  induction t with
  | ret => rfl
  | ask i _ ih => exact ih (w i)
  | draw d k ih =>
    simp only [ev, ih, mul_sum]
    rw [sum_comm]

def mass (x : X) := t.prob w (· = x)

theorem expand [Fintype X] (f : X → ℝ) :
    ∑ x, t.mass w x * f x = t.ev w f := by
  unfold mass prob
  simp_rw [← ev_mul]
  rw [← ev_sum t w (fun x a => ind (a = x) * f x)]
  simp [ind]

theorem mass_total [Fintype X] : ∑ x, t.mass w x = 1 := by
  simpa [ev_const] using t.expand w (fun _ => 1)

theorem mass_nn (x : X) : 0 ≤ t.mass w x := (t.prob_bounds w (· = x)).1

/-- If a skip reports L, there must be at least its mass available in Q. -/
theorem necessary {s : ℝ} (hs : s ≤ 1) (L : X) (u : Reader I S X)
    (h : ∀ f, t.ev w f = s * f L + (1-s) * u.ev w f) :
    s ≤ t.mass w L := by
  unfold mass prob
  rw [h, show ind (L = L) = 1 by simp [ind], mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs) (u.mass_nn w L))

/-- Remove mass from the *whole* counterfactual experiment. -/
def residual [Fintype X] (L : X) (s : ℝ) (hlt : s < 1) (hle : s ≤ t.mass w L) :
    Law X where
  p x := (t.mass w x - ind (L = x) * s) / (1-s)
  nn x := by
    apply div_nonneg _ (sub_pos.mpr hlt).le
    by_cases h : L = x
    · subst x; simpa [ind] using sub_nonneg.mpr hle
    · simpa [ind, h] using t.mass_nn w x
  total := by
    rw [← sum_div, sum_sub_distrib, mass_total]
    simpa [ind] using div_self (sub_pos.mpr hlt).ne'

theorem restore [Fintype X] (L : X) (s : ℝ) (hlt : s < 1) (hle : s ≤ t.mass w L)
    (f : X → ℝ) :
    s * f L + (1-s) * (∑ x, (t.residual w L s hlt hle).p x * f x) = t.ev w f := by
  simp only [residual, mul_sum, ← mul_assoc, mul_div_cancel₀ _ (sub_pos.mpr hlt).ne',
    sub_mul, sum_sub_distrib, expand]
  simp [ind]

/-- Read all coordinates before choosing a continuation that may depend on w. -/
def collect (is : List I) (u : Word I S) (k : Word I S → Reader I S X) :
    Reader I S X :=
  match is with
  | [] => k u
  | i :: is => .ask i (fun s => collect is (fun j => if j = i then s else u j) k)

theorem ev_collect (is : List I) (u : Word I S) (k : Word I S → Reader I S X)
    (f : X → ℝ) (h : ∀ i, i ∉ is → u i = w i) :
    (collect is u k).ev w f = (k w).ev w f := by
  induction is generalizing u with
  | nil => rw [collect, show u = w from funext (fun i => h i (by simp))]
  | cons i is ih =>
    rw [collect, ev]
    apply ih
    intro j hj
    by_cases e : j = i
    · simp [e]
    · simp [e, h j (by simp [e, hj])]

/-- Reference readers can specify arbitrary finite kernels. The entire
input is acquired before drawing from the word-dependent law. -/
theorem realize [Fintype I] [Fintype X] (init : Word I S) (Q : Word I S → Law X) :
    ∃ r : Reader I S X, ∀ w f, r.ev w f = ∑ x, (Q w).p x * f x := by
  refine ⟨collect univ.toList init (fun w => .draw (Q w) Reader.ret), ?_⟩
  intro w f
  rw [ev_collect w _ _ _ f (by simp)]
  rfl

end Reader

open Reader

/-- A deterministic first reader after fixing its private seed. -/
inductive Tree (I S X : Type) where
  | leaf (a : X)
  | node (i : I) (children : S → Tree I S X)

namespace Tree

def run : Tree I S X → Reader I S X
  | .leaf x => .ret x
  | .node i t => .ask i (fun s => (t s).run)

def answer (t : Tree I S X) (w : Word I S) : X :=
  match t with
  | .leaf x => x
  | .node i k => (k (w i)).answer w

@[simp] theorem eval (t : Tree I S X) (w : Word I S) (f : X → ℝ) :
    t.run.ev w f = f (t.answer w) := by
  induction t with
  | leaf => rfl
  | node i _ ih => exact ih (w i)

def probes : Tree I S X → Prop
  | .leaf _ => False
  | .node _ _ => True

theorem one_le {t : Tree I S X} (h : t.probes) (w : Word I S) :
    1 ≤ t.run.cost w := by
  cases t with
  | leaf => exact False.elim h
  | node i k => exact le_add_of_nonneg_right ((k (w i)).run.cost_nn w)

end Tree

def Agrees (W : Finset (Word I S)) (u v : Reader I S Y) :=
  ∀ w ∈ W, ∀ f, u.ev w f = v.ev w f

section Skip

variable {T : Type}
variable (preview : Reader I S T) (hit : T → Prop) (L : Y)
variable (t : Tree I S X) (j : X) (k : X → T → Reader I S Y)

/-- The skipped answer is never queried on a hit. Only a completed answer j
can invoke repair. -/
def splice (fixup : Reader I S Y) : Reader I S Y :=
  preview.seq fun u =>
    if hit u then .ret L
    else t.run.seq fun a => if a = j then fixup else k a u

/-- On other answers the same preview is reused, even on words of zero
witness weight. Each hit saves the entire remaining deterministic path. -/
theorem splice_other (fixup : Reader I S Y) (w : Word I S) (hne : t.answer w ≠ j)
    (hh : ∀ a u, a ≠ j → hit u → k a u = .ret L) :
    (∀ f, (splice preview hit L t j k fixup).ev w f =
      (preview.seq (k (t.answer w))).ev w f) ∧
    (splice preview hit L t j k fixup).cost w + preview.prob w hit * t.run.cost w =
      t.run.cost w + (preview.seq (k (t.answer w))).cost w := by
  constructor
  · intro f
    rw [splice, ev_seq, ev_seq]
    congr 1
    funext u
    by_cases hu : hit u
    · simp [hu, hh _ _ hne hu]
    · simp [hu, hne]
  · have hcost :
        (fun u => (if hit u then Reader.ret L
          else t.run.seq fun a => if a = j then fixup else k a u).cost w) =
        (fun u => (if hit u then 0 else t.run.cost w) + (k (t.answer w) u).cost w) := by
      funext u
      by_cases hu : hit u
      · simp [hu, hh _ _ hne hu, cost]
      · simp [hu, cost_seq, hne]
    rw [splice, cost_seq, cost_seq, hcost, ev_add, ev_ite]
    ring

variable [Fintype I] [Fintype Y]

/-- Outside the promise the guard may fail. No distributional claim is
made there. The initial word is overwritten before it can be used. -/
def repair (init : Word I S) (Q : Reader I S Y) : Reader I S Y :=
  collect univ.toList init fun w =>
    if h : preview.prob w hit < 1 ∧ preview.prob w hit ≤ Q.mass w L then
      .draw (Q.residual w L (preview.prob w hit) h.1 h.2) Reader.ret
    else .ret L

theorem splice_missing (init : Word I S) (Q : Reader I S Y)
    (w : Word I S) (he : t.answer w = j)
    (h : preview.prob w hit < 1 ∧ preview.prob w hit ≤ Q.mass w L) (f : Y → ℝ) :
    (splice preview hit L t j k (repair preview hit L init Q)).ev w f = Q.ev w f := by
  rw [splice, ev_seq]
  have eqn :
      (fun u => (if hit u then Reader.ret L else t.run.seq fun a =>
        if a = j then repair preview hit L init Q else k a u).ev w f) =
      (fun u => if hit u then f L else (repair preview hit L init Q).ev w f) := by
    funext u
    by_cases hu : hit u <;> simp [hu, he, ev]
  rw [eqn, ev_ite, repair, ev_collect w _ _ _ f (by simp), dif_pos h, ev]
  exact Q.restore w L _ h.1 h.2 f

end Skip

/-- The only rule required on mismatches is that ω ends the experiment
with L. The diagonal and the rest of the continuation are unrestricted. -/
structure Menu (I S X H Y : Type) where
  B : Reader I S X
  D : Reader I S H
  same : X → Reader I S Y
  after : X → X → H → Reader I S Y
  omega : H
  left : Y
  stop : ∀ a b, after a b omega = .ret left

namespace Menu

variable (m : Menu I S X H Y)

def follow (a b : X) : Reader I S Y :=
  if a = b then m.same a else m.D.seq (m.after a b)

def base (a : X) : Reader I S Y := m.B.seq (m.follow a)

/-- A single event on the preview transcript. None means D was not bought. -/
def hit (u : X × Option H) : Prop := u.2 = some m.omega

def ticket (j : X) : Reader I S (X × Option H) :=
  m.B.seq fun b =>
    if b = j then
      mix (1/2) (by norm_num) (by norm_num)
        (m.D.seq fun d => .ret (b, some d)) (.ret (b, none))
    else .ret (b, none)

def resume (a : X) (u : X × Option H) : Reader I S Y :=
  match u.2 with
  | none => m.follow a u.1
  | some d => m.after a u.1 d

theorem hit_stops (j : X) : ∀ a u, a ≠ j → m.hit u → m.resume a u = .ret m.left := by
  intro a u _ h
  unfold hit at h
  simp [resume, h, m.stop]

theorem reuse (a j : X) (hne : a ≠ j) (w : Word I S) :
    (∀ f, ((m.ticket j).seq (m.resume a)).ev w f = (m.base a).ev w f) ∧
    ((m.ticket j).seq (m.resume a)).cost w = (m.base a).cost w := by
  constructor
  · intro f
    simp only [ticket, base, ev_seq]
    congr 1
    funext b
    by_cases hb : b = j
    · subst b
      simp [ev, resume, follow, hne]
      ring
    · simp [hb, ev, resume]
  · simp only [ticket, base, cost_seq, ev_seq]
    rw [add_assoc, ← ev_add]
    congr 1
    congr 1
    funext b
    by_cases hb : b = j
    · subst b
      simp [cost_mix, cost_seq, cost, ev, resume, follow, hne, ev_const]
      ring
    · simp [hb, ev, cost, resume]

def sigma (j : X) (w : Word I S) := m.B.mass w j * (1/2) * m.D.mass w m.omega

theorem ticket_prob (j : X) (w : Word I S) :
    (m.ticket j).prob w m.hit = m.sigma j w := by
  unfold ticket prob sigma
  rw [ev_seq]
  have h (b : X) :
      (if b = j then mix (1/2) (by norm_num) (by norm_num)
        (m.D.seq fun d => .ret (b, some d)) (.ret (b, none))
      else .ret (b, none)).ev w (fun u => ind (m.hit u)) =
        (if b = j then (1/2) * m.D.mass w m.omega else 0) := by
    by_cases hb : b = j <;> simp [hb, ev, hit, ind, mass, prob]
  simp_rw [h]
  rw [ev_ite]
  unfold mass
  ring

/-- The contribution from all columns other than j already suffices. -/
theorem available (j : X) (w : Word I S) :
    (1 - m.B.mass w j) * m.D.mass w m.omega ≤ (m.base j).mass w m.left := by
  unfold base mass prob
  rw [ev_seq]
  refine le_trans (b := m.B.ev w (fun b => if b = j then 0 else m.D.mass w m.omega)) ?_ ?_
  · rw [ev_ite]
    simp [mass, prob]
  · apply ev_mono
    intro b
    by_cases hb : b = j
    · rw [if_pos hb]
      exact (m.follow j b).mass_nn w m.left
    · rw [if_neg hb, follow, if_neg (Ne.symm hb), ev_seq]
      apply ev_mono
      intro d
      by_cases hd : d = m.omega
      · subst d; simp [m.stop, ev, ind]
      · rw [ind, if_neg hd]
        exact (m.after j b d).mass_nn w m.left

/-- The minus row may put arbitrary mass on j, since ω cannot occur there.
On plus the non-strict threshold 2/3 suffices. -/
def Budget (w : Word I S) :=
  m.D.mass w m.omega = 0 ∨ ∀ j, m.B.mass w j ≤ 2/3

def Active (w : Word I S) :=
  0 < m.D.mass w m.omega ∧ ∀ j, 0 < m.B.mass w j

theorem feasible (w : Word I S) (h : m.Budget w) (j : X) :
    (m.ticket j).prob w m.hit < 1 ∧
    (m.ticket j).prob w m.hit ≤ (m.base j).mass w m.left := by
  rw [ticket_prob, sigma]
  have hn := m.D.mass_nn w m.omega
  constructor
  · have h1 : m.B.mass w j ≤ 1 := (m.B.prob_bounds w (· = j)).2
    have h2 : m.D.mass w m.omega ≤ 1 := (m.D.prob_bounds w (· = m.omega)).2
    linarith [mul_le_mul_of_nonneg_right h1 hn]
  · apply le_trans _ (m.available j w)
    rcases h with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (by linarith [h j]) hn

theorem positive (w : Word I S) (h : m.Active w) (j : X) :
    0 < (m.ticket j).prob w m.hit := by
  rw [ticket_prob, sigma]
  exact mul_pos (mul_pos (h.2 j) (by norm_num)) h.1

end Menu

/-- Agreement is global on the promise. Only the indicated subset receives
a cost guarantee. -/
def Better (W U : Finset (Word I S)) (v u : Reader I S Y) :=
  Agrees W v u ∧ (∀ w ∈ U, v.cost w ≤ u.cost w) ∧ ∃ w ∈ U, v.cost w < u.cost w

section Local

variable [Fintype I] [Fintype Y] (m : Menu I S X H Y)
variable {W U : Finset (Word I S)}

/-- The original first tree and the replacement are compared for every fixed
word, before mixing in the first seed. -/
theorem replace_missing (hw : ∀ w ∈ W, m.Budget w) (ha : ∀ w ∈ U, m.Active w)
    (hu : U.Nonempty) (t : Tree I S X) (ht : t.probes)
    (j : X) (absent : ∀ w ∈ U, t.answer w ≠ j) :
    ∃ v, Better W U v (t.run.seq m.base) := by
  obtain ⟨init, hi⟩ := hu
  let fixup := repair (m.ticket j) m.hit m.left init (m.base j)
  let v := splice (m.ticket j) m.hit m.left t j m.resume fixup
  have cheaper (w) (h : w ∈ U) : v.cost w < (t.run.seq m.base).cost w := by
    have he := (splice_other (m.ticket j) _ _ t j _ fixup w (absent w h) (m.hit_stops j)).2
    rw [(m.reuse _ _ (absent w h) w).2] at he
    rw [cost_seq, Tree.eval]
    rw [← he]
    exact lt_add_of_pos_right _ (mul_pos (m.positive w (ha w h) j)
      (lt_of_lt_of_le zero_lt_one (t.one_le ht w)))
  refine ⟨v, ?_, fun w h => (cheaper w h).le, init, hi, cheaper init hi⟩
  intro w h f
  rw [ev_seq, Tree.eval]
  by_cases he : t.answer w = j
  · rw [he]
    exact splice_missing _ _ _ t j _ init _ w he (m.feasible w (hw w h) j) f
  · exact ((splice_other (m.ticket j) _ _ t j _ fixup w he (m.hit_stops j)).1 f).trans
      ((m.reuse _ _ he w).1 f)

variable [Fintype S] [Fintype X]

/-- Descend into a supported probing child whenever possible. At the last
such node the supported answers factor through its single symbol. -/
theorem last_probe (small : Fintype.card S < Fintype.card X)
    (hw : ∀ w ∈ W, m.Budget w) (ha : ∀ w ∈ U, m.Active w) (hu : U.Nonempty)
    (t : Tree I S X) (ht : t.probes) :
    ∃ v, Better W U v (t.run.seq m.base) := by
  induction t generalizing U with
  | leaf => exact False.elim ht
  | node i k ih =>
    by_cases next : ∃ w ∈ U, (k (w i)).probes
    · obtain ⟨w₀, hw₀, hk⟩ := next
      let V := U.filter (fun w => w i = w₀ i)
      have hv : V.Nonempty := ⟨w₀, mem_filter.mpr ⟨hw₀, rfl⟩⟩
      obtain ⟨v, he, hc, w₁, hw₁, hs⟩ :=
        ih (w₀ i) (fun w h => ha w (mem_filter.mp h).1) hv hk
      refine ⟨.ask i (fun s => if s = w₀ i then v else (k s).run.seq m.base), ?_, ?_,
        w₁, (mem_filter.mp hw₁).1, ?_⟩
      · intro w h f
        by_cases e : w i = w₀ i
        · simp only [Tree.run, seq, ev, e, if_true]
          exact he w h f
        · simp only [Tree.run, seq, ev, if_neg e]
      · intro w h
        by_cases e : w i = w₀ i
        · simp only [Tree.run, seq, cost, e, if_true]
          exact add_le_add_left (hc w (mem_filter.mpr ⟨h, e⟩)) _
        · simp [Tree.run, seq, cost, e]
      · simp only [Tree.run, seq, cost, (mem_filter.mp hw₁).2, if_true]
        exact add_lt_add_left hs _
    · obtain ⟨init, hi⟩ := hu
      let g : S → X := fun s => (k s).answer init
      have hns : ¬Function.Surjective g :=
        fun hs => (not_le.mpr small) (Fintype.card_le_of_surjective g hs)
      have hex : ∃ j, ∀ s, g s ≠ j := by
        by_contra! hn
        exact hns hn
      obtain ⟨j, hj⟩ := hex
      apply replace_missing m hw ha ⟨init, hi⟩ _ ht j
      intro w h
      have hn : ¬(k (w i)).probes := fun hp => next ⟨w, h, hp⟩
      have eq : (k (w i)).answer w = g (w i) := by
        dsimp only [g]
        cases hk : k (w i) with
        | leaf => rfl
        | node => rw [hk] at hn; exact False.elim (hn trivial)
      rw [Tree.answer, eq]
      exact hj _

end Local

section Lottery
variable [Fintype R] (p : Law R) (t : R → Tree I S X)

def first : Reader I S X := .draw p (fun r => (t r).run)

/-- Different laws force a positive-weight tree that starts with a probe. -/
theorem probing_seed {w w' : Word I S} {f : X → ℝ}
    (hne : (first p t).ev w f ≠ (first p t).ev w' f) :
    ∃ r, 0 < p.p r ∧ (t r).probes := by
  by_contra h
  apply hne
  rw [first, ev, ev]
  apply sum_congr rfl
  intro r _
  rcases (p.nn r).eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul]
  · have hn : ¬(t r).probes := fun ht => h ⟨r, hp, ht⟩
    cases e : t r with
    | leaf => rfl
    | node => rw [e] at hn; exact False.elim (hn trivial)

/-- Substitute one positive seed without changing its probability. -/
theorem substitute {W U : Finset (Word I S)}
    (k : X → Reader I S Y) (r : R) (hr : 0 < p.p r)
    {v : Reader I S Y} (hv : Better W U v ((t r).run.seq k)) :
    ∃ u, Better W U u ((first p t).seq k) := by
  let g := fun a => if a = r then v else (t a).run.seq k
  obtain ⟨he, hc, w₀, h₀, hs⟩ := hv
  have le (w) (h : w ∈ U) (a : R) (_ : a ∈ univ) :
      p.p a * (g a).cost w ≤ p.p a * ((t a).run.seq k).cost w := by
    apply mul_le_mul_of_nonneg_left _ (p.nn a)
    by_cases e : a = r
    · subst a; simpa [g] using hc w h
    · simp [g, e]
  refine ⟨.draw p g, ?_, ?_, w₀, h₀, ?_⟩
  · intro w h f
    rw [first, seq, ev, ev]
    apply sum_congr rfl
    intro a _
    by_cases e : a = r
    · subst a; rw [show g r = v by simp [g], he w h f]
    · simp [g, e]
  · intro w h
    exact sum_le_sum (le w h)
  · apply sum_lt_sum (le w₀ h₀)
    exact ⟨r, mem_univ _, by rw [show g r = v by simp [g]]; exact mul_lt_mul_of_pos_left hs hr⟩

end Lottery

section Mixing
variable {W : Finset (Word I S)} {c : ℝ}

/-- A finite number of strict inequalities survive a small positive mixture.
No bound is needed on the repair costs beyond their finiteness. -/
theorem small_weight (u v : Reader I S Y) (c : ℝ) (W : Finset (Word I S)) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ p, 0 < p → p ≤ e →
      ∀ w ∈ W, u.cost w < c → p * v.cost w + (1-p) * u.cost w < c := by
  induction W using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
  | @insert w W _ ih =>
    obtain ⟨e, he, he1, h⟩ := ih
    have hw : ∃ d : ℝ, 0 < d ∧ ∀ p, 0 < p → p ≤ d →
        u.cost w < c → p * v.cost w + (1-p) * u.cost w < c := by
      by_cases hu : u.cost w < c
      · have hv := v.cost_nn w
        have hd : 0 < v.cost w + 1 := by linarith
        refine ⟨(c - u.cost w) / (v.cost w + 1),
          div_pos (sub_pos.mpr hu) hd, ?_⟩
        intro p hp hle _
        linarith [(le_div_iff hd).mp hle, mul_nonneg hp.le (u.cost_nn w)]
      · exact ⟨1, zero_lt_one, fun _ _ _ h' => False.elim (hu h')⟩
    obtain ⟨d, hd, hd'⟩ := hw
    refine ⟨min d e, lt_min hd he, (min_le_right _ _).trans he1, ?_⟩
    intro p hp hle a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hd' p hp (le_min_iff.mp hle).1
    · exact h p hp (le_min_iff.mp hle).2 _ ha

/-- Replace separation by induction on the set of tight words. An alternative
only has to be no worse on the current set and improve one member there. -/
theorem strictify (base : Reader I S Y) (active : Word I S → Prop)
    (bound : ∀ w ∈ W, base.cost w ≤ c)
    (slack : ∀ w ∈ W, base.cost w = c → active w)
    (step : ∀ U : Finset (Word I S), U.Nonempty → (∀ w ∈ U, active w) →
      ∃ v, Better W U v base) :
    ∃ u, Agrees W u base ∧ ∀ w ∈ W, u.cost w < c := by
  suffices aux : ∀ U : Finset (Word I S), (∀ w ∈ U, active w) →
      ∀ r : Reader I S Y, Agrees W r base → (∀ w ∈ W, r.cost w ≤ c) →
      (∀ w ∈ W, w ∉ U → r.cost w < c) →
      ∃ u, Agrees W u base ∧ ∀ w ∈ W, u.cost w < c by
    apply aux (W.filter (fun w => base.cost w = c)) _ base (fun _ _ _ => rfl) bound
    · intro w h hn
      exact lt_of_le_of_ne (bound w h) (fun he => hn (mem_filter.mpr ⟨h, he⟩))
    · intro w h
      exact slack w (mem_filter.mp h).1 (mem_filter.mp h).2
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro ha r he hb hl
    rcases U.eq_empty_or_nonempty with hempty | hU
    · exact ⟨r, he, fun w h => hl w h (by simp [hempty])⟩
    obtain ⟨v, hv, hc, x, hx, hs⟩ := step U hU ha
    obtain ⟨p, hp, hp1, hsmall⟩ := small_weight r v c W
    let r' := mix p hp.le hp1 v r
    have strict (w) (h : w ∈ W) (hw : w ∉ U ∨ w = x) : r'.cost w < c := by
      rw [cost_mix]
      rcases hw with hn | rfl
      · exact hsmall p hp le_rfl w h (hl w h hn)
      · linarith [mul_lt_mul_of_pos_left (hs.trans_le (bound _ h)) hp,
          mul_le_mul_of_nonneg_left (hb _ h) (sub_nonneg.mpr hp1)]
    apply ih (U.erase x) (erase_ssubset hx)
      (fun w h => ha w (mem_of_mem_erase h)) r'
    · intro w h f
      change (mix _ _ _ _ _).ev w f = _
      rw [ev_mix, hv w h, he w h]
      ring
    · intro w h
      by_cases hw : w ∈ U
      · change (mix _ _ _ _ _).cost w ≤ _
        rw [cost_mix]
        linarith [mul_le_mul_of_nonneg_left ((hc w hw).trans (bound w h)) hp.le,
          mul_le_mul_of_nonneg_left (hb w h) (sub_nonneg.mpr hp1)]
      · exact (strict w h (Or.inl hw)).le
    · intro w h hn
      apply strict w h
      by_cases heq : w = x
      · exact Or.inr heq
      · exact Or.inl (fun hw => hn (mem_erase.mpr ⟨heq, hw⟩))

end Mixing

/-- General finite-word theorem. Only words where the reference protocol
touches the cap need positive ticket probabilities. -/
theorem strict_cap [Fintype I] [Fintype S] [Fintype X] [Fintype Y] [Fintype R]
    (W : Finset (Word I S)) (p : Law R) (t : R → Tree I S X)
    (m : Menu I S X H Y) (c : ℝ)
    (small : Fintype.card S < Fintype.card X)
    (different : ∃ w w' f, (first p t).ev w f ≠ (first p t).ev w' f)
    (budget : ∀ w ∈ W, m.Budget w)
    (bound : ∀ w ∈ W, ((first p t).seq m.base).cost w ≤ c)
    (slack : ∀ w ∈ W, ((first p t).seq m.base).cost w = c → m.Active w) :
    ∃ u, Agrees W u ((first p t).seq m.base) ∧ ∀ w ∈ W, u.cost w < c := by
  obtain ⟨w, w', f, h⟩ := different
  obtain ⟨r, hr, ht⟩ := probing_seed p t h
  apply strictify _ _ bound slack
  intro U hu ha
  obtain ⟨v, hv⟩ := last_probe m small budget ha hu (t r) ht
  exact substitute p t m.base r hr hv

namespace Reader

/-- A syntactic check on every branch of the actual decision tree. -/
def fresh (t : Reader I S X) (seen : Finset I) : Prop :=
  match t with
  | .ret _ => True
  | .ask i k => i ∉ seen ∧ ∀ s, (k s).fresh (insert i seen)
  | @Reader.draw _ _ _ _R _inst _ k => ∀ r, (k r).fresh seen

def cache (t : Reader I S X) (seen : Finset I) (u : Word I S) : Reader I S X :=
  match t with
  | .ret x => .ret x
  | .ask i k =>
    if i ∈ seen then (k (u i)).cache seen u
    else .ask i (fun s => (k s).cache (insert i seen) (fun j => if j = i then s else u j))
  | @Reader.draw _ _ _ _R _inst d k => .draw d (fun r => (k r).cache seen u)

theorem cache_fresh (t : Reader I S X) (seen : Finset I) (u : Word I S) :
    (t.cache seen u).fresh seen := by
  induction t generalizing seen u with
  | ret => trivial
  | draw _ _ ih => exact fun r => ih r seen u
  | ask i k ih =>
    rw [cache]
    split
    · exact ih _ _ _
    · exact ⟨by assumption, fun s => ih s _ _⟩

theorem cache_valid (t : Reader I S X) (seen : Finset I) (u w : Word I S)
    (h : ∀ i ∈ seen, u i = w i) :
    (∀ f, (t.cache seen u).ev w f = t.ev w f) ∧ (t.cache seen u).cost w ≤ t.cost w := by
  induction t generalizing seen u with
  | ret => exact ⟨fun _ => rfl, le_rfl⟩
  | draw d _ ih =>
    constructor
    · intro f
      exact sum_congr rfl (fun r _ => congrArg (d.p r * ·) ((ih r seen u h).1 f))
    · exact sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (ih r seen u h).2 (d.nn r))
  | ask i k ih =>
    rw [cache]
    by_cases hi : i ∈ seen
    · rw [if_pos hi, h i hi]
      exact ⟨(ih _ seen u h).1, (ih _ seen u h).2.trans (le_add_of_nonneg_left zero_le_one)⟩
    · rw [if_neg hi]
      have hk := ih (w i) (insert i seen) (fun j => if j = i then w i else u j) (by
        intro j hj
        by_cases e : j = i
        · simp [e]
        · simp [e, h j ((mem_insert.mp hj).resolve_left e)])
      exact ⟨hk.1, add_le_add_left hk.2 _⟩

/-- A zero expected bill at even one word rules out any distributional change. -/
theorem zero_constant (t : Reader I S X) (w u : Word I S) (h : t.cost w = 0)
    (f : X → ℝ) : t.ev w f = t.ev u f := by
  induction t with
  | ret => rfl
  | ask i k =>
    rw [cost] at h
    linarith [(k (w i)).cost_nn w]
  | draw d k ih =>
    rw [cost] at h
    rw [ev, ev]
    apply sum_congr rfl
    intro r hr
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (d.nn a) ((k a).cost_nn w))).mp h r hr
    rcases mul_eq_zero.mp hz with hz | hz
    · rw [hz, zero_mul, zero_mul]
    · rw [ih r hz]

end Reader

/-- The target is specified extensionally by any reference experiment. -/
def caps (W : Finset (Word I S)) (target : Reader I S Y) : Set ℝ :=
  {b | ∃ t, t.fresh ∅ ∧ Agrees W t target ∧ ∀ w ∈ W, t.cost w ≤ b}

def price (W : Finset (Word I S)) (target : Reader I S Y) := sInf (caps W target)

/-- Finite word length makes pointwise strict improvement uniform. -/
theorem price_lt {W : Finset (Word I S)} (hw : W.Nonempty)
    {target t : Reader I S Y} {c : ℝ} (he : Agrees W t target)
    (hc : ∀ w ∈ W, t.cost w < c) : price W target < c := by
  obtain ⟨x, hx, hm⟩ := exists_max_image W t.cost hw
  have hlow : BddBelow (caps W target) := by
    refine ⟨0, ?_⟩
    rintro b ⟨u, _, _, h⟩
    exact (u.cost_nn x).trans (h x hx)
  have hcache (w) := t.cache_valid ∅ x w (by simp)
  apply lt_of_le_of_lt _ (hc x hx)
  exact csInf_le hlow ⟨t.cache ∅ x, t.cache_fresh ∅ x,
    fun w h f => ((hcache w).1 f).trans (he w h f),
    fun w h => (hcache w).2.trans (hm w h)⟩

/-! ## The five purchases of §2 -/

variable {V G : Type}

/-- Output maps can implement any terminal threshold. A D reply other than
ordinary or ω is a stop, corresponding to ⊥ in the text. -/
structure Purchases (I S X H V G Y : Type) where
  B : Reader I S X
  D : Reader I S H
  P : Reader I S V
  F : Reader I S G
  star : X
  omega : H
  ordinary : H
  distinct : ordinary ≠ omega
  L : Y
  T : Y
  fromP : X → V → Y
  fromD : X → X → Y
  fromF : X → X → G → Y

namespace Purchases
variable (e : Purchases I S X H V G Y) (A : Reader I S X)

def diag (a b : X) := a = b ∧ a ≠ e.star

def single (a b : X) := (a = e.star ∧ b ≠ e.star) ∨ (a ≠ e.star ∧ b = e.star)

def menu : Menu I S X H Y where
  B := e.B
  D := e.D
  same a := if a = e.star then .ret e.T else e.P.seq fun v => .ret (e.fromP a v)
  after a b d :=
    if d = e.omega then .ret e.L
    else if d = e.ordinary then
      if e.single a b then e.F.seq fun g => .ret (e.fromF a b g)
      else .ret (e.fromD a b)
    else .ret e.T
  omega := e.omega
  left := e.L
  stop := by intros; simp

def report : Reader I S Y := A.seq e.menu.base

def pair (w : Word I S) (E : X → X → Prop) :=
  A.ev w fun a => e.B.prob w (E a)

def rho (w : Word I S) := e.pair A w (fun a b => a ≠ b)
def tau (w : Word I S) := e.pair A w e.diag
def nu (w : Word I S) := e.pair A w e.single * e.D.mass w e.ordinary

theorem after_cost (a b : X) (w : Word I S) :
    (e.D.seq (e.menu.after a b)).cost w = e.D.cost w +
      ind (e.single a b) * (e.D.mass w e.ordinary * e.F.cost w) := by
  rw [cost_seq]
  have h (d : H) : (e.menu.after a b d).cost w =
      if d = e.ordinary then ind (e.single a b) * e.F.cost w else 0 := by
    by_cases hd : d = e.ordinary
    · subst d
      by_cases ha : e.single a b <;>
        simp [menu, e.distinct, ha, ind, cost_seq, cost, ev_const]
    · by_cases he : d = e.omega <;> simp [menu, hd, he, cost, e.distinct.symm]
  simp_rw [h]
  rw [ev_ite, mass]
  ring

theorem follow_cost (a b : X) (w : Word I S) :
    (e.menu.follow a b).cost w =
      ind (a ≠ b) * e.D.cost w + ind (e.diag a b) * e.P.cost w +
      ind (e.single a b) * (e.D.mass w e.ordinary * e.F.cost w) := by
  by_cases he : a = b
  · subst b
    by_cases ha : a = e.star <;>
      simp [Menu.follow, menu, ha, ind, diag, single, cost_seq, cost, ev_const]
  · rw [Menu.follow, if_neg he]
    change (e.D.seq (e.menu.after a b)).cost w = _
    rw [after_cost]
    simp [ind, he, diag]

def bill (w : Word I S) (a b d p f : ℝ) :=
  a + b + e.rho A w * d + e.tau A w * p + e.nu A w * f

/-- Logical costs add without assuming that cost and output of an individual
reader are independent. Only the new component draws are fresh. -/
theorem accounting (w : Word I S) :
    (e.report A).cost w =
      e.bill A w (A.cost w) (e.B.cost w) (e.D.cost w) (e.P.cost w) (e.F.cost w) := by
  simp only [report, cost_seq, Menu.base, follow_cost, ev_add, ev_const, ev_mul]
  unfold bill rho tau nu pair prob
  change A.cost w + (e.B.cost w + _) = _
  simp only [show e.menu.B = e.B from rfl]
  ring

theorem pair_bounds (w : Word I S) (E : X → X → Prop) :
    0 ≤ e.pair A w E ∧ e.pair A w E ≤ 1 := by
  constructor
  · rw [← A.ev_const w 0]
    exact A.ev_mono w (fun a => (e.B.prob_bounds w (E a)).1)
  · rw [← A.ev_const w 1]
    exact A.ev_mono w (fun a => (e.B.prob_bounds w (E a)).2)

def within (W : Finset (Word I S)) (t : Reader I S X) (c : ℝ) :=
  ∀ w ∈ W, t.cost w ≤ c

theorem bill_le (w : Word I S) (a b d p f : ℝ)
    (ha : A.cost w ≤ a) (hb : e.B.cost w ≤ b) (hd : e.D.cost w ≤ d)
    (hp : e.P.cost w ≤ p) (hf : e.F.cost w ≤ f) :
    (e.report A).cost w ≤ e.bill A w a b d p f := by
  rw [accounting, bill, bill]
  have hr : 0 ≤ e.rho A w := (e.pair_bounds A w _).1
  have ht : 0 ≤ e.tau A w := (e.pair_bounds A w _).1
  have hn : 0 ≤ e.nu A w := mul_nonneg (e.pair_bounds A w _).1 (e.D.mass_nn w _)
  exact add_le_add (add_le_add (add_le_add (add_le_add ha hb)
    (mul_le_mul_of_nonneg_left hd hr)) (mul_le_mul_of_nonneg_left hp ht))
    (mul_le_mul_of_nonneg_left hf hn)

theorem offdiag (a : X) (w : Word I S) :
    e.B.prob w (fun b => a ≠ b) = 1 - e.B.mass w a := by
  have he : (fun b => ind (a ≠ b)) = (fun b => if b = a then (0 : ℝ) else 1) := by
    funext b
    by_cases h : a = b <;> simp [ind, h, Ne.symm]
  rw [prob, he, ev_ite]
  simp [mass]

theorem rho_lower (w : Word I S) (h : ∀ a, e.B.mass w a ≤ 2/3) :
    1/3 ≤ e.rho A w := by
  unfold rho pair
  rw [← A.ev_const w (1/3)]
  apply ev_mono
  intro a
  rw [offdiag]
  linarith [h a]

theorem rho_upper (w : Word I S) :
    e.rho A w ≤ (1 - A.mass w e.star) + (1 - e.B.mass w e.star) := by
  refine le_trans (b := A.ev w (fun a => if a = e.star then
    1 - e.B.mass w e.star else 1)) ?_ ?_
  · apply ev_mono
    intro a
    by_cases h : a = e.star
    · subst a; rw [if_pos rfl, offdiag]
    · rw [if_neg h]
      exact (e.B.prob_bounds w _).2
  · rw [ev_ite]
    have h0 := (e.B.prob_bounds w (· = e.star)).2
    have h1 := (A.prob_bounds w (· = e.star)).2
    unfold mass
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h0)]

theorem single_upper (w : Word I S) : e.pair A w e.single ≤ e.rho A w := by
  apply ev_mono
  intro a
  apply ev_mono
  intro b
  by_cases h : a = b
  · subst b
    simp [ind, single]
  · simp only [ind, if_pos h]
    split <;> norm_num

theorem single_lower (w : Word I S) :
    A.mass w e.star * (1 - e.B.mass w e.star) ≤ e.pair A w e.single := by
  refine le_trans (b := A.ev w (fun a => if a = e.star then
    1 - e.B.mass w e.star else 0)) ?_ ?_
  · rw [ev_ite]
    simp [mass]
  · apply ev_mono
    intro a
    by_cases h : a = e.star
    · subst a
      rw [if_pos rfl, ← offdiag]
      simp [prob, single, ne_comm]
    · rw [if_neg h]
      exact (e.B.prob_bounds w _).1

theorem diag_prob (a : X) (w : Word I S) :
    e.B.prob w (e.diag a) = if a = e.star then 0 else e.B.mass w a := by
  by_cases h : a = e.star <;> simp [prob, mass, diag, h, eq_comm, ind, ev_const]

theorem tau_le [Fintype X] (u w : Word I S)
    (h : ∀ a, a ≠ e.star → A.mass w a ≤ A.mass u a ∧ e.B.mass w a ≤ e.B.mass u a) :
    e.tau A w ≤ e.tau A u := by
  unfold tau pair
  rw [← A.expand w, ← A.expand u]
  apply sum_le_sum
  intro a _
  rw [diag_prob, diag_prob]
  by_cases ha : a = e.star
  · simp [ha]
  · rw [if_neg ha, if_neg ha]
    exact mul_le_mul (h a ha).1 (h a ha).2 (e.B.mass_nn w a) (A.mass_nn u a)

/-- Local hypotheses on two representative rows. Negative integer powers
from §1 are written as reciprocals. Only marginal facts enter this record. -/
structure Rows (u v : Word I S) : Prop where
  aLower : 1 / 2^31 ≤ A.mass u e.star
  aUpper : A.mass u e.star ≤ 1/2
  bPos : ∀ j, 0 < e.B.mass u j
  bCap : ∀ j, e.B.mass u j ≤ 2/3
  hitPos : 0 < e.D.mass u e.omega
  dLower : 1/2 ≤ e.D.mass u e.ordinary
  noHit : e.D.mass v e.omega = 0
  aRare : 1 - A.mass v e.star ≤ 1 / 2^24
  bRare : 1 - e.B.mass v e.star ≤ 1 / 2^25
  dRare : e.D.mass v e.ordinary ≤ 1 / 2^32
  decrease : ∀ j, j ≠ e.star →
    A.mass v j ≤ A.mass u j ∧ e.B.mass v j ≤ e.B.mass u j

theorem minus_weights [Fintype X] (u v : Word I S) (h : e.Rows A u v) :
    e.rho A v < e.rho A u ∧ e.tau A v ≤ e.tau A u ∧ e.nu A v ≤ e.nu A u := by
  have hr : e.rho A v ≤ 1 / 2^24 + 1 / 2^25 :=
    (e.rho_upper A v).trans (add_le_add h.aRare h.bRare)
  refine ⟨lt_of_le_of_lt hr (lt_of_lt_of_le (by norm_num) (e.rho_lower A u h.bCap)),
    e.tau_le A u v h.decrease, ?_⟩
  have low : 1/3 ≤ 1 - e.B.mass u e.star := by linarith [h.bCap e.star]
  have hu : 1 / 2^31 * (1/3) * (1/2) ≤ e.nu A u :=
    mul_le_mul ((mul_le_mul h.aLower low (by norm_num) (A.mass_nn u _)).trans
      (e.single_lower A u)) h.dLower (by norm_num) (e.pair_bounds A u _).1
  have hv : e.nu A v ≤ (1 / 2^24 + 1 / 2^25) * (1 / 2^32) :=
    mul_le_mul ((e.single_upper A v).trans hr) h.dRare (e.D.mass_nn v _) (by norm_num)
  exact hv.trans (le_trans (by norm_num) hu)

def sameRow (w u : Word I S) :=
  (∀ f, A.ev w f = A.ev u f) ∧ (∀ f, e.B.ev w f = e.B.ev u f) ∧
  (∀ f, e.D.ev w f = e.D.ev u f)

theorem bill_row {w u : Word I S} (h : e.sameRow A w u) (a b d p f : ℝ) :
    e.bill A w a b d p f = e.bill A u a b d p f := by
  simp only [bill, rho, tau, nu, pair, mass, prob, h.1, h.2.1, h.2.2]

theorem menu_row {w u : Word I S} (h : e.sameRow A w u) :
    (e.menu.Budget w ↔ e.menu.Budget u) ∧ (e.menu.Active w ↔ e.menu.Active u) := by
  simp only [Menu.Budget, Menu.Active, menu, mass, prob, h.2.1, h.2.2, iff_self, and_self]

/-- Both signs occur. No cost uniformity within a sign is assumed. -/
structure Instance (W : Finset (Word I S)) (u v : Word I S) : Prop where
  plus : u ∈ W
  minus : v ∈ W
  rows : e.Rows A u v
  cover : ∀ w ∈ W, e.sameRow A w u ∨ e.sameRow A w v

structure Caps (W : Finset (Word I S)) (a b d p f : ℝ) : Prop where
  first : within W A a
  second : within W e.B b
  test : within W e.D d
  diagonal : within W e.P p
  extra : within W e.F f

theorem minus_bill [Fintype X] {W : Finset (Word I S)} {u v : Word I S}
    {a b d p f : ℝ} (h : e.Instance A W u v) (hc : e.Caps A W a b d p f) :
    e.bill A v a b d p f < e.bill A u a b d p f := by
  have hd : 0 < e.D.cost u := by
    apply lt_of_le_of_ne (e.D.cost_nn u)
    intro hz
    have hh : e.D.mass u e.omega = e.D.mass v e.omega :=
      e.D.zero_constant u v hz.symm _
    exact h.rows.hitPos.ne' (hh.trans h.rows.noHit)
  obtain ⟨hr, ht, hn⟩ := e.minus_weights A u v h.rows
  have h1 := mul_lt_mul_of_pos_right hr (hd.trans_le (hc.test u h.plus))
  have h2 := mul_le_mul_of_nonneg_right ht ((e.P.cost_nn u).trans (hc.diagonal u h.plus))
  have h3 := mul_le_mul_of_nonneg_right hn ((e.F.cost_nn u).trans (hc.extra u h.plus))
  unfold bill
  linarith

/-- Strict (1) for arbitrary achieved component budgets, finite promises,
and a finite lottery of deterministic first trees. -/
theorem strict_bill [Fintype I] [Fintype S] [Fintype X] [Fintype Y] [Fintype R]
    {W : Finset (Word I S)} {u v : Word I S} (law : Law R) (t : R → Tree I S X)
    {a b d p f : ℝ} (small : Fintype.card S < Fintype.card X)
    (h : e.Instance (first law t) W u v)
    (hc : e.Caps (first law t) W a b d p f) :
    price W (e.report (first law t)) < e.bill (first law t) u a b d p f := by
  let ref := first law t
  have diff : ∃ w w' g, ref.ev w g ≠ ref.ev w' g := by
    refine ⟨u, v, fun x => ind (x = e.star), ?_⟩
    change ref.mass u e.star ≠ ref.mass v e.star
    dsimp only [ref]
    intro eq
    have ha := h.rows.aUpper
    rw [eq] at ha
    have hr := h.rows.aRare
    have contra : (1:ℝ)/2 ≤ 1 / 2^24 := le_trans (by linarith only [ha]) hr
    norm_num at contra
  have bd (w) (hw : w ∈ W) : e.menu.Budget w := by
    rcases h.cover w hw with hp | hm
    · exact (e.menu_row ref hp).1.mpr (Or.inr h.rows.bCap)
    · exact (e.menu_row ref hm).1.mpr (Or.inl h.rows.noHit)
  have cmp (w) (hw : w ∈ W) :
      (e.report ref).cost w ≤ e.bill ref u a b d p f ∧
      ((e.report ref).cost w = e.bill ref u a b d p f → e.menu.Active w) := by
    have hb := e.bill_le ref w a b d p f (hc.first w hw) (hc.second w hw)
      (hc.test w hw) (hc.diagonal w hw) (hc.extra w hw)
    rcases h.cover w hw with hp | hm
    · rw [e.bill_row ref hp] at hb
      exact ⟨hb, fun _ => (e.menu_row ref hp).2.mpr ⟨h.rows.hitPos, h.rows.bPos⟩⟩
    · rw [e.bill_row ref hm] at hb
      have lt := hb.trans_lt (e.minus_bill ref h hc)
      exact ⟨lt.le, fun he => False.elim (lt.ne he)⟩
  obtain ⟨r, he, hr⟩ := strict_cap W law t e.menu (e.bill ref u a b d p f)
    small diff bd (fun w hw => (cmp w hw).1) (fun w hw => (cmp w hw).2)
  exact price_lt ⟨u, h.plus⟩ he hr

end Purchases


/-! ## Attainment in the finite model

Every cached reader is equivalent to a lottery on a *fixed finite* set of
deterministic trees. The lottery optimum is attained by elementary elimination
of linear inequalities. This avoids a separation or compactness assumption.
-/

namespace Law
variable [Fintype R] [Fintype X]

def point (a : X) : Law X :=
  ⟨fun x => ind (x = a), by intro x; by_cases h : x = a <;> simp [ind, h], by simp [ind]⟩

theorem avg_point (a : X) (f : X → ℝ) :
    ∑ x, (point a).p x * f x = f a := by simp [point, ind]

def flatten (p : Law R) (q : R → Law X) : Law X where
  p x := ∑ r, p.p r * (q r).p x
  nn _ := sum_nonneg fun r _ => mul_nonneg (p.nn r) ((q r).nn _)
  total := by
    rw [sum_comm]
    simp [← mul_sum, Law.total]

theorem avg_flatten (p : Law R) (q : R → Law X) (f : X → ℝ) :
    ∑ x, (p.flatten q).p x * f x = ∑ r, p.p r * ∑ x, (q r).p x * f x := by
  simp only [flatten, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

def product (q : R → Law X) : Law (R → X) where
  p z := ∏ r, (q r).p (z r)
  nn _ := prod_nonneg fun r _ => (q r).nn _
  total := by
    rw [← Fintype.prod_sum (fun r x => (q r).p x)]
    simp [Law.total]

theorem marginal (q : R → Law X) (i : R) (f : X → ℝ) :
    ∑ z, (product q).p z * f (z i) = ∑ x, (q i).p x * f x := by
  let g := fun r x => (q r).p x * (if r = i then f x else 1)
  have h (r : R) : ∑ x, g r x = if r = i then ∑ x, (q r).p x * f x else 1 := by
    by_cases e : r = i <;> simp [g, e, Law.total]
  calc
    _ = ∑ z : R → X, ∏ r, g r (z r) := by
      apply sum_congr rfl
      intro z _
      simp only [g, product, prod_mul_distrib]
      rw [Fintype.prod_ite_eq' i (fun r => f (z r))]
    _ = ∏ r, ∑ x, g r x := (Fintype.prod_sum g).symm
    _ = _ := by simp_rw [h]; simp

end Law

/-- Codes for all deterministic trees of depth at most n. Repetitions
are harmless since the optimized object can always be cached again. -/
def Code (I S X : Type) : ℕ → Type
  | 0 => X
  | n+1 => X ⊕ I × (S → Code I S X n)

namespace Code

instance [Fintype I] [Fintype S] [Fintype X] (n : ℕ) : Fintype (Code I S X n) := by
  induction n with
  | zero => exact (inferInstance : Fintype X)
  | succ n ih => exact (inferInstance : Fintype (X ⊕ I × (S → Code I S X n)))

def decode : (n : ℕ) → Code I S X n → Tree I S X
  | 0, a => .leaf a
  | _+1, .inl a => .leaf a
  | n+1, .inr (i,k) => .node i (fun s => decode n (k s))

def constant : (n : ℕ) → X → Code I S X n
  | 0, a => a
  | _+1, a => Sum.inl a

theorem decode_constant (n : ℕ) (a : X) :
    decode (I := I) (S := S) n (constant n a) = .leaf a := by cases n <;> rfl

variable [Fintype I] [Fintype S] [Fintype X]

def branch {n : ℕ} (i : I) (q : S → Law (Code I S X n)) : Law (Code I S X (n+1)) :=
  (Law.product q).flatten fun k => Law.point (Sum.inr (i,k))

theorem branch_ev {n : ℕ} (i : I) (q : S → Law (Code I S X n)) (w : Word I S) (f : X → ℝ) :
    (first (branch i q) (decode (n+1))).ev w f = (first (q (w i)) (decode n)).ev w f := by
  simp only [first, ev, branch, Law.avg_flatten, Law.avg_point]
  exact Law.marginal q (w i) (fun x => (decode n x).run.ev w f)

theorem branch_cost {n : ℕ} (i : I) (q : S → Law (Code I S X n)) (w : Word I S) :
    (first (branch i q) (decode (n+1))).cost w = 1 + (first (q (w i)) (decode n)).cost w := by
  simp only [first, cost, branch, Law.avg_flatten, Law.avg_point]
  change ∑ k, (Law.product q).p k * (1 + (decode n (k (w i))).run.cost w) = _
  simp only [mul_add, mul_one, sum_add_distrib, Law.total]
  exact congrArg (1 + ·) (Law.marginal q (w i) (fun x => (decode n x).run.cost w))

theorem normalize (t : Reader I S X) (seen : Finset I) (n : ℕ) (ht : t.fresh seen)
    (hn : (univ \ seen).card ≤ n) :
    ∃ p : Law (Code I S X n), ∀ w,
      (∀ f, (first p (decode n)).ev w f = t.ev w f) ∧
      (first p (decode n)).cost w = t.cost w := by
  induction t generalizing seen n with
  | ret a =>
    refine ⟨Law.point (constant n a), fun w => ?_⟩
    simp only [first, ev, cost, Law.avg_point, decode_constant, Tree.run]
    exact ⟨fun _ => trivial, trivial⟩
  | draw d k ih =>
    choose q hq using fun r => ih r seen n (ht r) hn
    refine ⟨d.flatten q, fun w => ⟨fun f => ?_, ?_⟩⟩
    · simp only [first, ev, Law.avg_flatten]
      exact sum_congr rfl fun r _ => congrArg (d.p r * ·) ((hq r w).1 f)
    · simp only [first, cost, Law.avg_flatten]
      exact sum_congr rfl fun r _ => congrArg (d.p r * ·) (hq r w).2
  | ask i k ih =>
    rw [fresh] at ht
    have hlt : (univ \ insert i seen).card < n := by
      apply lt_of_lt_of_le _ hn
      apply card_lt_card
      exact ⟨fun j hj => by simp at hj ⊢; exact hj.2,
        fun h => by have := h (show i ∈ univ \ seen by simp [ht.1]); simp at this⟩
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt)
    | succ n =>
      choose q hq using fun s =>
        ih s (insert i seen) n (ht.2 s) (Nat.le_of_lt_succ hlt)
      refine ⟨branch i q, fun w => ⟨fun f => ?_, ?_⟩⟩
      · rw [branch_ev, (hq (w i) w).1, ev]
      · rw [branch_cost, (hq (w i) w).2, cost]

end Code

namespace Linear
variable {J : Type} [Fintype J]

/-- Rows with zero coefficient survive. Each lower bound must also be no
greater than each upper bound. -/
abbrev Rows (q : J → ℝ) :=
  {i // q i = 0} ⊕ ({i // q i < 0} × {j // 0 < q j})

def eliminate (q b : J → ℝ) : Rows q → ℝ
  | .inl i => b i
  | .inr (i,j) => b j / q j - b i / q i

theorem scalar (q b : J → ℝ) :
    (∃ z, ∀ i, q i * z ≤ b i) ↔ ∀ j, 0 ≤ eliminate q b j := by
  constructor
  · rintro ⟨z,h⟩ (i | ⟨i,j⟩)
    · simpa [eliminate, i.property] using h i
    · apply sub_nonneg.mpr
      exact ((div_le_iff_of_neg i.property).mpr (by rw [mul_comm]; exact h i)).trans
        ((le_div_iff j.property).mpr (by rw [mul_comm]; exact h j))
  · intro h
    let lo := univ.filter (fun i => q i < 0)
    let hi := univ.filter (fun i => 0 < q i)
    have ok (i) (hi' : i ∈ lo) (j) (hj' : j ∈ hi) : b i / q i ≤ b j / q j :=
      sub_nonneg.mp (h (.inr (⟨i,(mem_filter.mp hi').2⟩, ⟨j,(mem_filter.mp hj').2⟩)))
    have hex : ∃ z, (∀ i ∈ lo, b i / q i ≤ z) ∧ ∀ j ∈ hi, z ≤ b j / q j := by
      rcases lo.eq_empty_or_nonempty with hl | hl
      · rcases hi.eq_empty_or_nonempty with hu | hu
        · exact ⟨0, by simp [hl], by simp [hu]⟩
        · obtain ⟨j, _, hj⟩ := exists_min_image hi (fun i => b i / q i) hu
          exact ⟨_, by simp [hl], hj⟩
      · obtain ⟨i, hi', hm⟩ := exists_max_image lo (fun i => b i / q i) hl
        exact ⟨_, hm, ok i hi'⟩
    obtain ⟨z, hl, hu⟩ := hex
    refine ⟨z, ?_⟩
    intro i
    rcases lt_trichotomy (q i) 0 with hs | hs | hs
    · rw [mul_comm]
      exact (div_le_iff_of_neg hs).mp (hl i (by simp [lo, hs]))
    · rw [hs, zero_mul]
      exact h (.inl ⟨i,hs⟩)
    · rw [mul_comm]
      exact (le_div_iff hs).mp (hu i (by simp [hi, hs]))

def feasible (s : Finset R) (a : R → J → ℝ) (b : J → ℝ) :=
  ∃ x : R → ℝ, ∀ j, ∑ r ∈ s, a r j * x r ≤ b j

theorem project (s : Finset R) (r : R) (hr : r ∉ s) (a : R → J → ℝ) (b : J → ℝ) :
    feasible (insert r s) a b ↔
      feasible s (fun i => eliminate (a r) (a i)) (eliminate (a r) b) := by
  have aux (x : R → ℝ) :
      (∃ z, ∀ j, a r j * z ≤ b j - ∑ i ∈ s, a i j * x i) ↔
        (∀ j, ∑ i ∈ s, eliminate (a r) (a i) j * x i ≤ eliminate (a r) b j) := by
    rw [scalar]
    apply forall_congr'
    rintro (j | ⟨j,k⟩)
    · simp [eliminate]
    · simp only [eliminate, sub_mul, sum_sub_distrib, div_mul_eq_mul_div, ← sum_div,
        sub_div]
      constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x, (aux x).mp ⟨x r, fun j => le_sub_iff_add_le.mpr ?_⟩⟩
    simpa [sum_insert hr] using h j
  · rintro ⟨x,h⟩
    obtain ⟨z,hz⟩ := (aux x).mpr h
    refine ⟨fun i => if i = r then z else x i, fun j => ?_⟩
    simp only [sum_insert hr, if_true]
    refine le_trans (le_of_eq (congrArg (a r j * z + ·) ?_)) (le_sub_iff_add_le.mp (hz j))
    exact sum_congr rfl fun i hi => by simp [show i ≠ r from fun h => hr (h ▸ hi)]

theorem limit_scalar (b c : ℝ) (h : ∀ x : ℝ, 0 < x → 0 ≤ b + c * x) : 0 ≤ b := by
  by_contra! hb
  by_cases hc : 0 < c
  · have hx : 0 < -b / (c + 1) := div_pos (neg_pos.mpr hb) (by linarith)
    have he := div_mul_cancel₀ (-b) (show c + 1 ≠ 0 by linarith)
    linarith [h _ hx]
  · linarith [h 1 zero_lt_one]

/-- A finite linear system feasible for every positive perturbation
of its right side is feasible at the limit. No sign condition on c. -/
theorem limit (s : Finset R) :
    ∀ {J : Type} [Fintype J] (a : R → J → ℝ) (b c : J → ℝ),
      (∀ x : ℝ, 0 < x → feasible s a (fun j => b j + c j * x)) → feasible s a b := by
  induction s using Finset.induction_on with
  | empty =>
    intro J _ a b c h
    refine ⟨fun _ => 0, fun j => ?_⟩
    rw [sum_empty]
    apply limit_scalar _ (c j)
    intro x hx
    obtain ⟨y, hy⟩ := h x hx
    simpa using hy j
  | @insert r s hr ih =>
    intro J _ a b c h
    rw [project s r hr]
    apply ih _ _ (eliminate (a r) c)
    intro x hx
    have he : (fun j => eliminate (a r) b j + eliminate (a r) c j * x) =
        eliminate (a r) (fun j => b j + c j * x) := by
      funext j
      rcases j with j | ⟨j,k⟩
      · rfl
      · simp only [eliminate, add_div]
        ring
    rw [he, ← project s r hr]
    exact h x hx

end Linear

namespace LotteryLP

variable [Fintype R] [Fintype X] (W : Finset (Word I S))
variable (t : R → Tree I S X) (target : Reader I S X)

/-- Nonnegative weights, two sides of normalization, two sides of every
output mass, and one upper bound per word. -/
abbrev Index (R X : Type) (W : Finset (Word I S)) :=
  R ⊕ Unit ⊕ Unit ⊕ (↥W × X) ⊕ (↥W × X) ⊕ ↥W

def coeff (r : R) : Index R X W → ℝ
  | .inl i => -ind (r = i)
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => -1
  | .inr (.inr (.inr (.inl (w,x)))) => (t r).run.mass w x
  | .inr (.inr (.inr (.inr (.inl (w,x))))) => -(t r).run.mass w x
  | .inr (.inr (.inr (.inr (.inr w)))) => (t r).run.cost w

def rhs (c : ℝ) : Index R X W → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => -1
  | .inr (.inr (.inr (.inl (w,x)))) => target.mass w x
  | .inr (.inr (.inr (.inr (.inl (w,x))))) => -target.mass w x
  | .inr (.inr (.inr (.inr (.inr _)))) => c

def delta : Index R X W → ℝ
  | .inr (.inr (.inr (.inr (.inr _)))) => 1
  | _ => 0

theorem encode (c : ℝ) :
    Linear.feasible univ (coeff W t) (rhs W target c) ↔
    ∃ p : Law R, Agrees W (first p t) target ∧ ∀ w ∈ W, (first p t).cost w ≤ c := by
  constructor
  · rintro ⟨x,h⟩
    have hn (i : R) : 0 ≤ x i := by
      simpa [coeff, rhs, ind] using h (.inl i)
    have ht : ∑ r, x r = 1 := by
      apply le_antisymm
      · simpa [coeff, rhs] using h (.inr (.inl ()))
      · simpa [coeff, rhs, sum_neg_distrib] using h (.inr (.inr (.inl ())))
    let p : Law R := ⟨x, hn, ht⟩
    refine ⟨p, ?_, ?_⟩
    · intro w hw f
      rw [← Reader.expand, ← target.expand]
      apply sum_congr rfl
      intro a _
      apply congrArg (· * f a)
      change ∑ r, x r * (t r).run.mass w a = _
      apply le_antisymm
      · simpa only [coeff, rhs, mul_comm] using h (.inr (.inr (.inr (.inl (⟨w,hw⟩,a)))))
      · simpa [coeff, rhs, mul_comm, sum_neg_distrib] using
          h (.inr (.inr (.inr (.inr (.inl (⟨w,hw⟩,a))))))
    · intro w hw
      change ∑ r, x r * (t r).run.cost w ≤ c
      simpa only [coeff, rhs, mul_comm] using h (.inr (.inr (.inr (.inr (.inr ⟨w,hw⟩)))))
  · rintro ⟨p,he,hc⟩
    have hm (w : ↥W) (a : X) : ∑ r, p.p r * (t r).run.mass w a = target.mass w a :=
      he w w.property (fun x => ind (x = a))
    refine ⟨p.p, ?_⟩
    rintro (i | _ | _ | ⟨w,a⟩ | ⟨w,a⟩ | w)
    · simpa [coeff, rhs, ind] using p.nn i
    · simp [coeff, rhs, p.total]
    · simp [coeff, rhs, sum_neg_distrib, p.total]
    · simpa only [coeff, rhs, mul_comm] using (hm w a).le
    · simpa [coeff, rhs, sum_neg_distrib, mul_comm] using (hm w a).ge
    · have hw : ∑ r, p.p r * (t r).run.cost w ≤ c := hc w w.property
      simpa only [coeff, rhs, mul_comm] using hw

theorem attain (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ p : Law R, Agrees W (first p t) target ∧
      ∀ w ∈ W, (first p t).cost w ≤ c + ε) :
    ∃ p : Law R, Agrees W (first p t) target ∧ ∀ w ∈ W, (first p t).cost w ≤ c := by
  rw [← encode]
  apply Linear.limit _ _ _ (delta W)
  intro ε hε
  have he : (fun j => rhs W target c j + delta W j * ε) =
      rhs (R := R) W target (c + ε) := by
    funext j
    rcases j with _ | _ | _ | _ | _ | _ <;> simp [rhs, delta]
  rw [he, encode]
  exact h ε hε

end LotteryLP

/-- Every specified finite reader admits an optimal finite first lottery.
The optimum is over all cached readers with the same wordwise law. -/
theorem optimum [Fintype I] [Fintype S] [Fintype X] {W : Finset (Word I S)}
    (hw : W.Nonempty) (target : Reader I S X) :
    ∃ p : Law (Code I S X (Fintype.card I)),
      Agrees W (first p (Code.decode _)) target ∧
      ∀ w ∈ W, (first p (Code.decode _)).cost w ≤ price W target := by
  have hne : (caps W target).Nonempty := by
    obtain ⟨u, _, hm⟩ := exists_max_image W target.cost hw
    have h (w) := target.cache_valid ∅ u w (by simp)
    exact ⟨target.cost u, target.cache ∅ u, target.cache_fresh ∅ u,
      fun w _ => (h w).1, fun w h' => (h w).2.trans (hm w h')⟩
  apply LotteryLP.attain
  intro ε hε
  obtain ⟨b, ⟨t,ht,he,hb⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (price W target) hε)
  obtain ⟨p,hp⟩ := Code.normalize t ∅ (Fintype.card I) ht (by simp)
  refine ⟨p, fun w h f => ((hp w).1 f).trans (he w h f), fun w h => ?_⟩
  rw [(hp w).2]
  exact (hb w h).trans hlt.le

theorem price_attained [Fintype I] [Fintype S] [Fintype X] {W : Finset (Word I S)}
    (hw : W.Nonempty) (target : Reader I S X) : price W target ∈ caps W target := by
  obtain ⟨p,he,hb⟩ := optimum hw target
  obtain ⟨u, _⟩ := hw
  let t := first p (Code.decode (Fintype.card I))
  have h (w) := t.cache_valid ∅ u w (by simp)
  exact ⟨t.cache ∅ u, t.cache_fresh ∅ u,
    fun w hw f => ((h w).1 f).trans (he w hw f),
    fun w hw => (h w).2.trans (hb w hw)⟩

theorem price_congr {W : Finset (Word I S)} {r t : Reader I S X}
    (h : Agrees W r t) : price W r = price W t := by
  have he : caps W r = caps W t := by
    ext b
    constructor
    · rintro ⟨u,hf,hu,hb⟩
      exact ⟨u,hf,fun w hw f => (hu w hw f).trans (h w hw f), hb⟩
    · rintro ⟨u,hf,hu,hb⟩
      exact ⟨u,hf,fun w hw f => (hu w hw f).trans (h w hw f).symm, hb⟩
  rw [price, price, he]

namespace Purchases

/-- The price is independent of the chosen reference implementations.
Terminal maps and the three distinguished D cases stay fixed. -/
theorem strict [Fintype I] [Fintype S] [Fintype X] [Fintype H] [Fintype Y]
    [Fintype V] [Fintype G] (e : Purchases I S X H V G Y) (A : Reader I S X)
    {W : Finset (Word I S)} {u v : Word I S} (small : Fintype.card S < Fintype.card X)
    (h : e.Instance A W u v) :
    price W (e.report A) <
      price W A + price W e.B + e.rho A u * price W e.D +
      e.tau A u * price W e.P + e.nu A u * price W e.F := by
  have hw : W.Nonempty := ⟨u,h.plus⟩
  obtain ⟨pa,ha,ca⟩ := optimum hw A
  obtain ⟨pb,hb,cb⟩ := optimum hw e.B
  obtain ⟨pd,hd,cd⟩ := optimum hw e.D
  obtain ⟨pp,hp,cp⟩ := optimum hw e.P
  obtain ⟨pf,hf,cf⟩ := optimum hw e.F
  let A' := first pa (Code.decode _)
  let e' := { e with B := first pb (Code.decode _), D := first pd (Code.decode _),
                      P := first pp (Code.decode _), F := first pf (Code.decode _) }
  have he : Agrees W (e'.report A') (e.report A) := by
    intro w h' f
    simp only [report, Menu.base, Menu.follow, menu, single, e', A', ev_seq, ha w h', hb w h']
    congr 1
    funext a
    congr 1
    funext b
    split
    · split <;> simp only [ev_seq, hp w h']
    · simp only [ev_seq, hd w h']
      congr 1
      funext d
      split
      · rfl
      · split
        · split <;> simp only [ev_seq, hf w h']
        · rfl
  have hs : e'.Instance A' W u v := by
    refine ⟨h.plus, h.minus, ?_, ?_⟩
    · have am (x) (hx : x ∈ W) (j) : A'.mass x j = A.mass x j := ha x hx _
      have bm (x) (hx : x ∈ W) (j) : e'.B.mass x j = e.B.mass x j := hb x hx _
      have dm (x) (hx : x ∈ W) (j) : e'.D.mass x j = e.D.mass x j := hd x hx _
      constructor <;>
        simp only [am u h.plus, am v h.minus, bm u h.plus, bm v h.minus, dm u h.plus,
          dm v h.minus]
      · exact h.rows.aLower
      · exact h.rows.aUpper
      · exact h.rows.bPos
      · exact h.rows.bCap
      · exact h.rows.hitPos
      · exact h.rows.dLower
      · exact h.rows.noHit
      · exact h.rows.aRare
      · exact h.rows.bRare
      · exact h.rows.dRare
      · exact h.rows.decrease
    · intro w h'
      simpa only [sameRow, A', e', ha w h', ha u h.plus, ha v h.minus,
        hb w h', hb u h.plus, hb v h.minus, hd w h', hd u h.plus, hd v h.minus]
        using h.cover w h'
  have hs' := e'.strict_bill pa (Code.decode _) small hs
    (a := price W A) (b := price W e.B) (d := price W e.D)
    (p := price W e.P) (f := price W e.F) ⟨ca,cb,cd,cp,cf⟩
  rw [price_congr he] at hs'
  simpa only [bill, rho, tau, nu, pair, prob, mass, diag, single, e',
    ha u h.plus, hb u h.plus, hd u h.plus] using hs'

variable (e : Purchases I S X H V G Y)

/-- A failed alternative. At the exceptional diagonal the old conditional
report is T with certainty. No repair confined to that column can absorb a
positive chance of L. -/
theorem column_obstruction (w : Word I S) (hne : e.T ≠ e.L)
    (hq : 0 < e.D.mass w e.omega) (r : Reader I S Y) :
    ¬∀ f, (e.menu.follow e.star e.star).ev w f =
      (1/2 * e.D.mass w e.omega) * f e.L +
      (1 - 1/2 * e.D.mass w e.omega) * r.ev w f := by
  intro h
  have h1 : e.D.mass w e.omega ≤ 1 := (e.D.prob_bounds w _).2
  have hs := Reader.necessary _ w (s := 1/2 * e.D.mass w e.omega)
    (by linarith) e.L r h
  have hz : (e.menu.follow e.star e.star).mass w e.L = 0 := by
    simp [Menu.follow, menu, mass, prob, ev, ind, hne]
  rw [hz] at hs
  linarith

end Purchases

/-! ## Substitution of the marginal formulas of §1 -/

namespace Table

def ea : ℝ := (1 - 1/2^24) / (2^30 - 1/2^24)
def eb : ℝ := (1 - 1/2^25) / (2^29 - 1/2^25)
def factor (s i : ℕ) : ℝ :=
  1 + (2 * (i : ℝ) - s - 1) * (1 / (10000 * s))
def rare (s : ℕ) : ℝ := (1 / 10^17) / (s : ℝ)^2

/-- Only the entries used in the upper bound and strictness argument.
No restriction on the order in which ordinary labels are numbered is needed. -/
structure Entries (e : Purchases I S X H V G Y) (A : Reader I S X)
    (u v : Word I S) (s : ℕ) (idx : X → ℕ) : Prop where
  size : 2 ≤ s
  rank : ∀ j, j ≠ e.star → 1 ≤ idx j ∧ idx j ≤ s
  plusA : A.mass u e.star = ea
  plusB : e.B.mass u e.star = eb
  minusA : A.mass v e.star = 2^30 * ea
  minusB : e.B.mass v e.star = 2^29 * eb
  beta : ∀ j, j ≠ e.star → e.B.mass u j = (1-eb) * factor s (idx j) / s
  ratioA : ∀ j, j ≠ e.star →
    A.mass v j = A.mass u j * (1 / 2^24 * factor s (idx j))
  ratioB : ∀ j, j ≠ e.star →
    e.B.mass v j = e.B.mass u j * (1 / 2^25 * (1 / factor s (idx j)))
  omegaPlus : e.D.mass u e.omega = rare s
  omegaMinus : e.D.mass v e.omega = 0
  dPlus : e.D.mass u e.ordinary = 1 - rare s
  dMinus : e.D.mass v e.ordinary = (1 - rare s) * (1 / 2^32)

theorem factor_bounds {s i : ℕ} (hs : 2 ≤ s) (hi : 1 ≤ i ∧ i ≤ s) :
    1/2 ≤ factor s i ∧ factor s i ≤ 5/4 := by
  have h : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
  have h2 : (i : ℝ) ≤ s := by exact_mod_cast hi.2
  have hp : (0 : ℝ) < 10000 * s := by linarith
  rw [factor, ← mul_div_assoc, mul_one]
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff hp]
    linarith
  · rw [← le_sub_iff_add_le', div_le_iff hp]
    linarith

theorem rare_bounds {s : ℕ} (hs : 2 ≤ s) : 0 < rare s ∧ rare s ≤ 1/2 := by
  have h : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hh : (4 : ℝ) ≤ (s : ℝ)^2 := by
    rw [sq]
    linarith [mul_le_mul h h (by norm_num) (by linarith)]
  have hp : (0 : ℝ) < (s : ℝ)^2 := by linarith
  exact ⟨div_pos (by norm_num) hp,
    (div_le_iff hp).mpr (le_trans (b := 1) (by norm_num) (by linarith))⟩

theorem rows {e : Purchases I S X H V G Y} {A : Reader I S X}
    {u v : Word I S} {s : ℕ} {idx : X → ℕ} (h : Entries e A u v s idx) :
    e.Rows A u v := by
  have hs : (2 : ℝ) ≤ s := by exact_mod_cast h.size
  have hp : (0 : ℝ) < s := by linarith
  have hb : 0 < eb ∧ eb < 1 := by norm_num [eb]
  have hq := rare_bounds h.size
  constructor
  · rw [h.plusA]; norm_num [ea]
  · rw [h.plusA]; norm_num [ea]
  · intro j
    by_cases hj : j = e.star
    · rw [hj, h.plusB]; exact hb.1
    rw [h.beta j hj]
    have hf := (factor_bounds h.size (h.rank j hj)).1
    exact div_pos (mul_pos (sub_pos.mpr hb.2) (by linarith)) hp
  · intro j
    by_cases hj : j = e.star
    · rw [hj, h.plusB]; norm_num [eb]
    rw [h.beta j hj, div_le_iff hp]
    have hf := factor_bounds h.size (h.rank j hj)
    linarith [mul_nonneg hb.1.le (show 0 ≤ factor s (idx j) by linarith [hf.1]), hf.2]
  · rw [h.omegaPlus]; exact hq.1
  · rw [h.dPlus]; linarith [hq.2]
  · exact h.omegaMinus
  · rw [h.minusA]; norm_num [ea]
  · rw [h.minusB]; norm_num [eb]
  · rw [h.dMinus]
    exact mul_le_of_le_one_left (by norm_num) (by linarith [hq.1])
  · intro j hj
    obtain ⟨hl,hu⟩ := factor_bounds h.size (h.rank j hj)
    have hy : 1 / factor s (idx j) ≤ 2 := by
      rw [div_le_iff (show 0 < factor s (idx j) by linarith)]
      linarith
    rw [h.ratioA j hj, h.ratioB j hj]
    exact ⟨mul_le_of_le_one_right (A.mass_nn u j)
      ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1 / 2^24)).trans (by norm_num)),
      mul_le_of_le_one_right (e.B.mass_nn u j)
      ((mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 1 / 2^25)).trans (by norm_num))⟩

end Table

/-- Section 2, in necessity form. The numeral s counts the ordinary
indices and r = s + 1 counts all first answers, including the star. -/
theorem alphabet_necessary [Fintype I] [Fintype S] [Fintype X] [Fintype H]
    [Fintype V] [Fintype G] [Fintype Y]
    (e : Purchases I S X H V G Y) (A : Reader I S X)
    {W : Finset (Word I S)} {u v : Word I S} {s : ℕ} {idx : X → ℕ}
    (size : Fintype.card X = s + 1) (tab : Table.Entries e A u v s idx)
    (plus : u ∈ W) (minus : v ∈ W)
    (cover : ∀ w ∈ W, e.sameRow A w u ∨ e.sameRow A w v)
    (equality : price W (e.report A) = price W A + price W e.B +
      e.rho A u * price W e.D + e.tau A u * price W e.P + e.nu A u * price W e.F) :
    s + 1 ≤ Fintype.card S := by
  rw [← size]
  exact le_of_not_gt fun small =>
    (e.strict A small ⟨plus,minus,Table.rows tab,cover⟩).ne equality

end QTLast

#print axioms QTLast.Reader.necessary
#print axioms QTLast.Reader.restore
#print axioms QTLast.splice_other
#print axioms QTLast.splice_missing
#print axioms QTLast.Purchases.column_obstruction
#print axioms QTLast.last_probe
#print axioms QTLast.strict_cap
#print axioms QTLast.Purchases.accounting
#print axioms QTLast.price_attained
#print axioms QTLast.Purchases.strict
#print axioms QTLast.alphabet_necessary
