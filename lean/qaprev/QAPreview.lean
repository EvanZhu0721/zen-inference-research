import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Guessing the last probe, §6 of probe-alphabet.md

All coins have finite support and real weights. Output tests may be arbitrary
real functions. Cache cost counts distinct addresses, even across purchases.
Depth index k represents probe number k + 1.
-/

open Finset
noncomputable section
namespace LastProbe

variable {ι : Type} {n r : ℕ}

/-- A finite lottery. Only weights on the specified support are used. -/
structure Law (ι : Type) where
  support : Finset ι
  weight : ι → ℝ
  nonneg : ∀ i ∈ support, 0 ≤ weight i
  total : ∑ i ∈ support, weight i = 1

namespace Law

def mean (p : Law ι) (f : ι → ℝ) : ℝ := ∑ i ∈ p.support, p.weight i * f i

variable (p : Law ι) {f g : ι → ℝ}

theorem congr (h : ∀ i ∈ p.support, f i = g i) : p.mean f = p.mean g :=
  sum_congr rfl fun i hi => congrArg (p.weight i * ·) (h i hi)

theorem mono (h : ∀ i ∈ p.support, f i ≤ g i) : p.mean f ≤ p.mean g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (p.nonneg i hi)

theorem exchange {κ : Type} (q : Law ι) (p' : Law κ) (F : ι → κ → ℝ) :
    q.mean (fun i => p'.mean (F i)) = p'.mean (fun j => q.mean (fun i => F i j)) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

@[simp] theorem const (x : ℝ) : p.mean (fun _ => x) = x := by
  rw [mean, ← sum_mul, p.total, one_mul]

theorem add (f g : ι → ℝ) : p.mean (fun i => f i + g i) = p.mean f + p.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem sub (f g : ι → ℝ) : p.mean (fun i => f i - g i) = p.mean f - p.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem scale (a : ℝ) (f : ι → ℝ) : p.mean (fun i => a * f i) = a * p.mean f := by
  simp only [mean, mul_sum, mul_left_comm a]

theorem bound {b : ℝ} (h : ∀ i ∈ p.support, f i ≤ b) : p.mean f ≤ b :=
  (p.mono (g := fun _ => b) h).trans_eq (p.const b)

theorem lower {a : ℝ} (h : ∀ i ∈ p.support, a ≤ f i) : a ≤ p.mean f :=
  (p.const a).symm.trans_le (p.mono (f := fun _ => a) h)

def uniform (hr : 0 < r) : Law (Fin r) where
  support := univ
  weight := fun _ => 1 / r
  nonneg := fun _ _ => (div_pos one_pos (Nat.cast_pos.mpr hr)).le
  total := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ 1 (Nat.cast_pos.mpr hr).ne'

theorem uniform_single (hr : 0 < r) (i : Fin r) (x : ℝ) :
    (uniform hr).mean (fun j => if j = i then x else 0) = x / r := by
  simp only [mean, uniform, mul_ite, mul_zero, Fintype.sum_ite_eq']
  ring

def coin {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : Law Bool where
  support := {true, false}
  weight := fun b => if b then p else 1 - p
  nonneg := by
    intro b _
    cases b
    · exact sub_nonneg.mpr hp'
    · exact hp
  total := by simp

theorem coin_mean {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Bool → ℝ) :
    (coin hp hp').mean f = p * f true + (1 - p) * f false := by
  simp [coin, mean]

end Law

section Depth

variable {B gain loss : ℝ}

theorem normalizer_pos (hn : 0 < n) (hB : 0 < B) :
    0 < ∑ k ∈ range n, B ^ k :=
  sum_pos (fun k _ => pow_pos hB k) ⟨0, mem_range.mpr hn⟩

def geometric (hn : 0 < n) (hB : 0 < B) : Law ℕ where
  support := range n
  weight := fun k => B ^ k / ∑ i ∈ range n, B ^ i
  nonneg := fun k _ => (div_pos (pow_pos hB k) (normalizer_pos hn hB)).le
  total := by rw [← sum_div, div_self (normalizer_pos hn hB).ne']

/-- Worst permitted saving for hit k when the chosen index is i. -/
def envelope (gain loss : ℝ) (k i : ℕ) : ℝ :=
  if i < k then -loss else if i = k then gain else 0

/-- At loss = gain * (B - 1) every exit has exactly the same margin. -/
theorem equal_margin (hn : 0 < n) (hB : 0 < B) (gain : ℝ) (k : ℕ) (hk : k < n) :
    (geometric hn hB).mean (envelope gain (gain * (B - 1)) k) =
      gain / ∑ i ∈ range n, B ^ i := by
  let s := envelope gain (gain * (B - 1)) k
  have prev : ∑ i ∈ range k, B ^ i * s i = gain - gain * B ^ k := by
    calc
      _ = ∑ i ∈ range k, (gain * B ^ (i+1) - gain * B ^ i) * (-1) := by
        refine sum_congr rfl fun i hi => ?_
        simp only [s, envelope, if_pos (mem_range.mp hi), pow_succ]
        ring
      _ = _ := by
        rw [← sum_mul, sum_range_sub (fun i => gain * B ^ i)]
        simp
  have raw : ∑ i ∈ range n, B ^ i * s i = gain := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n from hk)
    rw [hm, sum_range_add, sum_range_succ, prev]
    have tail : ∑ i ∈ range m, B ^ (k+1+i) * s (k+1+i) = 0 := by
      apply sum_eq_zero
      intro i _
      simp [s, envelope, show ¬ k + 1 + i < k by omega, show k + 1 + i ≠ k by omega]
    rw [tail, show s k = gain by simp [s, envelope]]
    ring
  simp only [Law.mean, geometric, div_mul_eq_mul_div, ← sum_div]
  exact congrArg (· / ∑ i ∈ range n, B ^ i) raw

/-- The same lottery works for every hit index and every real saving profile.
Only the indices actually sampled need bounds. -/
theorem depth_floor (hn : 0 < n) (hB : 0 < B) (h : loss ≤ gain * (B - 1))
    (s : ℕ → ℝ) (k : ℕ) (hk : k < n)
    (early : ∀ i < k, -loss ≤ s i) (hit : gain ≤ s k)
    (late : ∀ i, k < i → i < n → 0 ≤ s i) :
    gain / (∑ i ∈ range n, B ^ i) ≤ (geometric hn hB).mean s := by
  rw [← equal_margin hn hB gain k hk]
  refine (geometric hn hB).mono fun i hi => ?_
  unfold envelope
  split
  · exact (neg_le_neg h).trans (early i (by assumption))
  · split
    · subst i
      exact hit
    · exact late i (by omega) (mem_range.mp hi)

theorem depth_gain (hn : 0 < n) (hB : 0 < B)
    (hg : 0 < gain) (h : loss ≤ gain * (B - 1))
    (s : ℕ → ℝ) (k : ℕ) (hk : k < n)
    (early : ∀ i < k, -loss ≤ s i) (hit : gain ≤ s k)
    (late : ∀ i, k < i → i < n → 0 ≤ s i) :
    0 < (geometric hn hB).mean s :=
  (div_pos hg (normalizer_pos hn hB)).trans_le (depth_floor hn hB h s k hk early hit late)

/-- The floor is optimal for the envelope game. Average the exits in reverse
geometric order. Every fixed guess then has the same expected payoff. -/
theorem no_better_depth (hn : 0 < n) (hB : 0 < B) (gain : ℝ) (D : Law ℕ)
    (supp : D.support ⊆ range n) :
    ∃ k < n, D.mean (envelope gain (gain * (B - 1)) k) ≤
      gain / ∑ i ∈ range n, B ^ i := by
  let G := geometric hn hB
  let M := gain / ∑ i ∈ range n, B ^ i
  let f := envelope gain (gain * (B - 1))
  let rev := fun k => n - 1 - k
  have flip : ∀ i < n, ∀ j < n, f (rev j) i = f (rev i) j := by
    intro i hi j hj
    have a : i < rev j ↔ j < rev i := by dsimp only [rev]; omega
    have b : i = rev j ↔ j = rev i := by dsimp only [rev]; omega
    simp only [f, envelope, a, b]
  have eq : G.mean (fun j => D.mean (f (rev j))) = M := by
    rw [Law.exchange G D (fun j => f (rev j))]
    refine (D.congr (g := fun _ => M) ?_).trans (D.const _)
    intro i hi
    have hi' := mem_range.mp (supp hi)
    refine (G.congr (g := f (rev i)) ?_).trans (equal_margin hn hB gain (rev i) ?_)
    · exact fun j hj => flip i hi' j (mem_range.mp hj)
    · dsimp only [rev]
      omega
  by_contra h
  have lt : G.mean (fun _ => M) < G.mean (fun j => D.mean (f (rev j))) := by
    apply sum_lt_sum_of_nonempty (show G.support.Nonempty from ⟨0, mem_range.mpr hn⟩)
    intro j _
    apply mul_lt_mul_of_pos_left _ (div_pos (pow_pos hB j) (normalizer_pos hn hB))
    exact lt_of_not_ge fun hle => h ⟨rev j, by dsimp only [rev]; omega, hle⟩
  rw [Law.const, eq] at lt
  exact lt_irrefl _ lt

/-- Exact balance at the threshold in §6. -/
theorem ratio_identity (hr : 0 < r) (hq : 0 < gain) (loss : ℝ) :
    gain / r * ((1 + loss * r / gain) - 1) = loss := by
  rw [add_sub_cancel_left, div_mul_eq_mul_div, mul_div_cancel₀ _ hq.ne']
  exact mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hr).ne'

/-- Conversion from the ratio displayed in §6. -/
theorem ratio_condition (hr : 0 < r) (hq : 0 < gain)
    (h : 1 + loss * r / gain ≤ B) : loss ≤ gain / r * (B - 1) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h' := (div_le_iff hq).mp (show loss * r / gain ≤ B - 1 by linarith)
  rw [div_mul_eq_mul_div, le_div_iff hr']
  linarith only [h']

end Depth

section Reader

variable {σ X Y : Type}

abbrev Word (n : ℕ) (σ : Type) := Fin n → σ

/-- Finite private-coin readers. A full read fills the cache. Its continuation
can use the entire word. A single probe can use only the returned symbol. -/
inductive Plan (n : ℕ) (σ X : Type) : Type 1 where
  | done (x : X)
  | ask (a : Fin n) (next : σ → Plan n σ X)
  | draw {I : Type} (p : Law I) (next : I → Plan n σ X)
  | full (next : Word n σ → Plan n σ X)

namespace Plan

def bind (t : Plan n σ X) (k : X → Plan n σ Y) : Plan n σ Y :=
  match t with
  | done x => k x
  | ask a f => ask a fun s => (f s).bind k
  | draw p f => draw p fun i => (f i).bind k
  | full f => full fun w => (f w).bind k

/-- Expected test of the public answer. -/
def out (t : Plan n σ X) (w : Word n σ) (u : X → ℝ) : ℝ :=
  match t with
  | done x => u x
  | ask a f => (f (w a)).out w u
  | draw p f => p.mean fun i => (f i).out w u
  | full f => (f w).out w u

/-- Expected terminal cache size, including the incoming cache. -/
def reads (t : Plan n σ X) (w : Word n σ) (c : Finset (Fin n)) : ℝ :=
  match t with
  | done _ => c.card
  | ask a f => (f (w a)).reads w (insert a c)
  | draw p f => p.mean fun i => (f i).reads w c
  | full f => (f w).reads w univ

def cost (t : Plan n σ X) (w : Word n σ) : ℝ := t.reads w ∅

variable (t : Plan n σ X) (w : Word n σ)

theorem out_bind (k : X → Plan n σ Y) (u : Y → ℝ) :
    (t.bind k).out w u = t.out w (fun x => (k x).out w u) := by
  induction t with
  | done x => rfl
  | ask a _ ih => exact ih (w a)
  | draw p f ih => exact p.congr fun i _ => ih i
  | full _ ih => exact ih w

theorem bounds (c : Finset (Fin n)) : 0 ≤ t.reads w c ∧ t.reads w c ≤ n := by
  induction t generalizing c with
  | done x =>
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (by simpa using card_le_univ c)⟩
  | ask a _ ih => exact ih (w a) (insert a c)
  | draw p f ih =>
    exact ⟨p.lower fun i _ => (ih i c).1, p.bound fun i _ => (ih i c).2⟩
  | full _ ih => exact ih w univ

theorem cost_nonneg : 0 ≤ t.cost w := (t.bounds w ∅).1

theorem cost_cap : t.cost w ≤ n := (t.bounds w ∅).2

/-- Adding a cache cannot charge more than its size again. -/
theorem cache_bound (s c : Finset (Fin n)) :
    t.reads w (s ∪ c) ≤ (s.card : ℝ) + t.reads w c := by
  induction t generalizing c with
  | done x =>
    simp only [reads, ← Nat.cast_add, Nat.cast_le]
    exact card_union_le _ _
  | ask a f ih =>
    simp only [reads, ← union_insert]
    exact ih (w a) (insert a c)
  | draw p f ih =>
    simp only [reads]
    refine (p.mono (fun i _ => ih i c)).trans_eq ?_
    rw [p.add, p.const]
  | full f _ =>
    simp only [reads]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem cost_ask (a : Fin n) (f : σ → Plan n σ X) :
    (ask a f).cost w ≤ 1 + (f (w a)).cost w := by
  simpa [cost, reads] using (f (w a)).cache_bound w {a} ∅

@[simp] theorem cost_done (x : X) : (done x).cost w = 0 := by simp [cost, reads]

theorem cost_draw (p : Law ι) (f : ι → Plan n σ X) :
    (draw p f).cost w = p.mean (fun i => (f i).cost w) := rfl

/-- Independent logical counts dominate shared-cache implementation cost. -/
theorem reads_bind (k : X → Plan n σ Y) (c : Finset (Fin n)) :
    (t.bind k).reads w c ≤ t.reads w c + t.out w (fun x => (k x).cost w) := by
  induction t generalizing c with
  | done x => simpa [cost, bind, out, reads] using (k x).cache_bound w c ∅
  | ask a _ ih => exact ih (w a) (insert a c)
  | draw p f ih =>
    simp only [bind, reads, out]
    exact (p.mono (fun i _ => ih i c)).trans_eq (p.add _ _)
  | full _ ih => exact ih w univ

theorem cost_bind (k : X → Plan n σ Y) :
    (t.bind k).cost w ≤ t.cost w + t.out w (fun x => (k x).cost w) :=
  t.reads_bind w k ∅

end Plan
end Reader

section Branches

variable {σ : Type} [Fintype σ]

/-- A child contributes at most one ordinary leaf label. The value none
covers both a minus-only leaf and a child that still needs a probe. -/
theorem missing_label (hr : 0 < r) (hs : Fintype.card σ ≤ r - 1)
    (labels : σ → Option (Fin r)) : ∃ j, ∀ s, labels s ≠ some j := by
  by_contra h
  let f : σ → Fin r := fun s => (labels s).getD ⟨0, hr⟩
  have onto : Function.Surjective f := by
    intro j
    by_contra hj
    apply h
    refine ⟨j, fun s he => hj ⟨s, ?_⟩⟩
    simp [f, he]
  have hc := Fintype.card_le_of_surjective f onto
  rw [Fintype.card_fin] at hc
  exact (Nat.sub_lt hr Nat.one_pos).not_le (hc.trans hs)

end Branches

/-- Deterministic first purchase. A leaf labelled none is the reply ⊥. -/
inductive Tree (n r : ℕ) (σ : Type) where
  | leaf (label : Option (Fin r))
  | node (a : Fin n) (next : σ → Tree n r σ)

variable {σ Y : Type}

/-- A change of answer name does not change any read. -/
def Plan.map {X Z : Type} (t : Plan n σ X) (f : X → Z) : Plan n σ Z :=
  t.bind fun x => .done (f x)

theorem Plan.out_map {X Z : Type} (t : Plan n σ X) (f : X → Z) (w : Word n σ) (u : Z → ℝ) :
    (t.map f).out w u = t.out w (fun x => u (f x)) := by
  rw [Plan.map, Plan.out_bind]
  rfl

theorem Plan.reads_map {X Z : Type} (t : Plan n σ X) (f : X → Z)
    (w : Word n σ) (c : Finset (Fin n)) :
    (t.map f).reads w c = t.reads w c := by
  induction t generalizing c with
  | done x => rfl
  | ask a _ ih => exact ih (w a) (insert a c)
  | draw p _ ih => exact p.congr fun i _ => ih i c
  | full _ ih => exact ih w univ

theorem Plan.cost_map {X Z : Type} (t : Plan n σ X) (f : X → Z) (w : Word n σ) :
    (t.map f).cost w = t.cost w := t.reads_map f w ∅

namespace Tree

def result (t : Tree n r σ) (w : Word n σ) : Option (Fin r) :=
  match t with
  | leaf i => i
  | node a f => (f (w a)).result w

def depth (t : Tree n r σ) (w : Word n σ) : ℕ :=
  match t with
  | leaf _ => 0
  | node a f => (f (w a)).depth w + 1

def tip : Tree n r σ → Option (Fin r)
  | leaf i => i
  | node _ _ => none

theorem zero_depth {t : Tree n r σ} {w : Word n σ} (h : t.depth w = 0) :
    t = leaf (t.result w) := by
  cases t with
  | leaf i => rfl
  | node a f => simp [depth] at h

/-- A node's choice is a function of the child descriptions alone. -/
def missing [Fintype σ] (hr : 0 < r) (hs : Fintype.card σ ≤ r - 1)
    (f : σ → Tree n r σ) : Fin r :=
  Classical.choose (missing_label hr hs fun s => (f s).tip)

theorem avoids [Fintype σ] (hr : 0 < r) (hs : Fintype.card σ ≤ r - 1)
    (f : σ → Tree n r σ) (s : σ) : (f s).tip ≠ some (missing hr hs f) :=
  Classical.choose_spec (missing_label hr hs fun s => (f s).tip) s

end Tree

/-- The uniform tag is paired with each answer by the outer sampler. -/
inductive Answer (r : ℕ) (Y : Type) where
  | bottom
  | common
  | record (i : Fin r) (y : Y)

def route (j i : Fin r) : Fin r :=
  if i = j then ⟨(j.val + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ else j

def encode (i : Fin r) : Option Y → Answer r Y
  | none => .common
  | some y => .record i y

/-- The continuation sampler may read the same addresses as the first tree.
Its residual output law is available for free only after a full read. -/
structure Shop (n r : ℕ) (σ Y : Type) where
  buy : Fin r → Plan n σ (Option Y)
  rest : Fin r → Word n σ → Law Y

namespace Shop

variable (P : Shop n r σ Y)

/-- Exact continuation rows at one word with common conclusive mass e. -/
def Correct (w : Word n σ) (e : ℝ) : Prop :=
  ∀ j u, (P.buy j).out w u =
    e * u none + (1 - e) * (P.rest j w).mean (fun y => u (some y))

def stage (j : Fin r) : Option (Fin r) → Plan n σ (Answer r Y)
  | none => .done .bottom
  | some i => (P.buy (route j i)).map (encode i)

def fee (w : Word n σ) (j : Fin r) : Option (Fin r) → ℝ
  | none => 0
  | some i => (P.buy (route j i)).cost w

def bill (t : Tree n r σ) (w : Word n σ) (j : Fin r) : ℝ :=
  t.depth w + P.fee w j (t.result w)

def original (j : Fin r) : Tree n r σ → Plan n σ (Answer r Y)
  | .leaf i => P.stage j i
  | .node a f => .ask a fun s => original j (f s)

def residual (w : Word n σ) (j : Fin r) : Option (Fin r) → Plan n σ (Answer r Y)
  | none => .done .bottom
  | some i => .draw (P.rest (route j i) w) fun y => .done (.record i y)

/-- After a nonconclusive preview and the delayed probe. -/
def after (j : Fin r) (y : Y) : Tree n r σ → Plan n σ (Answer r Y)
  | .leaf none => .done .bottom
  | .leaf (some i) => .done (.record i y)
  | t@(.node _ _) => .full fun w => P.residual w j (t.result w)

def rush (j : Fin r) (a : Fin n) (f : σ → Tree n r σ) : Plan n σ (Answer r Y) :=
  (P.buy j).bind fun
    | none => .done .common
    | some y => .ask a fun s => P.after j y (f s)

variable [Fintype σ] (hr : 0 < r) (hs : Fintype.card σ ≤ r - 1)

/-- The decision to preview precedes inspection of the delayed symbol. -/
def preview (hr : 0 < r) (hs : Fintype.card σ ≤ r - 1) (j : Fin r) :
    ℕ → Tree n r σ → Plan n σ (Answer r Y)
  | _, .leaf i => P.stage j i
  | 0, .node a f =>
      if j = Tree.missing hr hs f then P.rush j a f else P.original j (.node a f)
  | k + 1, .node a f => .ask a fun s => preview hr hs j k (f s)

section Output

variable {w : Word n σ} {e : ℝ} (ok : P.Correct w e) (u : Answer r Y → ℝ)

theorem original_out (j : Fin r) (t : Tree n r σ) :
    (P.original j t).out w u = (P.stage j (t.result w)).out w u := by
  induction t with
  | leaf i => rfl
  | node a _ ih => exact ih (w a)

theorem stage_out (j i : Fin r) :
    (P.stage j (some i)).out w u = e * u .common +
      (1 - e) * (P.rest (route j i) w).mean (fun y => u (.record i y)) := by
  rw [stage, Plan.out_map, ok]
  rfl

theorem residual_out (j : Fin r) (i : Option (Fin r)) (valid : i = none → e = 0) :
    e * u .common + (1 - e) * (P.residual w j i).out w u =
      (P.stage j i).out w u := by
  cases i with
  | none => simp [valid rfl, stage, residual]
  | some i => exact (P.stage_out ok u j i).symm

/-- A leaf with ordinary label uses the very purchase just previewed.
For an unfinished subtree the residual draw ignores the previewed mark. -/
theorem after_out (j : Fin r) (t : Tree n r σ) (absent : t.tip ≠ some j)
    (valid : t.result w = none → e = 0) :
    e * u .common + (1 - e) * (P.rest j w).mean (fun y => (P.after j y t).out w u) =
      (P.stage j (t.result w)).out w u := by
  cases t with
  | leaf i =>
    cases i with
    | none => simp [valid rfl, after, Tree.result, stage, Plan.out]
    | some i =>
      have ne : i ≠ j := fun h => absent (congrArg some h)
      rw [Tree.result, P.stage_out ok, route, if_neg ne]
      rfl
  | node a f =>
    simp only [after, Plan.out, Law.const]
    exact P.residual_out ok u j _ valid

theorem rush_out (j : Fin r) (a : Fin n) (f : σ → Tree n r σ)
    (absent : (f (w a)).tip ≠ some j) (valid : (f (w a)).result w = none → e = 0) :
    (P.rush j a f).out w u = (P.stage j ((f (w a)).result w)).out w u := by
  rw [rush, Plan.out_bind, ok]
  exact P.after_out ok u j _ absent valid

/-- Wordwise equality for every tag and depth, before averaging. -/
theorem preview_out (j : Fin r) (k : ℕ) (t : Tree n r σ)
    (valid : t.result w = none → e = 0) :
    (P.preview hr hs j k t).out w u = (P.stage j (t.result w)).out w u := by
  induction t generalizing k with
  | leaf i => simp only [preview, Tree.result]
  | node a f ih =>
    cases k with
    | zero =>
      rw [preview]
      split
      · subst j
        exact P.rush_out ok u _ a f (Tree.avoids hr hs f (w a)) valid
      · exact P.original_out u _ _
    | succ k =>
      rw [preview, Plan.out]
      exact ih (w a) k valid

end Output

section Cost

theorem fee_nonneg (w : Word n σ) (j : Fin r) (i : Option (Fin r)) : 0 ≤ P.fee w j i := by
  cases i with
  | none => exact le_rfl
  | some i => exact (P.buy _).cost_nonneg w

theorem bill_nonneg (w : Word n σ) (t : Tree n r σ) (j : Fin r) : 0 ≤ P.bill t w j :=
  add_nonneg (Nat.cast_nonneg _) (P.fee_nonneg w j _)

theorem bill_node (w : Word n σ) (a : Fin n) (f : σ → Tree n r σ) (j : Fin r) :
    P.bill (.node a f) w j = 1 + P.bill (f (w a)) w j := by
  simp only [bill, Tree.depth, Tree.result, Nat.cast_add, Nat.cast_one]
  ring

variable {w : Word n σ} {e : ℝ} (ok : P.Correct w e)

theorem stage_cost (j : Fin r) (i : Option (Fin r)) :
    (P.stage j i).cost w = P.fee w j i := by
  cases i with
  | none => simp [stage, fee]
  | some i => exact Plan.cost_map _ _ _

theorem original_cost (j : Fin r) (t : Tree n r σ) :
    (P.original j t).cost w ≤ P.bill t w j := by
  induction t with
  | leaf i => simpa [bill, Tree.depth, Tree.result, original] using (P.stage_cost (w := w) j i).le
  | node a f ih =>
    rw [original, P.bill_node]
    exact (Plan.cost_ask _ _ _).trans (add_le_add_left (ih (w a)) 1)

/-- At a true last probe the nonconclusive branch pays at most one extra
read after buying J. The conclusive branch pays zero extra reads. -/
theorem rush_hit (he : e ≤ 1) (j i : Fin r) (a : Fin n) (f : σ → Tree n r σ)
    (child : f (w a) = .leaf (some i)) (ne : i ≠ j) :
    (P.rush j a f).cost w ≤ P.bill (.node a f) w j - e := by
  let k : Option Y → Plan n σ (Answer r Y)
    | none => .done .common
    | some y => .ask a fun s => P.after j y (f s)
  have hk : ∀ y, (k (some y)).cost w ≤ 1 := by
    intro y
    refine (Plan.cost_ask w a (fun s => P.after j y (f s))).trans ?_
    simp [child, after]
  have hrest := (P.rest j w).bound (f := fun y => (k (some y)).cost w) (b := 1)
    (fun y _ => hk y)
  refine ((P.buy j).cost_bind w k).trans ?_
  rw [ok, P.bill_node, child]
  have hnone : (k none).cost w = 0 := Plan.cost_done _ _
  simp only [hnone, bill, Tree.depth, Tree.result, Nat.cast_zero, zero_add, fee,
    route, if_neg ne]
  linarith only [mul_le_mul_of_nonneg_left hrest (sub_nonneg.mpr he)]

def nominal (hr : 0 < r) (w : Word n σ) (t : Tree n r σ) : ℝ :=
  (Law.uniform hr).mean (P.bill t w)

def atDepth (hr : 0 < r) (hs : Fintype.card σ ≤ r - 1)
    (w : Word n σ) (t : Tree n r σ) (k : ℕ) : ℝ :=
  (Law.uniform hr).mean fun j => (P.preview hr hs j k t).cost w

/-- Averaging over a uniform tag saves at least e/r on a hit.
Later guesses are billed at most the independent logical cost. -/
theorem hit_or_late (he : e ≤ 1) (t : Tree n r σ) (k : ℕ)
    (ordinary : t.result w ≠ none) (h : t.depth w ≤ k + 1) :
    P.atDepth hr hs w t k ≤ P.nominal hr w t -
      (if t.depth w = k + 1 then e / r else 0) := by
  induction t generalizing k with
  | leaf i =>
    simp only [atDepth, nominal, preview, Tree.depth, Nat.zero_ne_add_one, if_false, sub_zero]
    exact (Law.uniform hr).mono fun j _ => by
      simpa [bill, Tree.depth, Tree.result] using (P.stage_cost (w := w) j i).le
  | node a f ih =>
    cases k with
    | zero =>
      have dz : (f (w a)).depth w = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp
        (show (f (w a)).result w ≠ none from ordinary)
      have child : f (w a) = .leaf (some i) := (Tree.zero_depth dz).trans (by rw [hi])
      have ne : i ≠ Tree.missing hr hs f := by
        have hv := Tree.avoids hr hs f (w a)
        rw [child] at hv
        exact fun heq => hv (congrArg some heq)
      rw [Tree.depth, dz, if_pos rfl, nominal, ← Law.uniform_single hr (Tree.missing hr hs f),
        ← Law.sub]
      refine (Law.uniform hr).mono fun j _ => ?_
      rw [preview]
      by_cases hj : j = Tree.missing hr hs f
      · subst j
        rw [if_pos rfl, if_pos rfl]
        exact P.rush_hit ok he _ i a f child ne
      · rw [if_neg hj, if_neg hj, sub_zero]
        exact P.original_cost _ _
    | succ k =>
      have recBound := ih (w a) k ordinary (Nat.le_of_succ_le_succ h)
      have step : P.atDepth hr hs w (.node a f) (k+1) ≤ 1 + P.atDepth hr hs w (f (w a)) k := by
        unfold atDepth
        refine ((Law.uniform hr).mono (g := fun j =>
          1 + (P.preview hr hs j k (f (w a))).cost w) (fun j _ => ?_)).trans_eq ?_
        · rw [preview]
          exact Plan.cost_ask _ _ _
        · rw [Law.add, Law.const]
      have shift : P.nominal hr w (.node a f) = 1 + P.nominal hr w (f (w a)) := by
        unfold nominal
        rw [show P.bill (.node a f) w = fun j => 1 + P.bill (f (w a)) w j from
          funext (P.bill_node w a f), Law.add, Law.const]
      simp only [shift, Tree.depth, Nat.add_right_cancel_iff, add_sub_assoc]
      exact step.trans (add_le_add_left recBound 1)

end Cost

section Savings

variable {w : Word n σ} {q B : ℝ} (ok : P.Correct w q)
  (hn : 0 < n) (hB : 0 < B) (hq : 0 < q) (hq' : q ≤ 1)
  (large : 1 + (n : ℝ) * r / q ≤ B)

theorem atDepth_cap (t : Tree n r σ) (k : ℕ) :
    P.atDepth hr hs w t k ≤ n :=
  (Law.uniform hr).bound fun _ _ => Plan.cost_cap _ _

/-- An explicit lower bound independent of the particular positive exit depth. -/
theorem saving_floor (t : Tree n r σ) (ordinary : t.result w ≠ none)
    (starts : 0 < t.depth w) (bounded : t.depth w ≤ n) :
    (q / r) / (∑ i ∈ range n, B ^ i) ≤
      P.nominal hr w t - (geometric hn hB).mean (P.atDepth hr hs w t) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero starts.ne'
  have hnom : 0 ≤ P.nominal hr w t :=
    (Law.uniform hr).lower fun j _ => P.bill_nonneg w t j
  have hratio := ratio_condition hr hq large
  let s := fun i => P.nominal hr w t - P.atDepth hr hs w t i
  have floorBound : (q / r) / (∑ i ∈ range n, B ^ i) ≤ (geometric hn hB).mean s := by
    apply depth_floor hn hB hratio s k (show k.succ ≤ n from hk.symm.trans_le bounded)
    · intro i _
      dsimp only [s]
      linarith only [P.atDepth_cap hr hs (w := w) t i, hnom]
    · have hit := P.hit_or_late hr hs ok hq' t k ordinary hk.le
      rw [if_pos hk] at hit
      exact le_sub_comm.mpr hit
    · intro i hi _
      have hl : t.depth w < i + 1 := hk.trans_lt (Nat.succ_lt_succ hi)
      have late := P.hit_or_late hr hs ok hq' t i ordinary hl.le
      rw [if_neg hl.ne, sub_zero] at late
      exact sub_nonneg.mpr late
  dsimp only [s] at floorBound
  rwa [Law.sub, Law.const] at floorBound

/-- Strict for each positive exit depth, including maximum depth n. -/
theorem saving (t : Tree n r σ) (ordinary : t.result w ≠ none)
    (starts : 0 < t.depth w) (bounded : t.depth w ≤ n) :
    (geometric hn hB).mean (P.atDepth hr hs w t) < P.nominal hr w t := by
  have hgain := div_pos hq (show (0 : ℝ) < r from Nat.cast_pos.mpr hr)
  have floorBound := P.saving_floor hr hs ok hn hB hq hq' large t ordinary starts bounded
  exact sub_pos.mp ((div_pos hgain (normalizer_pos hn hB)).trans_le floorBound)

theorem weak_saving (t : Tree n r σ) (ordinary : t.result w ≠ none)
    (bounded : t.depth w ≤ n) :
    (geometric hn hB).mean (P.atDepth hr hs w t) ≤ P.nominal hr w t := by
  rcases (Nat.eq_zero_or_pos (t.depth w)) with h | h
  · refine (geometric hn hB).bound fun i _ => ?_
    have late := P.hit_or_late hr hs ok hq' t i ordinary (by rw [h]; exact Nat.zero_le _)
    simpa only [h, Nat.zero_ne_add_one, if_false, sub_zero] using late
  · exact (P.saving hr hs ok hn hB hq hq' large t ordinary h bounded).le

end Savings
end Shop

section Initial

/-- Tests and estimates can ignore zero-weight entries. -/
theorem Law.congr_pos (p : Law ι) {f g : ι → ℝ}
    (h : ∀ i ∈ p.support, 0 < p.weight i → f i = g i) : p.mean f = p.mean g := by
  refine sum_congr rfl fun i hi => ?_
  rcases (p.nonneg i hi).eq_or_lt with h0 | hp
  · simp [← h0]
  · rw [h i hi hp]

theorem Law.strict_pos (p : Law ι) {f g : ι → ℝ}
    (h : ∀ i ∈ p.support, 0 < p.weight i → f i ≤ g i)
    (w : ∃ i ∈ p.support, 0 < p.weight i ∧ f i < g i) : p.mean f < p.mean g := by
  obtain ⟨i, hi, hp, hlt⟩ := w
  refine sum_lt_sum (fun j hj => ?_) ⟨i, hi, mul_lt_mul_of_pos_left hlt hp⟩
  rcases (p.nonneg j hj).eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h j hj hpos) hpos.le

def Law.mass [DecidableEq ι] (p : Law ι) (x : ι) : ℝ :=
  p.mean fun i => if i = x then 1 else 0

variable (p : Law ι) (T : ι → Tree n r σ) {w v : Word n σ}

/-- A zero probability of ⊥ excludes it in every positive-weight tree. -/
theorem ordinary_leaf (hz : p.mean (fun i => if (T i).result w = none then 1 else 0) = 0)
    (i : ι) (hi : i ∈ p.support) (hp : 0 < p.weight i) : (T i).result w ≠ none := by
  intro bad
  have h := (sum_eq_zero_iff_of_nonneg (s := p.support)
    (f := fun j => p.weight j * (if (T j).result w = none then (1 : ℝ) else 0))
    (fun j hj => mul_nonneg (p.nonneg j hj) (by split <;> simp))).mp hz i hi
  exact hp.ne' (by simpa [bad] using h)

/-- Distinct rows force a positive-weight tree with a probe at its root.
This single witness works on all words. -/
theorem probing_tree (u : Option (Fin r) → ℝ)
    (hd : p.mean (fun i => u ((T i).result w)) ≠ p.mean (fun i => u ((T i).result v))) :
    ∃ i ∈ p.support, 0 < p.weight i ∧ ∀ x, 0 < (T i).depth x := by
  by_contra h
  apply hd
  apply p.congr_pos
  intro i hi hp
  cases hT : T i with
  | leaf a => rfl
  | node a f =>
    exact False.elim (h ⟨i, hi, hp, fun x => by rw [hT, Tree.depth]; exact Nat.succ_pos _⟩)

end Initial

abbrev Tagged (r : ℕ) (Y : Type) := Fin r × Answer r Y

namespace Shop

variable (P : Shop n r σ Y) (hr : 0 < r) (p : Law ι) (T : ι → Tree n r σ)

/-- The tag is retained even on ⊥. -/
def base : Plan n σ (Tagged r Y) :=
  .draw p fun i => .draw (Law.uniform hr) fun j =>
    (P.original j (T i)).map (Prod.mk j)

def upper (w : Word n σ) : ℝ := p.mean fun i => P.nominal hr w (T i)

variable [Fintype σ] (hs : Fintype.card σ ≤ r - 1)

def modified (D : Law ℕ) : Plan n σ (Tagged r Y) :=
  .draw p fun i => .draw D fun k => .draw (Law.uniform hr) fun j =>
    (P.preview hr hs j k (T i)).map (Prod.mk j)

variable {w : Word n σ} {e : ℝ} (ok : P.Correct w e)

theorem modified_out (D : Law ℕ)
    (valid : ∀ i ∈ p.support, 0 < p.weight i → (T i).result w = none → e = 0)
    (u : Tagged r Y → ℝ) :
    (P.modified hr p T hs D).out w u = (P.base hr p T).out w u := by
  simp only [modified, base, Plan.out, Plan.out_map]
  apply p.congr_pos
  intro i hi hp
  refine (D.congr (g := fun _ => (Law.uniform hr).mean fun j =>
    (P.original j (T i)).out w (fun x => u (j, x))) (fun k _ => ?_)).trans (D.const _)
  exact (Law.uniform hr).congr fun j _ =>
    (P.preview_out hr hs ok _ j k (T i) (valid i hi hp)).trans (P.original_out _ j (T i)).symm

theorem base_le : (P.base hr p T).cost w ≤ P.upper hr p T w := by
  simp only [base, Plan.cost_draw, Plan.cost_map, upper, nominal]
  exact p.mono fun i _ => (Law.uniform hr).mono fun j _ => P.original_cost j (T i)

/-- Exit depth can vary with both the private tree and the input word. -/
theorem modified_lt {B : ℝ} (hn : 0 < n) (hB : 0 < B) (hq : 0 < e) (hq' : e ≤ 1)
    (large : 1 + (n : ℝ) * r / e ≤ B)
    (ordinary : ∀ i ∈ p.support, 0 < p.weight i → (T i).result w ≠ none)
    (bounded : ∀ i ∈ p.support, (T i).depth w ≤ n)
    (starts : ∃ i ∈ p.support, 0 < p.weight i ∧ 0 < (T i).depth w) :
    (P.modified hr p T hs (geometric hn hB)).cost w < P.upper hr p T w := by
  simp only [modified, Plan.cost_draw, Plan.cost_map, upper]
  apply p.strict_pos
  · exact fun i hi hp => P.weak_saving hr hs ok hn hB hq hq' large
      (T i) (ordinary i hi hp) (bounded i hi)
  · obtain ⟨i, hi, hp, h⟩ := starts
    exact ⟨i, hi, hp, P.saving hr hs ok hn hB hq hq' large
      (T i) (ordinary i hi hp) h (bounded i hi)⟩

end Shop

section Slack

/-- One input-independent coin works for arbitrary word sets. The cost cap
replaces a maximum over the finite negative class. -/
theorem slack_coin {cap L H : ℝ} (hc : 0 ≤ cap) (gap : L < H) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ a b : ℝ, 0 ≤ a → b ≤ cap →
        ((a ≤ H ∧ b < H) ∨ a ≤ L) → η * b + (1 - η) * a < H := by
  let d := H - L
  have hd : 0 < d := sub_pos.mpr gap
  have den : 0 < cap + d := add_pos_of_nonneg_of_pos hc hd
  let η := d / (cap + d + 1)
  have hd' : 0 < cap + d + 1 := add_pos den one_pos
  have hp : 0 < η := div_pos hd hd'
  have hu : η < 1 := (div_lt_one hd').mpr (by linarith only [hc])
  refine ⟨η, hp, hu, ?_⟩
  intro a b ha hb h
  rcases h with ⟨ha', hb'⟩ | ha'
  · linarith only [mul_lt_mul_of_pos_left hb' hp,
      mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu.le)]
  · have small : η * cap < H - L := by
      calc
        η * cap < η * (cap + d + 1) := mul_lt_mul_of_pos_left (by linarith only [hd]) hp
        _ = H - L := div_mul_cancel₀ d hd'.ne'
    linarith only [small, mul_le_mul_of_nonneg_left hb hp.le, mul_nonneg hp.le ha, ha']

variable {X : Type}

/-- Mix two actual plans while retaining the output law on every word. -/
theorem mix_plans (W : Set (Word n σ)) (plus : Word n σ → Bool)
    (A C : Plan n σ X) {L H : ℝ} (gap : L < H)
    (same : ∀ w ∈ W, ∀ u, C.out w u = A.out w u)
    (high : ∀ w ∈ W, plus w = true → A.cost w ≤ H ∧ C.cost w < H)
    (low : ∀ w ∈ W, plus w = false → A.cost w ≤ L) :
    ∃ D : Plan n σ X, (∀ w ∈ W, ∀ u, D.out w u = A.out w u) ∧
      ∀ w ∈ W, D.cost w < H := by
  obtain ⟨η, hp, hu, bound⟩ := slack_coin (Nat.cast_nonneg n) gap
  refine ⟨.draw (Law.coin hp.le hu.le) (fun b => if b then C else A), ?_, ?_⟩
  · intro w hw u
    rw [Plan.out, Law.coin_mean]
    simp only [if_true, Bool.false_eq_true, if_false, same w hw u]
    ring
  · intro w hw
    rw [Plan.cost_draw, Law.coin_mean]
    refine bound _ _ (A.cost_nonneg w) (C.cost_cap w) ?_
    cases h : plus w with
    | true => exact Or.inl (high w hw h)
    | false => exact Or.inr (low w hw h)

end Slack

/-- Convert a mean vanishing at ⊥ to the sum over the ordinary letters. -/
theorem Law.expand (p : Law (Option (Fin r))) (f : Option (Fin r) → ℝ)
    (h : f none = 0) :
    p.mean f = ∑ i : Fin r, p.mass (some i) * f (some i) := by
  simp only [Law.mass, Law.mean, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  cases x with
  | none => simp [h]
  | some j => simp [ite_mul, mul_ite]

/-- Mathematical rows of the first purchase and all conditional continuations.
The exceptional answer of J is represented separately by its probability q. -/
structure Target (r : ℕ) (Y : Type) where
  first : Bool → Law (Option (Fin r))
  rest : Bool → Fin r → Law Y
  q : ℝ

namespace Target

variable (Z : Target r Y) (hr : 0 < r)

def event (b : Bool) : ℝ := if b then Z.q else 0

def test (b : Bool) (u : Tagged r Y → ℝ) : ℝ :=
  (Z.first b).mean fun a => (Law.uniform hr).mean fun j =>
    match a with
    | none => u (j, .bottom)
    | some i => Z.event b * u (j, .common) +
        (1 - Z.event b) * (Z.rest b (route j i)).mean (fun y => u (j, .record i y))

/-- The exactness criterion tests only the public tagged answer. -/
def Exact (W : Set (Word n σ)) (plus : Word n σ → Bool)
    (D : Plan n σ (Tagged r Y)) : Prop :=
  ∀ w ∈ W, ∀ u, D.out w u = Z.test hr (plus w) u

/-- A candidate worst-word lower bound at the target. -/
def Lower (W : Set (Word n σ)) (plus : Word n σ → Bool) (H : ℝ) : Prop :=
  ∀ D, Z.Exact hr W plus D → ∃ w ∈ W, H ≤ D.cost w

variable (c : ℝ) (price : Fin r → ℝ)

/-- Average nominal continuation fee following one first answer. -/
def extra (hr : 0 < r) (price : Fin r → ℝ) : Option (Fin r) → ℝ
  | none => 0
  | some i => (Law.uniform hr).mean fun j => price (route j i)

def nominal (b : Bool) : ℝ :=
  c + (Z.first b).mean (extra hr price)

/-- Strict mass loss on each ordinary letter implies strict nominal slack. -/
theorem slack (positive : ∀ j, 0 < price j)
    (thinner : ∀ i, (Z.first false).mass (some i) < (Z.first true).mass (some i)) :
    Z.nominal hr c price false < Z.nominal hr c price true := by
  unfold nominal
  rw [Law.expand _ _ (show extra hr price none = 0 from rfl),
    Law.expand (Z.first true) _ (show extra hr price none = 0 from rfl)]
  refine add_lt_add_left (sum_lt_sum_of_nonempty
    (univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) ?_) _
  intro i _
  apply mul_lt_mul_of_pos_right (thinner i)
  refine sum_pos (fun j _ => ?_) (show (Law.uniform hr).support.Nonempty from
    ⟨⟨0, hr⟩, mem_univ _⟩)
  exact mul_pos (div_pos one_pos (Nat.cast_pos.mpr hr)) (positive _)

variable (plus : Word n σ → Bool) (buy : Fin r → Plan n σ (Option Y))
  (p : Law ι) (T : ι → Tree n r σ)

/-- A full read reveals the sign, so the residual row is then available. -/
def shop : Shop n r σ Y where
  buy := buy
  rest := fun j w => Z.rest (plus w) j

def FirstExact (w : Word n σ) : Prop :=
  ∀ u, p.mean (fun i => u ((T i).result w)) = (Z.first (plus w)).mean u

variable {w : Word n σ}

theorem base_out (initial : Z.FirstExact plus p T w)
    (ok : (Z.shop plus buy).Correct w (Z.event (plus w))) (u : Tagged r Y → ℝ) :
    ((Z.shop plus buy).base hr p T).out w u = Z.test hr (plus w) u := by
  simp only [Shop.base, Plan.out, Plan.out_map, Shop.original_out, test]
  rw [← initial]
  apply p.congr
  intro k _
  apply (Law.uniform hr).congr
  intro j _
  cases (T k).result w with
  | none => rfl
  | some i => exact (Z.shop plus buy).stage_out ok _ j i

/-- Obtain the independent upper bill from component bounds in probe units. -/
theorem component_bound {S : ℝ} (initial : Z.FirstExact plus p T w)
    (firstBound : p.mean (fun i => ((T i).depth w : ℝ)) ≤ S * c)
    (buyBound : ∀ j, (buy j).cost w ≤ S * price j) :
    (Z.shop plus buy).upper hr p T w ≤ S * Z.nominal hr c price (plus w) := by
  unfold nominal
  rw [← initial, mul_add, ← Law.scale]
  refine le_trans ?_ (add_le_add firstBound le_rfl)
  rw [← Law.add]
  apply p.mono
  intro i _
  unfold Shop.nominal Shop.bill
  rw [Law.add, Law.const]
  apply add_le_add_left
  cases (T i).result w with
  | none => simp [Shop.fee, extra]
  | some a =>
    rw [extra, ← Law.scale]
    exact (Law.uniform hr).mono fun j _ => buyBound (route j a)

end Target

namespace Target

variable {W : Set (Word n σ)} {plus : Word n σ → Bool}
  {Z : Target r Y} {c S : ℝ} {price : Fin r → ℝ}
  {buy : Fin r → Plan n σ (Option Y)} {p : Law ι} {T : ι → Tree n r σ}

/-- Only local implementation data enter this interface. No lower bound on Z,
no cost cut for a preview and no output identity for a preview are assumed. -/
structure Components (Z : Target r Y) (W : Set (Word n σ)) (plus : Word n σ → Bool)
    (S c : ℝ) (price : Fin r → ℝ) (p : Law ι) (T : ι → Tree n r σ)
    (buy : Fin r → Plan n σ (Option Y)) : Prop where
  first : ∀ w ∈ W, Z.FirstExact plus p T w
  depth : ∀ w ∈ W, ∀ i ∈ p.support, (T i).depth w ≤ n
  firstCost : ∀ w ∈ W, p.mean (fun i => ((T i).depth w : ℝ)) ≤ S * c
  correct : ∀ w ∈ W, (Z.shop plus buy).Correct w (Z.event (plus w))
  secondCost : ∀ w ∈ W, ∀ j, (buy j).cost w ≤ S * price j

variable (hr : 0 < r) [Fintype σ] (hs : Fintype.card σ ≤ r - 1)
  (hS : 0 < S) (hq : 0 < Z.q) (hq' : Z.q ≤ 1)
  (noBot : (Z.first true).mass none = 0)
  (both : (∃ w ∈ W, plus w = true) ∧ (∃ v ∈ W, plus v = false))
  (imp : Z.Components W plus S c price p T buy)

/-- One word-independent exact plan beats the plus bill on every word.
This version accepts any source of strict nominal slack. -/
theorem improve (gap : Z.nominal hr c price false < Z.nominal hr c price true) :
    ∃ D, Z.Exact hr W plus D ∧ ∀ w ∈ W, D.cost w < S * Z.nominal hr c price true := by
  obtain ⟨⟨x, hx, px⟩, ⟨v, hv, pv⟩⟩ := both
  have diff : p.mean (fun i => extra hr price ((T i).result v)) ≠
      p.mean (fun i => extra hr price ((T i).result x)) := by
    rw [imp.first v hv, imp.first x hx, pv, px]
    exact (lt_of_add_lt_add_left gap).ne
  obtain ⟨i, hi, hp, root⟩ := probing_tree p T _ diff
  have hn : 0 < n := (root x).trans_le (imp.depth x hx i hi)
  let B := 1 + (n : ℝ) * r / Z.q
  have hB : 0 < B := add_pos one_pos
    (div_pos (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hr)) hq)
  have large : 1 + (n : ℝ) * r / Z.q ≤ B := le_rfl
  let P := Z.shop plus buy
  let A := P.base hr p T
  let C := P.modified hr p T hs (geometric hn hB)
  have ordinary : ∀ w ∈ W, plus w = true →
      ∀ k ∈ p.support, 0 < p.weight k → (T k).result w ≠ none := by
    intro w hw h
    apply ordinary_leaf p T
    rw [imp.first w hw (fun a => if a = none then 1 else 0), h]
    exact noBot
  have same : ∀ w ∈ W, ∀ u, C.out w u = A.out w u := by
    intro w hw
    apply P.modified_out hr p T hs (imp.correct w hw)
    intro k hk hk' bot
    cases h : plus w with
    | true => exact False.elim (ordinary w hw h k hk hk' bot)
    | false => rfl
  have bound : ∀ w ∈ W, P.upper hr p T w ≤ S * Z.nominal hr c price (plus w) := by
    intro w hw
    exact Z.component_bound hr c price plus buy p T (imp.first w hw)
      (imp.firstCost w hw) (imp.secondCost w hw)
  have baseBound : ∀ w ∈ W, A.cost w ≤ S * Z.nominal hr c price (plus w) := by
    intro w hw
    exact (P.base_le hr p T (w := w)).trans (bound w hw)
  have high : ∀ w ∈ W, plus w = true →
      A.cost w ≤ S * Z.nominal hr c price true ∧ C.cost w < S * Z.nominal hr c price true := by
    intro w hw h
    have ok : P.Correct w Z.q := by simpa [P, event, h] using imp.correct w hw
    have cut : C.cost w < P.upper hr p T w :=
      P.modified_lt hr p T hs ok hn hB hq hq' large (ordinary w hw h)
        (imp.depth w hw) ⟨i, hi, hp, root w⟩
    exact ⟨by simpa [h] using baseBound w hw, cut.trans_le (by simpa [h] using bound w hw)⟩
  have low : ∀ w ∈ W, plus w = false → A.cost w ≤ S * Z.nominal hr c price false :=
    fun w hw h => by simpa [h] using baseBound w hw
  obtain ⟨D, hout, cheap⟩ := mix_plans W plus A C (mul_lt_mul_of_pos_left gap hS) same high low
  refine ⟨D, ?_, cheap⟩
  intro w hw u
  exact (hout w hw u).trans
    (Z.base_out hr plus buy p T (imp.first w hw) (imp.correct w hw) u)

/-- The §6 obstruction. Component samplers at a common scale contradict
the proposed lower bound for Z on any such promise. -/
theorem obstruction (positive : ∀ j, 0 < price j)
    (thinner : ∀ i, (Z.first false).mass (some i) < (Z.first true).mass (some i)) :
    ¬ Z.Lower hr W plus (S * Z.nominal hr c price true) := by
  intro lower
  have gap := Z.slack hr c price positive thinner
  obtain ⟨D, exactD, cheap⟩ := improve hr hs hS hq hq' noBot both imp gap
  obtain ⟨w, hw, expensive⟩ := lower D exactD
  exact (cheap w hw).not_le expensive

end Target

section Limits

/-- At r branches the ordinary labels can already exhaust every tag. -/
theorem exhausted (r : ℕ) :
    ∃ labels : Fin r → Option (Fin r), ¬ ∃ j, ∀ s, labels s ≠ some j :=
  ⟨some, fun ⟨j, avoid⟩ => avoid j rfl⟩

/-- Each continuation probes exactly the same address as the first tree.
Its post-probe random answer may depend on both the tag and the symbol. -/
def shared (a : Fin n) (coin : Fin r → σ → Law (Option Y))
    (rest : Fin r → Word n σ → Law Y) : Shop n r σ Y where
  buy := fun j => .ask a fun s => .draw (coin j s) Plan.done
  rest := rest

/-- A strict saving against the logical bill need not be a strict saving
against the cached original. Both plans here always read one address. -/
theorem cache_tie [Fintype σ] (hr : 0 < r) (hs : Fintype.card σ ≤ r - 1)
    (a : Fin n) (label : σ → Option (Fin r)) (coin : Fin r → σ → Law (Option Y))
    (rest : Fin r → Word n σ → Law Y) (w : Word n σ) (j : Fin r) (k : ℕ) :
    let P := shared a coin rest
    let t := Tree.node a (fun s => .leaf (label s))
    (P.original j t).cost w = 1 ∧ (P.preview hr hs j k t).cost w = 1 ∧
      (label (w a) ≠ none → P.bill t w j = 2) := by
  let P := shared a coin rest
  let f : σ → Tree n r σ := fun s => .leaf (label s)
  have ho : (P.original j (.node a f)).cost w = 1 := by
    simp only [Shop.original, Plan.cost, Plan.reads, f]
    cases label (w a) <;>
      simp [Shop.stage, P, shared, Plan.map, Plan.bind, Plan.reads]
  have hu : (P.rush j a f).cost w = 1 := by
    simp only [Shop.rush, P, shared, Plan.bind, Plan.cost, Plan.reads]
    refine ((coin j (w a)).congr (g := fun _ => 1) ?_).trans (Law.const _ _)
    intro y _
    cases y <;> cases h : label (w a) <;>
      simp [f, h, Plan.reads, Shop.after]
  have bill : label (w a) ≠ none → P.bill (.node a f) w j = 2 := by
    intro h
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h
    simp [Shop.bill, Tree.depth, Tree.result, f, hi, P, Shop.fee, shared, Plan.cost, Plan.reads]
    norm_num
  refine ⟨ho, ?_, bill⟩
  cases k with
  | zero =>
    rw [Shop.preview]
    split
    · exact hu
    · exact ho
  | succ k =>
    simp only [Shop.preview, Plan.cost, Plan.reads]
    cases label (w a) <;>
      simp [Shop.stage, shared, Plan.map, Plan.bind, Plan.reads]

end Limits

#print axioms missing_label
#print axioms exhausted
#print axioms cache_tie
#print axioms ratio_identity
#print axioms depth_gain
#print axioms no_better_depth
#print axioms Shop.preview_out
#print axioms Shop.hit_or_late
#print axioms Shop.saving_floor
#print axioms Shop.saving
#print axioms Shop.modified_lt
#print axioms slack_coin
#print axioms mix_plans
#print axioms Target.slack
#print axioms Target.improve
#print axioms Target.obstruction

end LastProbe
