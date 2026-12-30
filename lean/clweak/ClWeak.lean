import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Root peeling for binary reports

A query costs one. Fixed real coins and terminal reports cost zero.
The experiment is specified separately at every promised word.
-/

noncomputable section
open Finset
open scoped Classical
namespace ClWeak

abbrev Word (Q : Type) := Q → Bool

/-- A total sign function restricted to a promise meeting both sign classes. -/
structure Problem (Q : Type) where
  valid : Set (Word Q)
  sign : Word Q → Bool
  both : ∀ b, ∃ w ∈ valid, sign w = b

/-- A finite tree. A coin can occur anywhere, including before the first probe. -/
inductive Tree (Q Y : Type) where
  | answer (y : Y)
  | ask (q : Q) (next : Bool → Tree Q Y)
  | coin (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v = 1)
      (left right : Tree Q Y)

variable {Q Y : Type}

namespace Tree

def prob : Tree Q Y → Word Q → Y → ℝ
  | .answer z, _, y => if z = y then 1 else 0
  | .ask q k, w, y => (k (w q)).prob w y
  | .coin u v _ _ _ l r, w, y => u * l.prob w y + v * r.prob w y

def cost : Tree Q Y → Word Q → ℝ
  | .answer _, _ => 0
  | .ask q k, w => 1 + (k (w q)).cost w
  | .coin u v _ _ _ l r, w => u * l.cost w + v * r.cost w

/-- Total probability of reaching a first query, before seeing any bits. -/
def start : Tree Q Y → ℝ
  | .answer _ => 0
  | .ask _ _ => 1
  | .coin u v _ _ _ l r => u * l.start + v * r.start

/-- Unconditional probability of reporting y without a query. -/
def root : Tree Q Y → Y → ℝ
  | .answer z, y => if z = y then 1 else 0
  | .ask _ _, _ => 0
  | .coin u v _ _ _ l r, y => u * l.root y + v * r.root y

variable (t : Tree Q Y) (w : Word Q) (y : Y)

theorem prob_mem : 0 ≤ t.prob w y ∧ t.prob w y ≤ 1 := by
  induction t with
  | answer => simp only [prob]; split <;> simp
  | ask q _ ih => exact ih (w q)
  | coin u v hu hv h l r il ir =>
    simp only [prob]
    exact ⟨add_nonneg (mul_nonneg hu il.1) (mul_nonneg hv ir.1),
      (add_le_add (mul_le_mul_of_nonneg_left il.2 hu)
        (mul_le_mul_of_nonneg_left ir.2 hv)).trans (by simpa using h.le)⟩

theorem sum_prob [Fintype Y] : ∑ z, t.prob w z = 1 := by
  induction t with
  | answer => simp [prob]
  | ask q _ ih => exact ih (w q)
  | coin u v _ _ h l r il ir =>
    simp only [prob, sum_add_distrib, ← mul_sum, il, ir, mul_one, h]

theorem start_nonneg : 0 ≤ t.start := by
  induction t with
  | answer | ask => simp [start]
  | coin u v hu hv _ l r il ir => exact add_nonneg (mul_nonneg hu il) (mul_nonneg hv ir)

theorem start_le_cost : t.start ≤ t.cost w := by
  induction t with
  | answer => simp [start, cost]
  | ask q k ih =>
    exact le_add_of_nonneg_right ((k (w q)).start_nonneg.trans (ih (w q)))
  | coin u v hu hv _ l r il ir =>
    exact add_le_add (mul_le_mul_of_nonneg_left il hu) (mul_le_mul_of_nonneg_left ir hv)

theorem root_nonneg : 0 ≤ t.root y := by
  induction t with
  | answer => simp only [root]; split <;> simp
  | ask => simp [root]
  | coin u v hu hv _ l r il ir => exact add_nonneg (mul_nonneg hu il) (mul_nonneg hv ir)

theorem root_mass [Fintype Y] : (∑ z, t.root z) + t.start = 1 := by
  induction t with
  | answer | ask => simp [root, start]
  | coin u v hu hv h l r il ir =>
    simp only [root, start, sum_add_distrib, ← mul_sum]
    linear_combination u * il + v * ir + h

/-- The event "report y" is contained in "root report y" union "start". -/
theorem prob_le_root_add_start : t.prob w y ≤ t.root y + t.start := by
  induction t with
  | answer => simp [prob, root, start]
  | ask q k => simpa [prob, root, start] using ((k (w q)).prob_mem w y).2
  | coin u v hu hv _ l r il ir =>
    simp only [prob, root, start]
    linarith only [mul_le_mul_of_nonneg_left il hu, mul_le_mul_of_nonneg_left ir hv]


/-- Normalize two nonnegative masses. With zero total mass the returned tree
has no effect, so we may use the left tree even in that case. -/
theorem combine (l r : Tree Q Y) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ s : Tree Q Y,
      (∀ w y, (u + v) * s.prob w y = u * l.prob w y + v * r.prob w y) ∧
      (∀ w, (u + v) * s.cost w = u * l.cost w + v * r.cost w) := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have hv0 : v = 0 := by linarith
    have hu0 : u = 0 := by linarith
    exact ⟨l, by simp [hu0, hv0]⟩
  · have hs : u / (u+v) + v / (u+v) = 1 := by rw [← add_div, div_self h.ne']
    refine ⟨.coin _ _ (div_nonneg hu h.le) (div_nonneg hv h.le) hs l r, ?_, ?_⟩
    · intro w y
      rw [prob, mul_add, ← mul_assoc, mul_div_cancel₀ _ h.ne', ← mul_assoc,
        mul_div_cancel₀ _ h.ne']
    · intro w
      rw [cost, mul_add, ← mul_assoc, mul_div_cancel₀ _ h.ne', ← mul_assoc,
        mul_div_cancel₀ _ h.ne']

/-- Reweight the pre-query coins to realize the law conditional on starting.
The scaled statement covers subtrees with zero start probability as well. -/
theorem afterStart :
    ∃ s : Tree Q Y,
      (∀ w y, t.root y + t.start * s.prob w y = t.prob w y) ∧
      (∀ w, t.start * s.cost w = t.cost w) := by
  induction t with
  | answer z => exact ⟨.answer z, by simp [start, root, prob, cost]⟩
  | ask q k => exact ⟨.ask q k, by simp [start, root, prob, cost]⟩
  | coin u v hu hv _ l r il ir =>
    obtain ⟨a, ap, ac⟩ := il
    obtain ⟨b, bp, bc⟩ := ir
    obtain ⟨s, sp, sc⟩ := combine a b (mul_nonneg hu l.start_nonneg) (mul_nonneg hv r.start_nonneg)
    refine ⟨s, ?_, ?_⟩
    · intro w y
      rw [start, sp, root, prob]
      linear_combination u * ap w y + v * bp w y
    · intro w
      rw [start, sc, cost]
      linear_combination u * ac w + v * bc w

/-- Free drawing from a finite list of masses, using binary coins only. -/
theorem draw [Nonempty Y] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (A : Finset Y) :
    ∃ s : Tree Q Y,
      (∀ w y, (∑ z ∈ A, p z) * s.prob w y = if y ∈ A then p y else 0) ∧
      (∀ w, s.cost w = 0) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨.answer (Classical.arbitrary Y), by simp [cost]⟩
  | @insert z A hz ih =>
    obtain ⟨r, pr, cr⟩ := ih
    by_cases h : p z + ∑ i ∈ A, p i = 0
    · have h0 := sum_nonneg (s := A) (fun i _ => hp i)
      have pz : p z = 0 := by linarith [hp z]
      refine ⟨r, ?_, cr⟩
      intro w y
      rw [sum_insert hz, pz, zero_add, pr]
      by_cases he : y = z
      · simp [he, pz, hz]
      · simp [he]
    · obtain ⟨s, sp, sc⟩ := combine (.answer z) r (hp z) (sum_nonneg fun i _ => hp i)
      refine ⟨s, ?_, ?_⟩
      · intro w y
        rw [sum_insert hz, sp, pr, prob]
        by_cases he : y = z
        · simp [he, hz]
        · simp [he, Ne.symm he]
      · intro w
        exact (mul_eq_zero.mp (by simpa [cost, cr] using sc w :
          (p z + ∑ i ∈ A, p i) * s.cost w = 0)).resolve_left h

/-- Reassemble arbitrary root masses with an existing continuation. -/
theorem attach [Fintype Y] [Nonempty Y] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y)
    {m : ℝ} (hm : 0 ≤ m) :
    ∃ s : Tree Q Y,
      (∀ w y, ((∑ z, p z) + m) * s.prob w y = p y + m * t.prob w y) ∧
      (∀ w, ((∑ z, p z) + m) * s.cost w = m * t.cost w) := by
  obtain ⟨l, lp, lc⟩ := draw (Q := Q) p hp univ
  obtain ⟨s, sp, sc⟩ := combine l t (sum_nonneg fun i _ => hp i) hm
  exact ⟨s, fun w y => by rw [sp, lp, if_pos (mem_univ y)], fun w => by simpa [lc] using sc w⟩


/-- Remove an arbitrary submeasure of the no-query reports. The very same
retained mass scales every word's cost, even off the promise. -/
theorem peel [Fintype Y] [Nonempty Y] (r : Y → ℝ) (hr : ∀ y, r y ≤ t.root y)
    (hr0 : ∀ y, 0 ≤ r y) :
    ∃ s : Tree Q Y,
      (∀ w y, (1 - ∑ z, r z) * s.prob w y = t.prob w y - r y) ∧
      (∀ w, (1 - ∑ z, r z) * s.cost w = t.cost w) ∧
      0 ≤ 1 - ∑ z, r z ∧ 1 - ∑ z, r z ≤ 1 := by
  obtain ⟨b, bp, bc⟩ := t.afterStart
  let p := fun z => t.root z - r z
  have hp : ∀ z, 0 ≤ p z := fun z => sub_nonneg.mpr (hr z)
  have he : (∑ z, p z) + t.start = 1 - ∑ z, r z := by
    dsimp [p]
    rw [sum_sub_distrib]
    linarith only [t.root_mass]
  obtain ⟨s, sp, sc⟩ := b.attach p hp t.start_nonneg
  refine ⟨s, ?_, ?_, he ▸ add_nonneg (sum_nonneg fun i _ => hp i) t.start_nonneg,
    sub_le_self _ (sum_nonneg fun i _ => hr0 i)⟩
  · intro w y
    rw [← he, sp, ← bp]
    dsimp [p]
    ring
  · intro w
    rw [← he, sc, bc]

end Tree

/-- A real two-row binary channel. -/
def binary (x : ℝ) (b y : Bool) : ℝ :=
  if b = y then (1+x)/2 else (1-x)/2

theorem binary_tv {x : ℝ} (hx : 0 ≤ x) :
    (∑ y, |binary x true y - binary x false y|) / 2 = x := by
  rw [Fintype.sum_bool]
  have hp : binary x true true - binary x false true = x := by simp [binary]; ring
  have hn : binary x true false - binary x false false = -x := by simp [binary]; ring
  rw [hp, hn, abs_neg, abs_of_nonneg hx]
  ring

/-- The signed output mean equals the required margin relative to the
correct sign. Normalization of the tree's row supplies the other equation. -/
theorem binary_iff_mean (t : Tree Q Bool) (w : Word Q) (b : Bool) (x : ℝ) :
    (∀ y, t.prob w y = binary x b y) ↔ t.prob w b - t.prob w (!b) = x := by
  have h := t.sum_prob w
  rw [Fintype.sum_bool] at h
  constructor
  · intro e
    rw [e, e]
    cases b <;> simp [binary] <;> ring
  · intro he y
    cases b <;> cases y <;> simp [binary] at he ⊢ <;> linarith

theorem binary_affine (x a : ℝ) (ha : a ≠ 0) (b y : Bool) :
    binary x b y = (1 - x/a)/2 + x/a * binary a b y := by
  unfold binary
  split <;> field_simp <;> ring

namespace Problem
variable (F : Problem Q)

/-- A budget is an upper bound on every word's expected probe count. -/
def Feasible (K : Bool → Y → ℝ) (c : ℝ) : Prop :=
  ∃ t : Tree Q Y, (∀ w ∈ F.valid, ∀ y, t.prob w y = K (F.sign w) y) ∧
    ∀ w ∈ F.valid, t.cost w ≤ c

def C (K : Bool → Y → ℝ) : ℝ := sInf {c | F.Feasible K c}

def L (x : ℝ) := F.C (binary x) / x

def R := F.C (binary 1)

def radius := 1 / (2 * F.R - 1)

theorem price_le {K : Bool → Y → ℝ} {c : ℝ} (h : F.Feasible K c) :
    F.C K ≤ c := by
  refine csInf_le (s := {b | F.Feasible K b}) ?_ h
  obtain ⟨w, hw, _⟩ := F.both true
  refine ⟨0, ?_⟩
  rintro b ⟨t, _, hc⟩
  exact t.start_nonneg.trans ((t.start_le_cost w).trans (hc w hw))

theorem le_price {K : Bool → Y → ℝ} {c : ℝ} (h : ∃ b, F.Feasible K b)
    (hb : ∀ b, F.Feasible K b → c ≤ b) : c ≤ F.C K :=
  le_csInf h (fun b h' => hb b h')

/-- Each letter uses its own favorable word, but the mass on the left
is a single pre-query quantity common to all words. -/
theorem favorable {t : Tree Q Bool} {x : ℝ}
    (ht : ∀ w ∈ F.valid, ∀ y, t.prob w y = binary x (F.sign w) y) (y : Bool) :
    (1 + x)/2 - t.start ≤ t.root y := by
  obtain ⟨w, hw, hs⟩ := F.both y
  have h := t.prob_le_root_add_start w y
  rw [ht w hw, hs, binary, if_pos rfl] at h
  exact sub_le_iff_le_add.mpr h

theorem unavoidable_start {t : Tree Q Bool} {x : ℝ}
    (ht : ∀ w ∈ F.valid, ∀ y, t.prob w y = binary x (F.sign w) y) :
    x ≤ t.start := by
  have h := t.root_mass
  rw [Fintype.sum_bool] at h
  linarith only [h, F.favorable ht true, F.favorable ht false]


/-- Probe a finite set of coordinates, filling the others from a fixed word. -/
theorem probeSet (A : Finset Q) (base : Word Q) :
    ∃ t : Tree Q Bool,
      (∀ w y, t.prob w y =
        binary 1 (F.sign (fun i => if i ∈ A then w i else base i)) y) ∧
      ∀ w, t.cost w = A.card := by
  induction A using Finset.induction_on generalizing base with
  | empty =>
    refine ⟨.answer (F.sign base), ?_, by simp [Tree.cost]⟩
    intro w y
    simp [Tree.prob, binary]
    split <;> norm_num
  | @insert q A hq ih =>
    have h := fun b => ih (fun i => if i = q then b else base i)
    choose k hk ck using h
    refine ⟨.ask q k, ?_, ?_⟩
    · intro w y
      rw [Tree.prob, hk]
      have he : (fun i => if i ∈ A then w i else if i = q then w q else base i) =
          (fun i => if i ∈ insert q A then w i else base i) := by
        funext i
        by_cases hi : i = q
        · simp [hi]
        · simp [hi]
      rw [he]
    · intro w
      rw [Tree.cost, ck, card_insert_of_not_mem hq, Nat.cast_add, Nat.cast_one, add_comm]

/-- Weakening is an independent root coin. -/
theorem weaken {a x c : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (ha : 0 < a)
    (h : F.Feasible (binary a) c) : F.Feasible (binary x) (x/a*c) := by
  obtain ⟨t, ht, hc⟩ := h
  have hq := div_nonneg hx ha.le
  have hr : 0 ≤ (1-x/a)/2 := div_nonneg (sub_nonneg.mpr ((div_le_one ha).mpr hxa)) (by norm_num)
  obtain ⟨s, sp, sc⟩ := t.attach (fun _ => (1-x/a)/2) (fun _ => hr) hq
  have hsum : (∑ _ : Bool, (1-x/a)/2) + x/a = 1 := by rw [Fintype.sum_bool]; ring
  rw [hsum] at sp sc
  refine ⟨s, ?_, ?_⟩
  · intro w hw y
    rw [← one_mul (s.prob w y), sp, ht w hw, binary_affine x a ha.ne']
  · intro w hw
    rw [← one_mul (s.cost w), sc]
    exact mul_le_mul_of_nonneg_left (hc w hw) hq

variable [Fintype Q]

theorem feasible_binary {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∃ b, F.Feasible (binary x) b := by
  obtain ⟨t, ht, hc⟩ := F.probeSet univ (fun _ => false)
  refine ⟨_, F.weaken hx hu one_pos (c := (univ : Finset Q).card) ⟨t, ?_, ?_⟩⟩
  · intro w _ y
    simpa using ht w y
  · exact fun w _ => (hc w).le

theorem binary_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : x ≤ F.C (binary x) := by
  apply F.le_price (F.feasible_binary hx hu)
  rintro c ⟨t, ht, hc⟩
  obtain ⟨w, hw, _⟩ := F.both true
  exact (F.unavoidable_start ht).trans ((t.start_le_cost w).trans (hc w hw))

theorem one_le_R : 1 ≤ F.R := F.binary_lower zero_le_one le_rfl

theorem radius_pos : 0 < F.radius :=
  one_div_pos.mpr (by linarith [F.one_le_R])

theorem radius_le_one : F.radius ≤ 1 :=
  (div_le_one (by linarith [F.one_le_R] : 0 < 2 * F.R - 1)).mpr (by linarith [F.one_le_R])

theorem mono_L {x a : ℝ} (hx : 0 < x) (hxa : x ≤ a) (ha : a ≤ 1) :
    F.L x ≤ F.L a := by
  have ha0 := hx.trans_le hxa
  apply (le_div_iff ha0).mpr
  apply F.le_price (F.feasible_binary ha0.le ha)
  intro c hc
  have h := F.price_le (F.weaken hx.le hxa ha0 hc)
  unfold L
  rw [div_mul_eq_mul_div, div_le_iff hx]
  rw [div_mul_eq_mul_div, le_div_iff ha0] at h
  simpa only [mul_comm x c] using h

theorem L_le_R {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : F.L x ≤ F.R := by
  simpa [L, R] using F.mono_L hx hu le_rfl


/-- The two no-query leaf bounds are simultaneous. The start constraint
follows from even one word's cost bound, with no averaging over the promise. -/
theorem root_floor {t : Tree Q Bool} {x : ℝ}
    (ht : ∀ w ∈ F.valid, ∀ y, t.prob w y = binary x (F.sign w) y)
    (hs : t.start ≤ F.R * x) (y : Bool) :
    (1 - x / F.radius)/2 ≤ t.root y := by
  rw [radius, div_div_eq_mul_div, div_one]
  linarith only [F.favorable ht y, hs]

/-- Keep probability x/a. All conditional word costs are exactly rescaled.
The residual tree may still have no-query leaves. -/
theorem peel_binary {t : Tree Q Bool} {x : ℝ} (hx : 0 < x) (hu : x ≤ F.radius)
    (ht : ∀ w ∈ F.valid, ∀ y, t.prob w y = binary x (F.sign w) y)
    (hs : t.start ≤ F.R * x) :
    ∃ s : Tree Q Bool,
      (∀ w ∈ F.valid, ∀ y, s.prob w y = binary F.radius (F.sign w) y) ∧
      (∀ w, s.cost w = t.cost w / (x / F.radius)) ∧
      (∀ w, s.cost w / F.radius = t.cost w / x) := by
  have ha := F.radius_pos
  have hq := div_pos hx ha
  have hr := F.root_floor ht hs
  have h0 : 0 ≤ (1 - x / F.radius)/2 :=
    div_nonneg (sub_nonneg.mpr ((div_le_one ha).mpr hu)) (by norm_num)
  obtain ⟨s, sp, sc, _⟩ := t.peel (fun _ => (1 - x / F.radius)/2) hr (fun _ => h0)
  have hm : 1 - (∑ _ : Bool, (1 - x / F.radius)/2) = x / F.radius := by
    rw [Fintype.sum_bool]; ring
  rw [hm] at sp sc
  have hc (w) : s.cost w = t.cost w / (x / F.radius) :=
    (eq_div_iff hq.ne').mpr (by rw [mul_comm, sc])
  refine ⟨s, ?_, hc, ?_⟩
  · intro w hw y
    apply mul_left_cancel₀ hq.ne'
    rw [sp, ht w hw, binary_affine x F.radius ha.ne', add_sub_cancel_left]
  · intro w
    rw [hc, div_div_eq_mul_div]
    field_simp
    ring

/-- No minimizer hypothesis. A budget above Rx already dominates L(a).
Every cheaper witness can be peeled before taking the infimum. -/
theorem binary_plateau {x : ℝ} (hx : 0 < x) (hu : x ≤ F.radius) :
    F.L x = F.L F.radius := by
  have ha := F.radius_pos
  refine le_antisymm (F.mono_L hx hu F.radius_le_one) ?_
  apply (le_div_iff hx).mpr
  apply F.le_price (F.feasible_binary hx.le (hu.trans F.radius_le_one))
  rintro c ⟨t, ht, hc⟩
  rcases le_total (F.R * x) c with hexp | hcheap
  · exact (mul_le_mul_of_nonneg_right (F.L_le_R ha F.radius_le_one) hx.le).trans hexp
  obtain ⟨w, hw, _⟩ := F.both true
  have hs := (t.start_le_cost w).trans ((hc w hw).trans hcheap)
  obtain ⟨s, sp, _, sc⟩ := F.peel_binary hx hu ht hs
  apply (le_div_iff hx).mp
  apply (div_le_iff ha).mpr
  apply F.price_le
  exact ⟨s, sp, fun z hz => (div_le_iff ha).mp
    ((sc z).le.trans (div_le_div_of_nonneg_right (hc z hz) hx.le))⟩


/-- Exact rows alone do not imply the root bound. Prefix a redundant
probe to a feasible tree at any interior positive margin. -/
theorem uncapped_counterexample {x : ℝ} (hx : 0 < x) (hu : x < F.radius) :
    ∃ t : Tree Q Bool,
      (∀ w ∈ F.valid, ∀ y, t.prob w y = binary x (F.sign w) y) ∧
      t.start = 1 ∧ F.R * x < t.start ∧
      ∀ y, t.root y = 0 ∧ t.root y < (1 - x / F.radius)/2 := by
  have hq : Nonempty Q := by
    by_contra hn
    obtain ⟨w, _, hw⟩ := F.both true
    obtain ⟨z, _, hz⟩ := F.both false
    have he : w = z := by funext i; exact False.elim (hn ⟨i⟩)
    rw [he, hz] at hw
    contradiction
  obtain ⟨q⟩ := hq
  have hx1 := hu.trans_le F.radius_le_one
  obtain ⟨_, t, ht, _⟩ := F.feasible_binary hx.le hx1.le
  refine ⟨.ask q (fun _ => t), ht, rfl, ?_, ?_⟩
  · have hd : 0 < 2 * F.R - 1 := by linarith [F.one_le_R]
    rw [radius, lt_div_iff hd] at hu
    rw [Tree.start]
    linarith only [hu, hx1]
  · intro y
    exact ⟨rfl, div_pos (sub_pos.mpr ((div_lt_one F.radius_pos).mpr hu)) (by norm_num)⟩

/-- Finite positive margins have this infimum. This definition of the level
does not identify it with the price of an uninformative channel. -/
def weak := sInf {l | ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ F.L x = l}

theorem level_le {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) : F.L F.radius ≤ F.L x := by
  rcases le_total x F.radius with h | h
  · exact (F.binary_plateau hx h).ge
  · exact F.mono_L F.radius_pos h hu

theorem weak_eq : F.weak = F.L F.radius := by
  apply le_antisymm
  · refine csInf_le (s := {l | ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ F.L x = l}) ?_
      ⟨F.radius, F.radius_pos, F.radius_le_one, rfl⟩
    refine ⟨F.L F.radius, ?_⟩
    rintro l ⟨x, hx, hu, rfl⟩
    exact F.level_le hx hu
  · apply le_csInf
    · exact ⟨_, F.radius, F.radius_pos, F.radius_le_one, rfl⟩
    · rintro l ⟨x, hx, hu, rfl⟩
      exact F.level_le hx hu

end Problem

#print axioms Tree.peel
#print axioms Problem.root_floor
#print axioms Problem.peel_binary
#print axioms Problem.binary_plateau
#print axioms Problem.weak_eq
#print axioms Problem.uncapped_counterexample


/-! ## Finite experiments and the radius estimate

Pair the two sides only by their total variation masses. The supported
portion uses the binary plateau, and a reveal pays for the residue.
No comparison theorem or limiting experiment enters the construction.
-/

namespace Tree

variable {Z : Type}

/-- Replace each terminal report by a new tree. -/
def bind (k : Y → Tree Q Z) : Tree Q Y → Tree Q Z
  | .answer y => k y
  | .ask q n => .ask q (fun b => bind k (n b))
  | .coin u v hu hv h l r => .coin u v hu hv h (bind k l) (bind k r)

theorem prob_bind [Fintype Y] (t : Tree Q Y) (k : Y → Tree Q Z) (w : Word Q) (z : Z) :
    (t.bind k).prob w z = ∑ y, t.prob w y * (k y).prob w z := by
  induction t with
  | answer => simp [bind, prob, ite_mul]
  | ask q _ ih => exact ih (w q)
  | coin u v _ _ _ l r il ir =>
    simp only [bind, prob, il, ir, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem cost_bind (t : Tree Q Y) (k : Y → Tree Q Z) (hk : ∀ y w, (k y).cost w = 0)
    (w : Word Q) : (t.bind k).cost w = t.cost w := by
  induction t with
  | answer y => exact hk y w
  | ask q _ ih => rw [bind, cost, cost, ih]
  | coin u v _ _ _ l r il ir => rw [bind, cost, cost, il, ir]

end Tree

/-- The finite signed posterior table. Indices can be padded by zero mass.
A zero magnitude contributes no normalized variation. -/
structure Table (I : Type) [Fintype I] where
  p : Bool × I → ℝ
  mag : Bool × I → ℝ
  hp : ∀ y, 0 ≤ p y
  hm : ∀ y, 0 ≤ mag y
  hu : ∀ y, mag y ≤ 1
  total : ∑ y, p y = 1
  v : ℝ
  hv : 0 < v
  balance : ∀ b, ∑ i, p (b,i) * mag (b,i) = v/2

variable {I : Type} [Fintype I]

def signed (s b : Bool) (r : ℝ) : ℝ := if s = b then r else -r

namespace Table
variable (E : Table I)

def d (y : Bool × I) := E.p y * E.mag y

def row (s : Bool) (y : Bool × I) := E.p y + signed s y.1 (E.d y)

/-- For a point target at zero, mean magnitude under normalized variation. -/
def distZero := (∑ y, E.d y * E.mag y) / E.v

theorem d_nonneg (y) : 0 ≤ E.d y := mul_nonneg (E.hp y) (E.hm y)

theorem d_le (y) : E.d y ≤ E.p y := mul_le_of_le_one_right (E.hp y) (E.hu y)

theorem posterior_rows (s y) :
    E.row s y = E.p y * (1 + signed s y.1 (E.mag y)) := by
  unfold row d signed
  split <;> ring

/-- The two conditional laws on magnitude indices. -/
def variationLaw (b : Bool) (i : I) := 2 * E.d (b,i) / E.v

theorem law_nonneg (b i) : 0 ≤ E.variationLaw b i :=
  div_nonneg (mul_nonneg (by norm_num) (E.d_nonneg _)) E.hv.le

theorem law_sum (b) : ∑ i, E.variationLaw b i = 1 := by
  simp only [variationLaw, d, ← sum_div, ← mul_sum, E.balance]
  field_simp [E.hv.ne']

/-- Transport to a point charges each atom exactly its own magnitude. -/
theorem distZero_eq :
    E.distZero = (∑ b, ∑ i, E.variationLaw b i * E.mag (b,i)) / 2 := by
  unfold distZero variationLaw
  rw [Fintype.sum_prod_type]
  simp only [div_mul_eq_mul_div, mul_assoc, ← sum_div, ← mul_sum]
  ring

theorem d_total : ∑ y, E.d y = E.v := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [d, E.balance, add_halves]

theorem v_le_one : E.v ≤ 1 := by
  rw [← E.d_total, ← E.total]
  exact sum_le_sum (fun y _ => E.d_le y)

theorem row_nonneg (s y) : 0 ≤ E.row s y := by
  unfold row signed
  split
  · exact add_nonneg (E.hp y) (E.d_nonneg y)
  · exact sub_nonneg.mpr (E.d_le y)

theorem group_row (s b) : ∑ i, E.row s (b,i) =
    (∑ i, E.p (b,i)) + signed s b (E.v/2) := by
  by_cases h : s = b <;>
    simp [row, signed, d, h, sum_add_distrib, E.balance]

theorem row_sum (s) : ∑ y, E.row s y = 1 := by
  have h := E.total
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at h ⊢
  rw [E.group_row, E.group_row]
  cases s <;> simp [signed] <;> linarith

theorem variation : (∑ y, |E.row true y - E.row false y|) / 2 = E.v := by
  have h (y) : |E.row true y - E.row false y| = 2 * E.d y := by
    have h' := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (E.d_nonneg y)
    rcases y with ⟨b, i⟩
    cases b
    · rw [show E.row true (false,i) - E.row false (false,i) = -(2 * E.d (false,i)) by
        simp [row, signed]; ring, abs_neg, abs_of_nonneg h']
    · rw [show E.row true (true,i) - E.row false (true,i) = 2 * E.d (true,i) by
        simp [row, signed]; ring, abs_of_nonneg h']
  simp_rw [h]
  rw [← mul_sum, E.d_total]
  ring

end Table


namespace Problem

variable (F : Problem Q) (E : Table I)

/-- Merge by side, then spend the other half of a free coin canceling
the possibly unequal fair group masses. The margin is exactly v/2. -/
theorem center {c : ℝ} (h : F.Feasible E.row c) :
    F.Feasible (binary (E.v/2)) (c/2) := by
  obtain ⟨t, ht, hc⟩ := h
  let k := fun y : Bool × I => (Tree.answer y.1 : Tree Q Bool)
  let u := t.bind k
  let m := fun b => ∑ i, E.p (b,i)
  have hm : m true + m false = 1 := by
    simpa only [m, Fintype.sum_prod_type, Fintype.sum_bool] using E.total
  have hm0 (b) : 0 ≤ m b := sum_nonneg (fun _ _ => E.hp _)
  let r := fun b => (1 - m b) / 2
  have hr (b) : 0 ≤ r b := by
    dsimp [r]
    cases b <;> linarith only [hm, hm0 true, hm0 false]
  have hr1 : (∑ b, r b) + 1/2 = 1 := by
    rw [Fintype.sum_bool]
    dsimp [r]
    linarith
  have hu (w) (hw : w ∈ F.valid) (b) :
      u.prob w b = m b + signed (F.sign w) b (E.v/2) := by
    rw [← show ∑ i, E.row (F.sign w) (b,i) = m b + signed (F.sign w) b (E.v/2)
      from E.group_row _ _]
    dsimp [u]
    rw [Tree.prob_bind, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp [k, Tree.prob, ht w hw]
  obtain ⟨s, sp, sc⟩ := u.attach r hr (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [hr1] at sp sc
  refine ⟨s, ?_, ?_⟩
  · intro w hw b
    rw [← one_mul (s.prob w b), sp, hu w hw]
    dsimp [r, binary, signed]
    split <;> ring
  · intro w hw
    have hcost : u.cost w = t.cost w := t.cost_bind k (by simp [k, Tree.cost]) w
    rw [← one_mul (s.cost w), sc, hcost]
    linarith [hc w hw]

variable [Nonempty I]

/-- Redistribute each binary report over one side with prescribed
variation masses u. A zero side total needs no conditional distribution. -/
theorem route {x b m : ℝ} (hx : 0 < x) (h : F.Feasible (binary x) b)
    (u : Bool × I → ℝ) (hu : ∀ y, 0 ≤ u y)
    (hs : ∀ c, ∑ i, u (c,i) = m/2) :
    ∃ s : Tree Q (Bool × I),
      (∀ w ∈ F.valid, ∀ y, m/x * s.prob w y =
        u y / x + signed (F.sign w) y.1 (u y)) ∧
      ∀ w ∈ F.valid, m/x * s.cost w ≤ m/x * b := by
  obtain ⟨t, ht, hc⟩ := h
  let r := fun (c : Bool) (y : Bool × I) => if c = y.1 then 2 * u y else 0
  have hr (c y) : 0 ≤ r c y := by
    dsimp [r]
    split
    · exact mul_nonneg (by norm_num) (hu y)
    · exact le_rfl
  have rt (c) : ∑ y, r c y = m := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases c <;> simp [r, ← mul_sum, hs] <;> ring
  have hdraw (c) := Tree.draw (Q := Q) (r c) (hr c) univ
  choose k pk ck using hdraw
  have kp (c w y) : m * (k c).prob w y = r c y := by
    simpa only [rt, mem_univ, if_true] using pk c w y
  refine ⟨t.bind k, ?_, ?_⟩
  · intro w hw y
    rw [Tree.prob_bind, Fintype.sum_bool, div_mul_eq_mul_div, mul_add,
      mul_left_comm m, kp, mul_left_comm m, kp, ht w hw, ht w hw]
    rcases y with ⟨c,i⟩
    cases c <;> cases F.sign w <;> simp [r, binary, signed] <;> field_simp <;> ring
  · intro w hw
    rw [Tree.cost_bind t k ck]
    have hm : 0 ≤ m := (rt true) ▸ sum_nonneg fun y _ => hr true y
    exact mul_le_mul_of_nonneg_left (hc w hw) (div_nonneg hm hx.le)

end Problem


namespace Table

variable (E : Table I) (a : ℝ)

/-- Keep equal amounts of variation at small magnitudes on the two sides. -/
def inside (y) := if E.mag y ≤ a then E.d y else 0

def available (b : Bool) := ∑ i, E.inside a (b,i)

def matched := min (E.available a true) (E.available a false)

def used (y : Bool × I) := E.inside a y * (E.matched a / E.available a y.1)

theorem inside_bounds (y) : 0 ≤ E.inside a y ∧ E.inside a y ≤ E.d y := by
  unfold inside
  split
  · exact ⟨E.d_nonneg y, le_rfl⟩
  · exact ⟨le_rfl, E.d_nonneg y⟩

theorem available_bounds (b) : 0 ≤ E.available a b ∧ E.available a b ≤ E.v/2 :=
  ⟨sum_nonneg fun i _ => (E.inside_bounds a (b,i)).1,
    (sum_le_sum fun i _ => (E.inside_bounds a (b,i)).2).trans (E.balance b).le⟩

theorem matched_nonneg : 0 ≤ E.matched a :=
  le_min (E.available_bounds a true).1 (E.available_bounds a false).1

theorem matched_le (b) : E.matched a ≤ E.available a b := by
  cases b
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem used_bounds (y) : 0 ≤ E.used a y ∧ E.used a y ≤ E.d y := by
  have h := (E.available_bounds a y.1).1
  have hf : E.matched a / E.available a y.1 ≤ 1 := by
    rcases h.eq_or_lt with hz | hp
    · simp [← hz]
    · exact (div_le_one hp).mpr (E.matched_le a _)
  exact ⟨mul_nonneg (E.inside_bounds a y).1 (div_nonneg (E.matched_nonneg a) h),
    (mul_le_of_le_one_right (E.inside_bounds a y).1 hf).trans (E.inside_bounds a y).2⟩

theorem used_sum (b) : ∑ i, E.used a (b,i) = E.matched a := by
  simp only [used, ← sum_mul]
  change E.available a b * (E.matched a / E.available a b) = E.matched a
  rcases (E.available_bounds a b).1.eq_or_lt with hz | hp
  · have hm := le_antisymm ((E.matched_le a b).trans hz.ge) (E.matched_nonneg a)
    simp [hm]
  · exact mul_div_cancel₀ _ hp.ne'

/-- The assigned weak and reveal probabilities fit inside each letter's
fair mass. This is necessary for the unused mass to be a free report. -/
theorem fits (ha : 0 < a) (hu : a ≤ 1) (y) :
    E.used a y / a + (E.d y - E.used a y) ≤ E.p y := by
  by_cases h : E.mag y ≤ a
  · have hd : E.d y / a ≤ E.p y :=
      (div_le_iff ha).mpr (mul_le_mul_of_nonneg_left h (E.hp y))
    have hd' := sub_nonneg.mpr (E.used_bounds a y).2
    have hu' : E.d y - E.used a y ≤ (E.d y - E.used a y) / a :=
      (le_div_iff ha).mpr (mul_le_of_le_one_right hd' hu)
    rw [sub_div] at hu'
    linarith only [hu', hd]
  · simpa [used, inside, h] using E.d_le y

theorem all_matched (h : ∀ y, E.p y ≠ 0 → E.mag y ≤ a) :
    E.matched a = E.v/2 := by
  have he (y) : E.inside a y = E.d y := by
    by_cases h0 : E.p y = 0
    · simp [inside, d, h0]
    · exact if_pos (h y h0)
  simp only [matched, available, he, d, E.balance, min_self]

/-- A finite Markov bound. Only the worse side needs to be paid for.
The factor two converts its variation to a shared two-sided budget. -/
theorem unmatched_bound (ha : 0 < a) :
    E.v - 2 * E.matched a ≤ 2 * (∑ y, E.d y * E.mag y) / a := by
  have hpoint (y) : (E.d y - E.inside a y) * a ≤ E.d y * E.mag y := by
    unfold inside
    split
    · rw [sub_self, zero_mul]
      exact mul_nonneg (E.d_nonneg y) (E.hm y)
    · rename_i h
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (E.d_nonneg y)
  have hsum := sum_le_sum (s := univ) (fun y _ => hpoint y)
  rw [← sum_mul, sum_sub_distrib, E.d_total,
    Fintype.sum_prod_type] at hsum
  have ht := (E.available_bounds a true).2
  have hf := (E.available_bounds a false).2
  have hsmall : E.v - 2 * E.matched a ≤
      2 * (E.v - (E.available a true + E.available a false)) := by
    unfold matched
    rcases le_total (E.available a true) (E.available a false) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  apply (le_div_iff ha).mpr
  apply (mul_le_mul_of_nonneg_right hsmall ha.le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fintype.sum_bool] at hsum
  exact hsum

end Table


namespace Problem

variable (F : Problem Q) (E : Table I) [Nonempty I]

/-- Allocation theorem. Use a binary tree for matched variation m, a
reveal for v-m, and no probes for the remaining fair mass. -/
theorem allocate {a b r m : ℝ} (ha : 0 < a)
    (hb : F.Feasible (binary a) b) (hr : F.Feasible (binary 1) r)
    (u : Bool × I → ℝ) (hu : ∀ y, 0 ≤ u y ∧ u y ≤ E.d y)
    (hs : ∀ z, ∑ i, u (z,i) = m/2)
    (hfit : ∀ y, u y/a + (E.d y - u y) ≤ E.p y) :
    F.Feasible E.row (m/a*b + (E.v-m)*r) := by
  let z := fun y => E.d y - u y
  have hz (y) : 0 ≤ z y := sub_nonneg.mpr (hu y).2
  have hzs (c) : ∑ i, z (c,i) = (E.v-m)/2 := by
    dsimp [z, Table.d]
    rw [sum_sub_distrib, E.balance, hs, sub_div]
  obtain ⟨l, lp, lc⟩ := F.route ha hb u (fun y => (hu y).1) hs
  obtain ⟨t, tp, tc⟩ := F.route one_pos hr z hz hzs
  simp only [div_one] at tp tc
  have hm : 0 ≤ m := by
    have h := sum_nonneg (s := univ) (fun i _ => (hu (true,i)).1)
    rw [hs] at h
    linarith
  have hz0 : 0 ≤ E.v - m := by
    have h := sum_nonneg (s := univ) (fun i _ => hz (true,i))
    rw [hzs] at h
    linarith
  have hleft := div_nonneg hm ha.le
  obtain ⟨g, gp, gc⟩ := Tree.combine l t hleft hz0
  let root := fun y => E.p y - (u y/a + z y)
  have hroot (y) : 0 ≤ root y := sub_nonneg.mpr (hfit y)
  obtain ⟨s, sp, sc⟩ := g.attach root hroot (add_nonneg hleft hz0)
  have hu1 : ∑ y, u y = m := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, hs, hs, add_halves]
  have hz1 : ∑ y, z y = E.v - m := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, hzs, hzs, add_halves]
  have hsum : (∑ y, root y) + (m/a + (E.v-m)) = 1 := by
    dsimp [root]
    rw [sum_sub_distrib, E.total, sum_add_distrib, ← sum_div, hu1, hz1]
    ring
  rw [hsum] at sp sc
  refine ⟨s, ?_, ?_⟩
  · intro w hw y
    rw [← one_mul (s.prob w y), sp, gp, lp w hw, tp w hw]
    dsimp [root, z, signed, Table.row]
    split <;> ring
  · intro w hw
    rw [← one_mul (s.cost w), sc, gc]
    exact add_le_add (lc w hw) (tc w hw)

/-- A linear budget inequality descends to an infimum without assuming
that the infimum is attained. -/
theorem at_price {K : Bool → Y → ℝ} (h : ∃ b, F.Feasible K b)
    {c k t : ℝ} (hk : 0 ≤ k) (hc : ∀ b, F.Feasible K b → c ≤ k*b + t) :
    c ≤ k * F.C K + t := by
  rcases hk.eq_or_lt with h0 | hp
  · obtain ⟨b, hb⟩ := h
    simpa [← h0] using hc b hb
  apply sub_le_iff_le_add.mp
  rw [mul_comm, ← div_le_iff hp]
  exact F.le_price h (fun b hb => (div_le_iff hp).mpr (by
    rw [mul_comm]
    exact sub_le_iff_le_add.mpr (hc b hb)))

variable [Fintype Q]

theorem split_budget {a b r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : F.Feasible (binary a) b) (hr : F.Feasible (binary 1) r) :
    F.Feasible E.row (2 * E.matched a / a * b + (E.v - 2 * E.matched a) * r) :=
  F.allocate E ha hb hr (E.used a) (E.used_bounds a)
    (fun z => by rw [E.used_sum]; ring) (E.fits a ha ha1)

theorem feasible_table : ∃ b, F.Feasible E.row b := by
  obtain ⟨r, hr⟩ := F.feasible_binary zero_le_one le_rfl
  exact ⟨_, F.split_budget E one_pos le_rfl hr hr⟩

theorem table_lower : F.weak ≤ F.C E.row / E.v := by
  rw [F.weak_eq, le_div_iff E.hv]
  apply F.le_price (F.feasible_table E)
  intro b hb
  have hp : 0 < E.v/2 := by linarith [E.hv]
  have h := F.level_le hp (by linarith [E.v_le_one])
  have h' := (le_div_iff hp).mp h
  linarith only [h', F.price_le (F.center E hb)]

theorem table_upper {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    F.C E.row ≤ 2 * E.matched a * F.L a + (E.v - 2 * E.matched a) * F.R := by
  have hm : 2 * E.matched a ≤ E.v := by
    linarith only [(E.matched_le a true).trans (E.available_bounds a true).2]
  rw [L, ← mul_div_assoc, ← div_mul_eq_mul_div]
  apply F.at_price (F.feasible_binary ha.le ha1)
    (div_nonneg (mul_nonneg (by norm_num) (E.matched_nonneg a)) ha.le)
  intro b hb
  rw [add_comm]
  apply F.at_price (F.feasible_binary zero_le_one le_rfl) (sub_nonneg.mpr hm)
  intro r hr
  rw [add_comm]
  exact F.price_le (F.split_budget E ha ha1 hb hr)


/-- The whole finite square, including arbitrary independent erasures. -/
theorem finite_plateau (h : ∀ y, E.p y ≠ 0 → E.mag y ≤ F.radius) :
    F.C E.row / E.v = F.weak := by
  refine le_antisymm ((div_le_iff E.hv).mpr ?_) (F.table_lower E)
  have ht := F.table_upper E F.radius_pos F.radius_le_one
  rw [E.all_matched _ h, ← F.weak_eq] at ht
  linarith only [ht]

/-- The unmatched fraction alone bounds the relative excess price. -/
theorem tail_bound :
    (F.C E.row / E.v - F.weak) / F.R ≤ (E.v - 2 * E.matched F.radius) / E.v := by
  have hr : 0 < F.R := lt_of_lt_of_le zero_lt_one F.one_le_R
  have hw : 0 ≤ F.weak := by
    rw [F.weak_eq]
    exact div_nonneg (F.radius_pos.le.trans
      (F.binary_lower F.radius_pos.le F.radius_le_one)) F.radius_pos.le
  have hm : 0 ≤ E.v - 2 * E.matched F.radius := by
    linarith only [(E.matched_le F.radius true).trans (E.available_bounds F.radius true).2]
  have ht := F.table_upper E F.radius_pos F.radius_le_one
  rw [← F.weak_eq] at ht
  rw [div_le_iff hr, sub_le_iff_le_add, div_le_iff E.hv, div_mul_eq_mul_div,
    add_mul, div_mul_cancel₀ _ E.hv.ne']
  linarith only [ht, mul_nonneg hm hw]

/-- Equation (5) at zero for every finite informative table. -/
theorem finite_lipschitz :
    0 ≤ (F.C E.row / E.v - F.weak) / F.R ∧
    (F.C E.row / E.v - F.weak) / F.R ≤ min 1 (2 * (2 * F.R - 1) * E.distZero) := by
  refine ⟨div_nonneg (sub_nonneg.mpr (F.table_lower E)) (zero_le_one.trans F.one_le_R),
    (F.tail_bound E).trans (le_min ?_ ?_)⟩
  · rw [div_le_one E.hv]
    exact sub_le_self _ (mul_nonneg (by norm_num) (E.matched_nonneg _))
  · apply (div_le_div_of_nonneg_right (E.unmatched_bound _ F.radius_pos) E.hv.le).trans
    rw [Table.distZero, radius, div_div_eq_mul_div, div_one]
    apply le_of_eq
    ring

end Problem

#print axioms Table.variation
#print axioms Table.distZero_eq
#print axioms Problem.center
#print axioms Problem.allocate
#print axioms Problem.finite_plateau
#print axioms Problem.finite_lipschitz

end ClWeak
