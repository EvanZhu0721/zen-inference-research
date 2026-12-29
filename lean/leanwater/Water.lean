import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Finset
noncomputable section
namespace LeanWater

/-! Chapter 2, Theorem 5. All masses are real. Division is total, so
    the fee of a slice with no mass at all is zero. -/

def fee (d r s : ℝ) := d * r * s / (r + s)
def gap (d l : ℝ) := max (Real.sqrt d - Real.sqrt l) 0
def coeff (d l : ℝ) := gap d l ^ 2
def ratio (d l : ℝ) := max (Real.sqrt (d / l) - 1) 0

section Scalar
variable {d r s l : ℝ}

theorem gap_zero (h : d ≤ l) : gap d l = 0 :=
  max_eq_right (sub_nonpos.mpr (Real.sqrt_le_sqrt h))

theorem gap_scale (hd : 0 ≤ d) (hl : 0 < l) :
    ratio d l * Real.sqrt l = gap d l := by
  have ht := Real.sqrt_pos.2 hl
  unfold ratio gap
  rw [Real.sqrt_div hd, max_mul_of_nonneg _ _ ht.le, sub_mul,
      div_mul_cancel₀ _ ht.ne', one_mul, zero_mul]

theorem coeff_mono (l : ℝ) : Monotone (fun d => coeff d l) := by
  intro a b h
  exact pow_le_pow_left (le_max_right _ 0)
    (max_le_max (sub_le_sub_right (Real.sqrt_le_sqrt h) _) le_rfl) 2

/-- The cleared difference in (8), on the active side of the cutoff. -/
theorem square_gap (ha : l ≤ d) (hl : 0 ≤ l) (r s : ℝ) :
    (l*r + coeff d l*s)*(r+s) - d*r*s =
      (Real.sqrt l*r - gap d l*s)^2 := by
  unfold coeff gap
  rw [max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt ha))]
  linear_combination r * s * (Real.sq_sqrt (hl.trans ha)) +
    (r^2 + r*s) * (Real.sq_sqrt hl).symm

theorem dual (hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 0 ≤ s) (hl : 0 < l) :
    fee d r s ≤ l*r + coeff d l*s ∧
    (fee d r s = l*r + coeff d l*s ↔ r = ratio d l*s) := by
  rcases (add_nonneg hr hs).eq_or_lt with h | h
  · have hr0 : r = 0 := by linarith
    have hs0 : s = 0 := by linarith
    simp [fee, hr0, hs0]
  unfold fee
  rw [div_le_iff h, div_eq_iff h.ne']
  by_cases ha : l ≤ d
  · have he := square_gap ha hl.le r s
    have ht := Real.sqrt_pos.2 hl
    constructor
    · linarith [sq_nonneg (Real.sqrt l*r - gap d l*s)]
    rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, he, sq_eq_zero_iff, sub_eq_zero,
        ← gap_scale hd hl, mul_right_comm (ratio d l), mul_comm (Real.sqrt l)]
    exact mul_left_inj' ht.ne'
  · have hg := gap_zero (le_of_not_ge ha)
    have hz := gap_scale hd hl
    rw [hg] at hz
    have hz' := (mul_eq_zero.mp hz).resolve_right (Real.sqrt_pos.2 hl).ne'
    simp only [coeff, hg, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, hz']
    rcases hr.eq_or_lt with hr | hr
    · simp [← hr]
    have hlt : d*r*s < l*r*(r+s) :=
      calc
        _ ≤ d*r*(r+s) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hd hr.le)
        _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_of_not_ge ha) hr) h
    exact ⟨hlt.le, iff_of_false hlt.ne hr.ne'⟩

end Scalar

section Ranking
variable {X : Type*} [Fintype X] {S : Finset X} {d w : X → ℝ}

def Top (S : Finset X) (d : X → ℝ) :=
  ∀ x ∈ S, ∀ y ∉ S, d y ≤ d x

def Budget (S : Finset X) (w : X → ℝ) :=
  (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ 1) ∧ ∑ x, w x ≤ S.card

/-- A tie may straddle S. Spending the entire budget is optional at price zero. -/
def Filled (c : ℝ) (a w : X → ℝ) (k : ℕ) :=
  c * (∑ x, w x) = c*k ∧
  (∀ x, c < a x → w x = 1) ∧ (∀ x, a x < c → w x = 0)

theorem cutoff (h : Top S d) (hne : S.Nonempty) :
    ∃ j ∈ S, (∀ x ∈ S, d j ≤ d x) ∧ (∀ y ∉ S, d y ≤ d j) := by
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image d hne
  exact ⟨j,hj,hmin,h j hj⟩

theorem knapsack {a : X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hi : ∀ x ∈ S, c ≤ a x) (ho : ∀ x ∉ S, a x ≤ c) (hw : Budget S w) :
    (∑ x, a x * w x) ≤ ∑ x ∈ S, a x ∧
    ((∑ x, a x * w x) = ∑ x ∈ S, a x ↔ Filled c a w S.card) := by
  let f := fun x => (a x - c) * w x
  let g := fun x => max (a x - c) 0
  have pt (x : X) : f x ≤ g x := by
    rcases le_total c (a x) with h|h
    · exact (mul_le_of_le_one_right (sub_nonneg.mpr h) (hw.2.1 x)).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hw.1 x)).trans
        (le_max_right _ _)
  have hg : ∑ x, g x = ∑ x ∈ S, (a x - c) := by
    refine (sum_subset (subset_univ S) (f := g) ?_).symm.trans ?_
    · exact fun x _ hx => max_eq_right (sub_nonpos.mpr (ho x hx))
    · exact sum_congr rfl fun x hx => max_eq_left (sub_nonneg.mpr (hi x hx))
  have ha : ∑ x, a x * w x = (∑ x, f x) + c * ∑ x, w x := by
    simp only [f, sub_mul, sum_sub_distrib, mul_sum, sub_add_cancel]
  have hb : ∑ x ∈ S, a x = (∑ x, g x) + c*S.card := by
    rw [hg, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm c, sub_add_cancel]
  have hf := sum_le_sum (s := univ) (fun x _ => pt x)
  have hcw := mul_le_mul_of_nonneg_left hw.2.2 hc
  rw [ha,hb]
  refine ⟨add_le_add hf hcw, ?_⟩
  constructor
  · intro h
    have hh : ∑ x, f x = ∑ x, g x := by linarith
    have hp (x : X) := (sum_eq_sum_iff_of_le (fun x _ => pt x)).mp hh x (mem_univ x)
    refine ⟨by linarith, ?_, ?_⟩
    · intro x hx
      have hx' := hp x
      dsimp only [f,g] at hx'
      rw [max_eq_left (sub_nonneg.mpr hx.le)] at hx'
      exact mul_left_cancel₀ (sub_pos.mpr hx).ne' (hx'.trans (mul_one _).symm)
    · intro x hx
      have hx' := hp x
      dsimp only [f,g] at hx'
      rw [max_eq_right (sub_nonpos.mpr hx.le)] at hx'
      exact (mul_eq_zero.mp hx').resolve_left (sub_ne_zero.mpr hx.ne)
  · rintro ⟨h,h1,h0⟩
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) h
    intro x _
    dsimp only [f,g]
    rcases lt_trichotomy c (a x) with hx|hx|hx
    · rw [h1 x hx, mul_one, max_eq_left (sub_nonneg.mpr hx.le)]
    · simp [hx]
    · rw [h0 x hx, mul_zero, max_eq_right (sub_nonpos.mpr hx.le)]

theorem top_exists (d : X → ℝ) {k : ℕ} (hk : k ≤ Fintype.card X) :
    ∃ S : Finset X, S.card = k ∧ Top S d := by
  classical
  induction k with
  | zero => exact ⟨∅,card_empty,fun x hx => (not_mem_empty x hx).elim⟩
  | succ k ih =>
    obtain ⟨S,hs,ht⟩ := ih (Nat.le_of_succ_le hk)
    have hn : (univ \ S).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff (subset_univ S), card_univ, hs]
      exact Nat.sub_pos_of_lt hk
    obtain ⟨j,hj,hm⟩ := (univ \ S).exists_max_image d hn
    have hj' := (mem_sdiff.mp hj).2
    refine ⟨insert j S, by rw [card_insert_of_not_mem hj',hs], ?_⟩
    intro x hx y hy
    have hy' : y ∉ S := fun h => hy (mem_insert_of_mem h)
    rcases mem_insert.mp hx with rfl|hx
    · exact hm y (mem_sdiff.mpr ⟨mem_univ _,hy'⟩)
    exact ht x hx y hy'

end Ranking

section Level
variable {X : Type*} {d : X → ℝ} {S : Finset X} {q l : ℝ}

def Balance (S : Finset X) (d : X → ℝ) (q l : ℝ) : Prop :=
  q * ∑ x ∈ S, ratio (d x) l = 1-q

private def residual (S : Finset X) (d : X → ℝ) (q t : ℝ) :=
  (1-q)*t - q * ∑ x ∈ S, max (Real.sqrt (d x) - t) 0

theorem balance_iff (hd : ∀ x, 0 ≤ d x) (hl : 0 < l) :
    Balance S d q l ↔ residual S d q (Real.sqrt l) = 0 := by
  unfold residual Balance
  rw [sub_eq_zero, eq_comm, ← mul_left_inj' (Real.sqrt_pos.2 hl).ne', mul_assoc, sum_mul]
  simp only [gap_scale (hd _) hl, gap]

theorem level_unique (hd : ∀ x, 0 ≤ d x) (h0 : 0 < q) (h1 : q < 1)
    {j : X} (hj : j ∈ S) (hm : ∀ x ∈ S, d x ≤ d j) (hp : 0 < d j) :
    ∃! l : ℝ, 0 < l ∧ l < d j ∧ Balance S d q l := by
  let F := residual S d q
  have mono : StrictMono F := by
    intro a b h
    dsimp only [F, residual]
    rw [sub_eq_add_neg (_ * a), sub_eq_add_neg (_ * b)]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sub_pos.mpr h1))
      (neg_le_neg (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
        max_le_max (sub_le_sub_left h.le _) le_rfl) h0.le))
  have cont : Continuous F := by
    exact (continuous_const.mul continuous_id).sub
      (continuous_const.mul (continuous_finset_sum S fun _ _ =>
        (continuous_const.sub continuous_id).max continuous_const))
  have ht := Real.sqrt_pos.2 hp
  have neg : F 0 < 0 := by
    dsimp only [F, residual]
    rw [mul_zero, zero_sub, neg_neg_iff_pos]
    exact mul_pos h0 (sum_pos' (fun _ _ => le_max_right _ _)
      ⟨j,hj,lt_of_lt_of_le (by simpa using ht : 0 < Real.sqrt (d j) - 0) (le_max_left _ _)⟩)
  have pos : 0 < F (Real.sqrt (d j)) := by
    have hh : ∑ x ∈ S, max (Real.sqrt (d x) - Real.sqrt (d j)) 0 = 0 :=
      sum_eq_zero fun x hx => max_eq_right (sub_nonpos.mpr (Real.sqrt_le_sqrt (hm x hx)))
    dsimp only [F, residual]
    rw [hh, mul_zero, sub_zero]
    exact mul_pos (sub_pos.mpr h1) ht
  obtain ⟨t,_,he⟩ := intermediate_value_Icc ht.le cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F 0) (F (Real.sqrt (d j))) from ⟨neg.le, pos.le⟩)
  have ht0 : 0 < t := mono.lt_iff_lt.mp (by rwa [he])
  have ht1 : t < Real.sqrt (d j) := mono.lt_iff_lt.mp (by rwa [he])
  have hl : 0 < t^2 := pow_pos ht0 2
  refine ⟨t^2, ⟨hl, ?_, (balance_iff hd hl).mpr ?_⟩, ?_⟩
  · exact (pow_lt_pow_left ht1 ht0.le (by decide : 2 ≠ 0)).trans_eq (Real.sq_sqrt hp.le)
  · rwa [Real.sqrt_sq ht0.le]
  · rintro y ⟨hy,_,hb⟩
    have e : Real.sqrt y = t := mono.injective (((balance_iff hd hy).mp hb).trans he.symm)
    rw [← e, Real.sq_sqrt hy.le]

end Level

section Optimum
variable {X : Type*} [Fintype X] {d r w : X → ℝ} {S : Finset X} {q l : ℝ}

def bonus (S : Finset X) (d : X → ℝ) (q l : ℝ) :=
  l*(1-q) + q * ∑ x ∈ S, coeff (d x) l

def gain (d r w : X → ℝ) (q : ℝ) :=
  ∑ x, fee (d x) (r x) (q*w x)

theorem budget_bound (hd : ∀ x, 0 ≤ d x) (hq : 0 < q) (hl : 0 < l)
    (hr : ∀ x, 0 ≤ r x) (hs : ∑ x, r x = 1-q) (hw : Budget S w)
    {c : ℝ} (hc : 0 ≤ c) (hi : ∀ x ∈ S, c ≤ coeff (d x) l)
    (ho : ∀ x ∉ S, coeff (d x) l ≤ c) :
    gain d r w q ≤ bonus S d q l ∧
    (gain d r w q = bonus S d q l ↔
      (∀ x, r x = ratio (d x) l * (q*w x)) ∧
      Filled c (fun x => coeff (d x) l) w S.card) := by
  have hp (x : X) := dual (hd x) (hr x) (mul_nonneg hq.le (hw.1 x)) hl
  have sumle := sum_le_sum (s := univ) fun x _ => (hp x).1
  have pack := knapsack hc hi ho hw
  let B := ∑ x, (l*r x + coeff (d x) l*(q*w x))
  have hB : B = l*(1-q) + q * ∑ x, coeff (d x) l * w x := by
    dsimp only [B]
    rw [sum_add_distrib, ← mul_sum, hs, mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have hb : B ≤ bonus S d q l := by
    rw [hB, bonus]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left pack.1 hq.le)
  have eq1 : gain d r w q = B ↔ ∀ x, r x = ratio (d x) l * (q*w x) := by
    unfold gain
    dsimp only [B]
    rw [sum_eq_sum_iff_of_le (fun x _ => (hp x).1)]
    simp only [mem_univ, forall_true_left, (hp _).2]
  have eq2 : B = bonus S d q l ↔ Filled c (fun x => coeff (d x) l) w S.card := by
    rw [hB, bonus, add_right_inj, mul_right_inj' hq.ne', pack.2]
  refine ⟨sumle.trans hb, ?_⟩
  rw [← eq1, ← eq2]
  exact ⟨fun e => ⟨le_antisymm sumle (e ▸ hb), le_antisymm hb (e ▸ sumle)⟩,
    fun h => h.1.trans h.2⟩

theorem top_bound (hd : ∀ x, 0 ≤ d x) (hq : 0 < q) (hl : 0 < l)
    (hr : ∀ x, 0 ≤ r x) (hs : ∑ x, r x = 1-q) (hw : Budget S w)
    (ht : Top S d) (hne : S.Nonempty) : gain d r w q ≤ bonus S d q l := by
  obtain ⟨j,_,hi,ho⟩ := cutoff ht hne
  exact (budget_bound hd hq hl hr hs hw (c := coeff (d j) l) (sq_nonneg _)
    (fun x hx => coeff_mono l (hi x hx)) (fun x hx => coeff_mono l (ho x hx))).1

variable [DecidableEq X]

def pick (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 else 0

def water (S : Finset X) (d : X → ℝ) (q l : ℝ) (x : X) :=
  ratio (d x) l * (q * pick S x)

theorem pick_budget (S : Finset X) : Budget S (pick S) := by
  refine ⟨fun x => by simp [pick]; split <;> simp,
    fun x => by simp [pick]; split <;> simp, ?_⟩
  simp [pick, ← sum_filter]

theorem water_nonneg (hq : 0 < q) (S : Finset X) (d : X → ℝ) (l : ℝ) (x : X) :
    0 ≤ water S d q l x :=
  mul_nonneg (le_max_right _ _) (mul_nonneg hq.le ((pick_budget S).1 x))

theorem water_sum (hb : Balance S d q l) : ∑ x, water S d q l x = 1-q := by
  rw [← show q * ∑ x ∈ S, ratio (d x) l = 1-q from hb, mul_sum]
  simp [water, pick, mul_ite, ← sum_filter, mul_comm]

theorem water_gain (hd : ∀ x, 0 ≤ d x) (hq : 0 < q) (hl : 0 < l)
    (hb : Balance S d q l) :
    gain d (water S d q l) (pick S) q = bonus S d q l := by
  unfold gain
  have hpt (x : X) := (dual (hd x) (water_nonneg hq S d l x)
    (mul_nonneg hq.le ((pick_budget S).1 x)) hl).2.mpr rfl
  simp only [hpt, sum_add_distrib, ← mul_sum, water_sum hb, bonus]
  simp [pick, mul_ite, ← sum_filter, mul_sum, mul_comm]

end Optimum

/-- Equation (7). Use the budget equation itself to eliminate the
    common allocation per selected word. -/
theorem constant_bonus {X : Type*} [Fintype X] {S : Finset X} {d l q : ℝ}
    (hd : 0 ≤ d) (hq : 0 < q) (hl : 0 < l) (hb : Balance S (fun _ => d) q l) :
    bonus S (fun _ => d) q l = d * ((1-q)*S.card*q/(1-q+S.card*q)) := by
  classical
  let a := ratio d l * q
  have hs : (S.card : ℝ)*a = 1-q := by
    simp only [Balance, sum_const, nsmul_eq_mul] at hb
    dsimp only [a]
    rw [← hb]
    ring
  rw [← water_gain (fun _ => hd) hq hl hb, gain]
  have e : ∀ x, fee d (water S (fun _ => d) q l x) (q * pick S x) =
      if x ∈ S then fee d a q else 0 := by
    intro x
    by_cases hx : x ∈ S <;> simp [water, pick, hx, fee, a]
  simp only [e, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [← hs, ← mul_add]
  have ha : 0 ≤ a := mul_nonneg (le_max_right _ _) hq.le
  by_cases hk : (S.card : ℝ) = 0
  · simp [hk]
  unfold fee
  field_simp
  ring

/-! Two-block feedback. V can depend on the first word. A plan gives
    the unread first-word mass and its continuation reservations. -/

abbrev Law (I X : Type*) (V : X → Type*) := I → (x : X) → V x → ℝ

structure Device (X Z : Type*) [Fintype Z] where
  a : X → Z → ℝ
  b : X → Z → ℝ
  an : ∀ x z, 0 ≤ a x z
  bn : ∀ x z, 0 ≤ b x z
  asum : ∀ x, ∑ z, a x z = 1
  bsum : ∀ x, ∑ z, b x z = 1

variable {I X Z : Type*} {V : X → Type*}
  [Fintype I] [Nonempty I] [Fintype X] [Fintype Z] [∀ x, Fintype (V x)]

namespace Device
variable (D : Device X Z)
def tv (x : X) := ∑ z, max (D.a x z - D.b x z) 0

theorem tv_nonneg (x : X) : 0 ≤ D.tv x := sum_nonneg fun _ _ => le_max_right _ _

theorem tv_le (x : X) : D.tv x ≤ 1 := by
  exact (sum_le_sum fun z _ => max_le (sub_le_self _ (D.bn x z)) (D.an x z)).trans_eq
    (D.asum x)

theorem tv_abs (x : X) : D.tv x = (∑ z, |D.a x z - D.b x z|) / 2 := by
  have h (z : Z) : |D.a x z - D.b x z| =
      2 * max (D.a x z - D.b x z) 0 - (D.a x z - D.b x z) := by
    rcases le_total 0 (D.a x z - D.b x z) with ht|ht
    · rw [abs_of_nonneg ht, max_eq_left ht]; ring
    · rw [abs_of_nonpos ht, max_eq_right ht]; ring
  simp only [h, sum_sub_distrib, ← mul_sum, D.asum, D.bsum, tv]
  ring
end Device

section Tables
variable (P : Law I X V) (D : Device X Z)

def mass (i : I) (x : X) := ∑ v, P i x v
def low (x : X) := univ.inf' univ_nonempty (fun i => mass P i x)
def high (x : X) := univ.sup' univ_nonempty (fun i => mass P i x)
def common (x : X) (v : V x) := univ.inf' univ_nonempty (fun i => P i x v)
def rest (x : X) := ∑ v, common P x v
def width (x : X) := high P x - low P x

structure Family (q : ℝ) : Prop where
  nn : ∀ i x v, 0 ≤ P i x v
  norm : ∀ i, ∑ x, mass P i x = 1
  fixed : ∑ x, rest P x = 1-q

def demand (i : I) (x : X) (z : Z) (v : V x) (u : ℝ) :=
  P i x v * (D.b x z + (D.a x z - D.b x z) * (u / mass P i x))

abbrev Reserve (V : X → Type*) (Z : Type*) := (x : X) → Z → V x → ℝ

structure Feasible (u : X → ℝ) (t : Reserve V Z) : Prop where
  un : ∀ x, 0 ≤ u x
  cap : ∀ i x, u x ≤ mass P i x
  tn : ∀ x z v, 0 ≤ t x z v
  supply : ∀ x z, ∑ v, t x z v ≤ D.a x z * u x
  need : ∀ i x z v, t x z v ≤ demand P D i x z v (u x)

def survive (t : Reserve V Z) (x : X) := ∑ z, ∑ v, t x z v

def costs : Set ℝ := {c | ∃ u t, Feasible P D u t ∧ c = 1 - ∑ x, survive t x}

def price := sInf (costs P D)

theorem common_le (i : I) (x : X) (v : V x) : common P x v ≤ P i x v :=
  inf'_le _ (mem_univ i)

theorem rest_le (i : I) (x : X) : rest P x ≤ mass P i x :=
  sum_le_sum fun v _ => common_le P i x v

theorem low_le (i : I) (x : X) : low P x ≤ mass P i x :=
  inf'_le _ (mem_univ i)

theorem le_high (i : I) (x : X) : mass P i x ≤ high P x :=
  le_sup' (fun j => mass P j x) (mem_univ i)

theorem rest_low (x : X) : rest P x ≤ low P x :=
  le_inf' _ _ fun i _ => rest_le P i x

theorem low_high (x : X) : low P x ≤ high P x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (low_le P i x).trans (le_high P i x)

variable {P D} {q : ℝ}
theorem Family.common_nn (h : Family P q) (x : X) (v : V x) : 0 ≤ common P x v :=
  le_inf' _ _ fun i _ => h.nn i x v

theorem Family.rest_nn (h : Family P q) (x : X) : 0 ≤ rest P x :=
  sum_nonneg fun v _ => h.common_nn x v

theorem Family.low_nn (h : Family P q) (x : X) : 0 ≤ low P x :=
  (h.rest_nn x).trans (rest_low P x)

theorem Family.residual_sum (h : Family P q) (i : I) :
    ∑ x, (mass P i x - rest P x) = q := by
  rw [sum_sub_distrib, h.norm, h.fixed]
  ring

theorem Family.width_le (h : Family P q) (x : X) : width P x ≤ q := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => mass P i x)
  unfold width high
  rw [hi]
  exact (sub_le_sub_left (rest_low P x) _).trans
    ((single_le_sum (f := fun y => mass P i y - rest P y)
      (fun y _ => sub_nonneg.mpr (rest_le P i y)) (mem_univ x)).trans_eq (h.residual_sum i))

def weights (P : Law I X V) (q : ℝ) (x : X) := width P x / q

theorem Family.budget (h : Family P q) (hq : 0 < q)
    {S : Finset X} (hk : S.card = min (Fintype.card I) (Fintype.card X)) :
    Budget S (weights P q) := by
  have h1 (x : X) : weights P q x ≤ 1 := (div_le_one hq).mpr (h.width_le x)
  refine ⟨fun x => div_nonneg (sub_nonneg.mpr (low_high P x)) hq.le, h1, ?_⟩
  rw [hk, Nat.cast_min]
  apply le_min
  · unfold weights
    rw [← sum_div, div_le_iff hq]
    have hw (x : X) : width P x ≤ ∑ i, (mass P i x - rest P x) := by
      obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => mass P i x)
      unfold width high
      rw [hi]
      exact (sub_le_sub_left (rest_low P x) _).trans
        (single_le_sum (f := fun j => mass P j x - rest P x)
          (fun j _ => sub_nonneg.mpr (rest_le P j x)) (mem_univ i))
    refine (sum_le_sum (fun x _ => hw x)).trans_eq ?_
    rw [sum_comm]
    simp [h.residual_sum]
  · simpa using sum_le_card_nsmul univ (weights P q) 1 (fun x _ => h1 x)

end Tables

section Signal
variable {P : Law I X V} {D : Device X Z} {q : ℝ}
  {u : X → ℝ} {t : Reserve V Z}

/-- The report mass times the conditional continuation law, including
    prefixes of mass zero (all entries there vanish). -/
theorem demand_joint (h : Family P q) (D : Device X Z) (i : I) (x : X)
    (z : Z) (v : V x) (u : ℝ) :
    demand P D i x z v u =
      (D.a x z * u + D.b x z * (mass P i x - u)) * (P i x v / mass P i x) := by
  have hv : P i x v ≤ mass P i x :=
    single_le_sum (f := P i x) (fun y _ => h.nn i x y) (mem_univ v)
  by_cases hp : mass P i x = 0
  · have hz := le_antisymm (hv.trans_eq hp) (h.nn i x v)
    simp [demand, hz]
  unfold demand
  field_simp
  ring

theorem Feasible.survive_le (f : Feasible P D u t) (x : X) : survive t x ≤ rest P x := by
  unfold survive rest
  rw [sum_comm]
  refine sum_le_sum fun v _ => le_inf' _ _ fun i _ => ?_
  refine (sum_le_sum (fun z _ => f.need i x z v)).trans_eq ?_
  simp only [demand, ← mul_sum, sum_add_distrib, ← sum_mul, sum_sub_distrib,
    D.asum, D.bsum, sub_self, zero_mul, add_zero, mul_one]

theorem Family.cost_lower (h : Family P q) (D : Device X Z) :
    q ∈ lowerBounds (costs P D) := by
  rintro _ ⟨u,t,f,rfl⟩
  have ht := sum_le_sum (s := univ) fun x _ => f.survive_le x
  rw [h.fixed] at ht
  linarith

def rate (a b C M : ℝ) := a - max (a-b) 0 * ((M-C)/M)

theorem rate_bounds {a b C M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hM : C ≤ M) : 0 ≤ rate a b C M ∧ rate a b C M ≤ a := by
  have hn := hC.trans hM
  have h1 : (M-C)/M ≤ 1 := by
    rcases hn.eq_or_lt with he|he
    · simp [← he]
    exact (div_le_one he).mpr (sub_le_self _ hC)
  have hm : 0 ≤ max (a-b) 0 := le_max_right _ _
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hm h1).trans
    (max_le (sub_le_self _ hb) ha)),
    sub_le_self _ (mul_nonneg hm (div_nonneg (sub_nonneg.mpr hM) hn))⟩

theorem rate_le {a b C M p : ℝ} (hC : 0 ≤ C) (hc : C ≤ p) (hp : 0 < p) (hm : p ≤ M) :
    rate a b C M ≤ b + (a-b)*(C/p) := by
  have hM := hp.trans_le hm
  have h1 := (div_le_one hp).mpr hc
  have h2 := div_le_div_of_nonneg_left hC hp hm
  unfold rate
  rw [sub_div, div_self hM.ne']
  rcases le_total b a with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    linarith [mul_le_mul_of_nonpos_left h1 (sub_nonpos.mpr h)]

def policy (P : Law I X V) (D : Device X Z) : Reserve V Z :=
  fun x z v => common P x v * rate (D.a x z) (D.b x z) (low P x) (high P x)

theorem Family.policy_ok (h : Family P q) (D : Device X Z) :
    Feasible P D (low P) (policy P D) := by
  have hb (x : X) (z : Z) :=
    rate_bounds (D.an x z) (D.bn x z) (h.low_nn x) (low_high P x)
  refine ⟨h.low_nn, low_le P, fun x z v => mul_nonneg (h.common_nn x v) (hb x z).1, ?_, ?_⟩
  · intro x z
    unfold policy
    rw [← sum_mul, mul_comm]
    exact mul_le_mul (hb x z).2 (rest_low P x) (h.rest_nn x) (D.an x z)
  · intro i x z v
    have hp := (h.low_nn x).trans (low_le P i x)
    rcases hp.eq_or_lt with he|he
    · have hv : P i x v ≤ mass P i x :=
        single_le_sum (f := P i x) (fun y _ => h.nn i x y) (mem_univ v)
      have hz := le_antisymm (hv.trans_eq he.symm) (h.nn i x v)
      have hr := le_antisymm ((common_le P i x v).trans_eq hz) (h.common_nn x v)
      simp [policy, demand, hr, hz]
    · exact mul_le_mul (common_le P i x v)
        (rate_le (h.low_nn x) (low_le P i x) he (le_high P i x)) (hb x z).1 (h.nn i x v)

theorem Family.has_cost (h : Family P q) (D : Device X Z) : (costs P D).Nonempty :=
  ⟨_, _, _, h.policy_ok D, rfl⟩

theorem Family.price_lower (h : Family P q) (D : Device X Z) : q ≤ price P D :=
  le_csInf (h.has_cost D) (h.cost_lower D)

def penalty (P : Law I X V) (D : Device X Z) (x : X) :=
  D.tv x * rest P x * width P x / high P x

theorem policy_value (P : Law I X V) (D : Device X Z) (x : X) :
    survive (policy P D) x = rest P x - penalty P D x := by
  unfold survive policy rate penalty width Device.tv rest
  simp only [← sum_mul, ← mul_sum, sum_sub_distrib, D.asum]
  ring

theorem Family.signal_bound (h : Family P q) (D : Device X Z) :
    price P D ≤ q + ∑ x, penalty P D x := by
  refine (csInf_le (s := costs P D) ⟨q,h.cost_lower D⟩
    (show 1 - ∑ x, survive (policy P D) x ∈ costs P D from
      ⟨_,_,h.policy_ok D,rfl⟩)).trans_eq ?_
  simp only [policy_value, sum_sub_distrib, h.fixed]
  ring

theorem Family.penalty_le (h : Family P q) (D : Device X Z) (hq : 0 < q) (x : X) :
    penalty P D x ≤ fee (D.tv x) (rest P x) (q * weights P q x) := by
  unfold fee weights penalty
  rw [mul_div_cancel₀ _ hq.ne']
  have hn : 0 ≤ width P x := sub_nonneg.mpr (low_high P x)
  rcases (add_nonneg (h.rest_nn x) hn).eq_or_lt with he|he
  · have hr : rest P x = 0 := by linarith [h.rest_nn x]
    simp [hr]
  · exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (D.tv_nonneg x) (h.rest_nn x)) hn)
      he (by unfold width; linarith [rest_low P x])

theorem Family.price_upper (h : Family P q) (D : Device X Z) (hq : 0 < q) :
    price P D ≤ q + gain D.tv (rest P) (weights P q) q :=
  (h.signal_bound D).trans (add_le_add le_rfl (sum_le_sum fun x _ => h.penalty_le D hq x))

theorem Family.no_variation (h : Family P q) (hz : ∀ x, D.tv x = 0) : price P D = q := by
  apply le_antisymm _ (h.price_lower D)
  simpa [penalty,hz] using h.signal_bound D

end Signal

section Marks

/-- Multiple inputs may use the same mark. Every selected word is
    hit by at least one input and missed by at least one input. -/
structure Marks (I : Type*) (V : X → Type*) (S : Finset X) where
  word : I → X
  inside : ∀ i, word i ∈ S
  hit : ∀ x ∈ S, ∃ i, word i = x
  miss : ∀ x, ∃ i, word i ≠ x
  mark : ∀ x, V x
  spare : ∀ x, V x
  diff : ∀ x, mark x ≠ spare x

variable {S : Finset X} {q : ℝ}

theorem marks_exist [∀ x, Nontrivial (V x)] (hs : 1 < S.card)
    (hk : S.card ≤ Fintype.card I) : Nonempty (Marks I V S) := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
  letI : Nonempty ↥S := ⟨⟨x,hx⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card I by simpa using hk)
  let f : I → X := fun i => (Function.invFun e i).val
  have hit (u : X) (hu : u ∈ S) : ∃ i, f i = u := by
    refine ⟨e ⟨u,hu⟩, ?_⟩
    exact congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨u,hu⟩)
  let v : ∀ u, V u := fun u => Classical.arbitrary (V u)
  choose w hw using fun u => exists_ne (v u)
  refine ⟨f, fun i => (Function.invFun e i).property, hit, ?_, w, v, hw⟩
  intro u
  obtain ⟨a,ha⟩ := hit x hx
  obtain ⟨b,hb⟩ := hit y hy
  by_cases hu : x = u
  · exact ⟨b, by rw [hb, ← hu]; exact hxy.symm⟩
  · exact ⟨a, ha ▸ hu⟩

abbrev Base (V : X → Type*) := (x : X) → V x → ℝ
def row (B : Base V) (x : X) := ∑ v, B x v

namespace Marks
variable [DecidableEq X] [∀ x, DecidableEq (V x)]
variable (A : Marks I V S) (B : Base V)

def addMarks (q : ℝ) : Law I X V :=
  fun i x v => B x v + if A.word i = x ∧ v = A.mark x then q else 0

theorem mass_eq (q : ℝ) (i : I) (x : X) :
    mass (A.addMarks B q) i x = row B x + if A.word i = x then q else 0 := by
  by_cases h : A.word i = x <;> simp [addMarks, mass, sum_add_distrib, h, row]

theorem common_eq (hq : 0 ≤ q) (x : X) (v : V x) :
    common (A.addMarks B q) x v = B x v := by
  obtain ⟨i,hi⟩ := A.miss x
  refine le_antisymm ((common_le _ i _ _).trans_eq ?_) (le_inf' _ _ ?_)
  · simp [addMarks, hi]
  · intro j _
    dsimp [addMarks]
    split <;> linarith

theorem rest_eq (hq : 0 ≤ q) (x : X) : rest (A.addMarks B q) x = row B x :=
  sum_congr rfl fun v _ => A.common_eq B hq x v

theorem family (hq : 0 ≤ q) (hn : ∀ x v, 0 ≤ B x v) (hs : ∑ x, row B x = 1-q) :
    Family (A.addMarks B q) q := by
  constructor
  · intro i x v
    exact add_nonneg (hn x v)
      (show (0 : ℝ) ≤ (if A.word i = x ∧ v = A.mark x then q else 0) by split <;> simp [hq])
  · intro i
    simp only [mass_eq, sum_add_distrib, hs, sum_ite_eq, mem_univ, if_true]
    ring
  · simpa only [A.rest_eq B hq] using hs

theorem positive (hq : 0 ≤ q) (hn : ∀ x v, 0 < B x v) (i : I) (x : X) (v : V x) :
    0 < A.addMarks B q i x v :=
  add_pos_of_pos_of_nonneg (hn x v)
    (show (0 : ℝ) ≤ (if A.word i = x ∧ v = A.mark x then q else 0) by split <;> simp [hq])

theorem cap_row {D : Device X Z} {u : X → ℝ} {t : Reserve V Z}
    (f : Feasible (A.addMarks B q) D u t) (x : X) : u x ≤ row B x := by
  obtain ⟨i,hi⟩ := A.miss x
  simpa [mass_eq,hi] using f.cap i x

end Marks
end Marks

/-! A converse for every strategy, with an explicit error term.
    For a>b the heavy input controls all unmarked columns. A light
    input controls the marked column. For a≤b only supply matters. -/

namespace Marks
variable [DecidableEq X] [∀ x, DecidableEq (V x)]
  {S : Finset X} {q : ℝ} {u : X → ℝ} {t : Reserve V Z} {D : Device X Z}
  (A : Marks I V S) (B : Base V)

theorem report_bound (hq : 0 < q) (hn : ∀ x v, 0 ≤ B x v)
    (f : Feasible (A.addMarks B q) D u t) {x : X} (hx : x ∈ S) (z : Z) :
    ∑ v, t x z v ≤ row B x * rate (D.a x z) (D.b x z) (row B x) (row B x + q)
      + B x (A.mark x) * max (D.a x z - D.b x z) 0 := by
  have hu := A.cap_row B f x
  have hr : 0 ≤ row B x := (f.un x).trans hu
  rcases le_total (D.a x z) (D.b x z) with h|h
  · simp only [rate, max_eq_right (sub_nonpos.mpr h), zero_mul, sub_zero, mul_zero, add_zero]
    rw [mul_comm (row B x)]
    exact (f.supply x z).trans (mul_le_mul_of_nonneg_left hu (D.an x z))
  have hg := sub_nonneg.mpr h
  have hp := add_pos_of_nonneg_of_pos hr hq
  let a := D.a x z
  let b := D.b x z
  let R := row B x
  let L := rate a b R (R+q)
  have hl : L = b + (a-b)*(R/(R+q)) := by
    dsimp only [L, rate]
    rw [max_eq_left hg, sub_div, div_self hp.ne']
    ring
  have pt (v : V x) :
      t x z v ≤ B x v * L + if v = A.mark x then B x (A.mark x) * (a-b) else 0 := by
    by_cases hv : v = A.mark x
    · subst v
      obtain ⟨i,hi⟩ := A.miss x
      have ht := f.need i x z (A.mark x)
      simp only [demand, mass_eq, hi, if_false, add_zero, addMarks, false_and] at ht
      rw [if_pos rfl, ← mul_add]
      refine ht.trans (mul_le_mul_of_nonneg_left ?_ (hn x _))
      have h1 : u x / R ≤ 1 := by
        rcases hr.eq_or_lt with he|he
        · simp [R, ← he]
        exact (div_le_one he).mpr hu
      rw [hl]
      have h2 : 0 ≤ (a-b)*(R/(R+q)) := mul_nonneg hg (div_nonneg hr hp.le)
      exact (add_le_add le_rfl (mul_le_of_le_one_right hg h1)).trans
        (add_le_add (le_add_of_nonneg_right h2) le_rfl)
    · obtain ⟨i,hi⟩ := A.hit x hx
      have ht := f.need i x z v
      simp only [demand, mass_eq, hi, if_true, addMarks, hv, and_false, if_false, add_zero] at ht
      rw [if_neg hv, add_zero, hl]
      exact ht.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hu hp.le) hg)) (hn x v))
  refine (sum_le_sum fun v _ => pt v).trans_eq ?_
  rw [sum_add_distrib, ← sum_mul, max_eq_left hg]
  simp [row, L, a, b, R]

theorem slice_bound (hq : 0 < q) (hn : ∀ x v, 0 ≤ B x v)
    (f : Feasible (A.addMarks B q) D u t) (x : X) :
    survive t x ≤ row B x - fee (D.tv x) (row B x) (q * pick S x) + B x (A.mark x) := by
  by_cases hx : x ∈ S
  · refine (sum_le_sum fun z _ => A.report_bound B hq hn f hx z).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    refine (add_le_add le_rfl (mul_le_of_le_one_right (hn x _) (D.tv_le x))).trans_eq ?_
    simp only [rate, sum_sub_distrib, D.asum, ← sum_mul, pick, hx, if_true, mul_one,
      fee, Device.tv, add_sub_cancel_left]
    ring
  · simpa [A.rest_eq B hq.le, pick, hx, fee] using
      (f.survive_le x).trans (le_add_of_nonneg_right (hn x (A.mark x)))

theorem marked_lower (hq : 0 < q) (hn : ∀ x v, 0 ≤ B x v)
    (hs : ∑ x, row B x = 1-q) (D : Device X Z) :
    q + gain D.tv (row B) (pick S) q - ∑ x, B x (A.mark x) ≤ price (A.addMarks B q) D := by
  apply le_csInf ((A.family B hq.le hn hs).has_cost D)
  rintro _ ⟨u,t,f,rfl⟩
  have h := sum_le_sum (s := univ) fun x _ => A.slice_bound B hq hn f x
  rw [sum_add_distrib, sum_sub_distrib, hs] at h
  unfold gain
  linarith
end Marks

section Smoothing
variable [DecidableEq X] [∀ x, DecidableEq (V x)]
  {S : Finset X} {q : ℝ} {r : X → ℝ}

theorem fee_scale {d r R s t : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : t*r ≤ R) :
    t * fee d r s ≤ fee d R s := by
  rcases hs.eq_or_lt with he|he
  · simp [fee, ← he]
  have hr' := (mul_nonneg ht hr).trans hR
  have h1 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr ht1) hr'
  have h2 := mul_le_mul_of_nonneg_right hR he.le
  have h3 : (t*r)*(R+s) ≤ R*(r+s) := by linarith
  unfold fee
  rw [← mul_div_assoc, div_le_div_iff (add_pos_of_nonneg_of_pos hr he)
      (add_pos_of_nonneg_of_pos hr' he)]
  convert mul_le_mul_of_nonneg_left h3 (mul_nonneg hd he.le) using 1 <;> ring

def uniformBase (V : X → Type*) [∀ x, Fintype (V x)] (q : ℝ) : Base V :=
  fun x _ => ((1-q) / Fintype.card X) / Fintype.card (V x)

theorem uniform_pos [Nonempty X] [∀ x, Nonempty (V x)] (h1 : q < 1) (x : X) (v : V x) :
    0 < uniformBase V q x v :=
  div_pos (div_pos (sub_pos.mpr h1) (Nat.cast_pos.mpr Fintype.card_pos))
    (Nat.cast_pos.mpr Fintype.card_pos)

theorem uniform_sum [Nonempty X] (V : X → Type*)
    [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (q : ℝ) :
    ∑ x, row (uniformBase V q) x = 1-q := by
  have h (x : X) : row (uniformBase V q) x = (1-q)/Fintype.card X := by
    simp only [row, uniformBase, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card (V x)).ne'
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card X).ne'

namespace Marks
variable (A : Marks I V S)
section
variable (r : X → ℝ) (U : Base V) (e : ℝ)

/-- The common mass is mixed with a positive table. The added q-atoms
    never move. At e = 0 this is the exact, possibly sparse, construction. -/
def mix : Base V :=
  fun x v => (if v = A.spare x then (1-e)*r x else 0) + e*U x v

theorem mix_row (x : X) : row (A.mix r U e) x = (1-e)*r x + e*row U x := by
  simp [row, mix, sum_add_distrib, mul_sum]

end
variable {U : Base V} {e : ℝ}
theorem mix_sum (hr : ∑ x, r x = 1-q) (hU : ∑ x, row U x = 1-q) (e : ℝ) :
    ∑ x, row (A.mix r U e) x = 1-q := by
  simp only [mix_row, sum_add_distrib, ← mul_sum, hr, hU]
  ring

theorem mix_first (hn : ∀ x, 0 ≤ r x) (he1 : e ≤ 1) (x : X) (v : V x) :
    0 ≤ (if v = A.spare x then (1-e)*r x else 0) := by
  split
  · exact mul_nonneg (sub_nonneg.mpr he1) (hn x)
  · exact le_rfl

theorem mix_positive (hn : ∀ x, 0 ≤ r x) (hp : ∀ x v, 0 < U x v)
    (he : 0 < e) (he1 : e ≤ 1) (x : X) (v : V x) : 0 < A.mix r U e x v :=
  add_pos_of_nonneg_of_pos (A.mix_first hn he1 x v) (mul_pos he (hp x v))

theorem mix_family (hq : 0 < q) (hn : ∀ x, 0 ≤ r x) (hr : ∑ x, r x = 1-q)
    (hp : ∀ x v, 0 < U x v) (hU : ∑ x, row U x = 1-q)
    (he : 0 ≤ e) (he1 : e ≤ 1) : Family (A.addMarks (A.mix r U e) q) q :=
  A.family _ hq.le (fun x v => add_nonneg (A.mix_first hn he1 x v)
    (mul_nonneg he (hp x v).le)) (A.mix_sum hr hU e)

theorem mix_lower (D : Device X Z) (hq : 0 < q) (hn : ∀ x, 0 ≤ r x)
    (hr : ∑ x, r x = 1-q) (hp : ∀ x v, 0 < U x v) (hU : ∑ x, row U x = 1-q)
    (he : 0 ≤ e) (he1 : e ≤ 1) :
    q + (1-e)*gain D.tv r (pick S) q - e*(1-q) ≤ price (A.addMarks (A.mix r U e) q) D := by
  have hb (x : X) (v : V x) : 0 ≤ A.mix r U e x v :=
    add_nonneg (A.mix_first hn he1 x v) (mul_nonneg he (hp x v).le)
  refine le_trans ?_ (A.marked_lower _ hq hb (A.mix_sum hr hU e) D)
  refine sub_le_sub (add_le_add le_rfl ?_) ?_
  · unfold gain
    rw [mul_sum]
    refine sum_le_sum fun x _ => fee_scale (D.tv_nonneg x) (hn x)
      (mul_nonneg hq.le ((pick_budget S).1 x)) (sub_nonneg.mpr he1)
      (sub_le_self _ he) ?_
    rw [mix_row]
    exact le_add_of_nonneg_right (mul_nonneg he (sum_nonneg fun v _ => (hp x v).le))
  · rw [← hU, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mix, if_neg (A.diff x), zero_add]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := U x) (fun v _ => (hp x v).le) (mem_univ _)) he

end Marks

def positivePrices (I : Type*) [Fintype I] [Nonempty I] (V : X → Type*)
    [∀ x, Fintype (V x)] (D : Device X Z) (q : ℝ) : Set ℝ :=
  {c | ∃ P : Law I X V, Family P q ∧ (∀ i x v, 0 < P i x v) ∧ c = price P D}

theorem sharp_from_gain [Nonempty X] [∀ x, Nonempty (V x)] (A : Marks I V S)
    (D : Device X Z) (hq : 0 < q) (h1 : q < 1) (hn : ∀ x, 0 ≤ r x)
    (hr : ∑ x, r x = 1-q)
    (hub : ∀ P : Law I X V, Family P q → price P D ≤ q + gain D.tv r (pick S) q) :
    (∃ P : Law I X V, Family P q ∧ price P D = q + gain D.tv r (pick S) q) ∧
    IsLUB (positivePrices I V D q) (q + gain D.tv r (pick S) q) := by
  let U := uniformBase V q
  have hp : ∀ x v, 0 < U x v := uniform_pos h1
  have hU := uniform_sum V q
  constructor
  · have h := A.mix_family hq hn hr hp hU (le_refl 0) zero_le_one
    refine ⟨_,h,le_antisymm (hub _ h) ?_⟩
    simpa using A.mix_lower D hq hn hr hp hU (le_refl 0) zero_le_one
  refine ⟨?_, ?_⟩
  · rintro _ ⟨P,f,_,rfl⟩
    exact hub P f
  intro b hb
  let G := gain D.tv r (pick S) q
  have gn : 0 ≤ G := sum_nonneg fun x _ =>
    have hs := mul_nonneg hq.le ((pick_budget S).1 x)
    div_nonneg (mul_nonneg (mul_nonneg (D.tv_nonneg x) (hn x)) hs) (add_nonneg (hn x) hs)
  have hp' : 0 < G + (1-q) := add_pos_of_nonneg_of_pos gn (sub_pos.mpr h1)
  by_contra! h
  obtain ⟨e,he,hle⟩ := exists_between
    (lt_min zero_lt_one (div_pos (sub_pos.mpr h) hp'))
  have he1 := (lt_min_iff.mp hle).1.le
  have hlt := (lt_div_iff hp').mp (lt_min_iff.mp hle).2
  have hf := A.mix_family hq hn hr hp hU he.le he1
  have hu : price (A.addMarks (A.mix r U e) q) D ≤ b :=
    hb ⟨_,hf,A.positive _ hq.le (A.mix_positive hn hp he he1),rfl⟩
  have hl := (A.mix_lower D hq hn hr hp hU he.le he1).trans hu
  dsimp only [G] at hlt
  linarith

end Smoothing

section Main
variable {S : Finset X} {q l : ℝ}

def Sharp (I : Type*) [Fintype I] [Nonempty I] (V : X → Type*)
    [∀ x, Fintype (V x)] (D : Device X Z) (q b : ℝ) :=
  (∀ P : Law I X V, Family P q → price P D ≤ b) ∧
  (∃ P : Law I X V, Family P q ∧ price P D = b) ∧
  IsLUB (positivePrices I V D q) b

theorem Family.fixed_bound {P : Law I X V} (h : Family P q) (D : Device X Z)
    (hq : 0 < q) (hl : 0 < l) (ht : Top S D.tv) (hs : S.Nonempty)
    (hk : S.card = min (Fintype.card I) (Fintype.card X)) :
    price P D ≤ q + bonus S D.tv q l :=
  (h.price_upper D hq).trans (add_le_add le_rfl
    (top_bound D.tv_nonneg hq hl h.rest_nn h.fixed (h.budget hq hk) ht hs))

variable [Nontrivial X]
  (I : Type*) [Fintype I] [Nontrivial I] (V : X → Type*) [∀ x, Fintype (V x)]
  [∀ x, Nontrivial (V x)] (D : Device X Z)

theorem selection_size (hk : S.card = min (Fintype.card I) (Fintype.card X)) :
    1 < S.card := by
  rw [hk]
  exact lt_min (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
    (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)

theorem sharp_level (hq : 0 < q) (h1 : q < 1)
    (hk : S.card = min (Fintype.card I) (Fintype.card X)) (ht : Top S D.tv)
    (hl : 0 < l) (hb : Balance S D.tv q l) :
    Sharp I V D q (q + bonus S D.tv q l) := by
  classical
  have hs := selection_size I hk
  obtain ⟨A⟩ := marks_exist (I := I) (V := V) hs (hk.trans_le (min_le_left _ _))
  have hne := card_pos.mp (lt_trans Nat.zero_lt_one hs)
  have hub (P : Law I X V) (h : Family P q) := h.fixed_bound D hq hl ht hne hk
  refine ⟨hub, ?_⟩
  rw [← water_gain D.tv_nonneg hq hl hb]
  apply sharp_from_gain A D hq h1 (water_nonneg hq S D.tv l) (water_sum hb)
  rw [water_gain D.tv_nonneg hq hl hb]
  exact hub

/-- Theorem 5, nonzero case. The witness j realizes δ₁ globally.
    The last conjunct states both attainment and positive sharpness. -/
theorem theorem_five (hq : 0 < q) (h1 : q < 1)
    (hk : S.card = min (Fintype.card I) (Fintype.card X)) (ht : Top S D.tv)
    (hp : ∃ x, 0 < D.tv x) :
    ∃ j ∈ S, (∀ x, D.tv x ≤ D.tv j) ∧
      (∃! l : ℝ, 0 < l ∧ l < D.tv j ∧ Balance S D.tv q l) ∧
      ∀ l, 0 < l → Balance S D.tv q l → Sharp I V D q (q + bonus S D.tv q l) := by
  obtain ⟨j,hj,hm⟩ := S.exists_max_image D.tv
    (card_pos.mp (lt_trans Nat.zero_lt_one (selection_size I hk)))
  have hmax (x : X) : D.tv x ≤ D.tv j := by
    by_cases hx : x ∈ S
    · exact hm x hx
    exact ht j hj x hx
  obtain ⟨x,hx⟩ := hp
  exact ⟨j,hj,hmax,level_unique D.tv_nonneg hq h1 hj hm (hx.trans_le (hmax x)),
    fun _ hl hb => sharp_level I V D hq h1 hk ht hl hb⟩

/-- Equation (7) includes the zero device. -/
theorem equal_variation {d : ℝ} (hq : 0 < q) (h1 : q < 1)
    (hk : S.card = min (Fintype.card I) (Fintype.card X)) (he : ∀ x, D.tv x = d) :
    Sharp I V D q (q + d * ((1-q)*S.card*q/(1-q+S.card*q))) := by
  classical
  have hs := selection_size I hk
  obtain ⟨x,_⟩ := card_pos.mp (lt_trans Nat.zero_lt_one hs)
  have hd := (D.tv_nonneg x).trans_eq (he x)
  rcases hd.eq_or_lt with h|h
  · rw [← h]
    have hz (y : X) : D.tv y = 0 := (he y).trans h.symm
    obtain ⟨A⟩ := marks_exist (I := I) (V := V) hs (hk.trans_le (min_le_left _ _))
    let r := row (uniformBase V q)
    have hn (y : X) : 0 ≤ r y := sum_nonneg fun v _ => (uniform_pos h1 y v).le
    have hub (P : Law I X V) (f : Family P q) : price P D ≤ q + gain D.tv r (pick S) q := by
      simp [f.no_variation hz, gain, fee, hz]
    have H : Sharp I V D q (q + gain D.tv r (pick S) q) :=
      ⟨hub,sharp_from_gain A D hq h1 hn (uniform_sum V q) hub⟩
    simpa [gain, fee, hz] using H
  · have ht : Top S D.tv := by intro a _ b _; simp [he]
    obtain ⟨_,_,_,⟨l,⟨hl,_,hb⟩,_⟩,H⟩ := theorem_five I V D hq h1 hk ht
      ⟨x, h.trans_eq (he x).symm⟩
    have hm := H l hl hb
    have hd' : D.tv = fun _ => d := funext he
    rw [hd'] at hb hm
    rwa [constant_bonus hd hq hl hb] at hm

end Main

/-! Equality for strictly positive laws. First certify that no individual
    reservation at u = C can be enlarged. This does not assume that C is
    optimal for general laws. -/
section Tight
variable {P : Law I X V} {D : Device X Z} {q : ℝ}

theorem Family.tight (h : Family P q)
    (eq : price P D = q + ∑ x, penalty P D x)
    (x : X) (z : Z) (v : V x)
    (slack : ∑ w, policy P D x z w < D.a x z * low P x) :
    ∃ i, demand P D i x z v (low P x) = policy P D x z v := by
  let T := policy P D
  let L := fun y k => D.a y k * low P y - ∑ w, T y k w
  let U := fun y k w => univ.inf' univ_nonempty (fun i => demand P D i y k w (low P y))
  let F : Reserve V Z := fun y k w =>
    min (U y k w) (T y k w + L y k / Fintype.card (V y))
  have ht := h.policy_ok D
  have hn (y : X) (k : Z) : 0 ≤ L y k := sub_nonneg.mpr (ht.supply y k)
  have inc (y : X) (k : Z) (w : V y) : T y k w ≤ F y k w :=
    le_min (le_inf' _ _ fun i _ => ht.need i y k w)
      (le_add_of_nonneg_right (div_nonneg (hn y k) (Nat.cast_nonneg _)))
  have ok : Feasible P D (low P) F := by
    refine ⟨ht.un,ht.cap,fun y k w => (ht.tn y k w).trans (inc y k w),?_,?_⟩
    · intro y k
      refine (sum_le_sum (s := univ) (fun w => fun _ =>
        min_le_right (U y k w) (T y k w + L y k / Fintype.card (V y)))).trans ?_
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      by_cases hc : (Fintype.card (V y) : ℝ) = 0
      · rw [hc, zero_mul, add_zero]
        exact ht.supply y k
      rw [mul_div_cancel₀ _ hc]
      exact le_of_eq (add_sub_cancel _ _)
    · exact fun i y k w => (min_le_left _ _).trans (inf'_le _ (mem_univ i))
  have hc : price P D ≤ 1 - ∑ y, survive F y :=
    csInf_le ⟨q,h.cost_lower D⟩ ⟨_,_,ok,rfl⟩
  have he : ∑ y, survive T y = ∑ y, survive F y := by
    refine le_antisymm (sum_le_sum fun y _ =>
      sum_le_sum fun k _ => sum_le_sum fun w _ => inc y k w) ?_
    dsimp only [T]
    simp only [policy_value, sum_sub_distrib, h.fixed]
    linarith
  have ep := (sum_eq_sum_iff_of_le (fun y _ => sum_le_sum fun k _ =>
    sum_le_sum fun w _ => inc y k w)).mp he x (mem_univ x)
  have ez := (sum_eq_sum_iff_of_le (fun k _ => sum_le_sum fun w _ =>
    inc x k w)).mp ep z (mem_univ z)
  have ev := (sum_eq_sum_iff_of_le (fun w _ => inc x z w)).mp ez v (mem_univ v)
  haveI : Nonempty (V x) := ⟨v⟩
  have hs : T x z v < T x z v + L x z / Fintype.card (V x) :=
    lt_add_of_pos_right _ (div_pos (sub_pos.mpr slack) (Nat.cast_pos.mpr Fintype.card_pos))
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => demand P D i x z v (low P x))
  refine ⟨i,hi.symm.trans ?_⟩
  exact le_antisymm (le_of_not_gt fun hu =>
    (lt_min hu hs).ne ev) (le_inf' _ _ fun j _ => ht.need j x z v)

def Covered (P : Law I X V) :=
  ∀ x v, ∃ i, mass P i x = high P x ∧ P i x v = common P x v

theorem Family.common_pos (hp : ∀ i x v, 0 < P i x v) (x : X) (v : V x) :
    0 < common P x v := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => P i x v)
  exact (hp i x v).trans_eq hi.symm

theorem Family.rest_pos [∀ x, Nonempty (V x)] (hp : ∀ i x v, 0 < P i x v) (x : X) :
    0 < rest P x :=
  sum_pos (fun v _ => Family.common_pos hp x v) univ_nonempty

theorem Family.covered (h : Family P q) (hp : ∀ i x v, 0 < P i x v)
    (hw : ∀ x, 0 < width P x) (hd : ∀ x, 0 < D.tv x)
    (eq : price P D = q + ∑ x, penalty P D x) : Covered P := by
  intro x v
  have hc := Family.common_pos hp x v
  have hr : 0 < rest P x := hc.trans_le
    (single_le_sum (f := common P x) (fun w _ => h.common_nn x w) (mem_univ v))
  have hl := hr.trans_le (rest_low P x)
  have hm := hl.trans_le (low_high P x)
  have hz : ∃ z, D.b x z < D.a x z := by
    by_contra! hno
    have he : D.tv x = 0 := sum_eq_zero fun z _ => max_eq_right (sub_nonpos.mpr (hno z))
    exact (hd x).ne' he
  obtain ⟨z,hz⟩ := hz
  have hg := sub_pos.mpr hz
  let L := rate (D.a x z) (D.b x z) (low P x) (high P x)
  have hL : L = D.b x z + (D.a x z - D.b x z) * (low P x / high P x) := by
    dsimp only [L, rate]
    rw [max_eq_left hg.le, sub_div, div_self hm.ne']
    ring
  have hLp : 0 < L := hL.symm ▸ add_pos_of_nonneg_of_pos (D.bn x z)
    (mul_pos hg (div_pos hl hm))
  have hLa : L < D.a x z := by
    dsimp only [L, rate]
    exact sub_lt_self _ (mul_pos (hg.trans_le (le_max_left _ _)) (div_pos (hw x) hm))
  have slack : ∑ w, policy P D x z w < D.a x z * low P x := by
    unfold policy
    rw [← sum_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (rest_low P x) hLp.le).trans_lt
      (mul_lt_mul_of_pos_right hLa hl)
  obtain ⟨i,hi⟩ := h.tight eq x z v slack
  have hi0 := hl.trans_le (low_le P i x)
  have hpm := le_high P i x
  have he : P i x v * (D.b x z + (D.a x z - D.b x z) * (low P x / mass P i x)) =
      common P x v * L := hi
  have hmass : mass P i x = high P x := by
    by_contra hne
    have ht := div_lt_div_of_pos_left hl hi0 (lt_of_le_of_ne hpm hne)
    rw [hL] at he
    have ht' := mul_lt_mul_of_pos_left
      (add_lt_add_left (mul_lt_mul_of_pos_left ht hg) (D.b x z)) (hp i x v)
    rw [← hL,he,← hL] at ht'
    exact (not_lt.mpr (mul_le_mul_of_nonneg_right (common_le P i x v) hLp.le)) ht'
  rw [hmass, ← hL] at he
  exact ⟨i,hmass,mul_right_cancel₀ hLp.ne' he⟩

end Tight

section Equality
variable {P : Law I X V} {D : Device X Z} {q l : ℝ} {S : Finset X}

theorem Family.covered_value (h : Family P q) (D : Device X Z)
    (hr : ∀ x, 0 < rest P x) (hc : ∀ x, low P x = rest P x)
    (cov : Covered P) : price P D = q + ∑ x, penalty P D x := by
  refine le_antisymm (h.signal_bound D) (le_csInf (h.has_cost D) ?_)
  rintro _ ⟨u,t,f,rfl⟩
  have ht (x : X) (z : Z) : ∑ v, t x z v ≤ ∑ v, policy P D x z v := by
    have hu : u x ≤ low P x := le_inf' _ _ fun i _ => f.cap i x
    rcases le_total (D.a x z) (D.b x z) with hz|hz
    · refine (f.supply x z).trans ((mul_le_mul_of_nonneg_left hu (D.an x z)).trans_eq ?_)
      unfold policy rate
      rw [max_eq_right (sub_nonpos.mpr hz), zero_mul, sub_zero, ← sum_mul, hc, mul_comm]
      rfl
    have hg := sub_nonneg.mpr hz
    have hm := (hr x).trans_le ((rest_low P x).trans (low_high P x))
    refine sum_le_sum fun v _ => ?_
    obtain ⟨i,hi,hv⟩ := cov x v
    refine (f.need i x z v).trans ?_
    unfold demand policy rate
    rw [hi,hv,max_eq_left hg,sub_div,div_self hm.ne']
    apply mul_le_mul_of_nonneg_left _ (h.common_nn x v)
    linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hm.le) hg]
  have hs : ∑ x, survive t x ≤ ∑ x, survive (policy P D) x :=
    sum_le_sum fun x _ => sum_le_sum fun z _ => ht x z
  simp only [policy_value, sum_sub_distrib, h.fixed] at hs
  linarith

theorem penalty_exact (P : Law I X V) (D : Device X Z) (hq : 0 < q)
    (hc : ∀ x, low P x = rest P x) :
    ∑ x, penalty P D x = gain D.tv (rest P) (weights P q) q := by
  refine sum_congr rfl fun x _ => ?_
  unfold penalty fee weights width
  rw [mul_div_cancel₀ _ hq.ne', hc, add_sub_cancel]

theorem Family.equality_iff [∀ x, Nonempty (V x)] (h : Family P q)
    (hp : ∀ i x v, 0 < P i x v) (D : Device X Z) (hq : 0 < q) (hl : 0 < l)
    (hk : S.card = min (Fintype.card I) (Fintype.card X))
    (ht : Top S D.tv) (hs : S.Nonempty) :
    price P D = q + bonus S D.tv q l ↔
      gain D.tv (rest P) (weights P q) q = bonus S D.tv q l ∧
      (∀ x, low P x = rest P x) ∧ Covered P := by
  constructor
  · intro eq
    have hsig := h.signal_bound D
    have hpen := sum_le_sum (s := univ) fun x _ => h.penalty_le D hq x
    have ht' := top_bound D.tv_nonneg hq hl h.rest_nn h.fixed (h.budget hq hk) ht hs
    have ge : gain D.tv (rest P) (weights P q) q = bonus S D.tv q l :=
      le_antisymm ht' (by rw [eq] at hsig; exact (le_of_add_le_add_left hsig).trans hpen)
    have pe : ∑ x, penalty P D x = gain D.tv (rest P) (weights P q) q :=
      le_antisymm hpen (by rw [ge]; exact le_of_add_le_add_left (eq ▸ hsig))
    have he (x : X) := (sum_eq_sum_iff_of_le (fun y _ =>
      h.penalty_le D hq y)).mp pe x (mem_univ x)
    have pos (x : X) : 0 < D.tv x ∧ 0 < width P x := by
      obtain ⟨j,_,hi,ho⟩ := cutoff ht hs
      have hx := ((budget_bound D.tv_nonneg hq hl h.rest_nn h.fixed (h.budget hq hk)
        (c := coeff (D.tv j) l) (sq_nonneg _) (fun y hy => coeff_mono l (hi y hy))
        (fun y hy => coeff_mono l (ho y hy))).2.mp ge).1 x
      rw [weights,mul_div_cancel₀ _ hq.ne'] at hx
      have hpos := Family.rest_pos hp x
      have hw := sub_nonneg.mpr (low_high P x)
      constructor
      · by_contra! hz
        have h0 := le_antisymm hz (D.tv_nonneg x)
        simp [h0,ratio] at hx
        linarith
      · exact lt_of_le_of_ne hw fun e => hpos.ne'
          (hx.trans (by rw [← e, mul_zero]))
    refine ⟨ge,?_,h.covered hp (fun x => (pos x).2) (fun x => (pos x).1)
      (by rw [pe, ge, eq])⟩
    intro x
    have hx := he x
    unfold penalty fee weights at hx
    rw [mul_div_cancel₀ _ hq.ne'] at hx
    have hr := Family.rest_pos hp x
    have hn := mul_pos (mul_pos (pos x).1 hr) (pos x).2
    by_contra hne
    have hlt := lt_of_le_of_ne (rest_low P x) (Ne.symm hne)
    exact (div_lt_div_of_pos_left hn (add_pos hr (pos x).2)
      (show rest P x + width P x < high P x by unfold width; linarith)).ne hx
  · rintro ⟨ge,hc,cov⟩
    rw [h.covered_value D (Family.rest_pos hp) hc cov, penalty_exact P D hq hc, ge]
end Equality

/-! When can a strictly positive family realize the supremum?
    A single high input cannot cover its own excess. Counting two
    high inputs per word forces at least 2n inputs. -/
section Necessity
variable {P : Law I X V} {D : Device X Z} {q l : ℝ} {S : Finset X}

theorem Covered.double (cov : Covered P) (x : X) :
    2 * width P x ≤ ∑ i, (mass P i x - rest P x) := by
  classical
  have nn (i : I) : 0 ≤ mass P i x - rest P x := sub_nonneg.mpr (rest_le P i x)
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => mass P i x)
  change high P x = mass P i x at hi
  by_cases h : ∀ v, P i x v = common P x v
  · have he : high P x = rest P x := hi.trans (sum_congr rfl fun v _ => h v)
    refine le_trans ?_ (sum_nonneg (fun j _ => nn j))
    unfold width
    linarith [rest_low P x]
  push_neg at h
  obtain ⟨v,hv⟩ := h
  obtain ⟨j,hj,hc⟩ := cov x v
  have hne : i ≠ j := by rintro rfl; exact hv hc
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := {i,j}) (subset_univ _)
    (f := fun k => mass P k x - rest P x) (fun k _ _ => nn k))
  rw [sum_pair hne, hj, ← hi]
  unfold width
  linarith [rest_low P x]

theorem Family.double_budget (h : Family P q) (hq : 0 < q) (cov : Covered P) :
    2 * ∑ x, weights P q x ≤ Fintype.card I := by
  unfold weights
  rw [← sum_div, ← mul_div_assoc, div_le_iff hq, mul_sum]
  refine (sum_le_sum (fun x _ => cov.double x)).trans_eq ?_
  rw [sum_comm]
  simp [h.residual_sum]

theorem Family.necessary [Nonempty X] [∀ x, Nonempty (V x)] (h : Family P q)
    (hp : ∀ i x v, 0 < P i x v) (D : Device X Z) (hq : 0 < q) (hl : 0 < l)
    (hk : S.card = min (Fintype.card I) (Fintype.card X))
    (ht : Top S D.tv) (hs : S.Nonempty) (he : price P D = q + bonus S D.tv q l) :
    (∀ x, l < D.tv x) ∧ 2 * Fintype.card X ≤ Fintype.card I := by
  obtain ⟨ge,_,cov⟩ := (h.equality_iff hp D hq hl hk ht hs).mp he
  obtain ⟨j,_,hi,ho⟩ := cutoff ht hs
  obtain ⟨pr,pc⟩ := (budget_bound D.tv_nonneg hq hl h.rest_nn h.fixed (h.budget hq hk)
    (c := coeff (D.tv j) l) (sq_nonneg _) (fun y hy => coeff_mono l (hi y hy))
    (fun y hy => coeff_mono l (ho y hy))).2.mp ge
  have active (x : X) : l < D.tv x := by
    by_contra! hle
    have hz := gap_scale (D.tv_nonneg x) hl
    rw [gap_zero hle] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_right (Real.sqrt_pos.mpr hl).ne'
    exact (Family.rest_pos hp x).ne' ((pr x).trans (by rw [h0,zero_mul]))
  have hc : 0 < coeff (D.tv j) l :=
    pow_pos ((sub_pos.mpr (Real.sqrt_lt_sqrt hl.le (active j))).trans_le
      (le_max_left _ _)) 2
  have hd := h.double_budget hq cov
  rw [mul_left_cancel₀ hc.ne' pc.1] at hd
  have hnat : 2 * S.card ≤ Fintype.card I := by exact_mod_cast hd
  refine ⟨active, ?_⟩
  rw [hk] at hnat
  rcases le_total (Fintype.card X) (Fintype.card I) with hn|hn
  · rwa [min_eq_right hn] at hnat
  · rw [min_eq_left hn] at hnat
    have := Fintype.card_pos (α := I)
    omega

end Necessity

/-- Two placements per word suffice. Any extra inputs may repeat a placement. -/
theorem placements (I : Type*) [Fintype I] [Nontrivial X]
    (V : X → Type*) [∀ x, Nontrivial (V x)]
    (hn : 2 * Fintype.card X ≤ Fintype.card I) :
    ∃ (g : I → X) (a : I → (x : X) → V x),
      (∀ x, ∃ i, g i ≠ x) ∧ (∀ x v, ∃ i, g i = x ∧ a i x ≠ v) := by
  classical
  have hc : Fintype.card (Bool × X) ≤ Fintype.card I := by
    simpa [Fintype.card_prod] using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f := Function.invFun e
  have hf : ∀ p, f (e p) = p := Function.leftInverse_invFun e.injective
  let u : ∀ x, V x := fun x => Classical.arbitrary (V x)
  choose w hw using fun x => exists_ne (u x)
  refine ⟨fun i => (f i).2, fun i x => if (f i).1 then w x else u x, ?_, ?_⟩
  · intro x
    obtain ⟨y,hy⟩ := exists_ne x
    exact ⟨e (false,y), by simp [hf,hy]⟩
  intro x v
  by_cases hv : u x = v
  · exact ⟨e (true,x), by simp [hf, ← hv, hw]⟩
  · exact ⟨e (false,x), by simp [hf,hv]⟩

section Positive
variable [Nontrivial X] {S : Finset X} {q l : ℝ}

/-- Realize any strictly positive common row allocation with full width q
    and simultaneous column coverage, regardless of the reporting laws. -/
theorem paired (I : Type*) [Fintype I] [Nonempty I] (V : X → Type*) [∀ x, Fintype (V x)]
    [∀ x, Nontrivial (V x)] (hn : 2 * Fintype.card X ≤ Fintype.card I) (hq : 0 < q)
    {r : X → ℝ} (hp : ∀ x, 0 < r x) (hs : ∑ x, r x = 1-q) :
    ∃ P : Law I X V, Family P q ∧ (∀ i x v, 0 < P i x v) ∧
      (∀ x, low P x = rest P x) ∧ Covered P ∧ rest P = r ∧ (∀ x, width P x = q) := by
  classical
  obtain ⟨g,a,miss,hit⟩ := placements I V hn
  let B : Base V := fun x _ => r x / Fintype.card (V x)
  let P : Law I X V := fun i x v =>
    B x v + if g i = x ∧ v = a i x then q else 0
  have hB (x : X) : row B x = r x := by
    simp only [row,B,sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card (V x)).ne'
  have hb (i : I) (x : X) (v : V x) : B x v ≤ P i x v := by
    dsimp only [P]
    split <;> linarith
  have pos (i : I) (x : X) (v : V x) : 0 < P i x v :=
    (div_pos (hp x) (Nat.cast_pos.mpr Fintype.card_pos)).trans_le (hb i x v)
  have hm (i : I) (x : X) : mass P i x = r x + if g i = x then q else 0 := by
    rw [← hB x]
    by_cases he : g i = x <;> simp [P, mass, row, he, sum_add_distrib]
  have hc (x : X) (v : V x) : common P x v = B x v := by
    obtain ⟨i,hi⟩ := miss x
    refine le_antisymm ((common_le P i x v).trans_eq ?_) (le_inf' _ _ fun j _ => hb j x v)
    simp [P,hi]
  have hr : rest P = r := funext fun x => (sum_congr rfl fun v _ => hc x v).trans (hB x)
  have hl (x : X) : low P x = rest P x := by
    obtain ⟨i,hi⟩ := miss x
    refine le_antisymm ((low_le P i x).trans_eq ?_) (rest_low P x)
    simp [hm,hr,hi]
  have hh (x : X) : high P x = r x + q := by
    obtain ⟨i,hi,_⟩ := hit x (Classical.arbitrary (V x))
    refine le_antisymm (sup'_le _ _ ?_) (le_trans ?_ (le_high P i x))
    · intro j _
      rw [hm]
      split <;> linarith
    · simp [hm,hi]
  refine ⟨P,⟨fun i x v => (pos i x v).le,?_,by rwa [hr]⟩,pos,hl,?_,hr,?_⟩
  · intro i
    simp only [hm,sum_add_distrib,hs,sum_ite_eq,mem_univ,if_true]
    ring
  · intro x v
    obtain ⟨i,hi,hv⟩ := hit x v
    refine ⟨i,by simp [hm,hh,hi],?_⟩
    rw [hc]
    simp [P,Ne.symm hv]
  · intro x
    rw [width,hh,hl,hr,add_sub_cancel_left]

/-- Membership, stronger than the least-upper-bound assertion.
    No positive family attains (6) unless every word is active and
    there are at least twice as many inputs as first words. -/
theorem positive_iff (I : Type*) [Fintype I] [Nontrivial I]
    (V : X → Type*) [∀ x, Fintype (V x)] [∀ x, Nontrivial (V x)]
    (D : Device X Z) (hq : 0 < q) (hl : 0 < l)
    (hk : S.card = min (Fintype.card I) (Fintype.card X)) (ht : Top S D.tv)
    (hb : Balance S D.tv q l) :
    q + bonus S D.tv q l ∈ positivePrices I V D q ↔
      (∀ x, l < D.tv x) ∧ 2 * Fintype.card X ≤ Fintype.card I := by
  classical
  have hs := card_pos.mp (lt_trans Nat.zero_lt_one (selection_size I hk))
  constructor
  · rintro ⟨P,h,hp,he⟩
    exact h.necessary hp D hq hl hk ht hs he.symm
  rintro ⟨ha,hn⟩
  have hu : S = univ := eq_univ_of_card S (hk.trans (min_eq_right (by omega)))
  have hp (x : X) : 0 < water S D.tv q l x := by
    have ht' : 0 < ratio (D.tv x) l := by
      have hd := (sub_pos.mpr (Real.sqrt_lt_sqrt hl.le (ha x))).trans_le (le_max_left _ 0)
      by_contra! h
      have h0 := mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg l)
      rw [gap_scale (D.tv_nonneg x) hl] at h0
      exact hd.not_le h0
    simpa [water,pick,hu] using mul_pos ht' hq
  obtain ⟨P,h,hpos,hc,cov,hr,hw⟩ := paired I V hn hq hp (water_sum hb)
  have hw' : weights P q = pick S := by
    funext x
    simp [weights,hw,pick,hu,hq.ne']
  refine ⟨P,h,hpos,((h.equality_iff hpos D hq hl hk ht hs).mpr ⟨?_,hc,cov⟩).symm⟩
  rw [hr,hw',water_gain D.tv_nonneg hq hl hb]

end Positive

/-! Existence of a minimizing feedback plan and the residual probability
    accounting. No compactness in the family P is used for sharpness. -/
section Allocation
variable {P : Law I X V} {D : Device X Z} {q : ℝ}
  {u : X → ℝ} {t : Reserve V Z}

abbrev Plan (V : X → Type*) (Z : Type*) := (X → ℝ) × Reserve V Z

theorem closed_plans (P : Law I X V) (D : Device X Z) :
    IsClosed {p : Plan V Z | Feasible P D p.1 p.2} := by
  have cu (x : X) : Continuous (fun p : Plan V Z => p.1 x) :=
    (continuous_apply x).comp continuous_fst
  have ct (x : X) (z : Z) (v : V x) : Continuous (fun p : Plan V Z => p.2 x z v) :=
    (continuous_apply v).comp ((continuous_apply z).comp
      ((continuous_apply x).comp continuous_snd))
  have eq (p : Plan V Z) : Feasible P D p.1 p.2 ↔
      (∀ x, 0 ≤ p.1 x) ∧ (∀ i x, p.1 x ≤ mass P i x) ∧
      (∀ x z v, 0 ≤ p.2 x z v) ∧ (∀ x z, ∑ v, p.2 x z v ≤ D.a x z * p.1 x) ∧
      (∀ i x z v, p.2 x z v ≤ demand P D i x z v (p.1 x)) :=
    ⟨fun h => ⟨h.un,h.cap,h.tn,h.supply,h.need⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
  simp only [eq, Set.setOf_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · rw [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (cu x)
  · rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    rw [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_le (cu x) continuous_const
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun z =>
      isClosed_iInter fun v => isClosed_le continuous_const (ct x z v)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun z =>
      isClosed_le (continuous_finset_sum _ fun v _ => ct x z v) (continuous_const.mul (cu x))
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun z =>
      isClosed_iInter fun v => isClosed_le (ct x z v) (continuous_const.mul
        (continuous_const.add (continuous_const.mul ((cu x).div_const (mass P i x)))))

theorem compact_plans (P : Law I X V) (D : Device X Z) :
    IsCompact {p : Plan V Z | Feasible P D p.1 p.2} := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let K := {p : Plan V Z | Feasible P D p.1 p.2}
  let b : Plan V Z := (mass P i, fun x z _ => D.a x z * mass P i x)
  have sub : K ⊆ Set.Icc 0 b := by
    intro p (f : Feasible P D p.1 p.2)
    refine ⟨⟨f.un,f.tn⟩,⟨f.cap i,?_⟩⟩
    intro x z v
    exact (single_le_sum (f := p.2 x z) (fun w _ => f.tn x z w) (mem_univ v)).trans
      ((f.supply x z).trans (mul_le_mul_of_nonneg_left (f.cap i x) (D.an x z)))
  exact isCompact_Icc.of_isClosed_subset (closed_plans P D) sub

theorem Family.optimal_plan (h : Family P q) (D : Device X Z) :
    IsLeast (costs P D) (price P D) := by
  let K := {p : Plan V Z | Feasible P D p.1 p.2}
  have hc : IsCompact K := compact_plans P D
  let F := fun p : Plan V Z => 1 - ∑ x, survive p.2 x
  have cont : Continuous F := continuous_const.sub (continuous_finset_sum _ fun x _ =>
    continuous_finset_sum _ fun z _ => continuous_finset_sum _ fun v _ =>
      (continuous_apply v).comp ((continuous_apply z).comp
        ((continuous_apply x).comp continuous_snd)))
  obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn
    (show K.Nonempty from ⟨(low P, policy P D),h.policy_ok D⟩) cont.continuousOn
  have he : IsLeast (costs P D) (F p) := by
    refine ⟨⟨p.1,p.2,hp,rfl⟩, ?_⟩
    rintro _ ⟨u,t,f,rfl⟩
    change F p ≤ F (u,t)
    exact (isMinOn_iff.mp hm) (u,t) f
  unfold price
  rwa [he.csInf_eq]

theorem Feasible.read_mass (f : Feasible P D u t) (h : Family P q) (i : I) :
    (∀ x, 0 ≤ mass P i x - u x) ∧
    ∑ x, (mass P i x - u x) = 1 - ∑ x, u x :=
  ⟨fun x => sub_nonneg.mpr (f.cap i x), by rw [sum_sub_distrib,h.norm]⟩

theorem Feasible.residual (f : Feasible P D u t) (i : I) (x : X) (z : Z) :
    (∀ v, 0 ≤ demand P D i x z v (u x) - t x z v) ∧
    ∑ v, (demand P D i x z v (u x) - t x z v) =
      (D.a x z * u x - ∑ v, t x z v) + D.b x z * (mass P i x - u x) := by
  refine ⟨fun v => sub_nonneg.mpr (f.need i x z v), ?_⟩
  unfold demand
  rw [sum_sub_distrib, ← sum_mul]
  change mass P i x * _ - _ = _
  by_cases hm : mass P i x = 0
  · have hu := le_antisymm ((f.cap i x).trans_eq hm) (f.un x)
    simp [hm,hu]
  field_simp
  ring

/-- Chapter 1, equation (2), before maximizing the scalar argument. -/
def column (P : Law I X V) (D : Device X Z) (x : X) (a : ℝ) (z : Z) (v : V x) :=
  univ.inf' univ_nonempty (fun i => demand P D i x z v a)

def slice (P : Law I X V) (D : Device X Z) (x : X) (a : ℝ) :=
  ∑ z, min (D.a x z * a) (∑ v, column P D x a z v)

theorem Feasible.slice_le (f : Feasible P D u t) (x : X) :
    survive t x ≤ slice P D x (u x) :=
  sum_le_sum fun z _ => le_min (f.supply x z)
    (sum_le_sum fun v _ => le_inf' _ _ fun i _ => f.need i x z v)

theorem Family.slice_plan (h : Family P q) (D : Device X Z)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ low P x) :
    ∃ t, Feasible P D u t ∧ ∀ x, survive t x = slice P D x (u x) := by
  let C := fun x => column P D x (u x)
  let B := fun x z => ∑ v, C x z v
  let A := fun x z => min (D.a x z * u x) (B x z)
  let t : Reserve V Z := fun x z v => C x z v * (A x z / B x z)
  have cap (i : I) (x : X) := (hu x).2.trans (low_le P i x)
  have cn (x : X) (z : Z) (v : V x) : 0 ≤ C x z v := by
    refine le_inf' _ _ fun i _ => ?_
    rw [demand_joint h]
    exact mul_nonneg (add_nonneg (mul_nonneg (D.an x z) (hu x).1)
      (mul_nonneg (D.bn x z) (sub_nonneg.mpr (cap i x))))
      (div_nonneg (h.nn i x v) ((hu x).1.trans (cap i x)))
  have bn (x : X) (z : Z) : 0 ≤ B x z := sum_nonneg fun v _ => cn x z v
  have an (x : X) (z : Z) : 0 ≤ A x z :=
    le_min (mul_nonneg (D.an x z) (hu x).1) (bn x z)
  have ab (x : X) (z : Z) : A x z ≤ B x z := min_le_right _ _
  have total (x : X) (z : Z) : ∑ v, t x z v = A x z := by
    dsimp only [t]
    rw [← sum_mul]
    change B x z * _ = _
    rcases (bn x z).eq_or_lt with he|he
    · rw [← he, zero_mul]
      exact le_antisymm (an x z) ((ab x z).trans_eq he.symm)
    exact mul_div_cancel₀ _ he.ne'
  refine ⟨t,⟨fun x => (hu x).1,cap,?_,?_,?_⟩,fun x => sum_congr rfl fun z _ => total x z⟩
  · exact fun x z v => mul_nonneg (cn x z v) (div_nonneg (an x z) (bn x z))
  · exact fun x z => (total x z).trans_le (min_le_left _ _)
  · intro i x z v
    have hd : A x z / B x z ≤ 1 := by
      rcases (bn x z).eq_or_lt with he|he
      · simp [← he]
      exact (div_le_one he).mpr (ab x z)
    exact (mul_le_of_le_one_right (cn x z v) hd).trans
      (inf'_le (fun j => demand P D j x z v (u x)) (mem_univ i))

/-- Independent maximizers exist at all words, and their sum gives the
    global optimal survival. Changing a single word preserves feasibility. -/
theorem Family.formula (h : Family P q) (D : Device X Z) :
    ∃ u : X → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ low P x) ∧
      (∀ x a, 0 ≤ a → a ≤ low P x → slice P D x a ≤ slice P D x (u x)) ∧
      price P D = 1 - ∑ x, slice P D x (u x) := by
  classical
  obtain ⟨u,t,f,he⟩ := (h.optimal_plan D).1
  have hu (x : X) : 0 ≤ u x ∧ u x ≤ low P x :=
    ⟨f.un x,le_inf' _ _ fun i _ => f.cap i x⟩
  have bound (w : X → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ low P x) :
      price P D ≤ 1 - ∑ x, slice P D x (w x) := by
    obtain ⟨s,fs,es⟩ := h.slice_plan D hw
    exact (h.optimal_plan D).2 ⟨w,s,fs,by simp only [es]⟩
  have eq : price P D = 1 - ∑ x, slice P D x (u x) :=
    le_antisymm (bound u hu) ((sub_le_sub_left
      (sum_le_sum fun x _ => f.slice_le x) _).trans_eq he.symm)
  refine ⟨u,hu,?_,eq⟩
  intro x a h0 h1
  by_contra! hl
  let w := fun y => if y = x then a else u y
  have hw (y : X) : 0 ≤ w y ∧ w y ≤ low P y := by
    by_cases hy : y = x
    · simpa [w,hy] using And.intro h0 h1
    · simpa [w,hy] using hu y
  have ht : ∑ y, slice P D y (u y) < ∑ y, slice P D y (w y) := by
    refine sum_lt_sum ?_ ⟨x,mem_univ _,by simpa [w] using hl⟩
    intro y _
    by_cases hy : y = x
    · simpa [w,hy] using hl.le
    · simp [w,hy]
  linarith [bound w hw]

end Allocation

end LeanWater

#print axioms LeanWater.top_exists
#print axioms LeanWater.dual
#print axioms LeanWater.knapsack
#print axioms LeanWater.level_unique
#print axioms LeanWater.budget_bound
#print axioms LeanWater.water_gain
#print axioms LeanWater.Family.no_variation
#print axioms LeanWater.theorem_five
#print axioms LeanWater.equal_variation
#print axioms LeanWater.Family.equality_iff
#print axioms LeanWater.positive_iff
#print axioms LeanWater.Family.optimal_plan
#print axioms LeanWater.Feasible.residual
#print axioms LeanWater.Family.formula
