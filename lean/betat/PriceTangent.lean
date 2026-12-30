import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Real
noncomputable section
namespace PriceTangent

/-!
Finite pricing with exponential remainders. All prices in the graph are in units of W.
The vertex, column and resource sets can have unrelated finite types.
-/

/-- The remainder at the tangent to exp at zero. -/
def rem (d : ℝ) := exp d - 1 - d

theorem rem_nonneg (d : ℝ) : 0 ≤ rem d := by
  unfold rem
  linarith [add_one_le_exp d]

theorem exp_tangent (d u : ℝ) : exp d * (u - d + 1) ≤ exp u := by
  calc
    _ ≤ exp d * exp (u - d) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add, add_sub_cancel]

theorem abs_le_rem (d : ℝ) : |d| ≤ rem d + 1 := by
  have h : 2 * d ≤ exp d := by
    by_cases hd : 0 ≤ d
    · have he : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
      linarith [mul_le_mul_of_nonneg_right he hd, exp_tangent 1 d]
    · linarith [exp_pos d]
  unfold rem
  exact abs_le.mpr ⟨by linarith [exp_pos d], by linarith⟩

variable {X J ι : Type*} [Fintype X] [Fintype J] [Fintype ι]

/-- Subprobability Jensen with the missing atom at zero. The tangent is taken at
the proposed lower bound d, which need not be the barycentre. -/
theorem tangent_sum (f u : X → ℝ) (d : ℝ) (hf : ∀ z, 0 ≤ f z)
    (hm : ∑ z, f z ≤ 1) (hd : d ≤ ∑ z, f z * u z) :
    d + rem d ≤ ∑ z, f z * (exp (u z) - 1) := by
  have h0 : exp d * (1 - d) ≤ 1 := by
    have h := exp_tangent d 0
    rw [exp_zero] at h
    linarith
  have h1 := mul_le_mul_of_nonneg_left (sub_nonneg.mpr h0) (sub_nonneg.mpr hm)
  have h2 := mul_le_mul_of_nonneg_left hd (exp_pos d).le
  calc
    d + rem d ≤ (∑ z, f z * u z) * exp d +
        (∑ z, f z) * (exp d * (1 - d) - 1) := by unfold rem; linarith
    _ ≤ _ := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      linarith [mul_le_mul_of_nonneg_left (exp_tangent d (u z)) (hf z)]

/-- The two terms in (6) and the floor, with prices shifted and scaled. -/
def reward (ρ V : X → ℝ) (x z : X) :=
  log (max (max 1 (ρ x / ρ z)) ((V x - V z) / 4))

def toll (D : X → X → Finset ι) (a : X → ι → ℝ) (x z : X) :=
  ∑ i ∈ D x z, a x i

def spend (p : ι → ℝ) (a : X → ι → ℝ) (x : X) := ∑ i, p i * a x i

/-- A single packing for all columns. Each resource is charged at most p i.
The last field can be checked directly on the certificate, without solving the LP. -/
structure Packing [DecidableEq ι] (D : X → X → Finset ι) (p : ι → ℝ) (ρ V : X → ℝ)
    (f : X → X → ℝ) : Prop where
  nonneg : ∀ x z, 0 ≤ f x z
  self : ∀ x, f x x = 0
  capacity : ∀ x i, (∑ z, if i ∈ D x z then f x z else 0) ≤ p i
  covers : ∀ x, V x ≤ ∑ z, f x z * reward ρ V x z

section Graph
variable [DecidableEq ι]
variable {D : X → X → Finset ι} {p : ι → ℝ} {ρ V : X → ℝ} {f : X → X → ℝ}
    {a : X → ι → ℝ}

/-- Charge each edge to every resource in its label. -/
theorem Packing.budget (P : Packing D p ρ V f) (ha : ∀ x i, 0 ≤ a x i) (x : X) :
    ∑ z, f x z * toll D a x z ≤ spend p a x := by
  classical
  calc
    _ = ∑ i, (∑ z, if i ∈ D x z then f x z else 0) * a x i := by
      simp only [sum_mul]
      rw [sum_comm (s := (univ : Finset ι))]
      refine sum_congr rfl fun z _ => ?_
      rw [toll, mul_sum]
      simp only [ite_mul, zero_mul, ← sum_filter]
      simp
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (P.capacity x i) (ha x i)

theorem Packing.row (P : Packing D p ρ V f) (hp : ∑ i, p i = 1)
    (sep : ∀ x z, x ≠ z → (D x z).Nonempty) (x : X) : ∑ z, f x z ≤ 1 := by
  have h := P.budget (a := fun _ _ => 1) (fun _ _ => zero_le_one) x
  simp only [spend, mul_one, hp] at h
  refine le_trans (sum_le_sum fun z _ => ?_) h
  by_cases e : x = z
  · simp [e, P.self]
  · obtain ⟨i, hi⟩ := sep x z e
    exact le_mul_of_one_le_right (P.nonneg x z)
      (single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) hi)

/-- Equation (D), including the entire tangent remainder. -/
theorem Packing.tangent_D (P : Packing D p ρ V f) (hp : ∑ i, p i = 1)
    (sep : ∀ x z, x ≠ z → (D x z).Nonempty) (ha : ∀ x i, 0 ≤ a x i) (x : X) :
    V x - spend p a x + rem (V x - spend p a x) ≤
      ∑ z, f x z * (exp (reward ρ V x z - toll D a x z) - 1) := by
  apply tangent_sum _ (fun z => reward ρ V x z - toll D a x z) _
    (P.nonneg x) (P.row hp sep x)
  simp only [mul_sub, sum_sub_distrib]
  exact sub_le_sub (P.covers x) (P.budget ha x)

/-- Stronger second half of (C). Only changed coordinates matter, and each
positive change is bounded by the entire toll. -/
theorem spend_gap (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ha : ∀ x i, 0 ≤ a x i) (same : ∀ x z i, i ∉ D x z → a x i = a z i)
    (x z : X) : spend p a x - spend p a z ≤ toll D a x z := by
  have h : 0 ≤ toll D a x z := sum_nonneg fun i _ => ha x i
  unfold spend
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, p i * toll D a x z := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      by_cases hi : i ∈ D x z
      · exact (sub_le_self _ (ha z i)).trans (single_le_sum (fun j _ => ha x j) hi)
      · simpa [same x z i hi] using h
    _ = _ := by rw [← sum_mul, hs, one_mul]

theorem comparison_C (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ha : ∀ x i, 0 ≤ a x i) (same : ∀ x z i, i ∉ D x z → a x i = a z i)
    (x z : X) :
    exp (-toll D a x z) * (spend p a x - spend p a z) ≤ 1 / exp 1 := by
  have h := spend_gap hp hs ha same x z
  rw [exp_neg, inv_mul_eq_div, div_le_div_iff (exp_pos _) (exp_pos _)]
  linarith [exp_tangent 1 (toll D a x z), mul_le_mul_of_nonneg_right h (exp_pos 1).le]

end Graph

/-- The price branch is local to a column. -/
theorem price_edge {u v U T A : ℝ} (hA : 0 ≤ A)
    (hC : exp (-A) * (U - T) ≤ 1 / exp 1) :
    4 * ((u - v) / 4 * exp (-A) - 1) ≤
      exp (-A) * (rem (u - U) + rem (v - T)) := by
  have hx := (le_abs_self (u - U)).trans (abs_le_rem _)
  have hz := (neg_le_abs (v - T)).trans (abs_le_rem _)
  have ha : exp (-A) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hA)
  have he : 1 / exp 1 ≤ 1 := (div_le_iff (exp_pos 1)).mpr (by linarith [add_one_le_exp 1])
  have h := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hx hz) (exp_pos (-A)).le) hC
  linarith

/-- Unnormalised first moment of the remainder at each vertex. -/
def reserve (m d : J → X → ℝ) (x : X) := ∑ j, m j x * rem (d j x)

theorem reserve_nonneg {m : J → X → ℝ} (hm : ∀ j x, 0 ≤ m j x)
    (d : J → X → ℝ) (x : X) : 0 ≤ reserve m d x :=
  sum_nonneg fun j _ => mul_nonneg (hm j x) (rem_nonneg _)

/-- Integrate a fixed edge first. Here m j x is joint mass, not a conditional
law. Only the price branch draws on the remainder at either endpoint. -/
theorem fixed_edge {m U : J → X → ℝ} {ρ V : X → ℝ} (x z : X)
    (A : J → ℝ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hm : ∀ j y, 0 ≤ m j y) (marg : ∀ y, ∑ j, m j y = ρ y)
    (hr : ∀ y, 0 < ρ y) (hA : ∀ j, 0 ≤ A j)
    (shift : ∀ j, m j x * exp (-A j) ≤ q * m j z)
    (gap : ∀ j, exp (-A j) * (U j x - U j z) ≤ 1 / exp 1) :
    4 * (∑ j, m j x * (exp (reward ρ V x z - A j) - 1)) ≤
      reserve m (fun j y => V y - U j y) x + q * reserve m (fun j y => V y - U j y) z := by
  have hpos : 0 < max (max 1 (ρ x / ρ z)) ((V x - V z) / 4) :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  simp only [reward, sub_eq_add_neg (log _) _, exp_add, exp_log hpos]
  have hn := reserve_nonneg hm (fun j y => V y - U j y)
  have hpay := add_nonneg (hn x) (mul_nonneg hq (hn z))
  rcases le_total ((V x - V z) / 4) (max 1 (ρ x / ρ z)) with hlo | hprice
  · rw [max_eq_left hlo]
    refine le_trans ?_ hpay
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    rcases le_total (ρ x / ρ z) 1 with hfloor | hratio
    · rw [max_eq_left hfloor]
      refine sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hm j x) ?_
      rw [one_mul]
      exact sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hA j)))
    · rw [max_eq_right hratio]
      calc
        _ ≤ ∑ j, (m j z * (ρ x / ρ z) - m j x) := by
          refine sum_le_sum fun j _ => ?_
          have hs := (shift j).trans (mul_le_of_le_one_left (hm j z) hq1)
          linarith [mul_le_mul_of_nonneg_right hs (div_pos (hr x) (hr z)).le]
        _ = 0 := by
          rw [sum_sub_distrib, ← sum_mul, marg, marg, mul_div_cancel₀ _ (hr z).ne', sub_self]
  · rw [max_eq_right hprice, mul_sum]
    unfold reserve
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h := mul_le_mul_of_nonneg_left
      (price_edge (u := V x) (v := V z) (hA j) (gap j)) (hm j x)
    have hx := mul_le_of_le_one_right (hm j x)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (hA j)))
    have ho := mul_le_mul_of_nonneg_right hx (rem_nonneg (V x - U j x))
    have hi := mul_le_mul_of_nonneg_right (shift j) (rem_nonneg (V z - U j z))
    linarith

/-- Both directions of the edge sum, prior to absorption. -/
theorem two_sided_sum (f q : X → X → ℝ) (r : X → ℝ) (I : ℝ)
    (hr : ∀ x, 0 ≤ r x) (outgoing : ∀ x, ∑ z, f x z ≤ 1)
    (incoming : ∀ z, ∑ x, f x z * q x z ≤ I) :
    (∑ x, ∑ z, f x z * (r x + q x z * r z)) ≤ (1 + I) * ∑ x, r x := by
  simp only [mul_add, ← mul_assoc, sum_add_distrib]
  rw [add_mul, one_mul]
  refine add_le_add (sum_le_sum fun x _ => ?_) ?_
  · rw [← sum_mul]
    exact mul_le_of_le_one_left (hr x) (outgoing x)
  · rw [sum_comm, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (incoming z) (hr z)

section Average
variable [DecidableEq ι] {D : X → X → Finset ι} {p : ι → ℝ} {ρ V : X → ℝ}
    {f : X → X → ℝ}

/-- Average (D) with a fixed packing. The common price vector V fixes which
of the three branches of (6) applies to each ordered pair. -/
theorem Packing.average_remainder (P : Packing D p ρ V f) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (sep : ∀ x z, x ≠ z → (D x z).Nonempty) (hr : ∀ y, 0 < ρ y)
    (a : J → X → ι → ℝ) (ha : ∀ j x i, 0 ≤ a j x i)
    (same : ∀ j x z i, i ∉ D x z → a j x i = a j z i)
    (m : J → X → ℝ) (hm : ∀ j x, 0 ≤ m j x) (marg : ∀ x, ∑ j, m j x = ρ x)
    (q : X → X → ℝ) (hq : ∀ x z, 0 ≤ q x z) (hq1 : ∀ x z, q x z ≤ 1)
    (shift : ∀ j x z, m j x * exp (-toll D (a j) x z) ≤ q x z * m j z)
    (I : ℝ) (incoming : ∀ z, ∑ x, f x z * q x z ≤ I) :
    4 * ((∑ x, ∑ j, m j x * (V x - spend p (a j) x)) +
      ∑ x, reserve m (fun j y => V y - spend p (a j) y) x) ≤
      (1 + I) * ∑ x, reserve m (fun j y => V y - spend p (a j) y) x := by
  let d := fun j x => V x - spend p (a j) x
  let r := reserve m d
  let gain := fun j x z => exp (reward ρ V x z - toll D (a j) x z) - 1
  have hrow (x : X) :
      4 * ((∑ j, m j x * d j x) + r x) ≤ ∑ z, f x z * (r x + q x z * r z) := by
    calc
      _ = 4 * ∑ j, m j x * (d j x + rem (d j x)) := by
        simp only [r, reserve, mul_add, sum_add_distrib]
      _ ≤ 4 * ∑ j, m j x * ∑ z, f x z * gain j x z := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (P.tangent_D hs sep (ha j) x) (hm j x)
      _ = ∑ z, f x z * (4 * ∑ j, m j x * gain j x z) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg x z)
        exact fixed_edge (V := V) (U := fun j => spend p (a j)) x z
          (fun j => toll D (a j) x z) (hq x z) (hq1 x z) hm marg hr
          (fun j => sum_nonneg fun i _ => ha j x i) (fun j => shift j x z)
          (fun j => comparison_C hp hs (ha j) (same j) x z)
  have h := (sum_le_sum (s := univ) (fun x _ => hrow x)).trans
    (two_sided_sum f q r I (reserve_nonneg hm d) (P.row hs sep) incoming)
  rw [← mul_sum, sum_add_distrib] at h
  exact h

/-- Absorb the remainder at incoming mass at most three. -/
theorem Packing.average (P : Packing D p ρ V f) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (sep : ∀ x z, x ≠ z → (D x z).Nonempty) (hr : ∀ y, 0 < ρ y)
    (a : J → X → ι → ℝ) (ha : ∀ j x i, 0 ≤ a j x i)
    (same : ∀ j x z i, i ∉ D x z → a j x i = a j z i)
    (m : J → X → ℝ) (hm : ∀ j x, 0 ≤ m j x) (marg : ∀ x, ∑ j, m j x = ρ x)
    (q : X → X → ℝ) (hq : ∀ x z, 0 ≤ q x z) (hq1 : ∀ x z, q x z ≤ 1)
    (shift : ∀ j x z, m j x * exp (-toll D (a j) x z) ≤ q x z * m j z)
    (incoming : ∀ z, ∑ x, f x z * q x z ≤ 3) :
    ∑ x, ∑ j, m j x * (V x - spend p (a j) x) ≤ 0 := by
  have h := P.average_remainder hp hs sep hr a ha same m hm marg q hq hq1 shift 3 incoming
  linarith

end Average

/-! Specialisation to the actual sign cube and the columns in (2). -/

abbrev Cube (ι : Type*) := ι → Bool

def diff (x z : Cube ι) := univ.filter fun i => x i ≠ z i

@[simp] theorem mem_diff {x z : Cube ι} {i : ι} :
    i ∈ diff x z ↔ x i ≠ z i := by simp [diff]

theorem separates (x z : Cube ι) (h : x ≠ z) : (diff x z).Nonempty := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact ⟨i, mem_diff.mpr hi⟩

theorem diff_injective (z : Cube ι) : Function.Injective (fun x => diff x z) := by
  intro x y h
  change diff x z = diff y z at h
  funext i
  have e : x i ≠ z i ↔ y i ≠ z i := by rw [← mem_diff, ← mem_diff, h]
  cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all

def L (q : ι → ℝ) (i : ι) := - log (q i)

def discount (q : ι → ℝ) (S : Finset ι) := ∏ i ∈ S, q i

def level (q t : ι → ℝ) (s x : Cube ι) (i : ι) :=
  L q i + if x i = s i then t i else -min (t i) (L q i)

def loss (s : Cube ι) (t : ι → ℝ) (x : Cube ι) :=
  ∑ i, if x i = s i then 0 else t i

def partition (t : ι → ℝ) := ∏ i, (1 + exp (-t i))

def column (s : Cube ι) (t : ι → ℝ) (x : Cube ι) :=
  exp (-loss s t x) / partition t

theorem partition_pos (t : ι → ℝ) : 0 < partition t :=
  prod_pos fun _ _ => add_pos zero_lt_one (exp_pos _)

theorem column_pos (s : Cube ι) (t : ι → ℝ) (x : Cube ι) : 0 < column s t x :=
  div_pos (exp_pos _) (partition_pos t)

theorem level_nonneg {q t : ι → ℝ} (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1)
    (ht : ∀ i, 0 ≤ t i) (s x : Cube ι) (i : ι) : 0 ≤ level q t s x i := by
  have hL : 0 ≤ L q i := neg_nonneg.mpr (log_nonpos (hq i).le (hq1 i))
  unfold level
  split
  · exact add_nonneg hL (ht i)
  · linarith [min_le_right (t i) (L q i)]

theorem level_same (q t : ι → ℝ) (s x z : Cube ι) (i : ι) (hi : i ∉ diff x z) :
    level q t s x i = level q t s z i := by
  have e : x i = z i := by simpa using hi
  simp [level, e]

/-- The signed loss difference is exact before truncation. Truncating the
negative contribution can only raise the toll. -/
theorem loss_gap (q t : ι → ℝ) (s x z : Cube ι) :
    loss s t z - loss s t x + (∑ i ∈ diff x z, L q i) ≤
      toll diff (level q t s) x z := by
  unfold loss toll diff
  rw [sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : x i = z i
  · simp [h]
  · simp only [if_pos (show x i ≠ z i from h), level]
    by_cases hx : x i = s i
    · have hz : z i ≠ s i := fun hz => h (hx.trans hz.symm)
      simp [hx, hz, add_comm]
    · have hz : z i = s i := by
        cases e : x i <;> cases f : z i <;> cases g : s i <;> simp_all
      simp only [if_neg hx, if_pos hz]
      linarith [min_le_left (t i) (L q i)]

theorem discount_exp {q : ι → ℝ} (hq : ∀ i, 0 < q i) (S : Finset ι) :
    discount q S = exp (-(∑ i ∈ S, L q i)) := by
  simp [discount, L, exp_sum, exp_log (hq _)]

/-- First half of (C) for the exact normalised exponential column. -/
theorem transport_C {q : ι → ℝ} (hq : ∀ i, 0 < q i) (t : ι → ℝ) (s x z : Cube ι) :
    column s t x * exp (-toll diff (level q t s) x z) ≤
      discount q (diff x z) * column s t z := by
  rw [column, column, discount_exp hq, div_mul_eq_mul_div, ← mul_div_assoc,
    ← exp_add, ← exp_add]
  apply div_le_div_of_nonneg_right _ (partition_pos t).le
  exact exp_le_exp.mpr (by linarith [loss_gap q t s x z])

section Income
variable [DecidableEq ι] {p q : ι → ℝ} {ρ V : Cube ι → ℝ} {f : Cube ι → Cube ι → ℝ}

/-- Giving the empty set weight zero lets us sum over the whole powerset. -/
def cheapest (p : ι → ℝ) (S : Finset ι) :=
  if h : S.Nonempty then S.inf' h p else 0

def budgetI (p q : ι → ℝ) :=
  ∑ S ∈ (univ : Finset ι).powerset, discount q S * cheapest p S

theorem Packing.edge_cap (P : Packing diff p ρ V f) (x z : Cube ι) :
    f x z ≤ cheapest p (diff x z) := by
  unfold cheapest
  split
  next h =>
    refine le_inf' h _ fun i hi => ?_
    have hb : f x z ≤ ∑ y, if i ∈ diff x y then f x y else 0 := by
      have hn (y : Cube ι) (_ : y ∈ univ) : 0 ≤ if i ∈ diff x y then f x y else 0 := by
        split
        · exact P.nonneg x y
        · exact le_rfl
      simpa only [if_pos hi] using single_le_sum hn (mem_univ z)
    exact hb.trans (P.capacity x i)
  next h =>
    have e : x = z := by_contra fun ne => h (separates x z ne)
    simp [e, P.self]

/-- For fixed z each subset has at most one source. The cap is a minimum,
not a sum of the prices of the flipped coordinates. -/
theorem Packing.incoming (P : Packing diff p ρ V f)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (z : Cube ι) :
    ∑ x, f x z * discount q (diff x z) ≤ budgetI p q := by
  have hd (S : Finset ι) : 0 ≤ discount q S := prod_nonneg fun i _ => hq i
  calc
    _ ≤ ∑ x, discount q (diff x z) * cheapest p (diff x z) := by
      refine sum_le_sum fun x _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (P.edge_cap x z) (hd _)
    _ = ∑ S ∈ univ.image (fun x => diff x z), discount q S * cheapest p S :=
      (sum_image (f := fun S => discount q S * cheapest p S)
        (fun _ _ _ _ h => diff_injective z h)).symm
    _ ≤ budgetI p q := by
      refine sum_le_sum_of_subset_of_nonneg (fun S _ => mem_powerset.mpr (subset_univ _))
        (fun S _ _ => mul_nonneg (hd S) ?_)
      unfold cheapest
      split
      next h => exact le_inf' h p fun i _ => hp i
      next => exact le_rfl

theorem weight_le_one (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (i : ι) :
    p i ≤ 1 := (single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)).trans_eq hs

theorem entropy_budget (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    budgetI p p ≤ exp 1 - 1 := by
  let S := (univ : Finset ι).powerset
  have h0 : (∅ : Finset ι) ∈ S := mem_powerset.mpr (empty_subset _)
  have hall : (∑ T ∈ S, discount p T) ≤ exp 1 := by
    calc
      _ = ∏ i, (p i + 1) := by
        rw [prod_add]
        simp [discount, S]
      _ ≤ ∏ i, exp (p i) :=
        prod_le_prod (fun i _ => add_nonneg (hp i) zero_le_one) (fun i _ => add_one_le_exp _)
      _ = exp 1 := by rw [← exp_sum, hs]
  unfold budgetI
  rw [← sum_erase_add S _ h0]
  have hsum := sum_erase_add S (discount p) h0
  have hle : (∑ T ∈ S.erase ∅, discount p T * cheapest p T) ≤
      ∑ T ∈ S.erase ∅, discount p T := by
    refine sum_le_sum fun T hT => mul_le_of_le_one_right
      (prod_nonneg fun i _ => hp i) ?_
    have ht := nonempty_iff_ne_empty.mpr (mem_erase.mp hT).1
    obtain ⟨i, hi⟩ := ht
    rw [cheapest, dif_pos (show T.Nonempty from ⟨i, hi⟩)]
    exact (inf'_le p hi).trans (weight_le_one hp hs i)
  have he : discount p ∅ = 1 := prod_empty
  have hc : cheapest p ∅ = 0 := by simp [cheapest]
  rw [he, hc, mul_zero, add_zero]
  linarith

theorem entropy_admissible (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    budgetI p p ≤ 3 := by
  have h := exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
  norm_num at h
  have he := mul_self_le_mul_self (exp_pos _).le h
  rw [← exp_add, show (1:ℝ)/2 + 1/2 = 1 by norm_num] at he
  linarith [entropy_budget hp hs]

end Income

/-- A finite mixture of (2). Thresholds may be continuous until the lattice
corollary. Neither price optimality nor independence across columns is assumed. -/
structure Mixture [DecidableEq ι] (ρ : Cube ι → ℝ) (μ : J → ℝ)
    (s : J → Cube ι) (t : J → ι → ℝ) : Prop where
  mass : ∀ j, 0 ≤ μ j
  total : ∑ j, μ j = 1
  levels : ∀ j i, 0 ≤ t j i
  marginal : ∀ x, ∑ j, μ j * column (s j) (t j) x = ρ x

section CubeAverage
variable [DecidableEq ι] {p q : ι → ℝ} {ρ V : Cube ι → ℝ} {f : Cube ι → Cube ι → ℝ}
    {μ : J → ℝ} {s : J → Cube ι} {t : J → ι → ℝ}

theorem Mixture.positive (M : Mixture ρ μ s t) (x : Cube ι) : 0 < ρ x := by
  have h : ∃ j, 0 < μ j := by
    by_contra! hn
    have hz := sum_nonpos (s := univ) (f := μ) fun j _ => hn j
    linarith [M.total]
  obtain ⟨j, hj⟩ := h
  rw [← M.marginal]
  exact lt_of_lt_of_le (mul_pos hj (column_pos _ _ _))
    (single_le_sum (f := fun k => μ k * column (s k) (t k) x)
      (fun k _ => mul_nonneg (M.mass k) (column_pos _ _ _).le) (mem_univ j))

/-- Main expectation bound for the sign cube. In particular both parts of (C),
the subprobability bound and all incoming coefficients are derived here. -/
theorem expected_gap (P : Packing diff p ρ V f) (M : Mixture ρ μ s t)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1) (hI : budgetI p q ≤ 3) :
    ∑ x, ∑ j, (μ j * column (s j) (t j) x) *
      (V x - spend p (level q (t j) (s j)) x) ≤ 0 := by
  let a := fun j => level q (t j) (s j)
  let m := fun j x => μ j * column (s j) (t j) x
  apply P.average hp hs separates M.positive a
    (fun j => level_nonneg hq hq1 (M.levels j) (s j))
    (fun j => level_same q (t j) (s j)) m
    (fun j _ => mul_nonneg (M.mass j) (column_pos _ _ _).le) M.marginal
    (fun x z => discount q (diff x z))
    (fun _ _ => prod_nonneg fun i _ => (hq i).le)
    (fun _ _ => prod_le_one (fun i _ => (hq i).le) (fun i _ => hq1 i))
  · intro j x z
    rw [mul_assoc, mul_left_comm (discount _ _) (μ j)]
    exact mul_le_mul_of_nonneg_left (transport_C hq _ _ _ _) (M.mass j)
  · exact fun z => (P.incoming hp (fun i => (hq i).le) z).trans hI

end CubeAverage

/-! Cost of one column and the correction in (B). -/

def factor (b : Bool) (u : ℝ) (y : Bool) :=
  exp (-(if y = b then 0 else u))

theorem factor_sum (b : Bool) (u : ℝ) :
    ∑ y, factor b u y = 1 + exp (-u) := by
  cases b <;> simp [Fintype.sum_bool, factor, add_comm]

section Marginal
variable [DecidableEq ι]

theorem column_total (s : Cube ι) (t : ι → ℝ) : ∑ x, column s t x = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i => factor (s i) (t i))
  simp only [factor_sum] at h
  unfold column loss
  simp only [← sum_div, ← sum_neg_distrib, exp_sum]
  exact (div_eq_one_iff_eq (partition_pos t).ne').mpr h.symm

/-- Calculate a coordinate mean by changing just its factor in the product. -/
theorem column_coordinate (s : Cube ι) (t : ι → ℝ) (i : ι) (g : Bool → ℝ) :
    (∑ x, column s t x * g (x i)) =
      (g (s i) + exp (-t i) * g (!s i)) / (1 + exp (-t i)) := by
  let F := fun (j : ι) (y : Bool) =>
    if j = i then factor (s j) (t j) y * g y else factor (s j) (t j) y
  have prodF (x : Cube ι) : (∏ j, F j (x j)) = exp (-loss s t x) * g (x i) := by
    have hx : exp (-loss s t x) = ∏ j, factor (s j) (t j) (x j) := by
      rw [loss, ← sum_neg_distrib, exp_sum]
      rfl
    rw [hx, ← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun j => factor (s j) (t j) (x j)) (mem_univ i)]
    have hrest : (∏ j ∈ univ.erase i, F j (x j)) =
        ∏ j ∈ univ.erase i, factor (s j) (t j) (x j) := by
      exact prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
    rw [hrest]
    simp only [F, if_true]
    ring
  have hi : ∑ y, F i y = g (s i) + exp (-t i) * g (!s i) := by
    cases h : s i <;> simp [Fintype.sum_bool, F, factor, h, add_comm]
  have hj : (∏ j ∈ univ.erase i, ∑ y, F j y) =
      ∏ j ∈ univ.erase i, (1 + exp (-t j)) := by
    refine prod_congr rfl fun j h => ?_
    simp only [F, if_neg (mem_erase.mp h).1, factor_sum]
  have hd : 0 < ∏ j ∈ univ.erase i, (1 + exp (-t j)) :=
    prod_pos fun _ _ => add_pos zero_lt_one (exp_pos _)
  simp only [column, div_mul_eq_mul_div, ← sum_div, ← prodF]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) F, partition,
    ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j => 1 + exp (-t j)) (mem_univ i),
    hi, hj, mul_div_mul_right _ _ hd.ne']

theorem tanh_half (u : ℝ) :
    tanh (u / 2) = (1 - exp (-u)) / (1 + exp (-u)) := by
  have h : exp (-(u / 2)) = exp (u / 2) * exp (-u) := by
    rw [← exp_add]
    congr 1
    ring
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, h,
    div_div_div_cancel_right _ (by norm_num : (2 : ℝ) ≠ 0),
    ← mul_one_sub, ← mul_one_add, mul_div_mul_left _ _ (exp_pos _).ne']

def correction (l u : ℝ) := max (u - l) 0 / (1 + exp u)

theorem level_identity (l u : ℝ) :
    (l + u + exp (-u) * (l + -min u l)) / (1 + exp (-u)) =
      u * tanh (u / 2) + (l + correction l u) := by
  have hm : u - min u l = max (u - l) 0 := by
    rcases le_total u l with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have hc : correction l u = (u - min u l) * exp (-u) / (1 + exp (-u)) := by
    rw [correction, ← hm, div_eq_div_iff (by positivity) (by positivity)]
    have h : exp (-u) * exp u = 1 := by rw [← exp_add, neg_add_self, exp_zero]
    linarith [congrArg (fun a => (u - min u l) * a) h]
  rw [hc, tanh_half]
  have hn : 1 + exp (-u) ≠ 0 := by positivity
  field_simp
  ring

def cost (p t : ι → ℝ) := ∑ i, p i * (t i * tanh (t i / 2))

def penalty (p q t : ι → ℝ) :=
  ∑ i, p i * (L q i + correction (L q i) (t i))

theorem column_cost (s : Cube ι) (p q t : ι → ℝ) :
    (∑ x, column s t x * spend p (level q t s) x) = cost p t + penalty p q t := by
  simp only [spend, mul_sum]
  rw [sum_comm, cost, penalty, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  let g := fun b : Bool => L q i + if b = s i then t i else -min (t i) (L q i)
  calc
    _ = p i * ∑ x, column s t x * g (x i) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ = _ := by
      have hne : (!s i) ≠ s i := by cases s i <;> decide
      rw [column_coordinate]
      simp only [g, if_true, if_neg hne]
      rw [level_identity, mul_add]

end Marginal

/-! The scalar root and the maximum on the entire nonnegative lattice. -/

theorem beta_exists : ∃ b : ℝ, b * exp b = exp (-1) := by
  have h : Continuous (fun x : ℝ => x * exp x) := continuous_id.mul continuous_exp
  have h0 : 0 * exp 0 ≤ exp (-1) := by simpa using (exp_pos (-1)).le
  have h1 : exp (-1) ≤ 1 * exp 1 := by
    rw [one_mul]
    exact exp_le_exp.mpr (by norm_num)
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc zero_le_one h.continuousOn ⟨h0, h1⟩
  exact ⟨b, hb⟩

theorem beta_pos {b : ℝ} (hb : b * exp b = exp (-1)) : 0 < b :=
  pos_of_mul_pos_left (hb.symm ▸ exp_pos (-1) : 0 < b * exp b) (exp_pos b).le

theorem beta_peak {b : ℝ} (hb : b * exp b = exp (-1)) :
    b * exp (1 + b) = 1 := by
  rw [add_comm, exp_add, ← mul_assoc, hb, ← exp_add, neg_add_self, exp_zero]

theorem beta_bound {b l : ℝ} (hb : b * exp b = exp (-1)) (hl : 0 ≤ l) (u : ℝ) :
    correction l u ≤ b := by
  have h := mul_le_mul_of_nonneg_left (exp_tangent (1 + b) u) (beta_pos hb).le
  rw [← mul_assoc, beta_peak hb] at h
  rw [correction, div_le_iff (by positivity)]
  exact max_le (by linarith) (mul_nonneg (beta_pos hb).le (by positivity))

theorem beta_equality {b : ℝ} (hb : b * exp b = exp (-1)) :
    correction 0 (1 + b) = b := by
  rw [correction, sub_zero, max_eq_left (add_pos zero_lt_one (beta_pos hb)).le,
    div_eq_iff (by positivity)]
  linarith [beta_peak hb]

theorem beta_unique {b c : ℝ} (hb : b * exp b = exp (-1)) (hc : c * exp c = exp (-1)) :
    b = c := by
  exact le_antisymm ((beta_equality hb).symm.trans_le (beta_bound hc le_rfl _))
    ((beta_equality hc).symm.trans_le (beta_bound hb le_rfl _))

/-- Beyond l+2 the correction is nonincreasing. This proves attainment of
(B)'s integer maximum even when the mixture has no column at its maximiser. -/
theorem correction_tail {l u v : ℝ} (hl : 0 ≤ l) (hu : l + 2 ≤ u) (hv : u ≤ v) :
    correction l v ≤ correction l u := by
  have he : 1 ≤ exp u := one_le_exp_iff.mpr (by linarith)
  have h1 : 1 + exp u ≤ (u - l) * exp u := by
    linarith [mul_le_mul_of_nonneg_right (show 2 ≤ u - l by linarith) (exp_pos u).le]
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hv)
  have h3 := mul_le_mul_of_nonneg_left (exp_tangent u v) (show 0 ≤ u - l by linarith)
  rw [correction, correction, max_eq_left (show 0 ≤ v - l by linarith),
    max_eq_left (show 0 ≤ u - l by linarith), div_le_div_iff (by positivity) (by positivity)]
  linarith

theorem lattice_attained {l e : ℝ} (hl : 0 ≤ l) (he : 0 < e) :
    ∃ k : ℕ, ∀ n : ℕ, correction l (n * e) ≤ correction l (k * e) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((l + 2) / e)
  have hmem : N ∈ range (N + 1) := mem_range.mpr (Nat.lt_succ_self _)
  obtain ⟨k, _, hk⟩ := exists_max_image (range (N + 1))
    (fun n : ℕ => correction l (n * e)) ⟨N, hmem⟩
  refine ⟨k, fun n => ?_⟩
  rcases le_total n N with hn | hn
  · exact hk n (mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact (correction_tail hl ((div_lt_iff he).mp hN).le
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) he.le)).trans (hk N hmem)

def latticeMax (l e : ℝ) := sSup (Set.range fun n : ℕ => correction l (n * e))

theorem lattice_maximum {l e : ℝ} (hl : 0 ≤ l) (he : 0 < e) :
    IsGreatest (Set.range fun n : ℕ => correction l (n * e)) (latticeMax l e) := by
  obtain ⟨k, hk⟩ := lattice_attained hl he
  have h : IsGreatest (Set.range fun n : ℕ => correction l (n * e))
      (correction l (k * e)) := by
    refine ⟨⟨k, rfl⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hk n
  rw [latticeMax, h.csSup_eq]
  exact h

/-! Returning to the original price units. -/

def scaled (v : X → ℝ) (η W : ℝ) (x : X) := (v x - η) / W

/-- The shift cancels in the price comparison, even for a negative residual. -/
theorem reward_scaled (ρ v : X → ℝ) (η W : ℝ) (x z : X) :
    reward ρ (scaled v η W) x z =
      log (max (max 1 (ρ x / ρ z)) ((v x - v z) / (4 * W))) := by
  have h : (scaled v η W x - scaled v η W z) / 4 = (v x - v z) / (4 * W) := by
    rw [scaled, scaled, ← sub_div, div_div, mul_comm W]
    ring
  rw [reward, h]

def entropy (p : ι → ℝ) := ∑ i, p i * log (1 / p i)

def latticeAllowance (p q e : ι → ℝ) :=
  ∑ i, p i * (L q i + latticeMax (L q i) (e i))

section Price
variable [DecidableEq ι] {p q : ι → ℝ} {ρ v : Cube ι → ℝ} {f : Cube ι → Cube ι → ℝ}
    {μ : J → ℝ} {s : J → Cube ι} {t : J → ι → ℝ} {η W : ℝ}

theorem Mixture.normalized (M : Mixture ρ μ s t) : ∑ x, ρ x = 1 := by
  simp_rw [← M.marginal]
  rw [sum_comm]
  simp only [← mul_sum, column_total, mul_one, M.total]

/-- Averaged lower bound with the actual corrections, before any uniform bound. -/
theorem lower_exact (P : Packing diff p ρ (scaled v η W) f) (M : Mixture ρ μ s t)
    (hW : 0 < W) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1) (hI : budgetI p q ≤ 3) :
    (∑ x, ρ x * v x) - η ≤
      W * ∑ j, μ j * (cost p (t j) + penalty p q (t j)) := by
  have h := expected_gap P M hp hs hq hq1 hI
  simp only [mul_sub, sum_sub_distrib] at h
  have hl : ∑ x, ∑ j, μ j * column (s j) (t j) x * scaled v η W x =
      ((∑ x, ρ x * v x) - η) / W := by
    simp only [← sum_mul, M.marginal, scaled, ← mul_div_assoc, ← sum_div]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, M.normalized, one_mul]
  have hu : (∑ x, ∑ j, μ j * column (s j) (t j) x *
      spend p (level q (t j) (s j)) x) = ∑ j, μ j * (cost p (t j) + penalty p q (t j)) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← column_cost (s j), mul_sum]
    exact sum_congr rfl fun x _ => mul_assoc _ _ _
  rw [hl, hu, sub_nonpos, div_le_iff hW, mul_comm _ W] at h
  exact h

theorem lower_uniform (P : Packing diff p ρ (scaled v η W) f) (M : Mixture ρ μ s t)
    (hW : 0 < W) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1) (hI : budgetI p q ≤ 3)
    (B : ℝ) (hB : ∀ j, penalty p q (t j) ≤ B) :
    (∑ x, ρ x * v x) - η - W * B ≤ ∑ j, μ j * (W * cost p (t j)) := by
  rw [sub_le_iff_le_add]
  refine (lower_exact P M hW hp hs hq hq1 hI).trans ?_
  calc
    _ ≤ W * ∑ j, μ j * (cost p (t j) + B) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hW.le
      exact mul_le_mul_of_nonneg_left (add_le_add_left (hB j) _) (M.mass j)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, M.total, one_mul]
      rw [mul_sum]
      exact congrArg (· + W * B) (sum_congr rfl fun j _ => mul_left_comm _ _ _)

/-- (B) for arbitrary mixtures on the full lattice, in original price units. -/
theorem lower_B (P : Packing diff p ρ (scaled v η W) f) (M : Mixture ρ μ s t)
    (hW : 0 < W) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1) (hI : budgetI p q ≤ 3)
    (e : ι → ℝ) (he : ∀ i, 0 < e i) (ht : ∀ j i, ∃ k : ℕ, t j i = k * e i) :
    (∑ x, ρ x * v x) - η - W * latticeAllowance p q e ≤ ∑ j, μ j * (W * cost p (t j)) := by
  refine lower_uniform P M hW hp hs hq hq1 hI _ fun j => sum_le_sum fun i _ => ?_
  have hl : 0 ≤ L q i := neg_nonneg.mpr (log_nonpos (hq i).le (hq1 i))
  obtain ⟨k, hk⟩ := ht j i
  apply mul_le_mul_of_nonneg_left _ (hp i)
  apply add_le_add_left
  rw [hk]
  exact (lattice_maximum hl (he i)).2 ⟨k, rfl⟩

/-- (A) actually holds without the lattice restriction. -/
theorem lower_A (P : Packing diff p ρ (scaled v η W) f) (M : Mixture ρ μ s t)
    (hW : 0 < W) (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {b : ℝ} (hb : b * exp b = exp (-1)) :
    (∑ x, ρ x * v x) - η - W * (entropy p + b) ≤ ∑ j, μ j * (W * cost p (t j)) := by
  have hn := fun i => (hp i).le
  have h1 := weight_le_one hn hs
  refine lower_uniform P M hW hn hs hp h1 (entropy_admissible hn hs) _ fun j => ?_
  calc
    _ ≤ ∑ i, p i * (L p i + b) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (hn i)
      exact beta_bound hb (neg_nonneg.mpr (log_nonpos (hn i) (h1 i))) _
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul, entropy, one_div, log_inv, L]

end Price

/-! Producing the packing from a primal lower bound by finite-dimensional
separation. No dual optimiser is required as input. -/

section Dual
variable [DecidableEq ι]

/-- The extra coordinate records negative reward, so all requirements are
upper bounds on coordinates. -/
def point (v : ℝ) (p : ι → ℝ) : Option ι → ℝ
  | none => -v
  | some i => p i

def mixMap (A : X → Option ι → ℝ) : (X → ℝ) →ₗ[ℝ] (Option ι → ℝ) where
  toFun g := ∑ z, g z • A z
  map_add' _ _ := by simp [add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum, mul_smul]

theorem mixMap_apply (A : X → Option ι → ℝ) (g : X → ℝ) (i : Option ι) :
    mixMap A g i = ∑ z, g z * A z i := by
  change (∑ z, g z • A z) i = _
  rw [sum_apply]
  rfl

/-- Either there is a distribution meeting all coordinate caps, or a
nonnegative linear functional strictly separates every action from the caps. -/
theorem separate_actions (A : X → Option ι → ℝ) (y : Option ι → ℝ)
    (h : ¬ ∃ g ∈ stdSimplex ℝ X, mixMap A g ≤ y) :
    ∃ (w : Option ι → ℝ) (c : ℝ), (∀ i, 0 ≤ w i) ∧
      (∑ i, y i * w i) < c ∧ ∀ z, c < ∑ i, A z i * w i := by
  classical
  have disj : Disjoint (Set.Iic y) (mixMap A '' stdSimplex ℝ X) := by
    rw [Set.disjoint_left]
    rintro _ hle ⟨g, hg, rfl⟩
    exact h ⟨g, hg, hle⟩
  obtain ⟨F, u, c, hlow, huc, hhigh⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic y) isClosed_Iic ((convex_stdSimplex ℝ X).linear_image (mixMap A))
    ((isCompact_stdSimplex X).image (mixMap A).continuous_of_finiteDimensional) disj
  let w := fun i => F (Pi.single i 1)
  have repr (a : Option ι → ℝ) : ∑ i, a i * w i = F a := by
    have e : ∑ i, a i • (Pi.single i 1 : Option ι → ℝ) = a := by
      funext j
      simp [sum_apply, Pi.single_apply, mul_ite]
    conv => rhs; rw [← e, map_sum]
    simp only [map_smul, smul_eq_mul, w]
  have hy := hlow y (Set.mem_Iic.mpr le_rfl)
  refine ⟨w, c, ?_, (repr y).trans_lt (hy.trans huc), fun z => ?_⟩
  · intro i
    by_contra! hi
    let k := (F y - u) / w i
    have hk : 0 ≤ k := div_nonneg_of_nonpos (sub_nonpos.mpr hy.le) hi.le
    have hle : y - k • (Pi.single i 1 : Option ι → ℝ) ≤ y := by
      apply sub_le_self
      intro j
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split <;> simp [hk]
    have hh := hlow _ hle
    rw [map_sub, map_smul, smul_eq_mul] at hh
    change F y - k * w i < u at hh
    have he : k * w i = F y - u := div_mul_cancel₀ _ hi.ne
    linarith
  · rw [repr]
    apply hhigh
    refine ⟨Pi.single z 1, single_mem_stdSimplex ℝ z, ?_⟩
    funext i
    simp [mixMap_apply, Pi.single_apply, ite_mul]

/-- For one row of (6), a lower bound on every feasible cover yields packing
weights attaining at least that much reward. The empty action x absorbs slack. -/
theorem cover_to_row (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (D : X → Finset ι) (b : X → ℝ) (x : X) (hx : D x = ∅) (hb : b x = 0)
    (sep : ∀ z, z ≠ x → (D z).Nonempty) (V : ℝ)
    (bound : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → (∀ z, z ≠ x → b z ≤ ∑ i ∈ D z, t i) →
      V ≤ ∑ i, p i * t i) :
    ∃ g : X → ℝ, (∀ z, 0 ≤ g z) ∧ g x = 0 ∧
      (∀ i, (∑ z, if i ∈ D z then g z else 0) ≤ p i) ∧ V ≤ ∑ z, g z * b z := by
  classical
  let A := fun z => point (b z) (fun i => if i ∈ D z then 1 else 0)
  by_cases h : ∃ g ∈ stdSimplex ℝ X, mixMap A g ≤ point V p
  · obtain ⟨g, hg, hfit⟩ := h
    refine ⟨fun z => if z = x then 0 else g z, ?_, if_pos rfl, ?_, ?_⟩
    · intro z
      dsimp only
      split
      · exact le_rfl
      · exact hg.1 z
    · intro i
      have hi := hfit (some i)
      rw [mixMap_apply] at hi
      refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) hi
      by_cases he : z = x <;> simp [A, point, he, hx, mul_ite]
    · have hi := hfit none
      simp only [mixMap_apply, A, point, mul_neg, sum_neg_distrib, neg_le_neg_iff] at hi
      refine hi.trans_eq (sum_congr rfl fun z _ => ?_)
      by_cases he : z = x <;> simp [he, hb]
  obtain ⟨w, c, hw, hy, hz⟩ := separate_actions A (point V p) h
  simp only [Fintype.sum_option, A, point, ite_mul, one_mul, zero_mul, sum_ite_mem,
    univ_inter] at hy hz
  have hc : c < 0 := by simpa [hx, hb] using hz x
  have hw0 : 0 < w none := by
    by_contra! hn
    rw [le_antisymm hn (hw none), mul_zero, zero_add] at hy
    exact (not_lt.mpr (sum_nonneg fun i _ => mul_nonneg (hp i) (hw (some i)))) (hy.trans hc)
  -- The separation gap c is negative. Adding -c to every resource pays
  -- for at least one copy on each nonempty edge, at total cost exactly -c.
  let t := fun i => (w (some i) - c) / w none
  have ht : ∀ i, 0 ≤ t i := fun i => div_nonneg (sub_nonneg.mpr (hc.le.trans (hw _))) hw0.le
  have he (z : X) (hne : z ≠ x) : b z ≤ ∑ i ∈ D z, t i := by
    obtain ⟨i, hi⟩ := sep z hne
    simp only [t, ← sum_div, le_div_iff hw0, sum_sub_distrib]
    have hcount : (∑ _i ∈ D z, c) ≤ c := by
      have hs' := single_le_sum (f := fun _ => -c) (fun _ _ => neg_nonneg.mpr hc.le) hi
      simpa using hs'
    linarith [hz z]
  have hcontra := bound t ht he
  simp only [t, ← mul_div_assoc, ← sum_div, le_div_iff hw0, mul_sub, sum_sub_distrib,
    ← sum_mul, hs, one_mul] at hcontra
  linarith

end Dual

section Primal
variable [DecidableEq ι] {p q : ι → ℝ} {ρ v : Cube ι → ℝ}
    {μ : J → ℝ} {s : J → Cube ι} {t : J → ι → ℝ} {η W : ℝ}

/-- The feasible costs in (6), with w_i = W p_i. Variables are real levels. -/
def coverCosts (p : ι → ℝ) (ρ v : Cube ι → ℝ) (W : ℝ) (x : Cube ι) : Set ℝ :=
  {c | ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧
    (∀ z, z ≠ x → log (max (max 1 (ρ x / ρ z)) ((v x - v z) / (4 * W))) ≤
      ∑ i ∈ diff x z, u i) ∧ W * (∑ i, p i * u i) = c}

def phi (p : ι → ℝ) (ρ v : Cube ι → ℝ) (W : ℝ) (x : Cube ι) :=
  sInf (coverCosts p ρ v W x)

def residual (p : ι → ℝ) (ρ v : Cube ι → ℝ) (W : ℝ) :=
  univ.sup' univ_nonempty fun x => v x - phi p ρ v W x

theorem coverCosts_nonempty (p : ι → ℝ) (ρ v : Cube ι → ℝ) (W : ℝ) (x : Cube ι) :
    (coverCosts p ρ v W x).Nonempty := by
  let b := fun z => log (max (max 1 (ρ x / ρ z)) ((v x - v z) / (4 * W)))
  let u := max 0 (univ.sup' univ_nonempty b)
  have hu : 0 ≤ u := le_max_left _ _
  refine ⟨_, (fun _ => u), (fun _ => hu), ?_, rfl⟩
  intro z hz
  obtain ⟨i, hi⟩ := separates x z (Ne.symm hz)
  have h : b z ≤ u := (le_sup' b (mem_univ z)).trans (le_max_right _ _)
  exact h.trans (single_le_sum (f := fun _ => u) (fun _ _ => hu) hi)

theorem coverCosts_bounded (hp : ∀ i, 0 ≤ p i) (hW : 0 < W)
    (ρ v : Cube ι → ℝ) (x : Cube ι) : BddBelow (coverCosts p ρ v W x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, hu, _, rfl⟩
  exact mul_nonneg hW.le (sum_nonneg fun i _ => mul_nonneg (hp i) (hu i))

/-- Every upper bound on the signed residual admits one simultaneous certificate. -/
theorem packing_of_residual (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hW : 0 < W) (hr : ∀ x, 0 < ρ x) (hη : ∀ x, v x - phi p ρ v W x ≤ η) :
    ∃ f, Packing diff p ρ (scaled v η W) f := by
  let V := scaled v η W
  have self (x : Cube ι) : reward ρ V x x = 0 := by
    simp [reward, div_self (hr x).ne']
  have hd (x : Cube ι) : diff x x = ∅ := by simp [diff]
  have bound (x : Cube ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
      (hb : ∀ z, z ≠ x → reward ρ V x z ≤ ∑ i ∈ diff x z, u i) :
      V x ≤ ∑ i, p i * u i := by
    have hcost : W * (∑ i, p i * u i) ∈ coverCosts p ρ v W x := by
      refine ⟨u, hu, fun z hz => ?_, rfl⟩
      rw [← reward_scaled ρ v η]
      exact hb z hz
    have hf : phi p ρ v W x ≤ _ := csInf_le (coverCosts_bounded hp hW ρ v x) hcost
    apply (div_le_iff hW).mpr
    linarith [hη x]
  have rows := fun x => cover_to_row p hp hs (diff x) (reward ρ V x) x (hd x) (self x)
    (fun z hz => separates x z (Ne.symm hz)) (V x) (bound x)
  choose f hf using rows
  exact ⟨f, fun x => (hf x).1, fun x => (hf x).2.1,
    fun x => (hf x).2.2.1, fun x => (hf x).2.2.2⟩

/-- Full (A) for the mean cost of any finite mixture, with η₋ computed by (6). -/
theorem trial_A (M : Mixture ρ μ s t) (v : Cube ι → ℝ) (hW : 0 < W)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) {b : ℝ} (hb : b * exp b = exp (-1)) :
    (∑ x, ρ x * v x) - residual p ρ v W - W * (entropy p + b) ≤
      ∑ j, μ j * (W * cost p (t j)) := by
  obtain ⟨f, P⟩ := packing_of_residual (v := v) (η := residual p ρ v W)
    (fun i => (hp i).le) hs hW M.positive (fun x => le_sup' (fun y => v y - phi p ρ v W y) (mem_univ x))
  exact lower_A P M hW hp hs hb

/-- Full (B) for any finite lattice mixture. -/
theorem trial_B (M : Mixture ρ μ s t) (v : Cube ι → ℝ) (hW : 0 < W)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1) (hI : budgetI p q ≤ 3)
    (e : ι → ℝ) (he : ∀ i, 0 < e i) (ht : ∀ j i, ∃ k : ℕ, t j i = k * e i) :
    (∑ x, ρ x * v x) - residual p ρ v W - W * latticeAllowance p q e ≤
      ∑ j, μ j * (W * cost p (t j)) := by
  obtain ⟨f, P⟩ := packing_of_residual (v := v) (η := residual p ρ v W) hp hs hW M.positive
    (fun x => le_sup' (fun y => v y - phi p ρ v W y) (mem_univ x))
  exact lower_B P M hW hp hs hq hq1 hI e he ht

end Primal

/-! One-bit sharpness. The parameters are real and the equality holds for
every solution of the scalar equation, without a numerical approximation. -/

namespace OneBit

def centre : Cube Unit := fun _ => true
def step (u : ℝ) : Unit → ℝ := fun _ => u
def law (u : ℝ) := column centre (step u)
def ask (u : ℝ) (x : Cube Unit) := if x () = true then u else 0
def trial (W u : ℝ) (x : Cube Unit) := W * ask u x

theorem different {x z : Cube Unit} (h : z ≠ x) : z () ≠ x () := by
  intro e
  exact h (funext fun i => by cases i; exact e)

theorem changed {x z : Cube Unit} (h : z ≠ x) : diff x z = univ := by
  ext i
  cases i
  simp [Ne.symm (different h)]

theorem demand {W u : ℝ} (hW : 0 < W) (hu : 0 < u) {x z : Cube Unit} (h : z ≠ x) :
    log (max (max 1 (law u x / law u z)) ((trial W u x - trial W u z) / (4 * W))) =
      ask u x := by
  have e : (trial W u x - trial W u z) / (4 * W) = (ask u x - ask u z) / 4 := by
    rw [trial, trial, ← mul_sub, mul_comm 4, mul_div_mul_left _ _ hW.ne']
  rw [e, law, column, column, div_div_div_cancel_right _ (partition_pos _).ne']
  have hn := different h
  cases hx : x () <;> cases hz : z () <;> simp [hx, hz] at hn
  · have hratio : exp (-loss centre (step u) x) / exp (-loss centre (step u) z) ≤ 1 := by
      simp [loss, Fintype.sum_unique, step, centre, hx, hz, hu.le]
    rw [max_eq_left hratio, max_eq_left (by simp [ask, hx, hz]; linarith), log_one]
    simp [ask, hx]
  · simp [loss, Fintype.sum_unique, step, centre, ask, hx, hz, exp_neg]
    rw [max_eq_right (one_le_exp_iff.mpr hu.le),
      max_eq_left (by linarith [add_one_le_exp u]), log_exp]

theorem fixed {W u : ℝ} (hW : 0 < W) (hu : 0 < u) (x : Cube Unit) :
    phi (step 1) (law u) (trial W u) W x = trial W u x := by
  apply le_antisymm
  · refine csInf_le (coverCosts_bounded (p := step 1) (fun _ => zero_le_one) hW _ _ _) ?_
    refine ⟨step (ask u x), ?_, ?_, ?_⟩
    · intro i
      unfold step ask
      split <;> linarith
    · intro z hz
      rw [demand hW hu hz, changed hz, Fintype.sum_unique]
      exact le_rfl
    · simp [step, Fintype.sum_unique, trial]
  · refine le_csInf (coverCosts_nonempty _ _ _ _ _) ?_
    rintro _ ⟨t, _, ht, rfl⟩
    let z : Cube Unit := fun _ => !x ()
    have hz : z ≠ x := by
      intro e
      have h := congrFun e ()
      simp [z] at h
    have h := ht z hz
    rw [demand hW hu hz, changed hz] at h
    simp only [step, one_mul, trial]
    exact mul_le_mul_of_nonneg_left h hW.le

theorem zero_residual {W u : ℝ} (hW : 0 < W) (hu : 0 < u) :
    residual (step 1) (law u) (trial W u) W = 0 := by
  simp only [residual, fixed hW hu, sub_self, sup'_const]

theorem zero_entropy : entropy (step 1) = 0 := by simp [entropy, step]

theorem single_column (u : ℝ) (hu : 0 < u) :
    Mixture (law u) (fun _ : Unit => 1) (fun _ => centre) (fun _ => step u) := by
  exact ⟨fun _ => zero_le_one, by simp, fun _ _ => hu.le,
    fun x => by simp [Fintype.sum_unique, law]⟩

theorem equality {b : ℝ} (hb : b * exp b = exp (-1)) (W : ℝ) :
    (∑ x, law (1 + b) x * trial W (1 + b) x) - W * b = W * cost (step 1) (step (1 + b)) := by
  let u := 1 + b
  have hu : 0 < u := add_pos zero_lt_one (beta_pos hb)
  have hlevel (x : Cube Unit) :
      spend (step 1) (level (step 1) (step u) centre) x = ask u x := by
    simp [spend, level, step, L, centre, Fintype.sum_unique, ask, min_eq_right hu.le]
  have hpen : penalty (step 1) (step 1) (step u) = b := by
    simp [penalty, step, Fintype.sum_unique, L, u, beta_equality hb]
  have hc := column_cost centre (step 1) (step 1) (step u)
  simp only [hlevel, hpen] at hc
  calc
    _ = W * (∑ x, column centre (step u) x * ask u x) - W * b := by
      rw [mul_sum]
      exact congrArg (· - W * b) (sum_congr rfl fun x _ => mul_left_comm _ _ _)
    _ = _ := by rw [hc, mul_add, add_sub_cancel_right]

/-- The same column is optimal against every finite mixture, even allowing
non-lattice competitors. This certifies the constant using the actual LP. -/
theorem sharp_A {b W : ℝ} (hb : b * exp b = exp (-1)) (hW : 0 < W)
    {μ : J → ℝ} {s : J → Cube Unit} {t : J → Unit → ℝ} (M : Mixture (law (1 + b)) μ s t) :
    W * cost (step 1) (step (1 + b)) ≤ ∑ j, μ j * (W * cost (step 1) (t j)) := by
  have hu := add_pos zero_lt_one (beta_pos hb)
  have h := trial_A M (trial W (1 + b)) hW (p := step 1)
    (fun _ => zero_lt_one) (by simp [step]) hb
  rw [zero_residual hW hu, sub_zero, zero_entropy, zero_add, equality hb] at h
  exact h

/-- The witnessing step is an interior channel with the prescribed log odds.
At the channel's own scale exactly one unit of cost is charged. -/
theorem channel {u : ℝ} (hu : 0 < u) :
    0 < tanh (u / 2) ∧ tanh (u / 2) < 1 ∧
    log ((1 + tanh (u / 2)) / (1 - tanh (u / 2))) = u ∧
    0 < 1 / (tanh (u / 2) * u) ∧
    (1 / (tanh (u / 2) * u)) * cost (step 1) (step u) = 1 := by
  have hn : exp (-u) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have hp : 0 < tanh (u / 2) := by
    rw [tanh_half]
    exact div_pos (sub_pos.mpr hn) (by positivity)
  have h1 : tanh (u / 2) < 1 := by
    rw [tanh_half, div_lt_iff (by positivity)]
    linarith [exp_pos (-u)]
  refine ⟨hp, h1, ?_, one_div_pos.mpr (mul_pos hp hu), ?_⟩
  · have he : (1 + tanh (u / 2)) / (1 - tanh (u / 2)) = exp u := by
      rw [div_eq_iff (sub_pos.mpr h1).ne', tanh_half]
      have h : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_self, exp_zero]
      have hd : 1 + exp (-u) ≠ 0 := by positivity
      field_simp
      linarith
    rw [he, log_exp]
  · simp only [cost, step, Fintype.sum_unique, one_mul]
    rw [mul_comm u, one_div, inv_mul_cancel (mul_pos hp hu).ne']

end OneBit

/-! Failure of the edge cancellation for column-dependent packing. -/

namespace Adaptive

open OneBit

def threshold (u : ℝ) (j : Bool) := step (if j then 0 else u)

def target (u : ℝ) (x : Cube Unit) := (law 0 x + law u x) / 2

def other : Cube Unit := fun _ => false

def select (j : Bool) (x z : Cube Unit) : ℝ :=
  if j = true ∧ x = centre ∧ z = other then 1 else 0

theorem mixture {u : ℝ} (hu : 0 < u) :
    Mixture (target u) (fun _ : Bool => 1 / 2) (fun _ => centre) (threshold u) := by
  refine ⟨fun _ => by norm_num, by norm_num [Fintype.sum_bool], ?_, ?_⟩
  · intro j i
    cases j <;> simp [threshold, step, hu.le]
  · intro x
    simp [Fintype.sum_bool, threshold, target, law]
    ring

theorem feasible (u : ℝ) (j : Bool) :
    Packing diff (step 1) (target u) (fun _ => 0) (select j) := by
  have hn (x z : Cube Unit) : 0 ≤ select j x z := by
    unfold select
    split <;> norm_num
  have hne : centre ≠ other := fun h => Bool.noConfusion (congrFun h ())
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro x
    unfold select
    exact if_neg fun h => hne (h.2.1.symm.trans h.2.2)
  · intro x i
    calc
      _ ≤ ∑ z : Cube Unit, if z = other then (1 : ℝ) else 0 := by
        refine sum_le_sum fun z _ => ?_
        by_cases hz : z = other
        · simp only [if_pos hz, select]
          split_ifs <;> norm_num
        · simp [select, hz]
      _ = _ := by simp [step]
  · intro x
    refine sum_nonneg fun z _ => mul_nonneg (hn x z) (log_nonneg ?_)
    exact (le_max_left _ _).trans (le_max_left _ _)

/-- Both rows are feasible, yet the selected ratio term is strictly positive.
Only the uniform component is charged. This refutes adaptive edge cancellation,
not the final lower bound. -/
theorem selected_positive {u : ℝ} (hu : 0 < u) :
    0 < ∑ j : Bool, select j centre other *
      ((1 / 2) * column centre (threshold u j) centre *
        (exp (reward (target u) (fun _ => 0) centre other -
          toll diff (level (step 1) (threshold u j) centre) centre other) - 1)) := by
  have h0 : law 0 centre = law 0 other := by
    simp [law, column, loss, Fintype.sum_unique, step]
  have h1 : law u other < law u centre := by
    apply div_lt_div_of_pos_right _ (partition_pos _)
    apply exp_lt_exp.mpr
    simp [loss, Fintype.sum_unique, other, centre, step, hu]
  have hratio : 1 < target u centre / target u other := by
    rw [one_lt_div ((mixture hu).positive other)]
    unfold target
    linarith
  have hreward : 0 < reward (target u) (fun _ => 0) centre other :=
    log_pos (hratio.trans_le ((le_max_right _ _).trans (le_max_left _ _)))
  have ht : toll diff (level (step 1) (threshold u true) centre) centre other = 0 := by
    simp [toll, level, threshold, step, L]
  rw [Fintype.sum_bool, ht, sub_zero]
  simp only [select, Bool.false_eq_true, false_and, if_false, if_true, and_self, zero_mul,
    add_zero, one_mul]
  exact mul_pos (mul_pos (by norm_num) (column_pos _ _ _))
    (sub_pos.mpr (one_lt_exp_iff.mpr hreward))

end Adaptive

end PriceTangent
end

#print axioms PriceTangent.comparison_C
#print axioms PriceTangent.transport_C
#print axioms PriceTangent.Packing.tangent_D
#print axioms PriceTangent.price_edge
#print axioms PriceTangent.fixed_edge
#print axioms PriceTangent.two_sided_sum
#print axioms PriceTangent.Packing.average_remainder
#print axioms PriceTangent.Packing.average
#print axioms PriceTangent.Packing.incoming
#print axioms PriceTangent.expected_gap
#print axioms PriceTangent.column_cost
#print axioms PriceTangent.beta_exists
#print axioms PriceTangent.beta_unique
#print axioms PriceTangent.lattice_maximum
#print axioms PriceTangent.lower_exact
#print axioms PriceTangent.cover_to_row
#print axioms PriceTangent.packing_of_residual
#print axioms PriceTangent.trial_A
#print axioms PriceTangent.trial_B
#print axioms PriceTangent.OneBit.fixed
#print axioms PriceTangent.OneBit.equality
#print axioms PriceTangent.OneBit.sharp_A
#print axioms PriceTangent.OneBit.channel
#print axioms PriceTangent.Adaptive.mixture
#print axioms PriceTangent.Adaptive.feasible
#print axioms PriceTangent.Adaptive.selected_positive
