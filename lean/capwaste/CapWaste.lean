import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Proposal waste under a deadline and an eligibility cap

The first part is a finite allocation result over the reals. The application
counts nonzero proposals, distinguishing the first zero from the time of
stopping. All indices start at zero. The deadline is a number of draws.
-/

open Finset
namespace CapWaste

noncomputable section

abbrev Seq := ℕ → ℝ

/-- Sum of the first n slots. -/
def mass (n : ℕ) (f : Seq) : ℝ := ∑ i ∈ range n, f i

def bill (n : ℕ) (f c : Seq) : ℝ := ∑ i ∈ range n, f i * c i

/-- Target mass still available at position k, limited by its capacity. -/
def front (w : Seq) (t : ℝ) (k : ℕ) : ℝ :=
  min (w k) (max (t - mass k w) 0)

variable {n m k : ℕ} {t x a : ℝ} {w u c G : Seq}

@[simp] theorem mass_zero (f : Seq) : mass 0 f = 0 := by simp [mass]

theorem mass_succ (n : ℕ) (f : Seq) : mass (n + 1) f = mass n f + f n :=
  sum_range_succ f n

theorem mass_mono (hw : ∀ i, 0 ≤ w i) : Monotone (fun j => mass j w) := by
  apply monotone_nat_of_le_succ
  intro i
  change mass i w ≤ mass (i + 1) w
  rw [mass_succ]
  exact le_add_of_nonneg_right (hw i)

theorem front_bounds (hw : ∀ i, 0 ≤ w i) (t : ℝ) (k : ℕ) :
    0 ≤ front w t k ∧ front w t k ≤ w k :=
  ⟨le_min (hw k) (le_max_right _ _), min_le_left _ _⟩

/-- The construction saturates each prefix up to the target mass. -/
theorem mass_front (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t) (n : ℕ) :
    mass n (front w t) = min (mass n w) t := by
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    rw [mass_succ, ih, mass_succ, front]
    rcases le_total t (mass n w) with h | h
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), min_eq_right (hw n),
          min_eq_right (h.trans (le_add_of_nonneg_right (hw n))), add_zero]
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
      rcases le_total (mass n w + w n) t with h' | h'
      · rw [min_eq_left (show w n ≤ t - mass n w by linarith), min_eq_left h']
      · rw [min_eq_right (show t - mass n w ≤ w n by linarith), min_eq_right h']
        ring

/-- Find a slot straddling the target, even with zero capacities or an endpoint tie. -/
theorem cut_exists (hn : 0 < n) (ht : 0 ≤ t) (h : t ≤ mass n w) :
    ∃ m < n, mass m w ≤ t ∧ t ≤ mass (m + 1) w := by
  induction n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n ih =>
    rcases le_total (mass n w) t with h' | h'
    · exact ⟨n, Nat.lt_succ_self _, h', h⟩
    · by_cases e : n = 0
      · subst n
        exact ⟨0, Nat.zero_lt_succ _, by simpa using ht, h⟩
      obtain ⟨j, hj, lo, hi⟩ := ih (Nat.pos_of_ne_zero e) h'
      exact ⟨j, Nat.lt_succ_of_lt hj, lo, hi⟩

theorem front_before (hw : ∀ i, 0 ≤ w i) (lo : mass m w ≤ t) (hk : k < m) :
    front w t k = w k := by
  have h : mass (k + 1) w ≤ t := (mass_mono hw (Nat.succ_le_of_lt hk)).trans lo
  rw [mass_succ] at h
  exact min_eq_left (le_max_of_le_left (by linarith))

theorem front_after (hw : ∀ i, 0 ≤ w i) (hi : t ≤ mass m w) (hk : m ≤ k) :
    front w t k = 0 := by
  have h := hi.trans (mass_mono hw hk)
  rw [front, max_eq_right (sub_nonpos.mpr h), min_eq_right (hw k)]

/-- A supporting price at the cut pays for every displacement.
The competitor may spend more total mass than required. -/
theorem front_optimal (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t)
    (hu : ∀ i < n, 0 ≤ u i ∧ u i ≤ w i) (htotal : t ≤ mass n u)
    (hc : ∀ i, 0 ≤ c i) (hmono : Monotone c) :
    bill n (front w t) c ≤ bill n u c := by
  have hcap : t ≤ mass n w :=
    htotal.trans (sum_le_sum (fun i hi => (hu i (mem_range.mp hi)).2))
  by_cases hn : n = 0
  · simp [hn, bill]
  obtain ⟨j, _, lo, hi⟩ := cut_exists (Nat.pos_of_ne_zero hn) ht hcap
  have step : ∀ i ∈ range n,
      0 ≤ (u i - front w t i) * (c i - c j) := by
    intro i hin
    obtain ⟨hu0, huw⟩ := hu i (mem_range.mp hin)
    rcases lt_trichotomy i j with h | rfl | h
    · rw [front_before hw lo h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huw)
        (sub_nonpos.mpr (hmono h.le))
    · simp
    · rw [front_after hw hi (Nat.succ_le_of_lt h), sub_zero]
      exact mul_nonneg hu0 (sub_nonneg.mpr (hmono h.le))
  have surplus := sum_nonneg step
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul] at surplus
  have extra := mul_le_mul_of_nonneg_right
    (show mass n (front w t) ≤ mass n u by
      rw [mass_front hw ht, min_eq_right hcap]
      exact htotal) (hc j)
  unfold mass at extra
  unfold bill
  linarith only [surplus, extra]


/-! ## Diminishing returns and the two flow constraints -/

def delta (G : Seq) (k : ℕ) := G (k + 1) - G k

structure Curve (G : Seq) : Prop where
  start : G 0 = 0
  lower : ∀ k, 0 ≤ delta G k
  upper : ∀ k, delta G k ≤ 1
  decreasing : Antitone (delta G)

def loss (G : Seq) (k : ℕ) : ℝ := 1 - delta G k

def price (G : Seq) (a : ℝ) (k : ℕ) : ℝ := G k + a * loss G k

theorem Curve.increasing (hG : Curve G) : Monotone G :=
  monotone_nat_of_le_succ (fun i => sub_nonneg.mp (hG.lower i))

theorem Curve.loss_nonneg (hG : Curve G) (i : ℕ) : 0 ≤ loss G i :=
  sub_nonneg.mpr (hG.upper i)

theorem price_nonneg (hG : Curve G) (ha : 0 ≤ a) (i : ℕ) :
    0 ≤ price G a i := by
  have h : G 0 ≤ G i := hG.increasing (Nat.zero_le _)
  rw [hG.start] at h
  exact add_nonneg h (mul_nonneg ha (hG.loss_nonneg i))

theorem price_mono (hG : Curve G) (ha : 0 ≤ a) : Monotone (price G a) := by
  intro i j hij
  exact add_le_add (hG.increasing hij)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (hG.decreasing hij) 1) ha)

theorem bill_price (n : ℕ) (f G : Seq) (a : ℝ) :
    bill n f (price G a) = bill n (fun i => a * f i) (loss G) + bill n f G := by
  unfold bill price
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- p is a tail, u counts first zeros on runs returning zero unread.
The bound only uses the indicated slotwise inequalities. -/
theorem flow_lower {p : Seq} (hG : Curve G) (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    (ht : 0 ≤ t) (hu : ∀ i < n, 0 ≤ u i ∧ u i ≤ w i) (htotal : t ≤ mass n u)
    (hp : ∀ i < n, a * u i ≤ p i) :
    bill n (front w t) (price G a) ≤ bill n p (loss G) + bill n u G := by
  refine (front_optimal hw ht hu htotal (price_nonneg hG ha) (price_mono hG ha)).trans ?_
  rw [bill_price]
  refine add_le_add ?_ le_rfl
  exact sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_right (hp i (mem_range.mp hi)) (hG.loss_nonneg i))

/-! ## Tails of finite length distributions

Histograms include length n. A first-zero index must be strictly below n.
-/

/-- Unnormalized mass strictly beyond k, for a histogram on 0,...,n. -/
def tail (n : ℕ) (f : Seq) (k : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), if k < i then f i else 0

theorem tail_split (f : Seq) (hk : k ≤ n) :
    tail n f k + mass (k + 1) f = mass (n + 1) f := by
  have he : mass (k + 1) f =
      ∑ i ∈ range (n + 1), if k < i then 0 else f i := by
    calc
      _ = ∑ i ∈ range (k + 1), if k < i then 0 else f i := by
        apply sum_congr rfl
        intro i hi
        rw [if_neg (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))]
      _ = _ := by
        apply sum_subset (range_mono (Nat.succ_le_succ hk))
        intro i _ hi
        rw [if_pos (Nat.lt_of_succ_le (le_of_not_gt (mt mem_range.mpr hi)))]
  rw [he, tail, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : k < i <;> simp [h]

/-- Discrete integration by parts, with the boundary term at zero removed. -/
theorem tail_pairing (n : ℕ) (f F : Seq) (hF : F 0 = 0) :
    bill n (tail n f) (delta F) = bill (n + 1) f F := by
  unfold bill tail
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  calc
    _ = ∑ k ∈ range i, (if k < i then f i else 0) * delta F k := by
      symm
      apply sum_subset (range_mono hin)
      intro k _ hk
      rw [if_neg (mt mem_range.mpr hk), zero_mul]
    _ = ∑ k ∈ range i, f i * delta F k := by
      apply sum_congr rfl
      intro k hk
      rw [if_pos (mem_range.mp hk)]
    _ = f i * F i := by
      unfold delta
      rw [← mul_sum, sum_range_sub, hF, sub_zero]


def weight (x : ℝ) (k : ℕ) : ℝ := x * (1 - x) ^ k
def odds (x : ℝ) : ℝ := (1 - x) / x

theorem weight_pos (hx : 0 < x) (hx1 : x < 1) (i : ℕ) : 0 < weight x i :=
  mul_pos hx (pow_pos (sub_pos.mpr hx1) i)

theorem weight_mass (x : ℝ) (n : ℕ) : mass n (weight x) = 1 - (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mass_succ, ih, weight, pow_succ]
    ring

theorem odds_weight (hx : 0 < x) (k : ℕ) :
    odds x * weight x k = (1 - x) ^ (k + 1) := by
  rw [odds, weight, pow_succ]
  field_simp [hx.ne']
  ring

/-- The auxiliary mass q is the probability of requesting draw k+1
after k initial nonzeros. No decision to return zero is required at that draw. -/
def Request (x : ℝ) (k : ℕ) (u p : ℝ) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q ≤ (1 - x) ^ k ∧ u ≤ x * q ∧ (1 - x) * q ≤ p

theorem request_iff {z p : ℝ} (hx : 0 < x) (hx1 : x < 1) (hz : 0 ≤ z) :
    Request x k z p ↔ z ≤ weight x k ∧ odds x * z ≤ p := by
  constructor
  · rintro ⟨q, _, hq, hzq, hp⟩
    refine ⟨hzq.trans (mul_le_mul_of_nonneg_left hq hx.le), ?_⟩
    have ha : 0 ≤ odds x := div_nonneg (sub_nonneg.mpr hx1.le) hx.le
    calc
      _ ≤ odds x * (x * q) := mul_le_mul_of_nonneg_left hzq ha
      _ = (1 - x) * q := by rw [← mul_assoc, odds, div_mul_cancel₀ _ hx.ne']
      _ ≤ p := hp
  · rintro ⟨hw, hp⟩
    refine ⟨z / x, div_nonneg hz hx.le, (div_le_iff hx).mpr ?_, ?_, ?_⟩
    · rw [mul_comm]
      exact hw
    · rw [mul_div_cancel₀ _ hx.ne']
    · rw [odds, div_mul_eq_mul_div] at hp
      rwa [← mul_div_assoc]

/-- Separate histograms for the first zero on U, final length on U,
and final length on the complement. Length counts nonzeros only. -/
structure Hist where
  first : Seq
  returned : Seq
  other : Seq

def Hist.survival (d : Hist) (n : ℕ) (k : ℕ) : ℝ :=
  tail n d.returned k + tail n d.other k

/-- Expected L minus the credit G(L) on the complement of U. -/
def Hist.waste (d : Hist) (n : ℕ) (G : Seq) : ℝ :=
  bill (n + 1) d.returned (fun i => (i : ℝ)) +
  bill (n + 1) d.other (fun i => (i : ℝ) - G i)

structure Feasible (n : ℕ) (x t : ℝ) (d : Hist) : Prop where
  returned_nonneg : ∀ i ≤ n, 0 ≤ d.returned i
  other_nonneg : ∀ i ≤ n, 0 ≤ d.other i
  normalized : mass (n + 1) d.returned + mass (n + 1) d.other = 1
  first_nonneg : ∀ i < n, 0 ≤ d.first i
  endpoint : d.first n = 0
  same_event : mass n d.first = mass (n + 1) d.returned
  demand : t ≤ mass n d.first
  delay : ∀ i < n, tail n d.first i ≤ tail n d.returned i
  request : ∀ i < n, Request x i (d.first i) (d.survival n i)

variable {d : Hist}

theorem waste_identity (hG : G 0 = 0) (n : ℕ) (d : Hist) :
    d.waste n G = bill n (d.survival n) (loss G) + bill (n + 1) d.returned G := by
  unfold Hist.waste
  rw [← tail_pairing n d.returned _ (by simp), ← tail_pairing n d.other _ (by simp [hG]),
      ← tail_pairing n d.returned G hG]
  unfold bill Hist.survival loss delta
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- Delaying the answer can only increase the G-charge on U. -/
theorem delay_charge (hG : Curve G) (hd : Feasible n x t d) :
    bill n d.first G ≤ bill (n + 1) d.returned G := by
  have he : bill (n + 1) d.first G = bill n d.first G := by
    simp [bill, sum_range_succ, hd.endpoint]
  rw [← he, ← tail_pairing _ _ _ hG.start, ← tail_pairing _ d.returned _ hG.start]
  exact sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_right (hd.delay i (mem_range.mp hi)) (hG.lower i))

/-- Finite version of F(t,x) with general eligibility credit G. -/
def bound (n : ℕ) (x t : ℝ) (G : Seq) :=
  bill n (front (weight x) t) (price G (odds x))

theorem deadline_and_lower (hx : 0 < x) (hx1 : x < 1) (ht : 0 ≤ t)
    (hG : Curve G) (hd : Feasible n x t d) :
    t ≤ 1 - (1 - x) ^ n ∧ bound n x t G ≤ d.waste n G := by
  have hw (i : ℕ) := (weight_pos hx hx1 i).le
  have ha : 0 ≤ odds x := div_nonneg (sub_nonneg.mpr hx1.le) hx.le
  have hreq (i : ℕ) (hi : i < n) :=
    (request_iff hx hx1 (hd.first_nonneg i hi)).mp (hd.request i hi)
  constructor
  · rw [← weight_mass]
    exact hd.demand.trans (sum_le_sum (fun i hi => (hreq i (mem_range.mp hi)).1))
  · rw [waste_identity hG.start]
    exact (flow_lower hG ha hw ht
      (fun i hi => ⟨hd.first_nonneg i hi, (hreq i hi).1⟩)
      hd.demand (fun i hi => (hreq i hi).2)).trans
        (add_le_add le_rfl (delay_charge hG hd))


/-! ## Adjacent caps

A cap m accepts at indexes 0,...,m-1 and leaves an atom of nonzero
proposals at length m if no zero has appeared.
-/

def mix (r a b : ℝ) : ℝ := (1 - r) * a + r * b

def blend (r : ℝ) (f g : Seq) (i : ℕ) : ℝ := mix r (f i) (g i)

def before (m : ℕ) (f : Seq) (i : ℕ) : ℝ := if i < m then f i else 0

def miss (m : ℕ) (x : ℝ) (i : ℕ) : ℝ := if i = m then (1 - x) ^ m else 0

theorem mass_blend (n : ℕ) (r : ℝ) (f g : Seq) :
    mass n (blend r f g) = mix r (mass n f) (mass n g) := by
  simp only [mass, blend, mix, sum_add_distrib, mul_sum]

theorem mass_before (f : Seq) (m n : ℕ) :
    mass n (before m f) = mass (min n m) f := by
  calc
    _ = ∑ i ∈ range (min n m), before m f i := by
      symm
      apply sum_subset (range_mono (min_le_left _ _))
      intro i hi h
      have hmi : ¬ i < m := fun him =>
        h (mem_range.mpr (lt_min (mem_range.mp hi) him))
      exact if_neg hmi
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      exact if_pos ((mem_range.mp hi).trans_le (min_le_right _ _))

theorem mass_miss (x : ℝ) (m n : ℕ) :
    mass n (miss m x) = if m < n then (1 - x) ^ m else 0 := by
  simp [mass, miss, sum_ite_eq']

/-- The interpolation is derived from the explicit front, for arbitrary
strictly positive weights. Here r is the probability of the larger cap. -/
theorem adjacent_front (hw : ∀ i, 0 < w i) (hn : 0 < n)
    (ht : 0 ≤ t) (hcap : t ≤ mass n w) :
    ∃ m < n, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      t = mix r (mass m w) (mass (m + 1) w) ∧
      front w t = blend r (before m w) (before (m + 1) w) := by
  obtain ⟨j, hj, lo, hi⟩ := cut_exists hn ht hcap
  have hw0 (i : ℕ) := (hw i).le
  have hle : t - mass j w ≤ w j := by rw [mass_succ] at hi; linarith
  let r := (t - mass j w) / w j
  have hr : r * w j = t - mass j w := div_mul_cancel₀ _ (hw j).ne'
  refine ⟨j, hj, r, div_nonneg (sub_nonneg.mpr lo) (hw0 j),
    (div_le_one (hw j)).mpr hle, ?_, ?_⟩
  · rw [mass_succ, mix]
    linarith only [hr]
  · funext i
    unfold blend mix before
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h, if_pos (Nat.lt_succ_of_lt h), front_before hw0 lo h]
      ring
    · rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), mul_zero, zero_add,
          hr, front, max_eq_left (sub_nonneg.mpr lo), min_eq_right hle]
    · rw [if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr (Nat.succ_le_of_lt h)),
          front_after hw0 hi (Nat.succ_le_of_lt h)]
      ring

/-- The terminal histograms of a randomized cap. No claim of optimality
is included in their definition. -/
def caps (m : ℕ) (x r : ℝ) : Hist where
  first := blend r (before m (weight x)) (before (m + 1) (weight x))
  returned := blend r (before m (weight x)) (before (m + 1) (weight x))
  other := blend r (miss m x) (miss (m + 1) x)

theorem cap_total (x : ℝ) (hm : m ≤ n) :
    mass (n + 1) (before m (weight x)) + mass (n + 1) (miss m x) = 1 := by
  have h := Nat.lt_succ_of_le hm
  rw [mass_before, min_eq_right h.le, weight_mass, mass_miss, if_pos h]
  ring

theorem cap_tail (hx : 0 < x) (hm : m ≤ n) (hk : k < n) :
    tail n (before m (weight x)) k + tail n (miss m x) k =
      odds x * before m (weight x) k := by
  have h := tail_split (before m (weight x)) hk.le
  have h' := tail_split (miss m x) hk.le
  have ht := cap_total x hm
  rw [mass_before, weight_mass] at h
  rw [mass_miss] at h'
  by_cases hkm : k < m
  · rw [min_eq_left (show k + 1 ≤ m from hkm)] at h
    rw [if_neg (not_lt.mpr (Nat.succ_le_of_lt hkm))] at h'
    rw [show before m (weight x) k = weight x k from if_pos hkm, odds_weight hx]
    linarith only [h, h', ht]
  · have hmk := Nat.lt_succ_of_le (le_of_not_gt hkm)
    rw [min_eq_right hmk.le] at h
    rw [if_pos hmk] at h'
    rw [show before m (weight x) k = 0 from if_neg hkm, mul_zero]
    linarith only [h, h', ht]


theorem tail_blend (n k : ℕ) (r : ℝ) (f g : Seq) :
    tail n (blend r f g) k = mix r (tail n f k) (tail n g k) := by
  unfold tail blend mix
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : k < i <;> simp [h]

theorem caps_tail {r : ℝ} (hx : 0 < x) (hm : m < n) (hk : k < n) :
    (caps m x r).survival n k = odds x * (caps m x r).first k := by
  simp only [Hist.survival, caps, tail_blend, blend, mix]
  have h := cap_tail hx hm.le hk
  have h' := cap_tail hx (show m + 1 ≤ n from hm) hk
  linarith only [congrArg (fun y : ℝ => (1 - r) * y) h, congrArg (fun y : ℝ => r * y) h']

theorem caps_normalized (x r : ℝ) (hm : m < n) :
    mass (n + 1) (caps m x r).returned + mass (n + 1) (caps m x r).other = 1 := by
  simp only [caps, mass_blend, mix]
  have h := cap_total x hm.le
  have h' := cap_total x (show m + 1 ≤ n from hm)
  linarith only [congrArg (fun y : ℝ => (1 - r) * y) h, congrArg (fun y : ℝ => r * y) h']

theorem caps_feasible {r : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (ht : 0 ≤ t) (hcap : t ≤ mass n (weight x)) (hm : m < n)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hv : (caps m x r).first = front (weight x) t) :
    Feasible n x t (caps m x r) := by
  have hw (i : ℕ) := (weight_pos hx hx1 i).le
  have hret : (caps m x r).returned = (caps m x r).first := rfl
  have hend : (caps m x r).first n = 0 := by
    rw [hv, front_after hw hcap le_rfl]
  have hb (i : ℕ) : 0 ≤ (caps m x r).first i ∧ (caps m x r).first i ≤ weight x i := by
    rw [hv]
    exact front_bounds hw _ _
  have hmiss (j i : ℕ) : 0 ≤ miss j x i := by
    unfold miss
    split
    · exact pow_nonneg (sub_nonneg.mpr hx1.le) _
    · exact le_rfl
  refine ⟨fun i _ => (hb i).1, ?_, caps_normalized _ _ hm, fun i _ => (hb i).1,
    hend, ?_, ?_, fun _ _ => le_rfl, ?_⟩
  · intro i _
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (hmiss m i))
      (mul_nonneg hr (hmiss (m + 1) i))
  · rw [hret, mass_succ, hend, add_zero]
  · rw [hv, mass_front hw ht, min_eq_right hcap]
  · intro i hi
    exact (request_iff hx hx1 (hb i).1).mpr ⟨(hb i).2, (caps_tail hx hm hi).symm.le⟩

theorem caps_exact {r : ℝ} (hx : 0 < x) (hm : m < n)
    (hG : G 0 = 0) (hv : (caps m x r).first = front (weight x) t) :
    (caps m x r).waste n G = bound n x t G := by
  have hend : (caps m x r).returned n = 0 := by
    simp [caps, blend, mix, before, not_lt.mpr hm.le, not_lt.mpr (Nat.succ_le_of_lt hm)]
  rw [waste_identity hG, bound, ← hv, bill_price]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [caps_tail hx hm (mem_range.mp hi)]
  · rw [bill, sum_range_succ, hend, zero_mul, add_zero]
    rfl

/-- An explicit pair of adjacent caps attains the bound.
The last conjunct witnesses optimality against all feasible histograms. -/
theorem optimal_caps (hn : 0 < n) (hx : 0 < x) (hx1 : x < 1)
    (ht : 0 ≤ t) (hcap : t ≤ 1 - (1 - x) ^ n) (hG : Curve G) :
    ∃ m < n, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      t = mix r (1 - (1 - x) ^ m) (1 - (1 - x) ^ (m + 1)) ∧
      (caps m x r).first = front (weight x) t ∧
      Feasible n x t (caps m x r) ∧ (caps m x r).waste n G = bound n x t G ∧
      ∀ d : Hist, Feasible n x t d → (caps m x r).waste n G ≤ d.waste n G := by
  rw [← weight_mass] at hcap
  obtain ⟨j, hj, r, hr, hr1, he, hv⟩ := adjacent_front (weight_pos hx hx1) hn ht hcap
  have hfirst : (caps j x r).first = front (weight x) t := hv.symm
  have heq := caps_exact hx hj hG.start hfirst
  rw [weight_mass, weight_mass] at he
  refine ⟨j, hj, r, hr, hr1, he, hfirst, caps_feasible hx hx1 ht hcap hj hr hr1 hfirst,
    heq, fun d hd => ?_⟩
  exact heq.le.trans (deadline_and_lower hx hx1 ht hG hd).2


/-! ## Cost in terms of the residual atom -/

theorem bill_blend (n : ℕ) (r : ℝ) (f g c : Seq) :
    bill n (blend r f g) c = mix r (bill n f c) (bill n g c) := by
  unfold bill blend mix
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem bill_before (m n : ℕ) (f c : Seq) :
    bill n (before m f) c = bill (min n m) f c := by
  have h := mass_before (fun i => f i * c i) m n
  simpa only [bill, mass, before, ite_mul, zero_mul] using h

/-- Increasing the cap by one pays for the new slot and changes
the credit on exactly the branch that reached the previous cap. -/
theorem cap_price (hx : 0 < x) (hG : G 0 = 0) (m : ℕ) :
    bill m (weight x) (price G (odds x)) =
      odds x * mass m (weight x) - (1 - x) ^ m * G m := by
  induction m with
  | zero => simp [bill, hG]
  | succ m ih =>
    rw [bill, sum_range_succ, mass_succ]
    unfold bill at ih
    rw [ih, price, loss, delta, odds, weight, pow_succ]
    field_simp [hx.ne']
    ring

/-- For adjacent caps, F = (1-x)t/x minus the *unconditional* cached
credit. This identity does not need concavity. -/
theorem bound_credit {r : ℝ} (hx : 0 < x) (hx1 : x < 1) (ht : 0 ≤ t)
    (hcap : t ≤ 1 - (1 - x) ^ n) (hm : m < n) (hG : G 0 = 0)
    (hv : (caps m x r).first = front (weight x) t) :
    bound n x t G = odds x * t -
      mix r ((1 - x) ^ m * G m) ((1 - x) ^ (m + 1) * G (m + 1)) := by
  rw [← weight_mass] at hcap
  have he : mass n (caps m x r).first = t := by
    rw [hv, mass_front (fun i => (weight_pos hx hx1 i).le) ht, min_eq_right hcap]
  have hmn : m + 1 ≤ n := hm
  simp only [caps, mass_blend, mass_before, min_eq_right hm.le, min_eq_right hmn] at he
  rw [bound, ← hv]
  simp only [caps, bill_blend, bill_before, min_eq_right hm.le, min_eq_right hmn, cap_price hx hG]
  rw [← he]
  unfold mix
  ring

/-! ## Eligibility-limited geometric credit -/

def geometric (b : ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, b ^ i

def credit (b : ℝ) (l k : ℕ) : ℝ := geometric b (min k l)

variable {b : ℝ} {l : ℕ}

theorem hit_credit (b : ℝ) (l k : ℕ) :
    (1 - b) * credit b l k = 1 - b ^ (min k l) := by
  have he (i : ℕ) : (1 - b) * geometric b i = 1 - b ^ i := by
    induction i with
    | zero => simp [geometric]
    | succ i ih =>
      unfold geometric at *
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  exact he (min k l)

theorem delta_credit (b : ℝ) (l k : ℕ) :
    delta (credit b l) k = if k < l then b ^ k else 0 := by
  unfold delta credit geometric
  by_cases h : k < l
  · rw [min_eq_left (show k + 1 ≤ l from h), min_eq_left h.le, if_pos h,
        sum_range_succ, add_sub_cancel_left]
  · have hl := le_of_not_gt h
    rw [min_eq_right hl, min_eq_right (Nat.le_succ_of_le hl), if_neg h, sub_self]

theorem credit_curve (hb : 0 ≤ b) (hb1 : b ≤ 1) (l : ℕ) : Curve (credit b l) := by
  constructor
  · simp [credit, geometric]
  · intro i
    rw [delta_credit]
    split
    · exact pow_nonneg hb _
    · exact le_rfl
  · intro i
    rw [delta_credit]
    split
    · exact pow_le_one _ hb hb1
    · exact zero_le_one
  · apply antitone_nat_of_succ_le
    intro i
    rw [delta_credit, delta_credit]
    by_cases h : i + 1 < l
    · rw [if_pos h, if_pos (Nat.lt_of_succ_lt h), pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hb _) hb1
    · rw [if_neg h]
      split
      · exact pow_nonneg hb _
      · exact le_rfl

theorem geometric_curve (hb : 0 ≤ b) (hb1 : b ≤ 1) : Curve (geometric b) := by
  have he : delta (geometric b) = fun k => b ^ k := by
    funext k
    rw [delta, geometric, geometric, sum_range_succ, add_sub_cancel_left]
  constructor
  · simp [geometric]
  · rw [he]
    exact pow_nonneg hb
  · rw [he]
    exact fun i => pow_le_one i hb hb1
  · rw [he]
    apply antitone_nat_of_succ_le
    intro i
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hb _) hb1

/-- Arbitrary natural eligibility limit l, including zero and l ≥ n. -/
theorem optimal_credit (hn : 0 < n) (hx : 0 < x) (hx1 : x < 1)
    (ht : 0 ≤ t) (hcap : t ≤ 1 - (1 - x) ^ n)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (l : ℕ) :
    ∃ m < n, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      Feasible n x t (caps m x r) ∧
      (caps m x r).waste n (credit b l) = bound n x t (credit b l) ∧
      bound n x t (credit b l) = odds x * t -
        mix r ((1 - x) ^ m * credit b l m) ((1 - x) ^ (m + 1) * credit b l (m + 1)) ∧
      ∀ d : Hist, Feasible n x t d → bound n x t (credit b l) ≤ d.waste n (credit b l) := by
  have hG := credit_curve hb hb1 l
  obtain ⟨j, hj, r, hr, hr1, _, hv, hf, he, _⟩ :=
    optimal_caps hn hx hx1 ht hcap hG
  exact ⟨j, hj, r, hr, hr1, hf, he, bound_credit hx hx1 ht hcap hj hG.start hv,
    fun _ hd => (deadline_and_lower hx hx1 ht hG hd).2⟩

theorem no_cache (hx : 0 < x) (hx1 : x < 1) (ht : 0 ≤ t)
    (hcap : t ≤ 1 - (1 - x) ^ n) (b : ℝ) :
    bound n x t (credit b 0) = odds x * t := by
  rw [← weight_mass] at hcap
  have ht' := mass_front (fun i => (weight_pos hx hx1 i).le) ht n
  rw [min_eq_right hcap] at ht'
  unfold bound bill
  simp only [price, loss, delta_credit, credit, geometric, Nat.min_zero, range_zero,
    sum_empty, Nat.not_lt_zero, if_false, sub_zero, mul_one, zero_add]
  rw [← sum_mul]
  change mass n (front (weight x) t) * odds x = _
  rw [ht', mul_comm]


/-! ## From finite runs to the flow inequalities

Index the runs by any finite list of classes, e.g. pairs (K,L).
K counts initial nonzeros, up to and excluding the first zero if there
was one. L counts all nonzeros up to the read or unread termination.
Within a class, 'seen' counts runs seeing a zero, 'give' the subset U.
-/

section Paths

variable {I : Type*} {s : Finset I} {Y : I → ℕ} {f : I → ℝ}

def histogram (s : Finset I) (Y : I → ℕ) (f : I → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ s, if Y i = j then f i else 0

def beyond (s : Finset I) (Y : I → ℕ) (f : I → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ s, if j < Y i then f i else 0

theorem histogram_bill (h : ∀ i ∈ s, Y i ≤ n) (f : I → ℝ) (c : Seq) :
    bill (n + 1) (histogram s Y f) c = ∑ i ∈ s, f i * c (Y i) := by
  unfold bill histogram
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single (Y i)]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg (Ne.symm hj), zero_mul]
  · exact fun h' => (h' (mem_range.mpr (Nat.lt_succ_of_le (h i hi)))).elim

theorem histogram_mass (h : ∀ i ∈ s, Y i ≤ n) (f : I → ℝ) :
    mass (n + 1) (histogram s Y f) = ∑ i ∈ s, f i := by
  simpa only [mass, bill, mul_one] using histogram_bill h f (fun _ => 1)

theorem histogram_tail (h : ∀ i ∈ s, Y i ≤ n) (f : I → ℝ) (k : ℕ) :
    tail n (histogram s Y f) k = beyond s Y f k := by
  simpa only [tail, bill, beyond, mul_ite, mul_one, mul_zero] using
    histogram_bill h f (fun j => if k < j then 1 else 0)

theorem histogram_nonneg (h : ∀ i ∈ s, 0 ≤ f i) (Y : I → ℕ) (k : ℕ) :
    0 ≤ histogram s Y f k := by
  apply sum_nonneg
  intro i hi
  split
  · exact h i hi
  · exact le_rfl

structure Runs (I : Type*) where
  states : Finset I
  K : I → ℕ
  L : I → ℕ
  prob : I → ℝ
  seen : I → ℝ
  give : I → ℝ

variable {R : Runs I}

/-- A request with an initial streak of k nonzeros ends that streak
with a zero or extends it by at least one nonzero. -/
def Runs.requested (R : Runs I) (k : ℕ) : ℝ :=
  histogram R.states R.K R.seen k + beyond R.states R.K R.prob k

def Runs.hist (R : Runs I) : Hist where
  first := histogram R.states R.K R.give
  returned := histogram R.states R.L R.give
  other := histogram R.states R.L (fun i => R.prob i - R.give i)

/-- Local freshness is imposed only on requests before the first zero.
The index and sign conditions are deterministic or ordinary mass constraints. -/
structure Valid (n : ℕ) (x : ℝ) (R : Runs I) : Prop where
  normalized : ∑ i ∈ R.states, R.prob i = 1
  nonneg : ∀ i ∈ R.states, 0 ≤ R.give i
  subset : ∀ i ∈ R.states, R.give i ≤ R.seen i
  seen_le : ∀ i ∈ R.states, R.seen i ≤ R.prob i
  order : ∀ i ∈ R.states, R.K i ≤ R.L i
  deadline : ∀ i ∈ R.states, R.L i ≤ n
  last : ∀ i ∈ R.states, R.L i = n → R.seen i = 0
  split : ∀ k < n, histogram R.states R.K R.seen k = x * R.requested k

namespace Valid

variable (h : Valid n x R)

theorem total_nonneg (i : I) (hi : i ∈ R.states) : 0 ≤ R.prob i :=
  ((h.nonneg i hi).trans (h.subset i hi)).trans (h.seen_le i hi)

theorem streak_bound (i : I) (hi : i ∈ R.states) : R.K i ≤ n :=
  (h.order i hi).trans (h.deadline i hi)

theorem request_zero : R.requested 0 ≤ 1 := by
  rw [← h.normalized, Runs.requested, histogram, beyond, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rcases Nat.eq_zero_or_pos (R.K i) with e | e
  · simpa [e] using h.seen_le i hi
  · simp [e, e.ne']

theorem request_next (k : ℕ) :
    R.requested (k + 1) ≤ beyond R.states R.K R.prob k := by
  rw [Runs.requested, histogram, beyond, beyond, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rcases lt_trichotomy (R.K i) (k + 1) with e | e | e
  · have hle := Nat.le_of_lt_succ e
    rw [if_neg e.ne, if_neg (not_lt.mpr e.le), if_neg (not_lt.mpr hle), add_zero]
  · rw [if_pos e, if_neg (not_lt.mpr e.le), if_pos (Nat.succ_le_iff.mp e.ge), add_zero]
    exact h.seen_le i hi
  · rw [if_neg e.ne', if_pos e, if_pos (Nat.lt_of_succ_lt e), zero_add]

theorem request_bound (hx1 : x < 1) (hk : k ≤ n) :
    R.requested k ≤ (1 - x) ^ k := by
  induction k with
  | zero => simpa using h.request_zero
  | succ k ih =>
    have hs := h.split k hk
    have he : beyond R.states R.K R.prob k = (1 - x) * R.requested k := by
      rw [sub_mul, one_mul, ← hs, Runs.requested]
      ring
    refine (h.request_next k).trans ?_
    rw [he, pow_succ, mul_comm ((1 - x) ^ k)]
    exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (sub_nonneg.mpr hx1.le)

theorem survival_eq (k : ℕ) :
    R.hist.survival n k = beyond R.states R.L R.prob k := by
  simp only [Runs.hist, Hist.survival, histogram_tail h.deadline, beyond]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases e : k < R.L i <;> simp [e]

theorem request_flow (hx1 : x < 1) (hk : k < n) :
    Request x k (R.hist.first k) (R.hist.survival n k) := by
  refine ⟨R.requested k, ?_, h.request_bound hx1 hk.le, ?_, ?_⟩
  · refine add_nonneg
      (histogram_nonneg (fun i hi => (h.nonneg i hi).trans (h.subset i hi)) R.K k) ?_
    apply sum_nonneg
    intro i hi
    split
    · exact h.total_nonneg i hi
    · exact le_rfl
  · rw [← h.split k hk]
    apply sum_le_sum
    intro i hi
    by_cases e : R.K i = k
    · simpa [e] using h.subset i hi
    · simp [e]
  · rw [h.survival_eq k, sub_mul, one_mul, ← h.split k hk, Runs.requested, add_sub_cancel_left]
    apply sum_le_sum
    intro i hi
    by_cases e : k < R.K i
    · rw [if_pos e, if_pos (e.trans_le (h.order i hi))]
    · rw [if_neg e]
      split
      · exact h.total_nonneg i hi
      · exact le_rfl


theorem endpoint : R.hist.first n = 0 := by
  apply sum_eq_zero
  intro i hi
  by_cases e : R.K i = n
  · have he := le_antisymm (h.deadline i hi) (e ▸ h.order i hi : n ≤ R.L i)
    have hu := (h.subset i hi).trans_eq (h.last i hi he)
    rw [if_pos e]
    exact le_antisymm hu (h.nonneg i hi)
  · exact if_neg e

theorem first_mass : mass n R.hist.first = ∑ i ∈ R.states, R.give i := by
  have he : mass (n + 1) R.hist.first = ∑ i ∈ R.states, R.give i :=
    histogram_mass h.streak_bound R.give
  rwa [mass_succ, h.endpoint, add_zero] at he

theorem feasible (hx1 : x < 1) (htotal : t ≤ ∑ i ∈ R.states, R.give i) :
    Feasible n x t R.hist := by
  have hg := histogram_nonneg h.nonneg
  have ho (i : I) (hi : i ∈ R.states) : 0 ≤ R.prob i - R.give i :=
    sub_nonneg.mpr ((h.subset i hi).trans (h.seen_le i hi))
  refine ⟨fun i _ => hg R.L i, fun i _ => histogram_nonneg ho R.L i, ?_,
    fun i _ => hg R.K i, h.endpoint, ?_, ?_, ?_, fun _ hi => h.request_flow hx1 hi⟩
  · simp only [Runs.hist, histogram_mass h.deadline, sum_sub_distrib, h.normalized]
    ring
  · rw [h.first_mass]
    exact (histogram_mass h.deadline R.give).symm
  · rwa [h.first_mass]
  · intro k _
    simp only [Runs.hist, histogram_tail h.streak_bound, histogram_tail h.deadline]
    apply sum_le_sum
    intro i hi
    by_cases e : k < R.K i
    · rw [if_pos e, if_pos (e.trans_le (h.order i hi))]
    · rw [if_neg e]
      split
      · exact h.nonneg i hi
      · exact le_rfl

end Valid

def Runs.cost (R : Runs I) (G : Seq) : ℝ :=
  ∑ i ∈ R.states, (R.prob i * (R.L i : ℝ) - (R.prob i - R.give i) * G (R.L i))

theorem cost_eq (h : Valid n x R) (G : Seq) : R.cost G = R.hist.waste n G := by
  simp only [Runs.cost, Hist.waste, Runs.hist, histogram_bill h.deadline]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- The lower bound in the units of the paper, before any passage to a limit. -/
theorem finite_runs_lower (hx : 0 < x) (hx1 : x < 1) (ht : 0 ≤ t)
    (hG : Curve G) (h : Valid n x R) (hd : t ≤ ∑ i ∈ R.states, R.give i) :
    t ≤ 1 - (1 - x) ^ n ∧ bound n x t G ≤ R.cost G := by
  rw [cost_eq h]
  exact deadline_and_lower hx hx1 ht hG (h.feasible hx1 hd)

end Paths

/-! ## Realization in the finite run model

At a randomized cap the streak and total length coincide. A class is
indexed just by that length. The successful mass is exactly the mass
that saw a zero, the rest is the mixture of the two failure atoms.
-/

def capRuns (n m : ℕ) (x r : ℝ) : Runs ℕ where
  states := range (n + 1)
  K := id
  L := id
  prob := fun i => (caps m x r).first i + (caps m x r).other i
  seen := (caps m x r).first
  give := (caps m x r).first

theorem histogram_id (f : Seq) (hi : ∀ i, n < i → f i = 0) :
    histogram (range (n + 1)) id f = f := by
  funext i
  simp only [histogram, id_eq, sum_ite_eq', mem_range]
  split
  · rfl
  · next h => exact (hi i (Nat.lt_of_succ_le (le_of_not_gt h))).symm

theorem capRuns_hist (x r : ℝ) (hm : m < n) :
    (capRuns n m x r).hist = caps m x r := by
  have hfirst (i : ℕ) (hi : n < i) : (caps m x r).first i = 0 := by
    have hmi : m + 1 ≤ i := (show m + 1 ≤ n from hm).trans hi.le
    simp [caps, blend, before, mix, not_lt.mpr (hm.le.trans hi.le), not_lt.mpr hmi]
  have hother (i : ℕ) (hi : n < i) : (caps m x r).other i = 0 := by
    have hmi : m + 1 < i := lt_of_le_of_lt hm hi
    simp [caps, blend, miss, mix, (hm.trans hi).ne', hmi.ne']
  simp only [Runs.hist, capRuns, add_sub_cancel_left,
    histogram_id _ hfirst, histogram_id _ hother]
  rfl

theorem capRuns_valid {r : ℝ} (hx : 0 < x) (hm : m < n)
    (hf : Feasible n x t (caps m x r)) : Valid n x (capRuns n m x r) := by
  have hb (i : ℕ) (hi : i ∈ range (n + 1)) := Nat.le_of_lt_succ (mem_range.mp hi)
  refine ⟨?_, fun i hi => hf.returned_nonneg i (hb i hi), fun _ _ => le_rfl,
    fun i hi => le_add_of_nonneg_right (hf.other_nonneg i (hb i hi)),
    fun _ _ => le_rfl, hb, ?_, ?_⟩
  · simp only [capRuns, sum_add_distrib]
    exact hf.normalized
  · intro i _ e
    change i = n at e
    subst i
    exact hf.endpoint
  · intro i hi
    have htail : beyond (range (n + 1)) id (capRuns n m x r).prob i =
        (caps m x r).survival n i := by
      rw [Hist.survival, tail, tail]
      unfold beyond
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases e : i < j
      · exact (if_pos e).trans (congrArg₂ (· + ·) (if_pos e).symm (if_pos e).symm)
      · simp [e]
    have hfirst := congrArg (fun d : Hist => d.first i) (capRuns_hist x r hm)
    change histogram (range (n + 1)) id (caps m x r).first i = (caps m x r).first i at hfirst
    simp only [Runs.requested, capRuns, hfirst]
    change (caps m x r).first i = x * ((caps m x r).first i +
      beyond (range (n + 1)) id (capRuns n m x r).prob i)
    rw [htail, caps_tail hx hm hi, odds]
    field_simp [hx.ne']
    ring


/-- Exact finite minimum. The witness is the distribution of an explicit
adjacent-cap sampler and has the requested mass exactly. -/
theorem finite_minimum (hn : 0 < n) (hx : 0 < x) (hx1 : x < 1)
    (ht : 0 ≤ t) (hcap : t ≤ 1 - (1 - x) ^ n) (hG : Curve G) :
    ∃ m < n, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      t = mix r (1 - (1 - x) ^ m) (1 - (1 - x) ^ (m + 1)) ∧
      Valid n x (capRuns n m x r) ∧
      (∑ i ∈ (capRuns n m x r).states, (capRuns n m x r).give i) = t ∧
      (capRuns n m x r).cost G = bound n x t G ∧
      bound n x t G = odds x * t -
        mix r ((1 - x) ^ m * G m) ((1 - x) ^ (m + 1) * G (m + 1)) ∧
      ∀ {I : Type*} (R : Runs I), Valid n x R →
        t ≤ ∑ i ∈ R.states, R.give i → bound n x t G ≤ R.cost G := by
  obtain ⟨j, hj, r, hr, hr1, he, hv, hf, heq, _⟩ := optimal_caps hn hx hx1 ht hcap hG
  have hvld := capRuns_valid hx hj hf
  refine ⟨j, hj, r, hr, hr1, he, hvld, ?_, ?_, bound_credit hx hx1 ht hcap hj hG.start hv,
    fun {_} _ hR htR => (finite_runs_lower hx hx1 ht hG hR htR).2⟩
  · rw [← hvld.first_mass, capRuns_hist _ _ hj, hv,
        mass_front (fun i => (weight_pos hx hx1 i).le) ht, weight_mass, min_eq_right hcap]
  · rw [cost_eq hvld, capRuns_hist _ _ hj, heq]


/-! ## A falsification test

With x = 1/2, choose cap 0 with probability 1/3 and cap 2 otherwise.
The first class contains the cap-0 paths and immediate zeros. The second
class is one nonzero followed by zero. The last is two nonzeros.
-/

namespace Test

def late (i : ℕ) : ℝ := if i < 2 then 0 else 1

def gap : Runs ℕ where
  states := range 3
  K := id
  L := id
  prob := fun i => if i = 0 then 2/3 else 1/6
  seen := fun i => if i = 0 then 1/3 else if i = 1 then 1/6 else 0
  give := fun i => if i = 0 then 1/3 else if i = 1 then 1/6 else 0

theorem late_increments :
    late 0 = 0 ∧ (∀ i, 0 ≤ delta late i ∧ delta late i ≤ 1) ∧
      ¬ Antitone (delta late) := by
  refine ⟨if_pos (by decide), ?_, ?_⟩
  · intro i
    rcases i with _ | (_ | i)
    · norm_num [delta, late]
    · norm_num [delta, late]
    · have hi : 2 ≤ i.succ.succ := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      rw [delta, late, late, if_neg (not_lt.mpr (Nat.le_succ_of_le hi)),
          if_neg (not_lt.mpr hi), sub_self]
      exact ⟨le_rfl, zero_le_one⟩
  · intro h
    have bad := h (show 0 ≤ (1 : ℕ) from Nat.zero_le _)
    norm_num [delta, late] at bad

theorem gap_valid : Valid 2 (1/2) gap := by
  refine ⟨?_, ?_, fun _ _ => le_rfl, ?_, fun _ _ => le_rfl,
    fun _ hi => Nat.le_of_lt_succ (mem_range.mp hi), ?_, ?_⟩
  · norm_num [gap, sum_range_succ]
  · intro i _
    simp only [gap]
    split <;> try split
    all_goals norm_num
  · intro i _
    simp only [gap]
    split <;> try split
    all_goals norm_num
  · intro i _ e
    change i = 2 at e
    subst i
    norm_num [gap]
  · intro k hk
    have h : k = 0 ∨ k = 1 := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | h
      · exact Or.inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
      · exact Or.inr h
    rcases h with rfl | rfl <;>
      norm_num [Runs.requested, histogram, gap, beyond, sum_range_succ]

/-- Bounded, nonnegative increments alone do not justify earliest filling. -/
theorem front_fails :
    Valid 2 (1/2) gap ∧ (∑ i ∈ gap.states, gap.give i) = 1/2 ∧
      gap.cost late = 1/3 ∧ bound 2 (1/2) (1/2) late = 1/2 ∧
      gap.cost late < bound 2 (1/2) (1/2) late := by
  have he : gap.cost late = 1/3 := by
    norm_num [Runs.cost, gap, late, sum_range_succ]
  have hf : bound 2 (1/2) (1/2) late = 1/2 := by
    norm_num [bound, bill, front, mass, weight, price, odds, loss, delta, late,
      sum_range_succ, min_def, max_def]
  refine ⟨gap_valid, ?_, he, hf, ?_⟩
  · norm_num [gap, sum_range_succ]
  · rw [he, hf]
    norm_num

end Test


end

#print axioms front_optimal
#print axioms flow_lower
#print axioms tail_pairing
#print axioms request_iff
#print axioms deadline_and_lower
#print axioms adjacent_front
#print axioms optimal_caps
#print axioms bound_credit
#print axioms hit_credit
#print axioms credit_curve
#print axioms geometric_curve
#print axioms optimal_credit
#print axioms no_cache
#print axioms Valid.request_flow
#print axioms finite_runs_lower
#print axioms finite_minimum
#print axioms Test.late_increments
#print axioms Test.front_fails

end CapWaste
