import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace StLife

/-! A revelation pays for a sign-dependent residual row. The other branch must
    return a fresh reply without alteration. The mixing rate cannot see the sign. -/

variable {Y S : Type*} [Fintype Y]

structure Law (p : Y → ℝ) : Prop where
  nn : ∀ y, 0 ≤ p y
  total : ∑ y, p y = 1

def residual (x p : Y → ℝ) (t : ℝ) (y : Y) : ℝ :=
  if t = 0 then p y else (p y - (1 - t) * x y) / t

def Mix (x p : Y → ℝ) (t : ℝ) : Prop :=
  ∃ z : Y → ℝ, Law z ∧ ∀ y, p y = (1 - t) * x y + t * z y

theorem residual_spec {x p : Y → ℝ} (hx : Law x) (hp : Law p)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ y, (1 - t) * x y ≤ p y) :
    Law (residual x p t) ∧ ∀ y, p y = (1 - t) * x y + t * residual x p t y := by
  rcases ht.eq_or_lt with h0 | ht
  · subst t
    have hle : ∀ y ∈ univ, x y ≤ p y := by simpa using h
    have he := (sum_eq_sum_iff_of_le hle).mp (hx.total.trans hp.total.symm)
    have hres : residual x p 0 = p := by funext y; simp [residual]
    refine ⟨hres.symm ▸ hp, fun y => ?_⟩
    simpa using (he y (mem_univ y)).symm
  · constructor
    · constructor
      · intro y
        simp only [residual, if_neg ht.ne']
        exact div_nonneg (sub_nonneg.mpr (h y)) ht.le
      · simp only [residual, if_neg ht.ne', ← sum_div, sum_sub_distrib, ← mul_sum,
          hx.total, hp.total, mul_one, sub_sub_cancel, div_self ht.ne']
    · intro y
      simp only [residual, if_neg ht.ne', mul_div_cancel₀ _ ht.ne']
      ring

theorem mix_iff {x p : Y → ℝ} (hx : Law x) (hp : Law p) {t : ℝ} (ht : 0 ≤ t) :
    Mix x p t ↔ ∀ y, (1 - t) * x y ≤ p y := by
  constructor
  · rintro ⟨z, hz, he⟩ y
    rw [he y]
    exact le_add_of_nonneg_right (mul_nonneg ht (hz.nn y))
  · intro h
    exact ⟨_, residual_spec hx hp ht h⟩

def deficit (a b : ℝ) := if a = 0 then (0 : ℝ) else 1 - b / a

theorem deficit_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    deficit a b ≤ t ↔ (1 - t) * a ≤ b := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [deficit, ht, hb]
  · rw [deficit, if_neg h.ne', sub_le_comm, le_div_iff h]

section Minimum

variable [Fintype S] [Nonempty S] [Nonempty Y]

def minimumRate (x p : S → Y → ℝ) : ℝ :=
  max 0 (univ.sup' univ_nonempty (fun sy : S × Y => deficit (x sy.1 sy.2) (p sy.1 sy.2)))

theorem shared_mix_iff {x p : S → Y → ℝ} (hx : ∀ s, Law (x s)) (hp : ∀ s, Law (p s))
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ s, Mix (x s) (p s) t) ↔ minimumRate x p ≤ t := by
  rw [minimumRate, max_le_iff, and_iff_right ht, sup'_le_iff]
  constructor
  · rintro h ⟨s,y⟩ _
    exact (deficit_le ((hx s).nn y) ((hp s).nn y) ht).mpr
      ((mix_iff (hx s) (hp s) ht).mp (h s) y)
  · intro h s
    apply (mix_iff (hx s) (hp s) ht).mpr
    intro y
    exact (deficit_le ((hx s).nn y) ((hp s).nn y) ht).mp (h (s,y) (mem_univ _))

theorem least_revelation {x p : S → Y → ℝ} (hx : ∀ s, Law (x s)) (hp : ∀ s, Law (p s)) :
    IsLeast {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ ∀ s, Mix (x s) (p s) t} (minimumRate x p) := by
  have h0 : 0 ≤ minimumRate x p := le_max_left _ _
  have h1 : minimumRate x p ≤ 1 := by
    apply (shared_mix_iff hx hp zero_le_one).mp
    intro s
    apply (mix_iff (hx s) (hp s) zero_le_one).mpr
    simpa using (hp s).nn
  exact ⟨⟨h0, h1, (shared_mix_iff hx hp h0).mpr le_rfl⟩,
    fun _ ht => (shared_mix_iff hx hp ht.1).mp ht.2.2⟩

/-- At an interior optimum there is a possible reply certifying that the
    revelation did not take place. A positive uniform hazard cannot follow
    from minimizing the probability of revelation at each history. -/
theorem minimum_witness {x p : S → Y → ℝ} (hx : ∀ s, Law (x s))
    (h0 : 0 < minimumRate x p) (h1 : minimumRate x p < 1) :
    ∃ s y, 0 < p s y ∧ (1 - minimumRate x p) * x s y / p s y = 1 := by
  obtain ⟨⟨s, y⟩, _, he⟩ := Finset.exists_mem_eq_sup' univ_nonempty
    (fun sy : S × Y => deficit (x sy.1 sy.2) (p sy.1 sy.2))
  have heq : minimumRate x p = max 0 (deficit (x s y) (p s y)) := by
    unfold minimumRate
    rw [he]
  have hd : 0 < deficit (x s y) (p s y) := by
    rw [heq] at h0
    exact (lt_max_iff.mp h0).resolve_left (lt_irrefl _)
  have hn : x s y ≠ 0 := by
    intro hz
    simp [deficit, hz] at hd
  rw [max_eq_right hd.le, deficit, if_neg hn] at heq
  have hmass : (1 - minimumRate x p) * x s y = p s y := by
    rw [heq, sub_sub_cancel, div_mul_cancel₀ _ hn]
  have hp : 0 < p s y := hmass ▸ mul_pos (sub_pos.mpr h1)
    (lt_of_le_of_ne ((hx s).nn y) (Ne.symm hn))
  exact ⟨s, y, hp, by rw [hmass, div_self hp.ne']⟩

/-- Requiring a conditional chance of revelation at least b at every
    possible reply changes the least unconditional rate from a to b + (1-b)a.
    Cross multiplication imposes no division on impossible replies. -/
theorem least_with_hazard {x p : S → Y → ℝ} (hx : ∀ s, Law (x s)) (hp : ∀ s, Law (p s))
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    IsLeast {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ ∀ s, Mix (x s) (p s) t ∧
      ∀ y, (1 - t) * x s y ≤ (1 - b) * p s y} (b + (1 - b) * minimumRate x p) := by
  obtain ⟨ha, ha1, hmix⟩ := (least_revelation hx hp).1
  have hc := sub_nonneg.mpr hb1
  have h0 := add_nonneg hb (mul_nonneg hc ha)
  have h1 : b + (1 - b) * minimumRate x p ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left ha1 hc]
  constructor
  · refine ⟨h0, h1, fun s => ?_⟩
    have hj (y : Y) : (1 - (b + (1 - b) * minimumRate x p)) * x s y ≤
        (1 - b) * p s y := by
      have hu := (mix_iff (hx s) (hp s) ha).mp (hmix s) y
      linarith only [mul_le_mul_of_nonneg_left hu hc]
    exact ⟨(mix_iff (hx s) (hp s) h0).mpr fun y =>
      (hj y).trans (mul_le_of_le_one_left ((hp s).nn y) (sub_le_self 1 hb)), hj⟩
  · rintro t ⟨_, _, h⟩
    have hbt : b ≤ t := by
      obtain ⟨s⟩ := (inferInstance : Nonempty S)
      have hsum := sum_le_sum (s := univ) (fun y _ => (h s).2 y)
      rw [← mul_sum, ← mul_sum, (hx s).total, (hp s).total] at hsum
      linarith only [hsum]
    rcases hb1.eq_or_lt with hfull | hlt
    · exact h1.trans (hfull ▸ hbt)
    have hc' := sub_pos.mpr hlt
    have hn : 0 ≤ 1 - (1 - t) / (1 - b) :=
      sub_nonneg.mpr ((div_le_iff hc').mpr (by linarith only [hbt]))
    have hmin : minimumRate x p ≤ 1 - (1 - t) / (1 - b) := by
      apply (shared_mix_iff hx hp hn).mp
      intro s
      apply (mix_iff (hx s) (hp s) hn).mpr
      intro y
      rw [sub_sub_cancel, div_mul_eq_mul_div, div_le_iff hc', mul_comm (p s y)]
      exact (h s).2 y
    have hu := mul_le_mul_of_nonneg_left hmin hc
    rw [mul_sub, mul_div_cancel₀ _ hc'.ne'] at hu
    linarith only [hu]

end Minimum


/-! Write D = L m. In the product n counts the openings strictly between
    opening 1 and the current opening r = n + 2. -/

def theta (D : ℝ) (r : ℕ) : ℝ := min 1 (4 * (r : ℝ) / D)

variable {D : ℝ}

theorem theta_nn (hD : 0 < D) (r : ℕ) : 0 ≤ theta D r :=
  le_min zero_le_one (by positivity)

theorem theta_cap (D : ℝ) (r : ℕ) : theta D r ≤ 1 := min_le_left _ _

theorem theta_compare (D : ℝ) {j r : ℕ} (h : j ≤ r) :
    (j : ℝ) * theta D r ≤ (r : ℝ) * theta D j := by
  unfold theta
  rcases le_total 1 (4 * (j : ℝ) / D) with hc | hc
  · rw [min_eq_left hc, mul_one]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (min_le_left _ _)).trans
      (Nat.cast_le.mpr h)
  · rw [min_eq_right hc]
    calc
      _ ≤ (j : ℝ) * (4 * (r : ℝ) / D) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ = _ := by ring

/-- A finite, distribution-free product inequality, including empty products. -/
theorem product_sum (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (n : ℕ) :
    (∏ i ∈ range n, (1 - f i)) * (1 + ∑ i ∈ range n, f i) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ]
    let P := ∏ i ∈ range n, (1 - f i)
    let A := ∑ i ∈ range n, f i
    have hp : 0 ≤ P := prod_nonneg fun i _ => sub_nonneg.mpr (h1 i)
    have ha : 0 ≤ A := sum_nonneg fun i _ => hf i
    calc
      P * (1 - f n) * (1 + (A + f n)) =
          P * (1 + A) - P * (f n * (A + f n)) := by ring
      _ ≤ P * (1 + A) := sub_le_self _ (mul_nonneg hp
          (mul_nonneg (hf n) (add_nonneg ha (hf n))))
      _ ≤ 1 := ih

theorem index_sum (n : ℕ) :
    (∑ i ∈ range n, ((i : ℝ) + 2)) = (n : ℝ) * (n + 3) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem hazard_sum (hD : 0 < D) (n : ℕ) :
    (n : ℝ) * theta D (n + 2) / 4 ≤ ∑ i ∈ range n, theta D (i + 2) / 2 := by
  have h : (∑ i ∈ range n, ((i : ℝ) + 2)) * theta D (n + 2) ≤
      ((n : ℝ) + 2) * ∑ i ∈ range n, theta D (i + 2) := by
    rw [sum_mul, mul_sum]
    apply sum_le_sum
    intro i hi
    have hij : i + 2 ≤ n + 2 := Nat.add_le_add_right (mem_range.mp hi).le 2
    simpa only [Nat.cast_add, Nat.cast_ofNat] using theta_compare D hij
  rw [index_sum] at h
  rw [← sum_div]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 2 by positivity)
  linarith only [h, mul_nonneg (Nat.cast_nonneg n) (theta_nn hD (n + 2))]

def survival (D : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (1 - theta D (i + 2) / 2)

theorem survival_nn (D : ℝ) (n : ℕ) : 0 ≤ survival D n := by
  apply prod_nonneg
  intro i _
  linarith only [theta_cap D (i + 2)]

theorem survival_bound (hD : 0 < D) (n : ℕ) :
    survival D n ≤ 1 / (1 + (n : ℝ) * theta D (n + 2) / 4) := by
  have ht := theta_nn hD (n + 2)
  apply (le_div_iff (by positivity : 0 < 1 + (n : ℝ) * theta D (n + 2) / 4)).mpr
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (hazard_sum hD n) 1)
    (survival_nn D n)).trans ?_
  apply product_sum (fun i => theta D (i + 2) / 2) _ _ n
  · intro i
    exact div_nonneg (theta_nn hD _) (by norm_num)
  · intro i
    dsimp
    linarith only [theta_cap D (i + 2)]


/-! At a fixed sign and an opened history, 'used' counts the previous openings
    of this particular table. Its capacity constraint also handles null names. -/

structure Row (Y : Type*) [Fintype Y] (L : ℕ) (m : ℝ) (r : ℕ) where
  fresh : Y → ℝ
  law : Law fresh
  floorMass : ∀ y, fresh y = 0 ∨ m ≤ fresh y
  seen : Y → ℕ
  used : ℕ
  count : ∑ y, seen y = used
  prior : used < r
  room : used < L
  compatible : ∀ y, (seen y : ℝ) ≤ (L : ℝ) * fresh y

variable {L r k : ℕ} {m : ℝ}

namespace Row

variable (R : Row Y L m r)

def target (y : Y) := ((L : ℝ) * R.fresh y - R.seen y) / ((L : ℝ) - R.used)

theorem remaining_pos : 0 < (L : ℝ) - R.used :=
  sub_pos.mpr (Nat.cast_lt.mpr R.room)

theorem size_pos : 0 < (L : ℝ) :=
  Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) R.room)

theorem target_law : Law R.target := by
  constructor
  · intro y
    exact div_nonneg (sub_nonneg.mpr (R.compatible y)) R.remaining_pos.le
  · unfold target
    rw [← sum_div, sum_sub_distrib, ← mul_sum, R.law.total, mul_one,
      ← Nat.cast_sum, R.count, div_self R.remaining_pos.ne']

theorem seen_le (y : Y) : R.seen y ≤ R.used := by
  rw [← R.count]
  exact single_le_sum (fun i _ => Nat.zero_le (R.seen i)) (mem_univ y)

theorem first (A : Row Y L m 1) (y : Y) : A.target y = A.fresh y := by
  have hu : A.used = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ A.prior)
  have hy : A.seen y = 0 := Nat.eq_zero_of_le_zero ((A.seen_le y).trans hu.le)
  rw [target, hu, hy, Nat.cast_zero, sub_zero, sub_zero, mul_div_cancel_left₀ _ A.size_pos.ne']

theorem minorant (hm : 0 < m) (hc : theta (L * m) r < 1) (y : Y) :
    (1 - theta (L * m) r / 4) * R.fresh y ≤ R.target y := by
  have hf := R.law.nn y
  have hl := R.size_pos
  have ht := theta_nn (mul_pos hl hm) r
  have hb : (R.seen y : ℝ) ≤ theta (L * m) r / 4 * ((L : ℝ) * R.fresh y) := by
    rcases R.floorMass y with h0 | hpos
    · simpa [h0] using R.compatible y
    · have he : theta (L * m) r = 4 * (r : ℝ) / (L * m) :=
        min_eq_right ((min_lt_iff.mp hc).resolve_left (lt_irrefl _)).le
      calc
        (R.seen y : ℝ) ≤ r := Nat.cast_le.mpr ((R.seen_le y).trans R.prior.le)
        _ = theta (L * m) r / 4 * ((L : ℝ) * m) := by
          rw [he]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpos hl.le)
          (by positivity)
  apply (le_div_iff R.remaining_pos).mpr
  have h0 : 0 ≤ (1 - theta (L * m) r / 4) * R.fresh y :=
    mul_nonneg (by linarith only [hc]) hf
  linarith only [hb, mul_nonneg h0 (Nat.cast_nonneg R.used)]

end Row

/-- A common upper bound on the least mixture rate over compatible signs
    when the schedule has not saturated. -/
theorem small_minimum [Fintype S] [Nonempty S] [Nonempty Y]
    (R : S → Row Y L m r) (hm : 0 < m) (hc : theta (L * m) r < 1) :
    minimumRate (fun s => (R s).fresh) (fun s => (R s).target) ≤ theta (L * m) r / 4 := by
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  have ht := div_nonneg (theta_nn (mul_pos (R s).size_pos hm) r) (by norm_num : (0 : ℝ) ≤ 4)
  apply (shared_mix_iff (fun i => (R i).law) (fun i => (R i).target_law) ht).mp
  intro i
  exact (mix_iff (R i).law (R i).target_law ht).mpr ((R i).minorant hm hc)

/-- k counts all prior openings. Opening 1 always buys the ordinary item. -/
def rate (D : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => theta D (n + 2)

theorem rate_nn (hD : 0 < D) (k : ℕ) : 0 ≤ rate D k := by
  cases k with
  | zero => exact le_rfl
  | succ n => exact theta_nn hD _

theorem rate_cap (D : ℝ) (k : ℕ) : rate D k ≤ 1 := by
  cases k with
  | zero => exact zero_le_one
  | succ n => exact theta_cap _ _

/-- This is a joint mass inequality. It still holds for zero-probability replies. -/
theorem Row.joint (R : Row Y L m (k + 1)) (hm : 0 < m) (y : Y) :
    (1 - rate (L * m) k) * R.fresh y ≤ (1 - rate (L * m) k / 2) * R.target y := by
  cases k with
  | zero => simp [rate, R.first y]
  | succ n =>
    simp only [rate]
    have hn := theta_nn (mul_pos R.size_pos hm) (n + 2)
    rcases (theta_cap (L * m) (n + 2)).eq_or_lt with h1 | hc
    · rw [h1, sub_self, zero_mul]
      exact mul_nonneg (by norm_num) (R.target_law.nn y)
    · have h := mul_le_mul_of_nonneg_left (R.minorant hm hc y)
        (show 0 ≤ 1 - theta (L * m) (n + 2) / 2 by linarith only [hc])
      refine le_trans ?_ h
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (R.law.nn y)
      linarith only [hn, sq_nonneg (theta (L * m) (n + 2))]

theorem Row.scheduled_mix (R : Row Y L m (k + 1)) (hm : 0 < m) :
    let t := rate (L * m) k
    Law (residual R.fresh R.target t) ∧
    ∀ y, R.target y = (1 - t) * R.fresh y + t * residual R.fresh R.target t y := by
  have ht := rate_nn (mul_pos R.size_pos hm) k
  apply residual_spec R.law R.target_law ht
  intro y
  exact (R.joint hm y).trans
    (mul_le_of_le_one_left (R.target_law.nn y) (by linarith only [ht]))

theorem Row.conditional (R : Row Y L m (k + 1)) (hm : 0 < m) {y : Y}
    (hy : 0 < R.target y) :
    (1 - rate (L * m) k) * R.fresh y / R.target y ≤ 1 - rate (L * m) k / 2 :=
  (div_le_iff hy).mpr (R.joint hm y)


/-! Conditional charges. q is the lower bound on the original prices, c is the
    discounted ordinary price, and B bounds the special revelation price. -/

variable {q B c t : ℝ}

def errorConstant (m q B : ℝ) := 4 * B * (2 + 8 * B / q) / m

theorem late_step (n : ℕ) (hc : q / 2 ≤ c) (ht : 0 ≤ t) (hlate : 8 * B ≤ (n : ℝ) * q) :
    (c + B * t) / (1 + (n : ℝ) * t / 4) ≤ c := by
  apply (div_le_iff (by positivity : 0 < 1 + (n : ℝ) * t / 4)).mpr
  have h : B ≤ c * (n : ℝ) / 4 := by
    linarith only [hlate, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)]
  linarith only [mul_le_mul_of_nonneg_right h ht]

theorem early_error (n : ℕ) (hL : 0 < (L : ℝ)) (hm : 0 < m) (hq : 0 < q)
    (hB : 0 ≤ B) (hearly : (n : ℝ) * q ≤ 8 * B) :
    B * theta (L * m) (n + 2) ≤ errorConstant m q B / L := by
  have hn := (le_div_iff hq).mpr hearly
  calc
    _ ≤ B * (4 * ((n + 2 : ℕ) : ℝ) / (L * m)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hB
    _ ≤ B * (4 * (2 + 8 * B / q) / (L * m)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply div_le_div_of_nonneg_right _ (mul_pos hL hm).le
      rw [Nat.cast_add, Nat.cast_ofNat]
      linarith only [hn]
    _ = _ := by unfold errorConstant; ring

theorem single_step (n : ℕ) (hL : 0 < (L : ℝ)) (hm : 0 < m) (hq : 0 < q)
    (hB : 0 ≤ B) (hc : q / 2 ≤ c) :
    let K := theta (L * m) (n + 2)
    (c + B * K) / (1 + (n : ℝ) * K / 4) ≤ c + errorConstant m q B / L := by
  have ht := theta_nn (mul_pos hL hm) (n + 2)
  have hc0 : 0 ≤ c := (by positivity : 0 ≤ q / 2).trans hc
  dsimp only
  rcases le_total (8 * B) ((n : ℝ) * q) with h | h
  · refine (late_step n hc ht h).trans (le_add_of_nonneg_right ?_)
    unfold errorConstant
    positivity
  · refine le_trans ?_ (add_le_add_left (early_error n hL hm hq hB h) c)
    exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

theorem conditional_bill (n : ℕ) (hD : 0 < D) {a d : ℝ} (ha : 0 ≤ a)
    (hs : a ≤ survival D n) (hc : 0 ≤ c) (hB : 0 ≤ B) (hd : d ≤ B) :
    let K := theta D (n + 2)
    a * ((1 - K) * c + K * d) ≤ (c + B * K) / (1 + (n : ℝ) * K / 4) := by
  have ht := theta_nn hD (n + 2)
  dsimp only
  calc
    _ ≤ a * (c + B * theta D (n + 2)) := by
      apply mul_le_mul_of_nonneg_left _ ha
      linarith only [mul_nonneg ht hc, mul_le_mul_of_nonneg_left hd ht]
    _ ≤ (1 / (1 + (n : ℝ) * theta D (n + 2) / 4)) * (c + B * theta D (n + 2)) :=
      mul_le_mul_of_nonneg_right (hs.trans (survival_bound hD n)) (by positivity)
    _ = _ := by ring


/-! Fix a sign and the reader's independent coins. Flow stores the two
    unnormalized masses arriving at a prefix of opened names. -/

structure Flow where
  live : ℝ
  done : ℝ

def Flow.mass (F : Flow) := F.live + F.done

def Flow.next (F : Flow) (R : Row Y L m (k + 1)) (y : Y) : Flow :=
  let t := rate (L * m) k
  ⟨F.live * ((1 - t) * R.fresh y),
   F.done * R.target y + F.live * (t * residual R.fresh R.target t y)⟩

theorem Flow.next_mass (F : Flow) (R : Row Y L m (k + 1)) (hm : 0 < m) (y : Y) :
    (F.next R y).mass = F.mass * R.target y := by
  let t := rate (L * m) k
  calc
    _ = F.live * ((1 - t) * R.fresh y + t * residual R.fresh R.target t y) +
        F.done * R.target y := by unfold Flow.mass Flow.next; dsimp only; ring
    _ = _ := by rw [← (R.scheduled_mix hm).2 y]; unfold Flow.mass; ring

def envelope (D : ℝ) (k : ℕ) := survival D (k - 1)

theorem envelope_succ (D : ℝ) (k : ℕ) :
    envelope D (k + 1) = envelope D k * (1 - rate D k / 2) := by
  cases k with
  | zero => simp [envelope, rate]
  | succ n => simp [envelope, rate, survival, prod_range_succ]

def start : Flow := ⟨1, 0⟩

/-- One constructor per requested name. The hidden branch is summed out,
    so the history can depend on replies but cannot select a branch. -/
inductive History (Y : Type*) [Fintype Y] (L : ℕ) (m : ℝ) : ℕ → Flow → Prop
  | root : History Y L m 0 start
  | step {k : ℕ} {F : Flow} (h : History Y L m k F)
      (R : Row Y L m (k + 1)) (y : Y) : History Y L m (k + 1) (F.next R y)

variable {F : Flow}

theorem History.invariant (H : History Y L m k F) (hm : 0 < m) :
    0 ≤ F.live ∧ 0 ≤ F.done ∧ F.live ≤ F.mass * envelope (L * m) k := by
  induction H with
  | root => simp [start, Flow.mass, envelope, survival]
  | @step k F _ R y ih =>
    have hr := R.target_law.nn y
    have hn := rate_nn (mul_pos R.size_pos hm) k
    obtain ⟨ha, hb, hs⟩ := ih
    refine ⟨mul_nonneg ha (mul_nonneg (sub_nonneg.mpr (rate_cap _ _)) (R.law.nn y)),
      add_nonneg (mul_nonneg hb hr)
        (mul_nonneg ha (mul_nonneg hn ((R.scheduled_mix hm).1.nn y))), ?_⟩
    rw [F.next_mass R hm y, envelope_succ]
    have hu : 0 ≤ 1 - rate (L * m) k / 2 := by linarith only [rate_cap (L * m) k]
    calc
      _ ≤ F.live * ((1 - rate (L * m) k / 2) * R.target y) :=
        mul_le_mul_of_nonneg_left (R.joint hm y) ha
      _ ≤ F.mass * envelope (L * m) k * ((1 - rate (L * m) k / 2) * R.target y) :=
        mul_le_mul_of_nonneg_right hs (mul_nonneg hu hr)
      _ = _ := by ring

theorem History.survival_at {n : ℕ} (H : History Y L m (n + 1) F) (hm : 0 < m)
    (hw : 0 < F.mass) :
    F.live / F.mass ≤ survival (L * m) n := by
  apply (div_le_iff hw).mpr
  rw [mul_comm]
  exact (H.invariant hm).2.2


/-- The same q and B work across all openings. -/
structure Prices (q B : ℝ) where
  ordinary : ℝ
  special : ℝ
  lower : q ≤ ordinary
  lowerSpecial : q ≤ special
  upperSpecial : special ≤ B

variable {ω : ℝ}

def discounted (k : ℕ) (w p : ℝ) := if k = 0 then p else p - w

def activeCharge (D ω : ℝ) (k : ℕ) (P : Prices q B) :=
  (1 - rate D k) * discounted k ω P.ordinary + rate D k * discounted k ω P.special

def allowance (w : ℝ) (k : ℕ) (P : Prices q B) := discounted k w P.ordinary

theorem History.charge_le (H : History Y L m k F) (P : Prices q B)
    (hL : 0 < (L : ℝ)) (hm : 0 < m) (hq : 0 < q) (hw : 0 ≤ ω) (hwq : ω ≤ q / 2) :
    F.live * activeCharge (L * m) ω k P ≤
      F.mass * allowance (ω - errorConstant m q B / L) k P := by
  obtain ⟨ha, hb, hs⟩ := H.invariant hm
  have hf : 0 ≤ F.mass := add_nonneg ha hb
  cases k with
  | zero =>
    simp only [activeCharge, allowance, rate, discounted, if_true, sub_zero, one_mul,
      zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (hq.le.trans P.lower)
  | succ n =>
    have hD := mul_pos hL hm
    have ht := theta_nn hD (n + 2)
    have hc : q / 2 ≤ P.ordinary - ω := by linarith only [P.lower, hwq]
    have hc0 : 0 ≤ P.ordinary - ω := by linarith only [hq, hc]
    have hd0 : 0 ≤ P.special - ω := by linarith only [hq, P.lowerSpecial, hwq]
    have hd : P.special - ω ≤ B := (sub_le_self _ hw).trans P.upperSpecial
    have hB := hd0.trans hd
    have hfee : 0 ≤ activeCharge (L * m) ω (n + 1) P := by
      simp only [activeCharge, rate, discounted, Nat.succ_ne_zero, if_false]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (theta_cap _ _)) hc0) (mul_nonneg ht hd0)
    refine (mul_le_mul_of_nonneg_right hs hfee).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hf
    simp only [allowance, activeCharge, discounted, Nat.succ_ne_zero, if_false, rate,
      envelope, Nat.add_sub_cancel, sub_sub_eq_add_sub]
    have h := (conditional_bill n hD (survival_nn _ n) le_rfl hc0 hB hd).trans
      (single_step n hL hm hq hB hc)
    convert h using 1
    ring


/-! A finite adaptive reader at one sign. Each outgoing edge is selected by
    the supplied name alone. The terminal payoff may depend on the whole
    history through the leaf label and the number of openings. -/

universe u v

inductive Tree (Y : Type u) [Fintype Y] (Z : Type v) (L : ℕ) (m q B : ℝ) :
    ℕ → Type (max u v)
  | stop {k} (z : Z) : Tree Y Z L m q B k
  | ask {k} (R : Row Y L m (k + 1)) (P : Prices q B)
      (child : Y → Tree Y Z L m q B (k + 1)) : Tree Y Z L m q B k

namespace Tree

variable {Z : Type*}

/-- Value under the target conditional rows. A charge is due at every node. -/
def reference {k : ℕ} (T : Tree Y Z L m q B k) (fee : ℕ → Prices q B → ℝ)
    (u : ℕ → Z → ℝ) : ℝ :=
  match T with
  | .stop z => u k z
  | .ask R P child => fee k P + ∑ y, R.target y * (child y).reference fee u

/-- Value under the two-branch sampler. Only the live mass pays a charge.
    A special purchase is charged on the edge that transfers mass to done. -/
def simulated {k : ℕ} (T : Tree Y Z L m q B k) (F : Flow) (fee : ℕ → Prices q B → ℝ)
    (u : ℕ → Z → ℝ) : ℝ :=
  match T with
  | .stop z => F.mass * u k z
  | .ask R P child =>
    F.live * fee k P + ∑ y, (child y).simulated (F.next R y) fee u

theorem same_law (T : Tree Y Z L m q B k) (hm : 0 < m) (u : ℕ → Z → ℝ) (F : Flow) :
    T.simulated F (fun _ _ => 0) u = F.mass * T.reference (fun _ _ => 0) u := by
  induction T generalizing F with
  | stop => simp [simulated, reference]
  | ask R P child ih =>
    simp only [simulated, reference, mul_zero, zero_add, mul_sum]
    apply sum_congr rfl
    intro y _
    rw [ih y, Flow.next_mass _ _ hm, mul_assoc]

theorem bill_le (T : Tree Y Z L m q B k) (H : History Y L m k F)
    (hL : 0 < (L : ℝ)) (hm : 0 < m) (hq : 0 < q) (hw : 0 ≤ ω) (hwq : ω ≤ q / 2) :
    T.simulated F (activeCharge (L * m) ω) (fun _ _ => 0) ≤
      F.mass * T.reference (allowance (ω - errorConstant m q B / L)) (fun _ _ => 0) := by
  induction T generalizing F with
  | stop => simp [simulated, reference]
  | ask R P child ih =>
    rw [simulated, reference, mul_add, mul_sum]
    refine add_le_add (H.charge_le P hL hm hq hw hwq) (sum_le_sum ?_)
    intro y _
    rw [← mul_assoc, ← F.next_mass R hm y]
    exact ih y (H.step R y)

/-- Expected total ordinary price, including openings made after revelation. -/
def gross (T : Tree Y Z L m q B k) :=
  T.reference (fun _ P => P.ordinary) (fun _ _ => 0)

/-- Expected positive part of N - 1. At a leaf k is the total N. -/
def repeats (T : Tree Y Z L m q B k) :=
  T.reference (fun _ _ => 0) (fun j _ => ((j - 1 : ℕ) : ℝ))

theorem allowance_eq (T : Tree Y Z L m q B k) (w : ℝ) :
    T.reference (allowance w) (fun _ _ => 0) =
      T.gross - w * (T.repeats - ((k - 1 : ℕ) : ℝ)) := by
  induction T with
  | stop => simp [gross, repeats, reference]
  | @ask k R P child ih =>
    have hfee : allowance w k P =
        P.ordinary - w * ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) := by
      cases k <;> simp [allowance, discounted]
    have hg : (ask R P child).gross =
        P.ordinary + ∑ y, R.target y * (child y).gross := by rw [gross, reference]; rfl
    have hr : (ask R P child).repeats =
        ∑ y, R.target y * (child y).repeats := by simp [repeats, reference]
    rw [reference, hg, hr, hfee]
    have hy (y : Y) : R.target y * (child y).reference (allowance w) (fun _ _ => 0) =
        R.target y * (child y).gross - w * (R.target y * (child y).repeats) +
          R.target y * (w * (k : ℝ)) := by
      rw [ih y, Nat.add_sub_cancel]
      ring
    simp only [hy, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, R.target_law.total]
    ring

/-- Equation (6), per fixed sign and fixed reader randomness, with adaptive
    stopping and no restriction on the finite depth. -/
theorem finite_bill (T : Tree Y Z L m q B 0)
    (hL : 0 < (L : ℝ)) (hm : 0 < m) (hq : 0 < q) (hw : 0 ≤ ω) (hwq : ω ≤ q / 2) :
    T.simulated start (activeCharge (L * m) ω) (fun _ _ => 0) ≤
      T.gross - (ω - errorConstant m q B / L) * T.repeats := by
  have h := T.bill_le History.root hL hm hq hw hwq
  rw [allowance_eq] at h
  simpa [start, Flow.mass] using h

theorem repeats_nn (T : Tree Y Z L m q B k) : 0 ≤ T.repeats := by
  unfold repeats
  induction T with
  | stop => rw [reference]; exact Nat.cast_nonneg _
  | ask R P child ih =>
    rw [reference, zero_add]
    exact sum_nonneg fun y _ => mul_nonneg (R.target_law.nn y) (ih y)

/-- Absorb the cumulative error into half the discount when L is large enough. -/
theorem half_discount (T : Tree Y Z L m q B 0)
    (hL : 0 < (L : ℝ)) (hm : 0 < m) (hq : 0 < q) (hw : 0 ≤ ω) (hwq : ω ≤ q / 2)
    (hsize : errorConstant m q B / L ≤ ω / 2) :
    T.simulated start (activeCharge (L * m) ω) (fun _ _ => 0) ≤
      T.gross - ω / 2 * T.repeats := by
  refine (T.finite_bill hL hm hq hw hwq).trans (sub_le_sub_left ?_ _)
  exact mul_le_mul_of_nonneg_right (by linarith only [hsize]) T.repeats_nn

/-- Finite randomization over readers, chosen before the openings. -/
theorem averaged_bill {I : Type*} [Fintype I] {p : I → ℝ} (hp : Law p)
    (T : I → Tree Y Z L m q B 0)
    (hL : 0 < (L : ℝ)) (hm : 0 < m) (hq : 0 < q) (hw : 0 ≤ ω) (hwq : ω ≤ q / 2) :
    (∑ i, p i * (T i).simulated start (activeCharge (L * m) ω) (fun _ _ => 0)) ≤
      (∑ i, p i * (T i).gross) -
        (ω - errorConstant m q B / L) * ∑ i, p i * (T i).repeats := by
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left ((T i).finite_bill hL hm hq hw hwq) (hp.nn i)).trans ?_
  exact le_of_eq (by ring)

end Tree

#print axioms residual_spec
#print axioms least_revelation
#print axioms minimum_witness
#print axioms least_with_hazard
#print axioms survival_bound
#print axioms Row.target_law
#print axioms Row.minorant
#print axioms small_minimum
#print axioms Row.scheduled_mix
#print axioms Row.conditional
#print axioms late_step
#print axioms single_step
#print axioms conditional_bill
#print axioms Flow.next_mass
#print axioms History.invariant
#print axioms History.survival_at
#print axioms History.charge_le
#print axioms Tree.same_law
#print axioms Tree.allowance_eq
#print axioms Tree.finite_bill
#print axioms Tree.half_discount
#print axioms Tree.averaged_bill

end StLife
end
