import ErasureOrder

/-!
# Appendix K, Corollary 2

All prices start from the finite probability table and the four terms of (K3)
in ErasureOrder.lean. Both maxima below are attained on the stated domains.
-/

noncomputable section
open Finset
namespace ErasureOrder

/-- The class term of (K12), with free-reveal probability 1 - e. -/
def classTerm (e r M : ℝ) := 1 - M - (1 - e) * (1 - r)

theorem formula_split (e r M C L : ℝ) :
    formula e r M C L =
      max (max 0 (e - C)) (L + max (e * classTerm e r M) (classTerm e r M)) := by
  dsimp only [formula, classTerm]
  rw [← max_add_add_left]
  congr 2 <;> ring

theorem classTerm_le {e r M : ℝ} (he1 : e ≤ 1) (hr : r ≤ M) :
    classTerm e r M ≤ e * (1 - M) := by
  unfold classTerm
  linarith only [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hr)]

/-- Pooling all shortages and surpluses before taking a positive part
gives precisely the two separate lower bounds, including the floor at zero. -/
theorem formula_pooled {e r M : ℝ} (C : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hM : M ≤ 1) (hr : r ≤ M) :
    formula e r M C (max (e * M - C) 0) = max (max 0 (e - C)) (classTerm e r M) := by
  rw [formula_split]
  let b := classTerm e r M
  have hb : b ≤ e * (1 - M) := classTerm_le he1 hr
  have hg := mul_nonneg he (sub_nonneg.mpr hM)
  have scale : ∀ t, 0 ≤ t → b ≤ t → e * b ≤ t := fun t ht hbt =>
    (mul_le_mul_of_nonneg_left hbt he).trans (mul_le_of_le_one_left ht he1)
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    rcases le_total (e * M - C) 0 with h | h
    · rw [max_eq_right h, zero_add]
      exact max_le (scale _ (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_max_right _ _)) (le_max_right _ _)
    · rw [max_eq_left h]
      apply le_trans _ ((le_max_right 0 (e - C)).trans (le_max_left _ _))
      have hmax : max (e * b) b ≤ e * (1 - M) := max_le (scale _ hg hb) hb
      change e * M - C + max (e * b) b ≤ e - C
      linarith only [hmax]
  · exact max_le_max le_rfl ((le_max_right _ _).trans
      (le_add_of_nonneg_left (le_max_right _ _)))

namespace Table
variable (P : Table) {e r : ℝ}

/-- The larger separate bill, clipped below by zero, as in (K12). -/
def B (e r : ℝ) := max (max 0 (e - P.C)) (classTerm e r P.M)

/-- Total common mass left over in classes with more than enough for blanks. -/
def surplus (e : ℝ) := ∑ y, max (P.c y - e * P.m y) 0

theorem shortage_sub_surplus (e : ℝ) : P.L e - P.surplus e = e * P.M - P.C := by
  unfold L surplus M C
  rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← neg_sub (e * P.m y) (P.c y), max_zero_sub_max_neg_zero_eq_self]

theorem net_shortage (e : ℝ) :
    P.L e - max (e * P.M - P.C) 0 = min (P.L e) (P.surplus e) := by
  rw [← P.shortage_sub_surplus e]
  rcases le_total (P.L e) (P.surplus e) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, min_eq_left h]
  · rw [max_eq_left (sub_nonneg.mpr h), sub_sub_cancel, min_eq_right h]

theorem B_pooled (he : 0 ≤ e) (he1 : e ≤ 1) (hr : r ≤ P.M) :
    P.B e r = formula e r P.M P.C (max (e * P.M - P.C) 0) :=
  (formula_pooled P.C he he1 P.M_le_one hr).symm

/-- The bill is a lower bound, and pooling can lose at most the smaller
of the two classwise totals. -/
theorem gap_bounds (he : 0 ≤ e) (he1 : e ≤ 1) (hr : r ≤ P.M) :
    0 ≤ P.H e r - P.B e r ∧
      P.H e r - P.B e r ≤ min (P.L e) (P.surplus e) := by
  have hl : max (e * P.M - P.C) 0 ≤ P.L e := max_le (P.L_lower e) (P.L_nn e)
  rw [← P.net_shortage, P.B_pooled he he1 hr, H, formula_split, formula_split]
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (add_le_add_right hl _))
  · rw [sub_le_iff_le_add]
    apply max_le
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left (sub_nonneg.mpr hl))
    · apply le_trans _ (add_le_add_left (le_max_right _ _) _)
      exact le_of_eq (by ring)

theorem k12 (he : 0 ≤ e) (he1 : e ≤ 1) (hr : r ≤ P.M) :
    P.B e r ≤ P.H e r := sub_nonneg.mp (P.gap_bounds he he1 hr).1

theorem B_full (he : 0 ≤ e) :
    P.B e P.M = max (e * P.M - P.C) 0 + e * (1 - P.M) := by
  have hg := mul_nonneg he (sub_nonneg.mpr P.M_le_one)
  unfold B classTerm
  rw [show 1 - P.M - (1 - e) * (1 - P.M) = e * (1 - P.M) by ring,
    max_assoc, max_eq_right (hg.trans (le_max_right _ _)), ← max_add_add_right]
  rw [zero_add, show e * P.M - P.C + e * (1 - P.M) = e - P.C by ring]

theorem gap_full (he : 0 ≤ e) (he1 : e ≤ 1) :
    P.H e P.M - P.B e P.M = min (P.L e) (P.surplus e) := by
  rw [P.H_full he he1, P.B_full he, add_sub_add_right_eq_sub, P.net_shortage]

theorem k13 (he : 0 ≤ e) (he1 : e ≤ 1) :
    IsGreatest {v : ℝ | ∃ r ∈ Set.Icc 0 P.M, P.H e r - P.B e r = v}
      (min (P.L e) (P.surplus e)) := by
  refine ⟨⟨P.M, ⟨P.M_nn, le_rfl⟩, P.gap_full he he1⟩, ?_⟩
  rintro v ⟨r, hr, rfl⟩
  exact (P.gap_bounds he he1 hr.2).2


theorem shortage_mono : Monotone P.L := by
  intro a b hab
  exact sum_le_sum fun y _ =>
    max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_right hab (P.m_nn y)) _) le_rfl

theorem surplus_anti : Antitone P.surplus := by
  intro a b hab
  exact sum_le_sum fun y _ =>
    max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hab (P.m_nn y)) _) le_rfl

theorem shortage_add_surplus (e : ℝ) :
    P.L e + P.surplus e = ∑ y, |P.c y - e * P.m y| := by
  unfold L surplus
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases le_total (e * P.m y) (P.c y) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      zero_add, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      add_zero, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

/-- All attainable underestimates, varying both rates in their feasible ranges. -/
def gaps : Set ℝ :=
  {v | ∃ e ∈ Set.Icc (0 : ℝ) 1, ∃ r ∈ Set.Icc 0 P.M, P.H e r - P.B e r = v}

variable {a : ℝ}

/-- At a balancing rate a, full commitment realizes the absolute-sum formula.
Keeping a * M = C free of division also covers zero class mass. -/
theorem gap_at_balance (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : a * P.M = P.C) :
    P.H a P.M - P.B a P.M = 1 / 2 * ∑ y, |P.c y - a * P.m y| := by
  have heq : P.L a = P.surplus a := sub_eq_zero.mp (by rw [P.shortage_sub_surplus, h, sub_self])
  rw [P.gap_full ha.1 ha.2, min_eq_left heq.le, ← P.shortage_add_surplus, ← heq]
  ring

theorem greatest_of_balance (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : a * P.M = P.C) :
    IsGreatest P.gaps (1 / 2 * ∑ y, |P.c y - a * P.m y|) := by
  refine ⟨⟨a, ha, P.M, ⟨P.M_nn, le_rfl⟩, P.gap_at_balance ha h⟩, ?_⟩
  rintro v ⟨e, he, r, hr, rfl⟩
  rw [← P.gap_at_balance ha h, P.gap_full ha.1 ha.2]
  have heq : P.L a = P.surplus a := sub_eq_zero.mp (by rw [P.shortage_sub_surplus, h, sub_self])
  rw [min_eq_left heq.le]
  apply (P.gap_bounds he.1 he.2 hr.2).2.trans
  rcases le_total e a with hl | hl
  · exact (min_le_left _ _).trans (P.shortage_mono hl)
  · exact (min_le_right _ _).trans ((P.surplus_anti hl).trans heq.ge)

theorem balance_rate (hM : 0 < P.M) :
    P.C / P.M ∈ Set.Icc (0 : ℝ) 1 ∧ P.C / P.M * P.M = P.C :=
  ⟨⟨div_nonneg P.C_nn hM.le, (div_le_one hM).mpr P.C_le_M⟩, div_mul_cancel₀ _ hM.ne'⟩

theorem k14 (hM : 0 < P.M) :
    IsGreatest P.gaps (1 / 2 * ∑ y, |P.c y - P.C / P.M * P.m y|) :=
  P.greatest_of_balance (P.balance_rate hM).1 (P.balance_rate hM).2

/-- Exactness at every pair of rates for this table. -/
def BillsExact : Prop :=
  ∀ e ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc 0 P.M, P.H e r = P.B e r

theorem exact_iff_zero_max : P.BillsExact ↔ IsGreatest P.gaps 0 := by
  constructor
  · intro hex
    refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, P.M_nn⟩, ?_⟩, ?_⟩
    · exact sub_eq_zero.mpr (hex 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, P.M_nn⟩)
    · rintro v ⟨e, he, r, hr, rfl⟩
      exact sub_nonpos.mpr (hex e he r hr).le
  · intro hz e he r hr
    exact le_antisymm (sub_nonpos.mp (hz.2 ⟨e, he, r, hr, rfl⟩)) (P.k12 he.1 he.2 hr.2)

theorem exact_iff_at_balance (ha : a ∈ Set.Icc (0 : ℝ) 1) (h : a * P.M = P.C) :
    P.BillsExact ↔ ∀ y, P.c y = a * P.m y := by
  rw [P.exact_iff_zero_max]
  have hm := P.greatest_of_balance ha h
  constructor
  · intro hz
    have hsum : ∑ y, |P.c y - a * P.m y| = 0 := by linarith only [hm.unique hz]
    intro y
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hsum y (mem_univ _)))
  · intro hp
    simpa [hp] using hm

theorem exact_iff_proportional :
    P.BillsExact ↔ ∃ a ∈ Set.Icc (0 : ℝ) 1, ∀ y, P.c y = a * P.m y := by
  constructor
  · intro hex
    rcases P.M_nn.eq_or_lt with hz | hp
    · have hc := le_antisymm (P.C_le_M.trans hz.ge) P.C_nn
      exact ⟨0, ⟨le_rfl, zero_le_one⟩,
        (P.exact_iff_at_balance ⟨le_rfl, zero_le_one⟩ (by rw [zero_mul, hc])).mp hex⟩
    · obtain ⟨ha, h⟩ := P.balance_rate hp
      exact ⟨_, ha, (P.exact_iff_at_balance ha h).mp hex⟩
  · rintro ⟨a, ha, hp⟩
    have h : a * P.M = P.C := by simp only [M, C, hp, mul_sum]
    exact (P.exact_iff_at_balance ha h).mpr hp

/-- No condition is imposed on the quotient at a class of zero mass. -/
theorem exact_iff_constant :
    P.BillsExact ↔ ∀ y z, 0 < P.m y → 0 < P.m z → P.c y / P.m y = P.c z / P.m z := by
  rw [P.exact_iff_proportional]
  constructor
  · rintro ⟨a, _, hp⟩ y z hy hz
    rw [hp, hp, mul_div_cancel_right₀ _ hy.ne', mul_div_cancel_right₀ _ hz.ne']
  · intro h
    by_cases hpos : ∃ y, 0 < P.m y
    · obtain ⟨z, hz⟩ := hpos
      refine ⟨P.x z, P.x_unit z, fun y => ?_⟩
      rcases (P.m_nn y).eq_or_lt with hy | hy
      · rw [← P.mass_x y, ← hy, zero_mul, mul_zero]
      · exact (div_eq_iff hy.ne').mp (h y z hy hz)
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun y => ?_⟩
      have hy := le_of_not_gt (fun h' => hpos ⟨y, h'⟩)
      rw [zero_mul]
      exact le_antisymm ((P.c_le_m y).trans hy) (P.c_nn y)


/-- No common leaf mass. The final read costs exactly the blank rate,
regardless of the early promise. The leaf-conditioned law is undefined. -/
theorem zero_C (hc : P.C = 0) :
    P.BillsExact ∧ ∀ e ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc 0 P.M, P.H e r = e := by
  have hx : P.BillsExact := by
    apply (P.exact_iff_at_balance (a := 0) ⟨le_rfl, zero_le_one⟩ (by rw [zero_mul, hc])).mpr
    intro y
    rw [zero_mul]
    exact (sum_eq_zero_iff_of_nonneg fun i _ => P.c_nn i).mp hc y (mem_univ y)
  refine ⟨hx, fun e he r hr => ?_⟩
  rw [hx e he r hr, B, hc, sub_zero, max_eq_right he.1]
  exact max_eq_left ((classTerm_le he.2 hr.2).trans
    (mul_le_of_le_one_right he.1 (sub_le_self _ P.M_nn)))

/-- With zero common class mass the feasible promise interval is a singleton. -/
theorem zero_M (hm : P.M = 0) :
    P.C = 0 ∧ Set.Icc 0 P.M = {0} ∧ P.BillsExact ∧
      ∀ e ∈ Set.Icc (0 : ℝ) 1, P.H e 0 = e := by
  have hc := le_antisymm (P.C_le_M.trans hm.le) P.C_nn
  obtain ⟨hx, hp⟩ := P.zero_C hc
  exact ⟨hc, by rw [hm, Set.Icc_self], hx, fun e he => hp e he 0 ⟨le_rfl, P.M_nn⟩⟩

theorem exact_of_C_eq_M (h : P.C = P.M) : P.BillsExact := by
  apply (P.exact_iff_at_balance (a := 1) ⟨zero_le_one, le_rfl⟩ (by rw [one_mul, h])).mpr
  intro y
  rw [one_mul]
  exact (sum_eq_sum_iff_of_le fun i _ => P.c_le_m i).mp h y (mem_univ y)

end Table

/-- Finite total variation in the half-L1 convention. -/
def totalVariation {Y : Type} [Fintype Y] (p q : Y → ℝ) :=
  1 / 2 * ∑ y, |p y - q y|

/-- The positive part attains the one-sided event bound on a signed mass of total zero. -/
private theorem positive_event {Y : Type} [Fintype Y] (f : Y → ℝ) (hf : ∑ y, f y = 0) :
    IsGreatest {v : ℝ | ∃ A : Finset Y, (∑ y ∈ A, f y) = v} (1 / 2 * ∑ y, |f y|) := by
  have hp : 1 / 2 * ∑ y, |f y| = ∑ y, max (f y) 0 := by
    calc
      _ = 1 / 2 * ((∑ y, |f y|) + ∑ y, f y) := by rw [hf, add_zero]
      _ = _ := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rcases le_total 0 (f y) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]
          ring
        · rw [abs_of_nonpos h, max_eq_right h]
          ring
  rw [hp]
  refine ⟨⟨univ.filter (fun y => 0 ≤ f y), ?_⟩, ?_⟩
  · rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split
    · next h => exact (max_eq_left h).symm
    · next h => exact (max_eq_right (le_of_not_ge h)).symm
  · rintro v ⟨A, rfl⟩
    exact (sum_le_sum fun y _ => le_max_left (f y) 0).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => le_max_right _ _))

/-- This distance is also the greatest absolute probability discrepancy
of an event. Equal total mass is enough for the identity. -/
theorem totalVariation_events {Y : Type} [Fintype Y] (p q : Y → ℝ)
    (ht : ∑ y, p y = ∑ y, q y) :
    IsGreatest {v : ℝ | ∃ A : Finset Y, |(∑ y ∈ A, p y) - ∑ y ∈ A, q y| = v}
      (totalVariation p q) := by
  have h := positive_event (fun y => p y - q y) (by rw [sum_sub_distrib, ht, sub_self])
  have h' := positive_event (fun y => q y - p y) (by rw [sum_sub_distrib, ht, sub_self])
  obtain ⟨A, ha⟩ := h.1
  unfold totalVariation
  constructor
  · refine ⟨A, ?_⟩
    rw [← sum_sub_distrib, ha, abs_of_nonneg]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  · rintro v ⟨D, rfl⟩
    rw [abs_le, neg_le, neg_sub]
    constructor
    · have hd := h'.2 (show (∑ y ∈ D, (q y - p y)) ∈ _ from ⟨D, rfl⟩)
      simpa only [sum_sub_distrib, abs_sub_comm (q _) (p _)] using hd
    · rw [← sum_sub_distrib]
      exact h.2 ⟨D, rfl⟩

namespace Table
variable (P : Table)

/-- The two conditional class laws are genuine probability vectors. -/
theorem conditional_laws (hc : 0 < P.C) :
    ((∀ y, 0 ≤ P.c y / P.C) ∧ (∑ y, P.c y / P.C) = 1) ∧
    ((∀ y, 0 ≤ P.m y / P.M) ∧ (∑ y, P.m y / P.M) = 1) := by
  have hm := hc.trans_le P.C_le_M
  exact ⟨⟨fun y => div_nonneg (P.c_nn y) hc.le, by rw [← sum_div]; exact div_self hc.ne'⟩,
    ⟨fun y => div_nonneg (P.m_nn y) hm.le, by rw [← sum_div]; exact div_self hm.ne'⟩⟩

theorem k14_tv (hc : 0 < P.C) :
    IsGreatest P.gaps
      (P.C * totalVariation (fun y => P.c y / P.C) (fun y => P.m y / P.M)) := by
  unfold totalVariation
  rw [mul_left_comm, mul_sum]
  convert P.k14 (hc.trans_le P.C_le_M) using 2
  refine sum_congr rfl fun y _ => ?_
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, mul_sub, mul_div_cancel₀ _ hc.ne']
  rw [div_mul_eq_mul_div, mul_div_assoc]
end Table


namespace ClassExamples
open Table

private theorem bool_inf (f : Bool → ℝ) :
    univ.inf' univ_nonempty f = min (f true) (f false) := by
  simp only [Fintype.univ_bool, inf'_insert (singleton_nonempty _), inf'_singleton, inf_eq_min]

/-- False is card 49 and true is card 51. A true word means yes. -/
def coin (i t : Bool) : ℝ := if i = t then 51 / 100 else 49 / 100

def cards : Table where
  I := Bool
  Y := Bool
  Z := fun _ => Bool
  row i y z := coin i y * coin i z
  nn := by
    intro i y z
    cases i <;> cases y <;> cases z <;> norm_num [coin]
  total := by
    intro i
    cases i <;> norm_num [Fintype.sum_bool, coin]

theorem card_masses :
    (∀ y, cards.m y = 49 / 100 ∧ cards.c y = 49 / 100) ∧
    cards.M = 98 / 100 ∧ cards.C = 98 / 100 := by
  have h : ∀ y, cards.m y = 49 / 100 ∧ cards.c y = 49 / 100 := by
    intro y
    change Bool at y
    cases y <;> simp only [Table.m, Table.c, cards, bool_inf, Fintype.sum_bool] <;>
      norm_num [coin, min_def]
  have sum2 : ∀ f : cards.Y → ℝ, ∑ y, f y = f true + f false := Fintype.sum_bool
  refine ⟨h, ?_⟩
  norm_num [M, C, sum2, (h true).1, (h true).2, (h false).1, (h false).2]

theorem card_exact : cards.BillsExact :=
  cards.exact_of_C_eq_M (card_masses.2.2.trans card_masses.2.1.symm)

theorem card_price {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (98 / 100)) :
    cards.H (1 / 2) r = max 0 (2 / 100 - (1 - r) / 2) := by
  rw [card_exact _ (by constructor <;> norm_num) r (by rw [card_masses.2.1]; exact hr),
    B, classTerm, card_masses.2.1, card_masses.2.2,
    max_eq_left (by norm_num : (1 : ℝ) / 2 - 98 / 100 ≤ 0)]
  congr 1
  ring

theorem card_tickets :
    cards.H (1 / 2) (9600 / 10000) = 0 ∧
    cards.H (1 / 2) (9800 / 10000) = 100 / 10000 := by
  rw [card_price (by constructor <;> norm_num), card_price (by constructor <;> norm_num)]
  norm_num [max_def]

/-- The first table puts its common leaves in just one class.
Its only positive leaves in row i are (false,i) and (true,false). -/
def concentrated : Table where
  I := Bool
  Y := Bool
  Z := fun _ => Bool
  row i y z := if z = (if y then false else i) then 1 / 2 else 0
  nn := by
    intro i y z
    cases i <;> cases y <;> cases z <;> norm_num
  total := by
    intro i
    cases i <;> norm_num [Fintype.sum_bool]

/-- In false-first order the rows are (2,0,1,1)/4 and (1,1,2,0)/4. -/
def spread : Table where
  I := Bool
  Y := Bool
  Z := fun _ => Bool
  row i y z := if i = y then (if z then 0 else 1 / 2) else 1 / 4
  nn := by
    intro i y z
    cases i <;> cases y <;> cases z <;> norm_num
  total := by
    intro i
    cases i <;> norm_num [Fintype.sum_bool]

theorem concentrated_masses :
    concentrated.m false = 1 / 2 ∧ concentrated.m true = 1 / 2 ∧
    concentrated.c false = 0 ∧ concentrated.c true = 1 / 2 := by
  simp only [Table.m, Table.c, concentrated, bool_inf, Fintype.sum_bool]
  norm_num [min_def]

theorem spread_masses :
    spread.m false = 1 / 2 ∧ spread.m true = 1 / 2 ∧
    spread.c false = 1 / 4 ∧ spread.c true = 1 / 4 := by
  simp only [Table.m, Table.c, spread, bool_inf, Fintype.sum_bool]
  norm_num [min_def]

theorem same_totals :
    concentrated.M = 1 ∧ concentrated.C = 1 / 2 ∧ spread.M = 1 ∧ spread.C = 1 / 2 := by
  obtain ⟨ma, mb, ca, cb⟩ := concentrated_masses
  obtain ⟨ma', mb', ca', cb'⟩ := spread_masses
  have s : ∀ f : concentrated.Y → ℝ, ∑ y, f y = f true + f false := Fintype.sum_bool
  have t : ∀ f : spread.Y → ℝ, ∑ y, f y = f true + f false := Fintype.sum_bool
  norm_num [M, C, s, t, ma, mb, ca, cb, ma', mb', ca', cb']

theorem different_maxima :
    IsGreatest concentrated.gaps (1 / 4) ∧ IsGreatest spread.gaps 0 := by
  obtain ⟨hm, hc, hm', hc'⟩ := same_totals
  obtain ⟨ma, mb, ca, cb⟩ := concentrated_masses
  obtain ⟨ma', mb', ca', cb'⟩ := spread_masses
  have s : ∀ f : concentrated.Y → ℝ, ∑ y, f y = f true + f false := Fintype.sum_bool
  have t : ∀ f : spread.Y → ℝ, ∑ y, f y = f true + f false := Fintype.sum_bool
  have h := concentrated.k14 (by rw [hm]; norm_num)
  have h' := spread.k14 (by rw [hm']; norm_num)
  norm_num [s, t, ma, mb, ca, cb, ma', mb', ca', cb', hm, hc, hm', hc', abs_of_neg, abs_of_pos] at h h'
  exact ⟨h, h'⟩


theorem fair_prices {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    concentrated.H (1 / 2) r = r / 4 ∧ spread.H (1 / 2) r = 0 := by
  obtain ⟨hm, hc, hm', hc'⟩ := same_totals
  constructor
  · obtain ⟨ma, mb, ca, cb⟩ := concentrated_masses
    have s : ∀ f : concentrated.Y → ℝ, ∑ y, f y = f true + f false := Fintype.sum_bool
    have hl : concentrated.L (1 / 2) = 1 / 4 := by norm_num [L, s, ma, mb, ca, cb, max_def]
    rw [H, formula_split, hm, hc, hl]
    unfold classTerm
    rw [max_eq_left (by linarith only [hr.2] :
      (1 : ℝ) - 1 - (1 - 1 / 2) * (1 - r) ≤ 1 / 2 * (1 - 1 - (1 - 1 / 2) * (1 - r)))]
    rw [max_eq_right (max_le (by linarith only [hr.1]) (by linarith only [hr.1]))]
    ring
  · have hx := spread.exact_iff_zero_max.mpr different_maxima.2
    rw [hx _ (by constructor <;> norm_num) r (by rw [hm']; exact hr), B, hm', hc', classTerm]
    rw [sub_self, max_self, max_eq_left (by linarith only [hr.2])]

end ClassExamples


/-! ## What can be inferred from the totals alone?

Exactness on a particular table differs from identification among all
tables having its two totals. We verify that distinction constructively.
-/
namespace Table
variable (P : Table)

/-- Class none carries all shared class mass. Each input also has a private
class. Within the shared class the leaf none has mass C on both inputs. -/
private def packedRow (i : Bool) : Option Bool → Option Bool → ℝ
  | none, none => P.C
  | none, some j => if i = j then P.M - P.C else 0
  | some j, none => if i = j then 1 - P.M else 0
  | some _, some _ => 0

private def packed : Table where
  I := Bool
  Y := Option Bool
  Z := fun _ => Option Bool
  row := P.packedRow
  nn := by
    intro i y z
    cases y <;> cases z <;> simp only [packedRow]
    · exact P.C_nn
    · split
      · exact sub_nonneg.mpr P.C_le_M
      · exact le_rfl
    · split
      · exact sub_nonneg.mpr P.M_le_one
      · exact le_rfl
    · exact le_rfl
  total := by
    intro i
    cases i <;> simp [Fintype.sum_option, Fintype.sum_bool, packedRow]

private theorem packed_spec :
    P.packed.M = P.M ∧ P.packed.C = P.C ∧ P.packed.BillsExact := by
  have masses : ∀ y : Option Bool,
      P.packed.m y = (if y = none then P.M else 0) ∧
      P.packed.c y = (if y = none then P.C else 0) := by
    have hd := sub_nonneg.mpr P.C_le_M
    have hs := sub_nonneg.mpr P.M_le_one
    rintro (_ | (_ | _)) <;>
      simp only [m, c, packed, ClassExamples.bool_inf, Fintype.sum_option, Fintype.sum_bool] <;>
      simp [packedRow, min_eq_left hd, min_eq_right hd, min_eq_left hs, min_eq_right hs]
  have sum3 : ∀ f : P.packed.Y → ℝ, ∑ y, f y = f none + (f (some true) + f (some false)) :=
    fun f => (Fintype.sum_option f).trans (congrArg (f none + ·) (Fintype.sum_bool _))
  refine ⟨?_, ?_, P.packed.exact_iff_constant.mpr ?_⟩
  · simp [M, sum3, fun y => (masses y).1]
  · simp [C, sum3, fun y => (masses y).2]
  · have only_shared (y : Option Bool) (hy : 0 < P.packed.m y) : y = none := by
      by_contra h
      rw [(masses y).1, if_neg h] at hy
      exact (lt_irrefl _ hy).elim
    intro y z hy hz
    rw [only_shared y hy, only_shared z hz]

/-- No lower bound based only on M and C can raise (K12) at any feasible pair.
The same table realizes the entire lower envelope. -/
theorem B_least {e r : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc 0 P.M) :
    IsLeast {v : ℝ | ∃ Q : Table, Q.M = P.M ∧ Q.C = P.C ∧ Q.H e r = v} (P.B e r) := by
  obtain ⟨hm, hc, hx⟩ := P.packed_spec
  refine ⟨⟨P.packed, hm, hc, ?_⟩, ?_⟩
  · rw [hx e he r (by rw [hm]; exact hr), B, B, hm, hc]
  · rintro v ⟨Q, hM, hC, rfl⟩
    have h := Q.k12 he.1 he.2 (r := r) (by rw [hM]; exact hr.2)
    simpa only [B, hM, hC] using h

/-- With interior totals the rows of (K11) always give a counterexample
to universal exactness. We use C and M as row parameters, independently
of the blank rate at which the price is evaluated. -/
theorem exact_for_all_iff :
    (∀ Q : Table, Q.M = P.M → Q.C = P.C → Q.BillsExact) ↔ P.C = 0 ∨ P.C = P.M := by
  constructor
  · intro h
    rcases P.C_nn.eq_or_lt with hc | hc
    · exact Or.inl hc.symm
    rcases P.C_le_M.eq_or_lt with hm | hm
    · exact Or.inr hm
    obtain ⟨mQ, cQ, _⟩ := Witness.totals P.C_nn P.C_le_M P.M_le_one
    obtain ⟨ma, mb, ca, cb⟩ := Witness.masses P.C_nn P.C_le_M P.M_le_one
    have hx := h _ mQ cQ
    have heq := (exact_iff_constant _).mp hx false true (by rw [ma]; exact hc)
      (by rw [mb]; exact sub_pos.mpr hm)
    rw [ma, ca, cb, zero_div, div_self hc.ne'] at heq
    exact (one_ne_zero heq).elim
  · rintro (h | h) Q hm hc
    · exact (Q.zero_C (hc.trans h)).1
    · exact Q.exact_of_C_eq_M (hc.trans (h.trans hm.symm))

/-- Equality of totals forces equality of the whole price surface precisely
in the two boundary cases. This quantifies over all finite tables. -/
theorem totals_identify_iff :
    (∀ Q : Table, Q.M = P.M → Q.C = P.C → ∀ e ∈ Set.Icc (0 : ℝ) 1,
      ∀ r ∈ Set.Icc 0 P.M, Q.H e r = P.H e r) ↔ P.C = 0 ∨ P.C = P.M := by
  rw [← P.exact_for_all_iff]
  constructor
  · intro hid Q hm hc e he r hr
    have hr' : r ∈ Set.Icc 0 P.M := by rw [← hm]; exact hr
    obtain ⟨T, mt, ct, ht⟩ := (P.B_least he hr').1
    rw [hid Q hm hc e he r hr', ← hid T mt ct e he r hr', ht, B, B, hm, hc]
  · intro h Q hm hc e he r hr
    rw [h Q hm hc e he r (by rw [hm]; exact hr), h P rfl rfl e he r hr, B, B, hm, hc]

end Table
end ErasureOrder


#print axioms ErasureOrder.formula_split
#print axioms ErasureOrder.classTerm_le
#print axioms ErasureOrder.formula_pooled
#print axioms ErasureOrder.totalVariation_events

#print axioms ErasureOrder.Table.shortage_sub_surplus
#print axioms ErasureOrder.Table.net_shortage
#print axioms ErasureOrder.Table.B_pooled
#print axioms ErasureOrder.Table.gap_bounds
#print axioms ErasureOrder.Table.k12
#print axioms ErasureOrder.Table.B_full
#print axioms ErasureOrder.Table.gap_full
#print axioms ErasureOrder.Table.k13
#print axioms ErasureOrder.Table.shortage_mono
#print axioms ErasureOrder.Table.surplus_anti
#print axioms ErasureOrder.Table.shortage_add_surplus
#print axioms ErasureOrder.Table.gap_at_balance
#print axioms ErasureOrder.Table.greatest_of_balance
#print axioms ErasureOrder.Table.balance_rate
#print axioms ErasureOrder.Table.k14
#print axioms ErasureOrder.Table.exact_iff_zero_max
#print axioms ErasureOrder.Table.exact_iff_at_balance
#print axioms ErasureOrder.Table.exact_iff_proportional
#print axioms ErasureOrder.Table.exact_iff_constant
#print axioms ErasureOrder.Table.zero_C
#print axioms ErasureOrder.Table.zero_M
#print axioms ErasureOrder.Table.exact_of_C_eq_M
#print axioms ErasureOrder.Table.conditional_laws
#print axioms ErasureOrder.Table.k14_tv
#print axioms ErasureOrder.Table.B_least
#print axioms ErasureOrder.Table.exact_for_all_iff
#print axioms ErasureOrder.Table.totals_identify_iff

#print axioms ErasureOrder.ClassExamples.card_masses
#print axioms ErasureOrder.ClassExamples.card_exact
#print axioms ErasureOrder.ClassExamples.card_price
#print axioms ErasureOrder.ClassExamples.card_tickets
#print axioms ErasureOrder.ClassExamples.concentrated_masses
#print axioms ErasureOrder.ClassExamples.spread_masses
#print axioms ErasureOrder.ClassExamples.same_totals
#print axioms ErasureOrder.ClassExamples.different_maxima
#print axioms ErasureOrder.ClassExamples.fair_prices
