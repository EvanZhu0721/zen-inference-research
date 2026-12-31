import FourLimits

/-!
# From Chapter 4 to Appendix K

The same finite allocation theorem underlies (4b) and (K6). The first
section expresses its cost in units withdrawn. The rest starts at the
two unscaled bills (K5), with no assumptions about their supports.
-/

noncomputable section

namespace BlankCaps

open Finset
open FourLimits (bill Separated penalty)

variable {Y : Type} [Fintype Y]

/-- Mass returned from the full vector `u`. -/
def withdrawn (u z : Y → ℝ) : ℝ := ∑ y, (u y - z y)

/-- Exact totals, recording a witness in the entire coordinate box. -/
def totals (u : Y → ℝ) (ok : (Y → ℝ) → Prop) : Set ℝ :=
  {d | ∃ z, 0 ≤ z ∧ z ≤ u ∧ ok z ∧ withdrawn u z = d}

section Allocation

variable {u z : Y → ℝ} {d : ℝ}

theorem withdrawn_eq (u z : Y → ℝ) :
    withdrawn u z = (∑ y, u y) - ∑ y, z y :=
  sum_sub_distrib

/-- (K5a). Chapter 4 charges the cost of the full vector as well.
Subtracting it leaves exactly the reduction of the coordinates. -/
theorem least_disjoint {I : Type} [Fintype I] {f : I → Y → ℝ} {t : I → ℝ}
    (hu : 0 ≤ u) (hz : ∀ i, bill (f i) 0 ≤ t i) (sep : Separated f u t) :
    IsLeast (totals u (fun z => ∀ i, bill (f i) z ≤ t i)) (penalty f u t) := by
  have extend (a : Y → ℝ) (ha : a ≤ u) (ht : ∀ i, bill (f i) a ≤ t i) :
      ∃ w, a ≤ w ∧ w ≤ u ∧ (∀ i, bill (f i) w ≤ t i) ∧ withdrawn u w = penalty f u t := by
    obtain ⟨w, haw, hwu, hw, hc⟩ := FourLimits.improve sep ha ht
    refine ⟨w, haw, hwu, hw, ?_⟩
    rw [withdrawn_eq]
    unfold FourLimits.cost at hc
    linarith only [hc]
  refine ⟨extend 0 hu hz, ?_⟩
  rintro _ ⟨a, _, ha, ht, rfl⟩
  obtain ⟨w, haw, _, _, hw⟩ := extend a ha ht
  rw [← hw, withdrawn_eq, withdrawn_eq]
  exact sub_le_sub_left (sum_le_sum fun y _ => haw y) _

/-- Starting at any nonnegative vector, withdraw any further amount up to
the full mass. This construction also works when nothing remains. -/
theorem trim (hz : 0 ≤ z) (lo : withdrawn u z ≤ d) (hi : d ≤ ∑ y, u y) :
    ∃ w, 0 ≤ w ∧ w ≤ z ∧ withdrawn u w = d := by
  rw [withdrawn_eq] at lo
  obtain ⟨w, hw, hs⟩ := SquareRead.sum_interval (lo := 0) (hi := z)
    (s := (∑ y, u y) - d) (fun y => hz y)
    (by simp only [Pi.zero_apply, sum_const_zero]; exact sub_nonneg.mpr hi)
    (by linarith only [lo])
  refine ⟨w, fun y => (hw y).1, fun y => (hw y).2, ?_⟩
  rw [withdrawn_eq, hs, sub_sub_cancel]

theorem totals_iff {ok : (Y → ℝ) → Prop} {p : ℝ}
    (down : ∀ ⦃a b⦄, a ≤ b → ok b → ok a) (least : IsLeast (totals u ok) p) :
    d ∈ totals u ok ↔ p ≤ d ∧ d ≤ ∑ y, u y := by
  constructor
  · intro hd
    refine ⟨least.2 hd, ?_⟩
    obtain ⟨a, ha, _, _, rfl⟩ := hd
    rw [withdrawn_eq]
    exact sub_le_self _ (sum_nonneg fun y _ => ha y)
  · rintro ⟨lo, hi⟩
    obtain ⟨z, hz, hzu, ht, rfl⟩ := least.1
    obtain ⟨w, hw, hwz, hd⟩ := trim hz lo hi
    exact ⟨w, hw, hwz.trans hzu, down hwz ht, hd⟩

end Allocation

/-! ## The original two bills (K5) -/

/-- Blank promises that cannot be filled for free. At `a = m` this is L. -/
def firstBill (e : ℝ) (c a : Y → ℝ) : ℝ :=
  ∑ y, max (e * a y - c y) 0

/-- Uncovered blank mass when we ignore the shared budget. -/
def secondBill (e : ℝ) (m c a : Y → ℝ) : ℝ :=
  e - (∑ y, c y) + ∑ y, max (c y - m y + (1 - e) * a y) 0

def price (e : ℝ) (m c a : Y → ℝ) : ℝ :=
  max (firstBill e c a) (secondBill e m c a)

/-- The candidate withdrawal in (K6), used only when `0 < e < 1`. -/
def needed (e : ℝ) (m c : Y → ℝ) (h : ℝ) : ℝ :=
  let L := firstBill e c m
  let G := e * (1 - ∑ y, m y)
  max (L - h) 0 / e + max (L + G - h) 0 / (1 - e)

variable {e h d : ℝ} {m c a : Y → ℝ}

/-- Extra withdrawal anywhere among remaining promises never raises the price. -/
theorem price_mono (he : 0 ≤ e) (hs : e ≤ 1) : Monotone (price e m c) := by
  intro a b hab
  apply max_le_max
  · exact sum_le_sum fun y _ => max_le_max
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (hab y) he) _) le_rfl
  · exact add_le_add_left (sum_le_sum fun y _ => max_le_max
      (add_le_add_left (mul_le_mul_of_nonneg_left (hab y) (sub_nonneg.mpr hs)) _) le_rfl) _

/-- From a specified allocation, reach any larger legal total by reductions
alone. The witness is dominated by the given allocation, even at the endpoints. -/
theorem further (he : 0 ≤ e) (hs : e ≤ 1) (ha : 0 ≤ a) (ham : a ≤ m)
    (lo : withdrawn m a ≤ d) (hi : d ≤ ∑ y, m y) :
    ∃ b, 0 ≤ b ∧ b ≤ a ∧ b ≤ m ∧ price e m c b ≤ price e m c a ∧ withdrawn m b = d := by
  obtain ⟨b, hb, hba, hd⟩ := trim ha lo hi
  exact ⟨b, hb, hba, hba.trans ham, price_mono he hs hba, hd⟩

/-- The floor comes from the constant term in the second bill. -/
theorem price_zero (hc : 0 ≤ c) (hcm : c ≤ m) :
    price e m c 0 = max 0 (e - ∑ y, c y) := by
  have f : firstBill e c 0 = 0 := by
    apply sum_eq_zero
    intro y _
    simp only [Pi.zero_apply, mul_zero, zero_sub]
    exact max_eq_right (neg_nonpos.mpr (hc y))
  have g : secondBill e m c 0 = e - ∑ y, c y := by
    unfold secondBill
    convert add_zero (e - ∑ y, c y) using 2
    apply sum_eq_zero
    intro y _
    rw [Pi.zero_apply, mul_zero, add_zero, max_eq_right (sub_nonpos.mpr (hcm y))]
  rw [price, f, g]

/-- At full commitment the second bill is L + G. This is a signed
identity and needs no strict inequalities on the class masses. -/
theorem second_full (e : ℝ) (m c : Y → ℝ) :
    secondBill e m c m = firstBill e c m + e * (1 - ∑ y, m y) := by
  have balance : firstBill e c m - (∑ y, max (c y - m y + (1 - e) * m y) 0) =
      e * (∑ y, m y) - ∑ y, c y := by
    unfold firstBill
    rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rw [show c y - m y + (1 - e) * m y = -(e * m y - c y) by ring]
    exact max_zero_sub_max_neg_zero_eq_self _
  unfold secondBill
  linarith only [balance]

/-! ## The actual rows of (K5b)

The `false` row is the first bill. The `true` row transfers the
constant e − C to the right side before dividing by s = 1 − e.
-/

def offset (e : ℝ) (m c : Y → ℝ) : Bool → Y → ℝ
  | false => fun y => -c y / e
  | true => fun y => (c y - m y) / (1 - e)

def cap (e : ℝ) (c : Y → ℝ) (h : ℝ) : Bool → ℝ
  | false => h / e
  | true => (h - e + ∑ y, c y) / (1 - e)

section Interior

theorem column_scale (he : 0 < e) (hs : e < 1) (m c a : Y → ℝ) (y : Y) :
    e * (offset e m c false y + a y) = e * a y - c y ∧
    (1 - e) * (offset e m c true y + a y) = c y - m y + (1 - e) * a y := by
  constructor
  · rw [offset, mul_add, mul_div_cancel₀ _ he.ne', add_comm, sub_eq_add_neg]
  · rw [offset, mul_add, mul_div_cancel₀ _ (sub_pos.mpr hs).ne']

/-- At equality neither row has a strictly positive summand. -/
theorem supports (he : 0 < e) (hs : e < 1) (m c : Y → ℝ) (y : Y) :
    (0 < offset e m c false y + m y ↔ c y < e * m y) ∧
    (0 < offset e m c true y + m y ↔ e * m y < c y) := by
  obtain ⟨f, g⟩ := column_scale he hs m c m y
  constructor
  · rw [← mul_lt_mul_left he, mul_zero, f, sub_pos]
  · rw [← mul_lt_mul_left (sub_pos.mpr hs), mul_zero, g,
      show c y - m y + (1 - e) * m y = c y - e * m y by ring, sub_pos]

/-- Even ignoring which rows are over budget, the supports are disjoint
throughout the box, for arbitrary limits. -/
theorem separated (he : 0 < e) (hs : e < 1) (ha : a ≤ m) (c : Y → ℝ) (t : Bool → ℝ) :
    Separated (offset e m c) a t := by
  intro i j y _ _ hi hj
  have pos (b : Bool) (hb : 0 < offset e m c b y + a y) :=
    hb.trans_le (add_le_add_left (ha y) (offset e m c b y))
  obtain ⟨f, g⟩ := supports he hs m c y
  cases i <;> cases j
  · rfl
  · exact (lt_asymm (f.mp (pos _ hi)) (g.mp (pos _ hj))).elim
  · exact (lt_asymm (g.mp (pos _ hi)) (f.mp (pos _ hj))).elim
  · rfl

theorem bills_zero (he : 0 < e) (hs : e < 1) (hc : 0 ≤ c) (hcm : c ≤ m) (i : Bool) :
    bill (offset e m c i) 0 = 0 := by
  apply sum_eq_zero
  intro y _
  rw [Pi.zero_apply, add_zero]
  apply max_eq_right
  cases i
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc y)) he.le
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hcm y)) (sub_pos.mpr hs).le

/-- Normalization preserves each bill, with the constant kept separate. -/
theorem rows (he : 0 < e) (hs : e < 1) (m c a : Y → ℝ) :
    bill (offset e m c false) a = firstBill e c a / e ∧
    bill (offset e m c true) a =
      (secondBill e m c a - (e - ∑ y, c y)) / (1 - e) := by
  constructor
  · apply (eq_div_iff he.ne').mpr
    rw [mul_comm, bill, mul_sum, firstBill]
    apply sum_congr rfl
    intro y _
    rw [mul_max_of_nonneg _ _ he.le, mul_zero, (column_scale he hs m c a y).1]
  · apply (eq_div_iff (sub_pos.mpr hs).ne').mpr
    rw [mul_comm, bill, mul_sum, secondBill, add_sub_cancel_left]
    apply sum_congr rfl
    intro y _
    rw [mul_max_of_nonneg _ _ (sub_pos.mpr hs).le, mul_zero,
      (column_scale he hs m c a y).2]

/-- (K5) fits under h exactly when both rows of (K5b) fit their caps. -/
theorem cap_iff (he : 0 < e) (hs : e < 1) :
    price e m c a ≤ h ↔ ∀ i, bill (offset e m c i) a ≤ cap e c h i := by
  obtain ⟨f, g⟩ := rows he hs m c a
  have left : bill (offset e m c false) a ≤ cap e c h false ↔ firstBill e c a ≤ h := by
    rw [f, cap, div_le_div_right he]
  have right : bill (offset e m c true) a ≤ cap e c h true ↔ secondBill e m c a ≤ h := by
    rw [g, cap, div_le_div_right (sub_pos.mpr hs)]
    constructor <;> intro h' <;> linarith only [h']
  rw [price, max_le_iff]
  constructor
  · rintro ⟨hf, hg⟩ (_ | _)
    exact left.mpr hf
    exact right.mpr hg
  · exact fun ht => ⟨left.mp (ht false), right.mp (ht true)⟩

private theorem scaled_excess {x t b : ℝ} (hb : 0 < b) :
    max (x / b - t / b) 0 = max (x - t) 0 / b := by
  rw [← sub_div, ← max_div_div_right hb.le, zero_div]

/-- Evaluate the two excesses at the full vector without clipping away
the constant in the second bill. -/
theorem penalty_eq (he : 0 < e) (hs : e < 1) :
    penalty (offset e m c) m (cap e c h) = needed e m c h := by
  obtain ⟨f, g⟩ := rows he hs m c m
  rw [penalty, Fintype.sum_bool, add_comm, f, g, cap, cap,
    scaled_excess he, scaled_excess (sub_pos.mpr hs),
    show secondBill e m c m - (e - ∑ y, c y) - (h - e + ∑ y, c y) =
      secondBill e m c m - h by ring, second_full]
  rfl

/-- (K6). The minimum is attained. No disjointness or optimal allocation
is required of the caller. -/
theorem least_withdrawal (he : 0 < e) (hs : e < 1) (hc : 0 ≤ c) (hcm : c ≤ m)
    (hh : max 0 (e - ∑ y, c y) ≤ h) :
    IsLeast (totals m (fun a => price e m c a ≤ h)) (needed e m c h) := by
  have atZero : ∀ i, bill (offset e m c i) 0 ≤ cap e c h i := by
    apply (cap_iff he hs).mp
    rw [price_zero hc hcm]
    exact hh
  have sep := separated he hs (le_refl m) c (cap e c h)
  have opt := least_disjoint (hc.trans hcm) atZero sep
  rw [penalty_eq he hs] at opt
  simpa only [totals, cap_iff he hs] using opt

/-- Exactly the feasible withdrawals for any proposed price, including
prices below the floor. Both endpoints are included. -/
theorem withdrawal_iff (he : 0 < e) (hs : e < 1) (hc : 0 ≤ c) (hcm : c ≤ m) :
    d ∈ totals m (fun a => price e m c a ≤ h) ↔
      max 0 (e - ∑ y, c y) ≤ h ∧ needed e m c h ≤ d ∧ d ≤ ∑ y, m y := by
  have interval (hh : max 0 (e - ∑ y, c y) ≤ h) :=
    totals_iff (d := d) (fun _ _ hab hb => (price_mono he.le hs.le hab).trans hb)
      (least_withdrawal he hs hc hcm hh)
  constructor
  · intro hd
    have hh : max 0 (e - ∑ y, c y) ≤ h := by
      obtain ⟨a, ha, _, hp, _⟩ := hd
      rw [← price_zero hc hcm]
      exact (price_mono he.le hs.le ha).trans hp
    exact ⟨hh, (interval hh).mp hd⟩
  · exact fun ⟨hh, hrest⟩ => (interval hh).mpr hrest

/-- In terms of the actual promised mass r, we must withdraw exactly M − r. -/
theorem rate_iff (he : 0 < e) (hs : e < 1) (hc : 0 ≤ c) (hcm : c ≤ m) (r : ℝ) :
    (∃ a, 0 ≤ a ∧ a ≤ m ∧ price e m c a ≤ h ∧ (∑ y, a y) = r) ↔
      max 0 (e - ∑ y, c y) ≤ h ∧ needed e m c h ≤ (∑ y, m y) - r ∧ 0 ≤ r := by
  have law := withdrawal_iff (h := h) (d := (∑ y, m y) - r) he hs hc hcm
  simpa only [totals, Set.mem_setOf_eq, withdrawn_eq, sub_right_inj, sub_le_self_iff] using law

end Interior

/-! ## Degenerate clerk probabilities

We stay in (K5) at both endpoints. No interpretation of division by
zero in the expression for `needed` is used.
-/

theorem never_blank (hc : 0 ≤ c) (ha : a ≤ m) : price 0 m c a = 0 := by
  have f (z : Y → ℝ) : firstBill 0 c z = 0 := by
    apply sum_eq_zero
    intro y _
    rw [zero_mul, zero_sub, max_eq_right (neg_nonpos.mpr (hc y))]
  refine le_antisymm ((price_mono le_rfl zero_le_one ha).trans ?_) ?_
  · rw [price, second_full, f, zero_mul, add_zero, max_self]
  · rw [price, f]
    exact le_max_left _ _

theorem always_blank (hcm : c ≤ m) (hm : (∑ y, m y) ≤ 1) (ha : a ≤ m) :
    price 1 m c a = 1 - ∑ y, c y := by
  have g : secondBill 1 m c a = 1 - ∑ y, c y := by
    unfold secondBill
    convert add_zero (1 - ∑ y, c y) using 2
    apply sum_eq_zero
    intro y _
    rw [sub_self, zero_mul, add_zero, max_eq_right (sub_nonpos.mpr (hcm y))]
  rw [price, g]
  apply max_eq_right
  calc
    firstBill 1 c a ≤ ∑ y, (m y - c y) := by
      apply sum_le_sum
      intro y _
      rw [one_mul]
      exact max_le (sub_le_sub_right (ha y) _) (sub_nonneg.mpr (hcm y))
    _ ≤ 1 - ∑ y, c y := by rw [sum_sub_distrib]; exact sub_le_sub_right hm _

private theorem constant_totals {p : ℝ} (hm : 0 ≤ m)
    (hp : ∀ a, a ≤ m → price e m c a = p) :
    d ∈ totals m (fun a => price e m c a ≤ h) ↔
      p ≤ h ∧ 0 ≤ d ∧ d ≤ ∑ y, m y := by
  constructor
  · rintro ⟨a, ha, ham, ok, rfl⟩
    rw [hp a ham] at ok
    refine ⟨ok, sum_nonneg fun y _ => sub_nonneg.mpr (ham y), ?_⟩
    rw [withdrawn_eq]
    exact sub_le_self _ (sum_nonneg fun y _ => ha y)
  · rintro ⟨hh, lo, hi⟩
    obtain ⟨a, ha, ham, hd⟩ := trim hm (by rwa [withdrawn_eq, sub_self]) hi
    exact ⟨a, ha, ham, (hp a ham).le.trans hh, hd⟩

theorem endpoint_totals (hc : 0 ≤ c) (hcm : c ≤ m) (hm : (∑ y, m y) ≤ 1) :
    (d ∈ totals m (fun a => price 0 m c a ≤ h) ↔ 0 ≤ h ∧ 0 ≤ d ∧ d ≤ ∑ y, m y) ∧
    (d ∈ totals m (fun a => price 1 m c a ≤ h) ↔
       1 - (∑ y, c y) ≤ h ∧ 0 ≤ d ∧ d ≤ ∑ y, m y) :=
  ⟨constant_totals (hc.trans hcm) (fun _ => never_blank hc),
    constant_totals (hc.trans hcm) (fun _ => always_blank hcm hm)⟩

/-! ## Two failure modes -/

/-- Without separation, two copies of the same zero-cap row would charge
twice the true minimum for every nonzero nonnegative vector. -/
theorem duplicate_rows (u : Y → ℝ) (hu : 0 ≤ u) :
    IsLeast (totals u (fun z => ∀ i, bill ((0 : Bool → Y → ℝ) i) z ≤ 0)) (∑ y, u y) ∧
    penalty (0 : Bool → Y → ℝ) u 0 = (∑ y, u y) + ∑ y, u y := by
  have row (z : Y → ℝ) (hz : 0 ≤ z) : bill 0 z = ∑ y, z y := by
    apply sum_congr rfl
    intro y _
    rw [Pi.zero_apply, zero_add, max_eq_left (show 0 ≤ z y from hz y)]
  constructor
  · refine ⟨⟨0, le_rfl, hu, fun _ => ?_, ?_⟩, ?_⟩
    · simp [bill]
    · simp [withdrawn]
    · rintro _ ⟨z, hz, _, h, rfl⟩
      have le : bill 0 z ≤ 0 := h false
      rw [row z hz] at le
      rw [withdrawn_eq]
      exact (le_sub_self_iff _).mpr le
  · simp only [penalty, Fintype.sum_bool, Pi.zero_apply, row u hu, sub_zero,
      max_eq_left (sum_nonneg fun y _ => hu y)]

/-- Chapter 4, equation (6). At cap 1/8 the least withdrawal is 1/2.
Withdrawing 5/8 in the wrong proportions still leaves a bill of 3/16. -/
theorem wrong_split :
    let m : Bool → ℝ := fun _ => 1 / 2
    let c : Bool → ℝ := fun y => if y then 1 / 2 else 0
    let a : Bool → ℝ := fun y => if y then 0 else 3 / 8
    IsLeast (totals m (fun z => price (1 / 2) m c z ≤ 1 / 8)) (1 / 2) ∧
      0 ≤ a ∧ a ≤ m ∧ withdrawn m a = 5 / 8 ∧ price (1 / 2) m c a = 3 / 16 := by
  intro m c a
  have hc : 0 ≤ c := by intro y; cases y <;> norm_num [c]
  have hcm : c ≤ m := by intro y; cases y <;> norm_num [c, m]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hl := least_withdrawal (e := 1 / 2) (h := 1 / 8) (by norm_num) (by norm_num)
      hc hcm (by norm_num [c, Fintype.sum_bool, max_def])
    have eq : needed (1 / 2) m c (1 / 8) = 1 / 2 := by
      norm_num [needed, firstBill, c, m, Fintype.sum_bool, max_def]
    rwa [eq] at hl
  · intro y; cases y <;> norm_num [a]
  · intro y; cases y <;> norm_num [a, m]
  · norm_num [withdrawn, m, a, Fintype.sum_bool]
  · norm_num [price, firstBill, secondBill, c, m, a, Fintype.sum_bool, max_def]

end BlankCaps

#print axioms FourLimits.improve
#print axioms BlankCaps.least_disjoint
#print axioms BlankCaps.trim
#print axioms BlankCaps.price_mono
#print axioms BlankCaps.further
#print axioms BlankCaps.totals_iff
#print axioms BlankCaps.supports
#print axioms BlankCaps.separated
#print axioms BlankCaps.bills_zero
#print axioms BlankCaps.cap_iff
#print axioms BlankCaps.penalty_eq
#print axioms BlankCaps.least_withdrawal
#print axioms BlankCaps.withdrawal_iff
#print axioms BlankCaps.rate_iff
#print axioms BlankCaps.endpoint_totals
#print axioms BlankCaps.duplicate_rows
#print axioms BlankCaps.wrong_split
