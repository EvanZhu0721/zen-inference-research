import Passive

/-!
# Chapter 5. When does every monitor give the distance price?

For a fixed probe, the positive and negative masses away from each state
give the exact tests. Failure yields a strictly positive Boolean channel.
-/

open Finset
open scoped Classical
noncomputable section

namespace Passive.ProbeBox

variable {S Z : Type} [Fintype S] [Fintype Z]

/-- Positive mass away from k. Applying this to -x gives the negative mass. -/
def off (x : S → ℝ) (k : S) : ℝ := ∑ s ∈ univ.erase k, max (x s) 0

/-- Both statewise inequalities (A). -/
def condition (p : Probe S) (x : S → ℝ) : Prop :=
  ∀ k, off (-x) k ≤ (1 - p.d) * p.m k ∧ off x k ≤ p.d * p.m k + p.a k

/-- The interval (B) in the null-space coordinates. -/
def inBox (p : Probe S) (u : S → ℝ) : Prop :=
  ∀ k, -(p.d * p.m k + p.a k) ≤ u k ∧ u k ≤ (1 - p.d) * p.m k

private lemma split_half {x : S → ℝ} (hx : ∑ s, x s = 0) (k : S) :
    off x k + max (x k) 0 = L x / 2 := by
  unfold off
  rw [sum_erase_add _ _ (mem_univ k), positive_half hx]

private lemma off_balance {x : S → ℝ} (hx : ∑ s, x s = 0) (k : S) :
    off (-x) k - off x k = x k := by
  have hn := split_half (x := -x) (by simp [sum_neg_distrib, hx]) k
  have hp := split_half hx k
  simp only [L, Pi.neg_apply, abs_neg] at hn hp
  rcases le_total (x k) 0 with h | h
  · rw [max_eq_right h] at hp
    rw [max_eq_left (neg_nonneg.mpr h)] at hn
    linarith
  · rw [max_eq_left h] at hp
    rw [max_eq_right (neg_nonpos.mpr h)] at hn
    linarith

/-! Equality of the price for one monitor. -/

/-- Equality needs at least one nearest vector satisfying (B). -/
theorem price_iff (E : Channel S Z) (p : Probe S) {x : S → ℝ}
    (ha : ∀ s, p.a s = p.d * p.m s + x s) (hx : ∑ s, x s = 0) :
    price p.task E = distance E x / 2 ↔
      ∃ u ∈ E.nulls, L (x - u) = distance E x ∧ inBox p u := by
  constructor
  · intro he
    obtain ⟨δ, hδ, hval⟩ := (Probe.binary_price E p).1
    let u := fun s => δ s - p.d * p.m s
    have hu : u ∈ E.nulls := hδ.1
    have hz : ∑ s, (u-x) s = 0 := by simp [sum_sub_distrib, E.centered hu, hx]
    have step (s : S) (_ : s ∈ univ) :
        max ((u-x) s) 0 ≤ max (|δ s| - p.a s) 0 := by
      apply max_le_max _ le_rfl
      simp only [Pi.sub_apply, u, ha]
      linarith [le_abs_self (δ s)]
    have eq : (∑ s, max ((u-x) s) 0) = p.loss δ := by
      refine le_antisymm (sum_le_sum step) ?_
      rw [hval, he, positive_half hz, L_sym]
      exact div_le_div_of_nonneg_right (distance_le E x hu) (by norm_num)
    refine ⟨u, hu, ?_, ?_⟩
    · rw [positive_half hz, L_sym, hval, he] at eq
      linarith
    intro s
    have hs := (sum_eq_sum_iff_of_le step).mp eq s (mem_univ s)
    have hcap := (abs_le.mp (hδ.2 s)).2
    dsimp only [u, Pi.sub_apply] at hs ⊢
    refine ⟨?_, by linarith⟩
    by_contra! hbad
    have hneg : δ s < -p.a s := by linarith
    have hzero : δ s - p.d * p.m s - x s ≤ 0 := by linarith [ha s, (p.bounds s).1]
    rw [max_eq_right hzero] at hs
    linarith [le_max_left (|δ s| - p.a s) 0, neg_le_abs (δ s)]
  · rintro ⟨u, hu, hmin, hb⟩
    refine le_antisymm ?_ (Probe.half_lower E p ha hx)
    let δ := fun s => p.d * p.m s + u s
    have box (s : S) : -p.a s ≤ δ s ∧ δ s ≤ p.m s := by
      dsimp only [δ]
      constructor <;> linarith [hb s]
    have hd : Probe.allowed E p δ := by
      constructor
      · simpa only [δ, add_sub_cancel_left] using hu
      · intro s
        exact abs_le.mpr ⟨(neg_le_neg (p.bounds s).2).trans (box s).1, (box s).2⟩
    refine le_trans ((Probe.binary_price E p).2 ⟨δ, hd, rfl⟩) ?_
    have hz : ∑ s, (u-x) s = 0 := by simp [sum_sub_distrib, E.centered hu, hx]
    change p.loss δ ≤ _
    rw [← hmin, L_sym, ← positive_half hz]
    apply sum_le_sum
    intro s _
    apply max_le _ (le_max_right _ _)
    rw [sub_le_iff_le_add, abs_le]
    have hs : δ s - p.a s = (u-x) s := by simp only [Pi.sub_apply, δ, ha]; ring
    constructor <;> linarith [(box s).1, le_max_left ((u-x) s) 0, le_max_right ((u-x) s) 0]

/-! Every nearest vector satisfies (C). -/

private lemma nearest_neg (E : Channel S Z) {x u : S → ℝ}
    (hu : u ∈ E.nulls) (hmin : L (x-u) = distance E x) :
    L (-x - -u) = distance E (-x) := by
  refine le_antisymm ?_ (distance_le E (-x) (E.nulls.neg_mem hu))
  obtain ⟨w, hw, hwmin⟩ := (nearest E (-x)).1
  change L (-x-w) = distance E (-x) at hwmin
  have h := distance_le E x (E.nulls.neg_mem hw)
  have hflip : -w - x = -x - w := by simp [sub_eq_add_neg, add_comm]
  rw [L_sym, hflip, hwmin] at h
  rw [neg_sub_neg, L_sym, hmin]
  exact h

private lemma off_shrink (x u : S → ℝ) (k : S) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    off (t • u - x) k ≤ t * off (u - x) k + (1 - t) * off (-x) k := by
  simp only [off, mul_sum, ← sum_add_distrib, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply]
  apply sum_le_sum
  intro s _
  have h := sub_nonneg.mpr ht'
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left (u s - x s) 0) ht,
      mul_le_mul_of_nonneg_left (le_max_left (-x s) 0) h]
  · exact add_nonneg (mul_nonneg ht (le_max_right _ _)) (mul_nonneg h (le_max_right _ _))

private lemma nearest_upper (E : Channel S Z) {x u : S → ℝ}
    (hx : ∑ s, x s = 0) (hu : u ∈ E.nulls) (hmin : L (x-u) = distance E x) (k : S) :
    u k ≤ off (-x) k := by
  by_contra! h
  have hn (v : S → ℝ) : 0 ≤ off v k := sum_nonneg fun _ _ => le_max_right _ _
  have huk : 0 < u k := (hn (-x)).trans_lt h
  have hxk : x k < u k := by linarith [off_balance hx k, hn x]
  -- Shrink exactly to the point at which k reaches max (x k) 0.
  let t := max (x k) 0 / u k
  have ht : 0 ≤ t := div_nonneg (le_max_right _ _) huk.le
  have ht' : t < 1 := (div_lt_one huk).mpr (max_lt hxk huk)
  have htk : x k ≤ t * u k := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ huk.ne']
    exact le_max_left _ _
  have htu := E.nulls.smul_mem t hu
  have split (v : S → ℝ) (hv : v ∈ E.nulls) :
      off (v-x) k + max (v k - x k) 0 = L (x-v) / 2 := by
    rw [L_sym]
    exact split_half (x := v-x) (by simp [sum_sub_distrib, E.centered hv, hx]) k
  have before := split u hu
  have after := split (t • u) htu
  rw [max_eq_left (sub_nonneg.mpr hxk.le), hmin] at before
  simp only [Pi.smul_apply, smul_eq_mul, max_eq_left (sub_nonneg.mpr htk)] at after
  have saved := mul_lt_mul_of_pos_left h (sub_pos.mpr ht')
  have rest := mul_nonneg (sub_pos.mpr ht').le (hn (u-x))
  linarith only [before, after, saved, rest, off_shrink x u k ht ht'.le, distance_le E x htu]

/-- The two coordinate bounds (C) hold simultaneously for any minimizer. -/
theorem nearest_bounds (E : Channel S Z) {x u : S → ℝ}
    (hx : ∑ s, x s = 0) (hu : u ∈ E.nulls) (hmin : L (x-u) = distance E x) (k : S) :
    -off x k ≤ u k ∧ u k ≤ off (-x) k := by
  refine ⟨?_, nearest_upper E hx hu hmin k⟩
  have hn := nearest_upper E (x := -x) (by simp [sum_neg_distrib, hx])
    (E.nulls.neg_mem hu) (nearest_neg E hu hmin) k
  rw [neg_neg, Pi.neg_apply] at hn
  exact neg_le.mp hn

/-- Sufficiency of (A), for any finite report type. -/
theorem price_of_condition (p : Probe S) {x : S → ℝ}
    (ha : ∀ s, p.a s = p.d * p.m s + x s) (hx : ∑ s, x s = 0)
    (hc : condition p x) (E : Channel S Z) :
    price p.task E = distance E x / 2 := by
  obtain ⟨u, hu, hmin⟩ := (nearest E x).1
  refine (price_iff E p ha hx).mpr ⟨u, hu, hmin, ?_⟩
  intro k
  obtain ⟨hl, hr⟩ := nearest_bounds E hx hu hmin k
  exact ⟨(neg_le_neg (hc k).2).trans hl, hr.trans (hc k).1⟩

/-! A two-report witness with no zero entries. -/

/-- Encode a score h in [0,1] with two positive columns, retaining its exact
orthogonality test on centered vectors. -/
private lemma positive_channel (h : S → ℝ) (hh : ∀ s, 0 ≤ h s ∧ h s ≤ 1) :
    ∃ E : Channel S Bool, (∀ s y, 0 < E.e s y) ∧
      ∀ u, u ∈ E.nulls ↔ (∑ s, u s) = 0 ∧ pair u h = 0 := by
  let e := fun s (y : Bool) =>
    if y then 1/4 + h s * (1/2) else 3/4 - h s * (1/2)
  have hp (s : S) (y : Bool) : 0 < e s y := by
    cases y <;> simp only [e, Bool.false_eq_true, ↓reduceIte] <;> linarith [hh s]
  let E : Channel S Bool :=
    { e := e
      pos := fun s y => (hp s y).le
      row := by intro s; simp [Fintype.sum_bool, e]; ring }
  refine ⟨E, hp, ?_⟩
  intro u
  have ht : pair u (E.col true) = (∑ s, u s) * (1/4) + pair u h * (1/2) := by
    simp only [Channel.col, E, e, pair, ↓reduceIte, mul_add, ← mul_assoc,
      sum_add_distrib, ← sum_mul]
  have hf : pair u (E.col false) = (∑ s, u s) * (3/4) - pair u h * (1/2) := by
    simp only [Channel.col, E, e, pair, Bool.false_eq_true, ↓reduceIte, mul_sub, ← mul_assoc,
      sum_sub_distrib, ← sum_mul]
  constructor
  · intro hu
    have hz := E.centered hu
    exact ⟨hz, by linarith only [ht, hz, show pair u (E.col true) = 0 from hu true]⟩
  · rintro ⟨hz, ho⟩ y
    cases y <;> simp [ht, hf, hz, ho]

/-- A residual of mass q on j and -q on k gives the matching upper bound. -/
private lemma spike_bound (E : Channel S Bool) (z h : S → ℝ) (k j : S)
    (hz : ∑ s, z s = 0) (hk : h k = 0) (hj : h j = 1) (hq : 0 < pair z h)
    (hnull : ∀ u, u ∈ E.nulls ↔ (∑ s, u s) = 0 ∧ pair u h = 0) :
    distance E z / 2 ≤ pair z h := by
  let q := pair z h
  let r := fun s => (if s = j then q else 0) - (if s = k then q else 0)
  have hr : ∑ s, r s = 0 := by simp [r, sum_sub_distrib]
  have hd : pair r h = q := by simp [pair, r, sub_mul, ite_mul, sum_sub_distrib, hj, hk]
  have hu : z - r ∈ E.nulls := by
    rw [hnull]
    exact ⟨by simp [sum_sub_distrib, hz, hr], by rw [pair_sub, hd]; exact sub_self _⟩
  have hb := distance_le E z hu
  rw [sub_sub_cancel] at hb
  calc
    distance E z / 2 ≤ L r / 2 := div_le_div_of_nonneg_right hb (by norm_num)
    _ = ∑ s, max (r s) 0 := (positive_half hr).symm
    _ ≤ ∑ s, if s = j then q else 0 := by
      apply sum_le_sum
      intro s _
      have hn (i : S) : (0 : ℝ) ≤ if s = i then q else 0 := by split; exact hq.le; exact le_rfl
      exact max_le (sub_le_self _ (hn k)) (hn j)
    _ = pair z h := by simp [q]

/- If a centered residual attains the score bound, every negative entry
must lie at the unique zero of the score. -/
private lemma tight_score {r h : S → ℝ} {k : S} (hr : ∑ s, r s = 0)
    (hh : ∀ s, 0 ≤ h s ∧ h s ≤ 1) (hpos : ∀ s, s ≠ k → 0 < h s)
    (hp : 0 < pair r h) (ht : L r / 2 ≤ pair r h) :
    -r k = pair r h := by
  have step (s : S) (_ : s ∈ univ) : r s * h s ≤ max (r s) 0 := by
    rcases le_total (r s) 0 with h' | h'
    · exact (mul_nonpos_of_nonpos_of_nonneg h' (hh s).1).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_right h' (hh s).2).trans (le_max_left _ _)
  have eq : pair r h = ∑ s, max (r s) 0 :=
    le_antisymm (sum_le_sum step) ((positive_half hr).trans_le ht)
  have hn : off (-r) k = 0 := by
    apply sum_eq_zero
    intro s hs
    have he := (sum_eq_sum_iff_of_le step).mp eq s (mem_univ s)
    apply max_eq_right
    change -r s ≤ 0
    by_contra! hbad
    have hneg := mul_neg_of_neg_of_pos (neg_pos.mp hbad) (hpos s (mem_erase.mp hs).1)
    exact (not_lt_of_ge (le_max_right (r s) 0)) (he ▸ hneg)
  have hb := split_half (x := -r) (by simp [sum_neg_distrib, hr]) k
  rw [hn, zero_add, Pi.neg_apply] at hb
  rw [positive_half hr] at eq
  have hmax : max (-r k) 0 = pair r h := hb.trans (by simpa [L] using eq.symm)
  rcases le_total 0 (-r k) with h' | h'
  · rwa [max_eq_left h'] at hmax
  · rw [max_eq_right h'] at hmax
    exact (hp.ne hmax).elim

/-- If the upper endpoint b is too low, two positive reports force *all*
nearest null vectors past it. The reflected task uses the same construction. -/
theorem force_upper {z : S → ℝ} (hz : ∑ s, z s = 0) (k : S) {b : ℝ}
    (hb : 0 ≤ b) (hzb : z k ≤ b) (hfail : b < off (-z) k) :
    ∃ E : Channel S Bool, (∀ s y, 0 < E.e s y) ∧
      ∀ u ∈ E.nulls, L (z-u) = distance E z → b < u k := by
  let M := off (-z) k
  have hM : 0 < M := hb.trans_lt hfail
  have hbal : M - off z k = z k := off_balance hz k
  have hP : 0 < off z k := by linarith only [hbal, hzb, show b < M from hfail]
  obtain ⟨j, hj, hjz⟩ : ∃ j, j ≠ k ∧ 0 < z j := by
    by_contra! h
    have ho : off z k = 0 :=
      sum_eq_zero fun s hs => max_eq_right (h s (mem_erase.mp hs).1)
    exact hP.ne' ho
  -- Choose e = (M-b)/2, so 0 < e/M < 1.
  let t := ((M-b)/2) / M
  have ht : 0 < t := div_pos (half_pos (sub_pos.mpr hfail)) hM
  have ht' : t < 1 := (div_lt_one hM).mpr (by linarith only [hb, hM])
  have htM : t * M = (M-b)/2 := div_mul_cancel₀ _ hM.ne'
  let h := fun s => if s = k then (0 : ℝ) else if 0 < z s then 1 else t
  have hk : h k = 0 := by simp [h]
  have hj' : h j = 1 := by simp [h, hj, hjz]
  have hpos (s : S) (hs : s ≠ k) : 0 < h s := by
    simp only [h, if_neg hs]
    split <;> first | exact ht | exact zero_lt_one
  have hh (s : S) : 0 ≤ h s ∧ h s ≤ 1 := by
    by_cases hs : s = k
    · rw [hs, hk]; exact ⟨le_rfl, zero_le_one⟩
    refine ⟨(hpos s hs).le, ?_⟩
    simp only [h, if_neg hs]
    split <;> first | exact ht'.le | exact le_rfl
  have score : pair z h = off z k - t * M := by
    unfold pair
    rw [← sum_erase_add _ _ (mem_univ k), hk, mul_zero, add_zero]
    simp only [M, off, mul_sum, ← sum_sub_distrib, Pi.neg_apply]
    apply sum_congr rfl
    intro s hs
    simp only [h, if_neg (mem_erase.mp hs).1]
    by_cases hzs : 0 < z s
    · rw [if_pos hzs, max_eq_left hzs.le, max_eq_right (neg_nonpos.mpr hzs.le)]
      ring
    · have hz' := le_of_not_gt hzs
      rw [if_neg hzs, max_eq_right hz', max_eq_left (neg_nonneg.mpr hz')]
      ring
  have gap : b < z k + pair z h := by
    linarith only [hbal, score, htM, show b < M from hfail]
  have hq : 0 < pair z h := by linarith only [gap, hzb]
  obtain ⟨E, he, hnull⟩ := positive_channel h hh
  refine ⟨E, he, ?_⟩
  intro u hu hmin
  have hres : ∑ s, (z-u) s = 0 := by simp [sum_sub_distrib, hz, E.centered hu]
  have hd : pair (z-u) h = pair z h := by rw [pair_sub, ((hnull u).mp hu).2, sub_zero]
  have hbnd : L (z-u) / 2 ≤ pair (z-u) h := by
    rw [hmin, hd]
    exact spike_bound E z h k j hz hk hj' hq hnull
  have heq := tight_score hres hh hpos (hd.symm ▸ hq) hbnd
  rw [hd, Pi.sub_apply] at heq
  linarith only [gap, heq]

/-! Failure of either test has a strict price consequence. -/

/-- Necessity, with a strictly positive two-report counterexample. -/
theorem positive_witness (p : Probe S) {x : S → ℝ}
    (ha : ∀ s, p.a s = p.d * p.m s + x s) (hx : ∑ s, x s = 0)
    (hfail : ¬ condition p x) :
    ∃ E : Channel S Bool, (∀ s y, 0 < E.e s y) ∧ distance E x / 2 < price p.task E := by
  have strict (E : Channel S Bool)
      (outside : ∀ u ∈ E.nulls, L (x-u) = distance E x → ¬ inBox p u) :
      distance E x / 2 < price p.task E := by
    refine lt_of_le_of_ne (Probe.half_lower E p ha hx) ?_
    intro he
    obtain ⟨u, hu, hmin, hb⟩ := (price_iff E p ha hx).mp he.symm
    exact outside u hu hmin hb
  obtain ⟨k, hk⟩ := not_forall.mp hfail
  obtain ⟨ha0, ham⟩ := p.bounds k
  have hm := ha0.trans ham
  rcases lt_or_ge ((1 - p.d) * p.m k) (off (-x) k) with bad | good
  · have hb := mul_nonneg (sub_nonneg.mpr (abs_le.mp p.bias).2) hm
    have hxb : x k ≤ (1 - p.d) * p.m k := by linarith only [ha k, ham]
    obtain ⟨E, he, force⟩ := force_upper hx k hb hxb bad
    refine ⟨E, he, strict E ?_⟩
    intro u hu hmin hbox
    exact (force u hu hmin).not_le (hbox k).2
  · -- Centering implies d = sum a, so the lower endpoint has nonnegative magnitude.
    have hd : 0 ≤ p.d := by
      have hs : 0 ≤ ∑ s, p.a s := sum_nonneg fun s _ => (p.bounds s).1
      simpa only [ha, sum_add_distrib, ← mul_sum, p.mass, mul_one, hx, add_zero] using hs
    have hb := add_nonneg (mul_nonneg hd hm) ha0
    have hxb : (-x) k ≤ p.d * p.m k + p.a k := by
      rw [Pi.neg_apply]
      linarith only [ha k, ha0]
    have bad : p.d * p.m k + p.a k < off (- -x) k := by
      rw [neg_neg]
      exact lt_of_not_ge fun h => hk ⟨good, h⟩
    have hz : ∑ s, (-x) s = 0 := by simp [sum_neg_distrib, hx]
    obtain ⟨E, he, force⟩ := force_upper hz k hb hxb bad
    refine ⟨E, he, strict E ?_⟩
    intro u hu hmin hbox
    have h := force (-u) (E.nulls.neg_mem hu) (nearest_neg E hu hmin)
    rw [Pi.neg_apply] at h
    exact h.not_le (neg_le.mp (hbox k).1)

/-- Statements 2 and 3 of the fixed-probe criterion. -/
theorem two_iff (p : Probe S) {x : S → ℝ}
    (ha : ∀ s, p.a s = p.d * p.m s + x s) (hx : ∑ s, x s = 0) :
    (∀ E : Channel S Bool, price p.task E = distance E x / 2) ↔ condition p x := by
  constructor
  · intro h
    by_contra hfail
    obtain ⟨E, _, hgap⟩ := positive_witness p ha hx hfail
    exact hgap.ne (h E).symm
  · exact price_of_condition p ha hx

/-- Statements 1 and 3. The probe and x are fixed before quantifying over reports. -/
theorem all_iff (p : Probe S) {x : S → ℝ}
    (ha : ∀ s, p.a s = p.d * p.m s + x s) (hx : ∑ s, x s = 0) :
    (∀ (Z : Type) [Fintype Z] (E : Channel S Z), price p.task E = distance E x / 2) ↔
      condition p x := by
  constructor
  · intro h
    exact (two_iff p ha hx).mp (h Bool)
  · intro hc Z _ E
    exact price_of_condition p ha hx hc E

#print axioms price_iff
#print axioms nearest_bounds
#print axioms price_of_condition
#print axioms force_upper
#print axioms positive_witness
#print axioms two_iff
#print axioms all_iff

end Passive.ProbeBox
