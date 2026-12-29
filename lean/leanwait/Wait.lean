import Record

/-!
# Can a forced edge be contracted without changing a fixed law's price?

A read may intervene between two fresh flag reports. No text choice occurs
there. All masses refer to one first word and are unconditional on that word.
-/
noncomputable section
open Finset Record
namespace Wait

variable {I V X Z Y : Type} [Fintype I] [Nonempty I] [Fintype V]
  [Fintype X] [Fintype Z] [Fintype Y]

/-! ## One intermediate decision, for arbitrary finite reports -/

section Stage
variable (W : Channel Z) (T : Slice I V)

/-- For a first report with rows a,b, retain a*w out of a*u unread.
The two origins of paid mass are distinct until the second report. -/
def live (a w : ℝ) (z : Z) := W.a z * (a*w)
def paid (a b u w : ℝ) (z : Z) (i : I) :=
  W.b z * (b*(T.p i-u) + a*(u-w))
def row (a b u w : ℝ) (z : Z) (i : I) (v : V) :=
  (live W a w z + paid W T a b u w z i) * T.q i v

/-- The allowed values of w span every physical split, even for a dead report. -/
theorem retention {u a k : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) :
    k ∈ Set.Icc 0 (a*u) ↔ ∃ t : ℝ, unitInterval t ∧ k = a*(u*t) := by
  constructor
  · rintro ⟨hk, hb⟩
    rcases (mul_nonneg ha hu).eq_or_lt with h|h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
        rw [mul_zero, mul_zero]
        exact le_antisymm (hb.trans_eq h.symm) hk⟩
    · exact ⟨k/(a*u), ⟨div_nonneg hk h.le, (div_le_one h).mpr hb⟩,
        by rw [← mul_assoc, mul_div_cancel₀ _ h.ne']⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mul_nonneg ha (mul_nonneg hu ht.1),
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu ht.2) ha⟩

/-- A ceiling computed from the two physical populations and the demanded law. -/
def stage (a b u w : ℝ) :=
  ∑ z, min (live W a w z) (common (row W T a b u w z))

theorem row_sum (a b u w : ℝ) (z : Z) (i : I) :
    ∑ v, row W T a b u w z i v = live W a w z + paid W T a b u w z i := by
  simp only [row, ← mul_sum, T.norm, mul_one]

theorem row_text (a b u w : ℝ) (i : I) (v : V) :
    ∑ z, row W T a b u w z i v = (a*u+b*(T.p i-u))*T.q i v := by
  simp only [row, live, paid, ← sum_mul, sum_add_distrib, W.asum, W.bsum]
  ring

variable (E : Channel X)

/-- A separate terminal flow at each *observed pair*. w is set before z. -/
structure Plan where
  u : ℝ
  fits : Fits T u
  w : X → ℝ
  range : ∀ x, w x ∈ Set.Icc 0 u
  f : ∀ x z, Flow I V (live W (E.a x) (w x) z)
    (paid W T (E.a x) (E.b x) u (w x) z)

variable {E W T}
def Plan.saved (P : Plan W T E) := ∑ x, ∑ z, (P.f x z).saved
def Plan.exactLaw (P : Plan W T E) :=
  ∀ x z, (P.f x z).joint = row W T (E.a x) (E.b x) P.u (P.w x) z

theorem Plan.text (P : Plan W T E) (hp : P.exactLaw) (i : I) (v : V) :
    ∑ x, ∑ z, (P.f x z).joint i v = T.p i*T.q i v := by
  unfold Plan.exactLaw at hp
  simp only [hp, row_text, ← sum_mul, sum_add_distrib, E.asum, E.bsum]
  ring

theorem Plan.bound (P : Plan W T E) (hp : P.exactLaw) :
    P.saved ≤ ∑ x, stage W T (E.a x) (E.b x) P.u (P.w x) := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro z _
  apply le_min (P.f x z).supply
  rw [← hp x z]
  exact common_bound (P.f x z).cell

variable (E W T)

theorem live_nonneg {w : ℝ} (hw : 0 ≤ w) (x : X) (z : Z) :
    0 ≤ live W (E.a x) w z :=
  mul_nonneg (W.a0 z) (mul_nonneg (E.a0 x) hw)

theorem paid_nonneg {u w : ℝ} (hu : Fits T u) (hw : w ≤ u) (x : X) (z : Z) (i : I) :
    0 ≤ paid W T (E.a x) (E.b x) u w z i :=
  mul_nonneg (W.b0 z) (add_nonneg (mul_nonneg (E.b0 x) (sub_nonneg.mpr (hu.le i)))
    (mul_nonneg (E.a0 x) (sub_nonneg.mpr hw)))

/-- Every ceiling can be met simultaneously, including at zero histories. -/
theorem fixed {u : ℝ} (hu : Fits T u) {w : X → ℝ} (hw : ∀ x, w x ∈ Set.Icc 0 u) :
    Best (fun P : Plan W T E => P.u = u ∧ P.w = w ∧ P.exactLaw) Plan.saved
      (∑ x, stage W T (E.a x) (E.b x) u (w x)) := by
  have h (x : X) (z : Z) : ∃ F : Flow I V (live W (E.a x) (w x) z)
      (paid W T (E.a x) (E.b x) u (w x) z),
      F.joint = row W T (E.a x) (E.b x) u (w x) z ∧
      F.saved = min (live W (E.a x) (w x) z)
        (common (row W T (E.a x) (E.b x) u (w x) z)) := by
    have hl := live_nonneg W E (hw x).1 x z
    have hr := paid_nonneg W T E hu (hw x).2 x z
    exact (allocate _ (fun i v => mul_nonneg (add_nonneg hl (hr i)) (T.q0 i v))
      hl hr (row_sum W T _ _ _ _ z)).1
  choose f hrow hv using h
  constructor
  · exact ⟨⟨u, hu, w, hw, f⟩, ⟨rfl, rfl, hrow⟩,
      sum_congr rfl fun x _ => sum_congr rfl fun z _ => hv x z⟩
  · rintro r ⟨P, ⟨rfl, rfl, hp⟩, rfl⟩
    exact P.bound hp

end Stage


/-! ## Contraction and the three erasure outcomes -/
section Reports
variable (E : Channel X) (W : Channel Z) (T : Slice I V)

/-- With no intervening decision the same flag is sampled twice. -/
def both : Channel (X × Z) where
  a := fun xz => E.a xz.1 * W.a xz.2
  b := fun xz => E.b xz.1 * W.b xz.2
  a0 := fun xz => mul_nonneg (E.a0 _) (W.a0 _)
  b0 := fun xz => mul_nonneg (E.b0 _) (W.b0 _)
  asum := by simp only [Fintype.sum_prod_type, ← mul_sum, W.asum, mul_one, E.asum]
  bsum := by simp only [Fintype.sum_prod_type, ← mul_sum, W.bsum, mul_one, E.bsum]

theorem product_score (u : ℝ) :
    score (both E W) T u = ∑ x, stage W T (E.a x) (E.b x) u u := by
  rw [score, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  have he : target (both E W) T u (x,z) = row W T (E.a x) (E.b x) u u z := by
    funext i v
    simp only [target, mass, early, both, row, live, paid]
    ring
  rw [cap, he]
  simp only [both, live, mul_left_comm, mul_assoc]

theorem no_intervention {u : ℝ} (hu : Fits T u) :
    Best (fun P : Plan W T E => P.u = u ∧ P.w = (fun _ => u) ∧ P.exactLaw)
      Plan.saved (score (both E W) T u) := by
  rw [product_score]
  exact fixed W T E hu (fun _ => ⟨hu.1, le_rfl⟩)

theorem overlap_bounds : unitInterval (common T.q) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨sum_nonneg fun v _ => le_low fun j => T.q0 j v,
    (common_le T.q i).trans_eq (T.norm i)⟩

theorem scaled_overlap {d : ℝ} (hd : 0 ≤ d) :
    common (fun i v => d*T.q i v) = d*common T.q := by
  unfold common
  rw [mul_sum]
  exact sum_congr rfl fun v _ => low_mul (fun i => T.q i v) hd

/-- Blank: the early and intervening reads together give exactly the
paid population of a single-report problem with commitment w. -/
theorem blank {a : ℝ} (ha : 0 ≤ a) (u w : ℝ) :
    stage W T a a u w = a*score W T w := by
  rw [stage, score, mul_sum]
  apply sum_congr rfl
  intro z _
  have e : row W T a a u w z = demand T w (a*W.a z) (a*W.b z) := by
    funext i v
    unfold row live paid demand
    ring
  rw [e, show live W a w z = a*W.a z*w by unfold live; ring]
  exact payoff_homogeneous T w a ha (W.a z) (W.b z)

/-- A report certifying an earlier read supplies no unread mass. -/
theorem seenPaid {b u : ℝ} (hb : 0 ≤ b) (hu : Fits T u) (w : ℝ) :
    stage W T 0 b u w = 0 := by
  apply sum_eq_zero
  intro z _
  have h : 0 ≤ common (row W T 0 b u w z) := by
    apply sum_nonneg
    intro v _
    apply le_low
    intro i
    simp only [row, live, paid, zero_mul, mul_zero, zero_add, add_zero]
    exact mul_nonneg (mul_nonneg (W.b0 z) (mul_nonneg hb (sub_nonneg.mpr (hu.le i))))
      (T.q0 i v)
  rw [min_eq_left (by simpa only [live, zero_mul, mul_zero] using h : live W 0 w z ≤ _)]
  simp [live]

theorem revealed {a u w : ℝ} (ha : 0 ≤ a) (hw : w ∈ Set.Icc 0 u) (z : Z) :
    common (row W T a 0 u w z) =
      (live W a w z + W.b z*(a*(u-w)))*common T.q := by
  have e : row W T a 0 u w z = fun i v =>
      (live W a w z + W.b z*(a*(u-w)))*T.q i v := by
    funext i v
    simp only [row, paid, zero_mul, zero_add]
  rw [e]
  exact scaled_overlap T (add_nonneg (mul_nonneg (W.a0 z) (mul_nonneg ha hw.1))
    (mul_nonneg (W.b0 z) (mul_nonneg ha (sub_nonneg.mpr hw.2))))

/-- Even a randomized read on the certified-unread branch cannot beat
the overlap of the continuation laws on that whole branch. -/
theorem seenLive_bound {a u w : ℝ} (ha : 0 ≤ a) (hw : w ∈ Set.Icc 0 u) :
    stage W T a 0 u w ≤ a*u*common T.q := by
  calc
    _ ≤ ∑ z, common (row W T a 0 u w z) := sum_le_sum fun _ _ => min_le_right _ _
    _ = _ := by
      simp only [revealed W T ha hw, live, ← sum_mul, sum_add_distrib, W.asum, W.bsum]
      ring

theorem seenLive {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    stage W T a 0 u u = a*u*common T.q := by
  have eq (z : Z) : min (live W a u z) (common (row W T a 0 u u z)) =
      live W a u z * common T.q := by
    rw [revealed W T ha (show u ∈ Set.Icc 0 u from ⟨hu, le_rfl⟩)]
    simp only [sub_self, mul_zero, add_zero]
    exact min_eq_right (mul_le_of_le_one_right
      (mul_nonneg (W.a0 z) (mul_nonneg ha hu)) (overlap_bounds T).2)
  simp only [stage, eq]
  simp only [live, ← sum_mul, W.asum, one_mul]

end Reports


section Erasure
variable {d : ℝ} (hd : unitInterval d) (W : Channel Z) (T : Slice I V)

/-- none is blank, some true certifies unread, some false certifies paid. -/
def erase : Channel Three where
  a := triple (1-d) d 0
  b := triple (1-d) 0 d
  a0 := by rintro (_|(_|_)) <;> simp [triple, hd.1, hd.2]
  b0 := by rintro (_|(_|_)) <;> simp [triple, hd.1, hd.2]
  asum := by simp [Fintype.sum_option, Fintype.sum_bool, triple]
  bsum := by simp [Fintype.sum_option, Fintype.sum_bool, triple]

/-- w is the blank commitment, u the first commitment. -/
def mix (d u w : ℝ) := (1-d)*score W T w + d*u*common T.q

theorem erasure_sum {u : ℝ} (hu : Fits T u) (w : Three → ℝ) :
    (∑ x, stage W T ((erase hd).a x) ((erase hd).b x) u (w x)) =
      (1-d)*score W T (w none) + stage W T d 0 u (w (some true)) := by
  simp only [Fintype.sum_option, Fintype.sum_bool, erase, triple,
    seenPaid W T hd.1 hu, blank W T (sub_nonneg.mpr hd.2), add_zero, zero_add]

theorem merged_score {u : ℝ} (hu : Fits T u) :
    score (both (erase hd) W) T u = mix W T d u u := by
  rw [product_score, erasure_sum hd W T hu, seenLive W T hd.1 hu.1]
  rfl

theorem wait_bound (P : Plan W T (erase hd)) (hp : P.exactLaw) :
    P.saved ≤ mix W T d P.u (P.w none) := by
  have h := P.bound hp
  rw [erasure_sum hd W T P.fits] at h
  exact h.trans (add_le_add le_rfl (seenLive_bound W T hd.1 (P.range _)))

/-- The optimal value with just u and the blank decision prescribed.
The bound permits arbitrary decisions on both nonblank histories. -/
theorem wait_fixed {u w : ℝ} (hu : Fits T u) (hw : w ∈ Set.Icc 0 u) :
    Best (fun P : Plan W T (erase hd) => P.u = u ∧ P.w none = w ∧ P.exactLaw)
      Plan.saved (mix W T d u w) := by
  have hf : ∀ x, triple w u 0 x ∈ Set.Icc 0 u := by
    rintro (_|(_|_))
    · exact hw
    · exact ⟨le_rfl, hu.1⟩
    · exact ⟨hu.1, le_rfl⟩
  obtain ⟨P, ⟨hp, he, hl⟩, hv⟩ := (fixed W T (erase hd) hu hf).1
  simp only [erasure_sum hd W T hu, triple, seenLive W T hd.1 hu.1] at hv
  constructor
  · exact ⟨P, ⟨hp, by rw [he]; rfl, hl⟩, hv⟩
  · rintro r ⟨Q, ⟨rfl, rfl, hq⟩, rfl⟩
    exact wait_bound hd W T Q hq

/-- An attained maximizer, obtained by compactness in Record.theorem2. -/
def arg := Classical.choose (theorem2 W T)
def optimum := score W T (arg W T)

theorem arg_fits : Fits T (arg W T) := (Classical.choose_spec (theorem2 W T)).1

theorem score_le {u : ℝ} (hu : Fits T u) : score W T u ≤ optimum W T :=
  (Classical.choose_spec (theorem2 W T)).2.1 u hu

theorem optimal : Best (fun P : Feedback W T => P.exactLaw) Feedback.saved (optimum W T) :=
  (Classical.choose_spec (theorem2 W T)).2.2

theorem merged_optimal :
    Best (Fits T) (fun u => mix W T d u u) (optimum (both (erase hd) W) T) ∧
    Best (fun P : Feedback (both (erase hd) W) T => P.exactLaw) Feedback.saved
      (optimum (both (erase hd) W) T) := by
  refine ⟨⟨⟨_, arg_fits _ _, (merged_score hd W T (arg_fits _ _)).symm⟩, ?_⟩,
    optimal _ _⟩
  rintro r ⟨u, hu, rfl⟩
  change mix W T d u u ≤ _
  rw [← merged_score hd W T hu]
  exact score_le _ _ hu

def separated (d : ℝ) := (1-d)*optimum W T + d*T.m*common T.q

theorem mix_le {u w : ℝ} (hu : Fits T u) (hw : Fits T w) :
    mix W T d u w ≤ separated W T d :=
  add_le_add (mul_le_mul_of_nonneg_left (score_le W T hw) (sub_nonneg.mpr hd.2))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hd.1) (overlap_bounds T).1)

theorem wait_optimal :
    Best (fun P : Plan W T (erase hd) => P.exactLaw) Plan.saved (separated W T d) := by
  obtain ⟨P, ⟨_, _, hp⟩, hv⟩ := (wait_fixed hd W T T.full (arg_fits W T)).1
  refine ⟨⟨P, hp, hv⟩, ?_⟩
  rintro r ⟨Q, hq, rfl⟩
  exact (wait_bound hd W T Q hq).trans (mix_le hd W T Q.fits
    ⟨(Q.range none).1, (Q.range none).2.trans Q.fits.2⟩)

theorem contraction_bound :
    optimum (both (erase hd) W) T ≤ separated W T d := by
  obtain ⟨u, hu, hv⟩ := (merged_optimal hd W T).1.1
  exact hv.symm.le.trans (mix_le hd W T hu hu)


/-- Equality requires both independent maxima. This also applies to any
optimal sequential plan, before imposing w = u for contraction. -/
theorem mix_eq_iff (hd0 : 0 < d) (hd1 : d < 1) (hc : 0 < common T.q)
    {u w : ℝ} (hu : Fits T u) (hw : Fits T w) :
    mix W T d u w = separated W T d ↔ u = T.m ∧ score W T w = optimum W T := by
  constructor
  · intro he
    have h₁ := mul_le_mul_of_nonneg_left (score_le W T hw) (sub_nonneg.mpr hd1.le)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hd0.le) hc.le
    unfold mix separated at he
    constructor
    · by_contra hn
      have hl := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (lt_of_le_of_ne hu.2 hn) hd0) hc
      exact (add_lt_add_of_le_of_lt h₁ hl).ne he
    · by_contra hn
      have hl := mul_lt_mul_of_pos_left (lt_of_le_of_ne (score_le W T hw) hn) (sub_pos.mpr hd1)
      exact (add_lt_add_of_lt_of_le hl h₂).ne he
  · rintro ⟨rfl, h⟩
    rw [mix, separated, h]

theorem wait_necessary (hd0 : 0 < d) (hd1 : d < 1) (hc : 0 < common T.q)
    (P : Plan W T (erase hd)) (hp : P.exactLaw) (hv : P.saved = separated W T d) :
    P.u = T.m ∧ score W T (P.w none) = optimum W T := by
  have hw : Fits T (P.w none) := ⟨(P.range none).1, (P.range none).2.trans P.fits.2⟩
  exact (mix_eq_iff W T hd0 hd1 hc P.fits hw).mp
    (le_antisymm (mix_le hd W T P.fits hw) (hv.symm.le.trans (wait_bound hd W T P hp)))

theorem latest_iff : LatestOptimal W T ↔ score W T T.m = optimum W T :=
  ⟨fun h => IsGreatest.unique h (optimal W T), fun h => by
    unfold LatestOptimal
    rw [h]
    exact optimal W T⟩

theorem contraction_iff (hd0 : 0 < d) (hd1 : d < 1) (hc : 0 < common T.q) :
    optimum (both (erase hd) W) T = separated W T d ↔ LatestOptimal W T := by
  rw [latest_iff]
  constructor
  · intro he
    obtain ⟨u, hu, hv⟩ := (merged_optimal hd W T).1.1
    obtain ⟨rfl, h⟩ := (mix_eq_iff W T hd0 hd1 hc hu hu).mp (hv.trans he)
    exact h
  · intro h
    have he := (mix_eq_iff W T hd0 hd1 hc T.full T.full).mpr ⟨rfl, h⟩
    exact le_antisymm (contraction_bound hd W T)
      (he.symm.le.trans ((merged_optimal hd W T).1.bound T.m T.full))

theorem degenerate (h : d = 0 ∨ d = 1 ∨ common T.q = 0) :
    optimum (both (erase hd) W) T = separated W T d := by
  apply le_antisymm (contraction_bound hd W T)
  have ha := (merged_optimal hd W T).1.bound _ (arg_fits W T)
  have hm := (merged_optimal hd W T).1.bound _ T.full
  rcases h with h|h|h
  · subst d
    simpa [mix, separated, optimum] using ha
  · subst d
    simpa [mix, separated] using hm
  · simpa [mix, separated, optimum, h] using ha

theorem positive_overlap (ht : FullSupport T) : 0 < common T.q := by
  obtain ⟨j⟩ := ‹Nonempty I›
  have hv : (univ : Finset V).Nonempty := by
    by_contra h
    have he := T.norm j
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at he
    exact zero_ne_one he
  apply sum_pos _ hv
  intro v _
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => T.q i v)
  rw [low, hi]
  exact ht.2 i v

/-- A channel-level test. Three positive rows and two continuations
already detect any violation of the unrestricted single-report criterion. -/
theorem positive_test (hd0 : 0 < d) (hd1 : d < 1) :
    (∀ S : Slice Three Bool, FullSupport S →
      optimum (both (erase hd) W) S = separated W S d) ↔ Safe W := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨S, hs, hf⟩ := (positive_witnesses W hn).2
    exact hf ((contraction_iff hd W S hd0 hd1 (positive_overlap S hs)).mp (h S hs))
  · intro hs S ht
    exact (contraction_iff hd W S hd0 hd1 (positive_overlap S ht)).mpr (latest_safe W hs S)

end Erasure


/-! ## Three positive rows. The contraction loss for every erasure rate. -/
namespace ThreeRows
open Record.Examples

theorem min_p : review.m = 1/3 := by
  rw [Slice.m, three_low]
  norm_num [review, triple, min_def]

theorem overlap : common review.q = 3/8 := by
  norm_num [common, Fintype.sum_bool, three_low, review, bit, triple, min_def]

theorem single : optimum reviewW review = 25/144 :=
  IsGreatest.unique (optimal reviewW review) review_peak.2.2.2.2.2

theorem reservations :
    cap reviewW review (5/18) true = 5/48 ∧
    cap reviewW review (5/18) false = 5/72 := by
  norm_num [cap, common, Fintype.sum_bool, three_low, target, mass, early,
    reviewW, device, bit, review, triple, min_def]

/-- An affine majorant tight at both 5/18 and 1/3.
For yes use row 1. For no use rows 3 and 2 respectively. -/
theorem tilted (u : ℝ) : score reviewW review u + u/8 ≤ 5/24 := by
  have h := add_le_add
    (cut_bound reviewW review true (some (fun v => if v then none else some false)) u)
    (cut_bound reviewW review false (some (fun v => if v then none else some true)) u)
  rw [score, Fintype.sum_bool]
  apply (add_le_add h (le_refl (u/8))).trans
  norm_num [cut, Fintype.sum_bool, target, mass, early, reviewW, device, bit,
    review, triple]
  linarith

variable {d : ℝ} (hd : unitInterval d)

theorem split_value :
    separated reviewW review d = (1-d)*(25/144) + d/8 := by
  rw [separated, single, min_p, overlap]
  ring

/-- The product problem has an optimizer at 5/18 below the threshold. -/
theorem small_rate (h : d ≤ 1/4) :
    optimum (both (erase hd) reviewW) review = mix reviewW review d (5/18) (5/18) := by
  have b := (merged_optimal hd reviewW review).1
  apply le_antisymm _ (b.bound _ review_peak.1)
  obtain ⟨u, hu, hv⟩ := b.1
  have hs := score_le reviewW review hu
  rw [single] at hs
  change mix reviewW review d u u = _ at hv
  rw [← hv, mix, mix, overlap, review_peak.2.1]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1-4*d by linarith),
    mul_le_mul_of_nonneg_left (tilted u) (show 0 ≤ 3*d by linarith [hd.1])]

theorem product_line {u : ℝ} :
    mix reviewW review d u u ≤ (1-d)*(5/24) + (4*d-1)*u/8 := by
  rw [mix, overlap]
  linarith only [mul_le_mul_of_nonneg_left (tilted u) (sub_nonneg.mpr hd.2)]

/-- At and above the threshold m is optimal. At 1/4 both certificates apply. -/
theorem large_rate (h : 1/4 ≤ d) :
    optimum (both (erase hd) reviewW) review =
      mix reviewW review d review.m review.m := by
  have b := (merged_optimal hd reviewW review).1
  apply le_antisymm _ (b.bound _ review.full)
  obtain ⟨u, hu, hv⟩ := b.1
  rw [← hv]
  apply (product_line hd).trans
  rw [mix, review_peak.2.2.1, overlap, min_p]
  have hm := hu.2
  rw [min_p] at hm
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*d-1 by linarith)]

/-- The exact loss is triangular, with its maximum at d = 1/4. -/
theorem gap :
    separated reviewW review d - optimum (both (erase hd) reviewW) review =
      min (d/48) ((1-d)/144) := by
  rw [split_value]
  rcases le_total d (1/4) with h|h
  · rw [small_rate hd h, mix, review_peak.2.1, overlap, min_eq_left (by linarith)]
    ring
  · rw [large_rate hd h, mix, review_peak.2.2.1, overlap, min_p, min_eq_right (by linarith)]
    ring

theorem sharp :
    separated reviewW review d - optimum (both (erase hd) reviewW) review ≤ 1/192 ∧
    (separated reviewW review d - optimum (both (erase hd) reviewW) review = 1/192 ↔
      d = 1/4) := by
  rw [gap]
  rcases le_total d (1/4) with h|h
  · rw [min_eq_left (by linarith : d/48 ≤ (1-d)/144)]
    constructor
    · linarith
    · constructor <;> intro <;> linarith
  · rw [min_eq_right (by linarith : (1-d)/144 ≤ d/48)]
    constructor
    · linarith
    · constructor <;> intro <;> linarith

def half : unitInterval (1/2) := by norm_num [unitInterval]
abbrev first := erase half
abbrev joint := both first reviewW

theorem split_half : separated reviewW review (1/2) = 43/288 := by
  rw [split_value]
  norm_num

theorem merged_half : optimum joint review = 7/48 := by
  rw [joint, first, large_rate half (by norm_num), mix, review_peak.2.2.1, min_p, overlap]
  norm_num

theorem split_solution :
    Best (fun P : Plan reviewW review first => P.exactLaw) Plan.saved (43/288) ∧
    ∀ P : Plan reviewW review first, P.exactLaw → P.saved = 43/288 →
      P.u = 1/3 ∧ P.w none = 5/18 ∧
      first.a none * (P.u - P.w none) = 1/36 := by
  constructor
  · rw [← split_half]
    exact wait_optimal half reviewW review
  · intro P hp hv
    obtain ⟨hu, hw⟩ := wait_necessary half reviewW review (by norm_num) (by norm_num)
      (by rw [overlap]; norm_num) P hp (hv.trans split_half.symm)
    rw [min_p] at hu
    rw [single] at hw
    have h : P.w none = 5/18 := by
      by_contra hn
      exact (review_peak.2.2.2.2.1 _ hn).ne hw
    exact ⟨hu, h, by rw [hu, h]; norm_num [first, erase, triple]⟩

theorem merged_solution :
    Best (fun P : Feedback joint review => P.exactLaw) Feedback.saved (7/48) ∧
    ∀ P : Feedback joint review, P.exactLaw → P.saved = 7/48 → P.u = 1/3 := by
  constructor
  · rw [← merged_half]
    exact optimal joint review
  · intro P hp hv
    have h := P.bound hp
    rw [hv, merged_score half reviewW review P.fits] at h
    have hu := P.fits.2
    rw [min_p] at hu
    linarith only [hu, h.trans (product_line half)]

end ThreeRows


/-! ## Reassemble all first words and charge each first read once -/
section Accounting
variable (E : Channel X) (W : Channel Z) {G : Y → Slice I V}

theorem accounting (hg : Complete G) (P : ∀ y, Plan W (G y) E) (i : I) :
    (∑ y, ((G y).p i - (P y).u)) +
    (∑ y, ∑ x, E.a x * ((P y).u - (P y).w x)) +
    (∑ y, ∑ x, ∑ z, (live W (E.a x) ((P y).w x) z - ((P y).f x z).saved)) =
      1 - ∑ y, (P y).saved := by
  simp only [live, Plan.saved, mul_sub, sum_sub_distrib, ← sum_mul, E.asum, W.asum,
    one_mul, hg i]
  ring

/-- Survival optima can be combined because first commitments fit
simultaneously. The corresponding root sampler is given below. -/
theorem cost_of_sum {A : Y → Type} {ok : ∀ y, A y → Prop} {s : ∀ y, A y → ℝ}
    {v : Y → ℝ} (h : ∀ y, Best (ok y) (s y) (v y)) :
    IsLeast {r | ∃ P : ∀ y, A y, (∀ y, ok y (P y)) ∧ 1 - (∑ y, s y (P y)) = r}
      (1 - ∑ y, v y) := by
  have hb := sum_best h
  obtain ⟨P, hp, hv⟩ := hb.1
  constructor
  · exact ⟨P, hp, congrArg (fun r : ℝ => 1-r) hv⟩
  · rintro r ⟨Q, hq, rfl⟩
    exact sub_le_sub_left (hb.bound Q hq) _

def splitCosts (G : Y → Slice I V) : Set ℝ :=
  {r | ∃ P : ∀ y, Plan W (G y) E, (∀ y, (P y).exactLaw) ∧
    1 - (∑ y, (P y).saved) = r}

def mergedCosts (G : Y → Slice I V) : Set ℝ :=
  {r | ∃ P : ∀ y, Feedback (both E W) (G y), (∀ y, (P y).exactLaw) ∧
    1 - (∑ y, (P y).saved) = r}

def Independent (T : Slice I V) := ∀ i j, T.q i = T.q j

theorem constant_score (T : Slice I V) (h : Independent T) {u : ℝ} (hu : Fits T u) :
    score W T u = u := by
  obtain ⟨j⟩ := ‹Nonempty I›
  have e (z : Z) : cap W T u z = W.a z*u := by
    apply min_eq_left
    have hl (i : I) (v : V) : W.a z*u*T.q j v ≤ target W T u z i v := by
      rw [h j i]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (W.b0 z) (sub_nonneg.mpr (hu.le i)))) (T.q0 i v)
    have hb := common_bound hl
    rw [← mul_sum, T.norm j, mul_one] at hb
    exact hb
  simp only [score, e, ← sum_mul, W.asum, one_mul]

theorem constant_optimum (T : Slice I V) (h : Independent T) :
    optimum W T = T.m := by
  apply le_antisymm
  · rw [optimum, constant_score W T h (arg_fits W T)]
    exact (arg_fits W T).2
  · exact (constant_score W T h T.full).symm.le.trans (score_le W T T.full)

theorem constant_separated (T : Slice I V) (h : Independent T) (d : ℝ) :
    separated W T d = T.m := by
  obtain ⟨j⟩ := ‹Nonempty I›
  have hc : common T.q = 1 := by
    apply le_antisymm (overlap_bounds T).2
    rw [← T.norm j]
    exact common_bound fun i v => le_of_eq (congrFun (h j i) v)
  rw [separated, constant_optimum W T h, hc]
  ring

end Accounting

namespace ThreeRows
open Record.Examples

/-- No particular yes probability is imposed on the other first word. -/
theorem prices {G : Bool → Slice Three Bool} (hg : Complete G)
    (ht : G true = review) (hc : Independent (G false)) :
    IsLeast (splitCosts first reviewW G) (149/288) ∧
    IsLeast (mergedCosts first reviewW G) (150/288) := by
  have hp : (G false).p = (other review none).p := by
    funext i
    have h := hg i
    rw [Fintype.sum_bool, ht] at h
    change (G false).p i = 1-review.p i
    linarith only [h]
  have hm : (G false).m = 1/3 := by
    rw [Slice.m, hp, three_low]
    norm_num [other, review, triple, min_def]
  have hs : IsLeast (splitCosts first reviewW G)
      (1 - ∑ y, separated reviewW (G y) (1/2)) :=
    cost_of_sum (A := fun y => Plan reviewW (G y) first)
      (ok := fun _ => Plan.exactLaw) (s := fun _ => Plan.saved)
      (fun y => wait_optimal half reviewW (G y))
  have hmrg : IsLeast (mergedCosts first reviewW G)
      (1 - ∑ y, optimum joint (G y)) :=
    cost_of_sum (A := fun y => Feedback joint (G y))
      (ok := fun _ => Feedback.exactLaw) (s := fun _ => Feedback.saved)
      (fun y => optimal joint (G y))
  rw [Fintype.sum_bool, ht, split_half, constant_separated reviewW _ hc, hm] at hs
  rw [Fintype.sum_bool, ht, merged_half, constant_optimum joint _ hc, hm] at hmrg
  norm_num only at hs hmrg ⊢
  exact ⟨hs, hmrg⟩

theorem positive_example :
    Complete (pair review none) ∧ (∀ y, FullSupport (pair review none y)) ∧
    IsLeast (splitCosts first reviewW (pair review none)) (149/288) ∧
    IsLeast (mergedCosts first reviewW (pair review none)) (150/288) := by
  refine ⟨pair_complete _ _, ?_, prices (pair_complete _ _) rfl (fun _ _ => rfl)⟩
  intro y
  cases y
  · change FullSupport (other review none)
    refine ⟨?_, fun _ v => (review_positive none v).2.2⟩
    intro i
    exact ⟨sub_pos.mpr (review_positive i true).2.1,
      sub_lt_self _ (review_positive i true).1⟩
  · exact ⟨fun i => ⟨(review_positive i true).1, (review_positive i true).2.1⟩,
      fun i v => (review_positive i v).2.2⟩

end ThreeRows


/-! ## Local random actions behind the mass constraints

All kernels below are normalized, including on histories of probability
zero. The optional outcome none requests a read. The kernels can be chosen
once for each public history, with the input available only after a read.
-/
section Actions

structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  nonneg : ∀ v, 0 ≤ p v
  total : ∑ v, p v = 1

def request (A : Type) [Fintype A] : Law (Option A) where
  p := fun o => Option.elim o 1 (fun _ => 0)
  nonneg := by rintro (_|_) <;> simp
  total := by simp [Fintype.sum_option]

/-- A dead parent may use an arbitrary normalized fallback. -/
theorem normalize (base : Law V) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {U : ℝ} (hs : ∑ v, f v = U) :
    ∃ k : Law V, ∀ v, U*k.p v = f v := by
  obtain ⟨p, hp, hn, he⟩ := disintegrate f hf hs
  have h : 0 ≤ U := (sum_nonneg fun v _ => hf v).trans_eq hs
  rcases h.eq_or_lt with h0|h0
  · refine ⟨base, fun v => ?_⟩
    rw [← he v, ← h0, zero_mul, zero_mul]
  · exact ⟨⟨p, hp, hn h0⟩, he⟩

variable {G : Y → Slice I V}

structure Root (G : Y → Slice I V) where
  start : Law (Option Y)
  after : I → Law Y
  deliver : ∀ i y, start.p (some y) + start.p none * (after i).p y = (G y).p i

theorem Root.fits (R : Root G) (y : Y) : Fits (G y) (R.start.p (some y)) := by
  refine ⟨R.start.nonneg _, le_low fun i => ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg (R.start.nonneg none)
    ((R.after i).nonneg y))).trans_eq (R.deliver i y)

theorem root_exists (hg : Complete G) {u : Y → ℝ} (hu : ∀ y, Fits (G y) (u y)) :
    ∃ R : Root G, ∀ y, R.start.p (some y) = u y := by
  obtain ⟨j⟩ := ‹Nonempty I›
  let p : Option Y → ℝ := fun o => Option.elim o (1 - ∑ y, u y) u
  have hp : ∀ o, 0 ≤ p o := by
    rintro (_|y)
    · exact sub_nonneg.mpr (first_stage hg hu j).1
    · exact (hu y).1
  have hn : ∑ o, p o = 1 := by
    simp [Fintype.sum_option, p]
  have h (i : I) := normalize ⟨fun y => (G y).p i, fun y => (G y).p0 i, hg i⟩
    (fun y => (G y).p i - u y) (first_stage hg hu i).2.1 (first_stage hg hu i).2.2
  choose k hk using h
  have he (i : I) (y : Y) : u y + (1 - ∑ w, u w)*(k i).p y = (G y).p i := by
    rw [hk]
    ring
  exact ⟨⟨⟨p, hp, hn⟩, k, he⟩, fun _ => rfl⟩

/-- The terminal decision after both reports. An already paid run may
use the same kernel regardless of when it first read. -/
structure Action (I V : Type) [Fintype V] where
  start : Law (Option V)
  late : I → Law V
  known : I → Law V

variable {U : ℝ} {R : I → ℝ}

def Action.flow (K : Action I V) (hu : 0 ≤ U) (hr : ∀ i, 0 ≤ R i) : Flow I V U R where
  n := fun v => U*K.start.p (some v)
  s := fun i v => U*K.start.p (some v) + U*K.start.p none*(K.late i).p v
  r := fun i v => R i*(K.known i).p v
  n0 := fun v => mul_nonneg hu (K.start.nonneg _)
  ns := fun i v => le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hu (K.start.nonneg _)) ((K.late i).nonneg v))
  r0 := fun i v => mul_nonneg (hr i) ((K.known i).nonneg v)
  su := by
    intro i
    have h := K.start.total
    rw [Fintype.sum_option] at h
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, (K.late i).total, mul_one, ← mul_add]
    rw [add_comm, h, mul_one]
  sr := fun i => by rw [← mul_sum, (K.known i).total, mul_one]

theorem terminal_exists (base : Law V) (F : Flow I V U R) (hu : 0 ≤ U)
    (hr : ∀ i, 0 ≤ R i) : ∃ K : Action I V, K.flow hu hr = F := by
  let f : Option V → ℝ := fun o => Option.elim o (U-F.saved) F.n
  have hf : ∀ o, 0 ≤ f o := by
    rintro (_|v)
    · exact sub_nonneg.mpr F.supply
    · exact F.n0 v
  have hs : ∑ o, f o = U := by
    simp [Fintype.sum_option, f, Flow.saved]
  obtain ⟨k, hk⟩ := normalize (request V) f hf hs
  choose l hl using fun i => normalize base _ (F.late i).1 (F.late i).2
  choose r hr' using fun i => normalize base _ (F.r0 i) (F.sr i)
  have ext (A B : Flow I V U R) (hn : A.n = B.n) (hs : A.s = B.s) (hr : A.r = B.r) :
      A = B := by
    cases A
    cases B
    simp_all only [Flow.mk.injEq]
  refine ⟨⟨k, l, r⟩, ext _ _ (funext fun v => hk (some v)) ?_ (funext fun i => funext (hr' i))⟩
  funext i v
  change U*k.p (some v) + U*k.p none*(l i).p v = F.s i v
  rw [hk, hk]
  change F.n v + (U-F.saved)*(l i).p v = _
  rw [hl]
  ring


/-- Pooling histories that already know the input loses no outcome law.
The two conditional kernels may have been different. -/
theorem pool (a b : Law V) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ c : Law V, ∀ v, (x+y)*c.p v = x*a.p v + y*b.p v := by
  apply normalize a _ (fun v => add_nonneg (mul_nonneg hx (a.nonneg v))
    (mul_nonneg hy (b.nonneg v)))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, a.total, b.total, mul_one, mul_one]

variable {E : Channel X} {W : Channel Z} {T : Slice I V}

/-- Convert choices of terminal kernels into mass tables. -/
def assemble {u : ℝ} {w : X → ℝ} (hu : Fits T u) (hw : ∀ x, w x ∈ Set.Icc 0 u)
    (K : X → Z → Action I V) (E : Channel X) (W : Channel Z) : Plan W T E :=
  ⟨u, hu, w, hw, fun x z => (K x z).flow (live_nonneg W E (hw x).1 x z)
    (paid_nonneg W T E hu (hw x).2 x z)⟩

theorem tabulate (P : Plan W T E) :
    ∃ K, assemble P.fits P.range K E W = P := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let base : Law V := ⟨T.q i, T.q0 i, T.norm i⟩
  choose K hK using fun x z => terminal_exists base (P.f x z)
    (live_nonneg W E (P.range x).1 x z) (paid_nonneg W T E P.fits (P.range x).2 x z)
  have h : (assemble P.fits P.range K E W).f = P.f := funext fun x => funext (hK x)
  refine ⟨K, ?_⟩
  change (⟨P.u, P.fits, P.w, P.range, (assemble P.fits P.range K E W).f⟩ : Plan W T E) = P
  rw [h]

/-- The root may read before the word. On a still-unread run, toss exactly
one retention coin indexed by the word and first report. Only the terminal
actions see z. No action is available on the forced edge itself. -/
structure Program (G : Y → Slice I V) (X Z : Type) where
  root : Root G
  retain : Y → X → ℝ
  prob : ∀ y x, unitInterval (retain y x)
  act : Y → X → Z → Action I V

theorem retained {u t : ℝ} (hu : 0 ≤ u) (ht : unitInterval t) :
    u*t ∈ Set.Icc 0 u := ⟨mul_nonneg hu ht.1, mul_le_of_le_one_right hu ht.2⟩

def Program.run (E : Channel X) (W : Channel Z) (B : Program G X Z) (y : Y) :
    Plan W (G y) E :=
  assemble (B.root.fits y) (fun x => retained (B.root.start.nonneg _) (B.prob y x))
    (B.act y) E W

/-- Equality of entire plans, including each unpaid and paid outcome cell.
No optimality or terminal exactness assumption is needed. -/
theorem execute (E : Channel X) (W : Channel Z) (hg : Complete G)
    (P : ∀ y, Plan W (G y) E) : ∃ B : Program G X Z, B.run E W = P := by
  obtain ⟨r, hr⟩ := root_exists hg (fun y => (P y).fits)
  have coin (y : Y) (x : X) : ∃ t : ℝ, unitInterval t ∧ (P y).w x = (P y).u*t := by
    have h := retention (k := (P y).w x) (P y).fits.1 zero_le_one
    simp only [one_mul] at h
    exact h.mp ((P y).range x)
  choose t ht he using coin
  choose K hK using fun y => tabulate (P y)
  refine ⟨⟨r, t, ht, K⟩, ?_⟩
  funext y
  have rebuild {u : ℝ} {w : X → ℝ} (hu : Fits (G y) u) (hw : ∀ x, w x ∈ Set.Icc 0 u)
      (eu : u = (P y).u) (ew : w = (P y).w) :
      assemble hu hw (K y) E W = P y := by
    subst u w
    exact hK y
  exact rebuild (r.fits y) (fun x => retained (r.start.nonneg _) (ht y x))
    (hr y) (funext fun x => by rw [hr, he])

/-- The direct program has no retention coin. Its single signal may
itself be a pair, for instance the output of both E W. -/
structure Direct (G : Y → Slice I V) (Z : Type) where
  root : Root G
  act : Y → Z → Action I V

def directFlow {u : ℝ} (hu : Fits T u) (K : Z → Action I V) (W : Channel Z) :
    Feedback W T :=
  ⟨u, hu, fun z => (K z).flow (mul_nonneg (W.a0 z) hu.1)
    (fun i => mul_nonneg (W.b0 z) (sub_nonneg.mpr (hu.le i)))⟩

def Direct.run (W : Channel Z) (B : Direct G Z) (y : Y) : Feedback W (G y) :=
  directFlow (B.root.fits y) (B.act y) W

theorem direct_table (P : Feedback W T) :
    ∃ K, directFlow P.fits K W = P := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let base : Law V := ⟨T.q i, T.q0 i, T.norm i⟩
  choose K hK using fun z => terminal_exists base (P.f z) (mul_nonneg (W.a0 z) P.fits.1)
    (fun j => mul_nonneg (W.b0 z) (sub_nonneg.mpr (P.fits.le j)))
  have h : (directFlow P.fits K W).f = P.f := funext hK
  refine ⟨K, ?_⟩
  change (⟨P.u, P.fits, (directFlow P.fits K W).f⟩ : Feedback W T) = P
  rw [h]

theorem execute_direct (W : Channel Z) (hg : Complete G) (P : ∀ y, Feedback W (G y)) :
    ∃ B : Direct G Z, B.run W = P := by
  obtain ⟨r, hr⟩ := root_exists hg (fun y => (P y).fits)
  choose K hK using fun y => direct_table (P y)
  refine ⟨⟨r, K⟩, ?_⟩
  funext y
  have rebuild {u : ℝ} (hu : Fits (G y) u) (eu : u = (P y).u) :
      directFlow hu (K y) W = P y := by
    subst u
    exact hK y
  exact rebuild (r.fits y) (hr y)

end Actions


/-! ## Price of the normalized programs, in probabilities of read actions -/
section Fees
variable (E : Channel X) (W : Channel Z) {G : Y → Slice I V}

def Program.fee (B : Program G X Z) :=
  B.root.start.p none +
  (∑ y, ∑ x, E.a x * B.root.start.p (some y) * (1-B.retain y x)) +
  (∑ y, ∑ x, ∑ z, W.a z * (E.a x * (B.root.start.p (some y) * B.retain y x)) *
    (B.act y x z).start.p none)

def Direct.fee (B : Direct G Z) :=
  B.root.start.p none +
  (∑ y, ∑ z, W.a z * B.root.start.p (some y) * (B.act y z).start.p none)

theorem root_fee (hg : Complete G) (B : Root G) (i : I) :
    B.start.p none = ∑ y, ((G y).p i - B.start.p (some y)) := by
  have h := B.start.total
  rw [Fintype.sum_option] at h
  rw [sum_sub_distrib, hg]
  linarith only [h]

theorem terminal_fee {U : ℝ} {R : I → ℝ} (K : Action I V) (hu : 0 ≤ U)
    (hr : ∀ i, 0 ≤ R i) : U*K.start.p none = U - (K.flow hu hr).saved := by
  have h := K.start.total
  rw [Fintype.sum_option] at h
  have hn : K.start.p none = 1 - ∑ v, K.start.p (some v) := by linarith only [h]
  simp only [hn, mul_sub, mul_one, Flow.saved, Action.flow, ← mul_sum]

theorem program_fee (hg : Complete G) (B : Program G X Z) :
    B.fee E W = 1 - ∑ y, (B.run E W y).saved := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← accounting E W hg (B.run E W) i]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (root_fee hg B.root i) ?_) ?_
  · refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    change E.a x * B.root.start.p (some y) * (1-B.retain y x) =
      E.a x * (B.root.start.p (some y) - B.root.start.p (some y)*B.retain y x)
    ring
  · refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
    exact terminal_fee (B.act y x z) (live_nonneg W E ((B.run E W y).range x).1 x z)
      (paid_nonneg W (G y) E (B.run E W y).fits ((B.run E W y).range x).2 x z)

theorem direct_fee (hg : Complete G) (B : Direct G Z) :
    B.fee W = 1 - ∑ y, (B.run W y).saved := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← feedback_accounting W hg (B.run W) i]
  refine congrArg₂ (· + ·) (root_fee hg B.root i) ?_
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  exact terminal_fee (B.act y z) (mul_nonneg (W.a0 z) (B.root.fits y).1)
    (fun j => mul_nonneg (W.b0 z) (sub_nonneg.mpr ((B.root.fits y).le j)))

theorem split_fees (hg : Complete G) :
    {r | ∃ B : Program G X Z, (∀ y, (B.run E W y).exactLaw) ∧ B.fee E W = r} =
      splitCosts E W G := by
  ext r
  constructor
  · rintro ⟨B, hb, rfl⟩
    exact ⟨B.run E W, hb, (program_fee E W hg B).symm⟩
  · rintro ⟨P, hp, rfl⟩
    obtain ⟨B, rfl⟩ := execute E W hg P
    exact ⟨B, hp, program_fee E W hg B⟩

theorem merged_fees (hg : Complete G) :
    {r | ∃ B : Direct G (X × Z), (∀ y, (B.run (both E W) y).exactLaw) ∧
      B.fee (both E W) = r} = mergedCosts E W G := by
  ext r
  constructor
  · rintro ⟨B, hb, rfl⟩
    exact ⟨B.run (both E W), hb, (direct_fee _ hg B).symm⟩
  · rintro ⟨P, hp, rfl⟩
    obtain ⟨B, rfl⟩ := execute_direct (both E W) hg P
    exact ⟨B, hp, direct_fee _ hg B⟩

end Fees

namespace ThreeRows
open Record.Examples

/-- End-to-end statement in terms of normalized random actions. -/
theorem program_prices {G : Bool → Slice Three Bool} (hg : Complete G)
    (ht : G true = review) (hc : Independent (G false)) :
    IsLeast {r | ∃ B : Program G Three Bool,
      (∀ y, (B.run first reviewW y).exactLaw) ∧ B.fee first reviewW = r} (149/288) ∧
    IsLeast {r | ∃ B : Direct G (Three × Bool),
      (∀ y, (B.run joint y).exactLaw) ∧ B.fee joint = r} (150/288) := by
  unfold joint
  rw [split_fees first reviewW hg, merged_fees first reviewW hg]
  exact prices hg ht hc

end ThreeRows


namespace ThreeRows
open Record.Examples

/-- Reading after a certified-unread report is optional here. Even if
the same 5/6 retention coin is used on every unread run, both terminal
caps on that report still cover the required overlap. -/
theorem reveal_slack {d : ℝ} (hd : 0 ≤ d) :
    stage reviewW review d 0 (1/3) (5/18) = d*(1/3)*common review.q := by
  have hw : (5/18 : ℝ) ∈ Set.Icc 0 (1/3) := by norm_num
  have e (z : Bool) :
      min (live reviewW d (5/18) z) (common (row reviewW review d 0 (1/3) (5/18) z)) =
        (live reviewW d (5/18) z + reviewW.b z*(d*(1/3-5/18)))*common review.q := by
    rw [revealed reviewW review hd hw]
    apply min_eq_right
    rw [overlap]
    cases z <;> norm_num [live, reviewW, device, bit] <;> linarith
  rw [stage]
  simp only [e]
  simp only [live, ← sum_mul, sum_add_distrib, reviewW.asum, reviewW.bsum]
  ring

/-- The ordinary conditional policy and a policy with no dependence of
the intermediate coin on the first report both attain the unrestricted
optimum. The terminal action still uses both reports. -/
theorem two_policies {d : ℝ} (hd : unitInterval d) :
    ∀ w : Three → ℝ, (w = triple (5/18) (1/3) 0 ∨ w = fun _ => 5/18) →
      ∃ P : Plan reviewW review (erase hd),
        P.u = 1/3 ∧ P.w = w ∧ P.exactLaw ∧ P.saved = separated reviewW review d := by
  intro w hw
  have hu : Fits review (1/3) := by rw [← min_p]; exact review.full
  have hr : ∀ x, w x ∈ Set.Icc 0 (1/3) := by
    rcases hw with rfl|rfl <;> rintro (_|(_|_)) <;> norm_num [triple]
  obtain ⟨P, ⟨h₁, h₂, h₃⟩, hv⟩ := (fixed reviewW review (erase hd) hu hr).1
  refine ⟨P, h₁, h₂, h₃, hv.trans ?_⟩
  rw [erasure_sum hd reviewW review hu, separated, single, min_p]
  rcases hw with rfl|rfl
  · simp only [triple, review_peak.2.1, seenLive reviewW review hd.1 hu.1]
  · rw [review_peak.2.1, reveal_slack hd.1]

/-- In the complete positive example even an optimal normalized program
can choose the retention probability by first word alone. -/
theorem constant_coin :
    ∃ B : Program (pair review none) Three Bool,
      (∀ y, (B.run first reviewW y).exactLaw) ∧
      (∀ y x, B.retain y x = if y then 5/6 else 1) ∧
      B.fee first reviewW = 149/288 := by
  obtain ⟨A, ha, hw, he, hv⟩ :=
    two_policies half (fun _ => 5/18) (Or.inr rfl)
  have hm : (other review none).m = 1/3 := by
    rw [Slice.m, three_low]
    norm_num [other, review, triple, min_def]
  obtain ⟨C, ⟨hc, hk, hf⟩, hs⟩ :=
    (no_intervention first reviewW _ (other review none).full).1
  rw [constant_score (both first reviewW) (other review none) (fun _ _ => rfl)
    (other review none).full, hm] at hs
  rw [split_half] at hv
  let P : ∀ y, Plan reviewW (pair review none y) first :=
    fun y => match y with
    | true => A
    | false => C
  obtain ⟨B, hb⟩ := execute first reviewW (pair_complete _ _) P
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [hb]
    rintro (_|_)
    · exact hf
    · exact he
  · intro y x
    have eq : (B.run first reviewW y).w x =
        (B.run first reviewW y).u * B.retain y x := rfl
    rw [hb] at eq
    cases y
    · change C.w x = C.u * B.retain false x at eq
      simp only [hk, hc, hm] at eq
      change B.retain false x = 1
      linarith only [eq]
    · change A.w x = A.u * B.retain true x at eq
      simp only [hw, ha] at eq
      change B.retain true x = 5/6
      linarith only [eq]
  · rw [program_fee first reviewW (pair_complete _ _), hb, Fintype.sum_bool]
    change 1 - (A.saved + C.saved) = _
    rw [hs, hv]
    norm_num

end ThreeRows

#print axioms fixed
#print axioms no_intervention
#print axioms wait_fixed
#print axioms wait_optimal
#print axioms merged_optimal
#print axioms contraction_bound
#print axioms wait_necessary
#print axioms contraction_iff
#print axioms degenerate
#print axioms positive_test
#print axioms ThreeRows.gap
#print axioms ThreeRows.sharp
#print axioms ThreeRows.split_solution
#print axioms ThreeRows.merged_solution
#print axioms ThreeRows.two_policies
#print axioms ThreeRows.constant_coin
#print axioms ThreeRows.prices
#print axioms ThreeRows.positive_example
#print axioms execute
#print axioms execute_direct
#print axioms split_fees
#print axioms merged_fees
#print axioms ThreeRows.program_prices

end Wait
end
