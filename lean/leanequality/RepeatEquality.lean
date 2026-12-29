import Repeated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Equality at two independent reports

All sums below include zero-mass symbols. The lower equality proof compares
two one-coordinate tests against the optimal two-coordinate test. Equality
forces their payoffs to agree after summing over just the second coordinate.
The upper equality proof works with the common part of the two rows.
-/

open Finset
noncomputable section

namespace Switch.Repeat.Equality

variable {Z Y : Type} [Fintype Z] [Fintype Y] {a b : Z → ℝ} {d : ℝ}

section Grouping

variable [DecidableEq Y]

/-- The mass assigned to each label of a deterministic grouping. -/
def mass (s : Z → Y) (a : Z → ℝ) (y : Y) : ℝ :=
  ∑ i ∈ univ.filter (fun i => s i = y), a i

theorem mass_total (s : Z → Y) (a : Z → ℝ) : ∑ y, mass s a y = ∑ i, a i :=
  sum_fiberwise univ s a

theorem prob_mass (s : Z → Y) (ha : Prob a) : Prob (mass s a) :=
  ⟨fun _ => sum_nonneg fun i _ => ha.nn i, (mass_total s a).trans ha.total⟩

theorem tv_mass_le (s : Z → Y) (a b : Z → ℝ) : tv (mass s a) (mass s b) ≤ tv a b := by
  unfold tv
  rw [← sum_fiberwise univ s (fun i => max (a i - b i) 0)]
  refine sum_le_sum fun y _ => max_le ?_ (sum_nonneg fun _ _ => le_max_right _ _)
  unfold mass
  rw [← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_left _ _

/-- Grouping the whole word coordinatewise gives the product of the grouped masses. -/
theorem iid_mass (s : Z → Y) (a : Z → ℝ) (n : ℕ) :
    iid (mass s a) n = mass (fun z : Fin n → Z => s ∘ z) (iid a n) := by
  funext y
  simp only [iid, mass, sum_filter]
  rw [Fintype.prod_sum (fun (j : Fin n) (i : Z) => if s i = y j then a i else 0)]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : s ∘ z = y
  · subst y
    simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp (mt funext h)
    exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem v_mass_le (s : Z → Y) (a b : Z → ℝ) (n : ℕ) :
    v (mass s a) (mass s b) n ≤ v a b n := by
  rw [v, iid_mass, iid_mass]
  exact tv_mass_le _ _ _

end Grouping

/-- A tie, including a common zero, has label false. -/
def positive (a b : Z → ℝ) (i : Z) : Bool := decide (b i < a i)

private lemma sum_positive (a b : Z → ℝ) :
    (∑ i ∈ univ.filter (fun i => positive a b i = true), (a i - b i)) = tv a b := by
  rw [sum_filter, tv]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : b i < a i
  · simp [positive, h, max_eq_left (sub_nonneg.mpr h.le)]
  · simp [positive, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

theorem positive_gap (a b : Z → ℝ) :
    mass (positive a b) a true - mass (positive a b) b true = tv a b := by
  rw [mass, mass, ← sum_sub_distrib, sum_positive]

private lemma bool_row {c : Bool → ℝ} (hc : Prob c) :
    c true ∈ Set.Icc (0 : ℝ) 1 ∧ c = bern (c true) := by
  have h := hc.total
  rw [Fintype.sum_bool] at h
  refine ⟨⟨hc.nn _, by linarith [hc.nn false]⟩, ?_⟩
  funext y
  cases y
  · change c false = 1 - c true
    linarith
  · rfl

/-- A single pair of Bernoulli parameters works simultaneously at every length. -/
theorem positive_grouping (ha : Prob a) (hb : Prob b) (hd : tv a b = d) :
    ∃ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧ p - q = d ∧
      ∀ n, v (bern p) (bern q) n ≤ v a b n := by
  let s := positive a b
  obtain ⟨hp, ep⟩ := bool_row (prob_mass s ha)
  obtain ⟨hq, eq⟩ := bool_row (prob_mass s hb)
  refine ⟨_, _, hp, hq, (positive_gap a b).trans hd, fun n => ?_⟩
  exact ep ▸ eq ▸ v_mass_le s a b n

section TwoReports

theorem v_one (a b : Z → ℝ) : v a b 1 = tv a b := by
  unfold v tv
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Z) _ _ fun z => ?_
  simp only [iid, Fin.prod_univ_one]
  rfl

private def rowPayoff (a b : Z → ℝ) (i : Z) : ℝ :=
  ∑ j, max (a i * a j - b i * b j) 0

private lemma two_sum (a b : Z → ℝ) : v a b 2 = ∑ i, rowPayoff a b i := by
  unfold v tv rowPayoff
  let f (p : Z × Z) := max (a p.1 * a p.2 - b p.1 * b p.2) 0
  have h := Fintype.sum_prod_type (f := f)
  refine Eq.trans ?_ h
  refine Fintype.sum_equiv (finTwoArrowEquiv Z) _ _ fun z => ?_
  simp only [iid, Fin.prod_univ_two]
  rfl

private lemma first_le (ha : Prob a) (hb : Prob b) (i : Z) :
    max (a i - b i) 0 ≤ rowPayoff a b i := by
  refine max_le ?_ (sum_nonneg fun _ _ => le_max_right _ _)
  calc
    a i - b i = ∑ j, (a i * a j - b i * b j) := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ha.total, hb.total, mul_one, mul_one]
    _ ≤ rowPayoff a b i := sum_le_sum fun _ _ => le_max_left _ _

theorem v_two_ge (ha : Prob a) (hb : Prob b) : tv a b ≤ v a b 2 := by
  rw [two_sum]
  exact sum_le_sum fun i _ => first_le ha hb i

private lemma second_le (a b : Z → ℝ) (i : Z) :
    a i * mass (positive a b) a true - b i * mass (positive a b) b true ≤
      rowPayoff a b i := by
  rw [mass, mass, mul_sum, mul_sum, ← sum_sub_distrib, sum_filter]
  refine sum_le_sum fun j _ => ?_
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- At equality, deciding by the first or the second observation has exactly
the same signed payoff on each first-symbol slice. -/
private lemma slice_eq (ha : Prob a) (hb : Prob b) (h : v a b 2 = tv a b) (i : Z) :
    a i * mass (positive a b) a true - b i * mass (positive a b) b true =
      max (a i - b i) 0 := by
  have h₁ := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => first_le ha hb j)).mp
    (h.symm.trans (two_sum a b))
  have h₂ := sum_eq_sum_iff_of_le (s := univ) (fun j _ => second_le a b j)
  refine (h₂.mp ?_ i (mem_univ i)).trans (h₁ i (mem_univ i)).symm
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, ha.total, hb.total, one_mul, one_mul,
    positive_gap, ← two_sum, h]

/-- Summing the slice identity on the positive set gives A² - B² = d.
Since A - B = d > 0, the grouped masses satisfy A + B = 1. -/
theorem refines_of_v_two (ha : Prob a) (hb : Prob b) (hd : tv a b = d) (hd0 : 0 < d)
    (h : v a b 2 = d) : Refines a b d := by
  let s := positive a b
  let A := mass s a true
  let B := mass s b true
  have gap : A - B = d := (positive_gap a b).trans hd
  have slice : ∀ i, a i * A - b i * B = max (a i - b i) 0 :=
    slice_eq ha hb (h.trans hd.symm)
  have sq : A * A - B * B = d := by
    calc
      _ = ∑ i ∈ univ.filter (fun i => s i = true), (a i * A - b i * B) := by
        rw [sum_sub_distrib, ← sum_mul, ← sum_mul]
        rfl
      _ = ∑ i ∈ univ.filter (fun i => s i = true), (a i - b i) := by
        refine sum_congr rfl fun i hi => ?_
        have hp : b i < a i := of_decide_eq_true (mem_filter.mp hi).2
        exact (slice i).trans (max_eq_left (sub_nonneg.mpr hp.le))
      _ = d := (sum_positive a b).trans hd
  have bal : A + B = 1 := by
    apply mul_left_cancel₀ hd0.ne'
    rw [mul_one, ← gap]
    linarith only [sq, gap]
  intro i
  have e : 2 * (a i * A - b i * B) = a i - b i + d * (a i + b i) := by
    rw [← gap]
    have hmul : (a i - b i) * (A + B) = (a i - b i) * 1 := by rw [bal]
    linarith only [hmul]
  rw [slice] at e
  rcases le_total (a i - b i) 0 with hi | hi
  · rw [abs_of_nonpos hi]
    rw [max_eq_right hi] at e
    linarith only [e]
  · rw [abs_of_nonneg hi]
    rw [max_eq_left hi] at e
    linarith only [e]

end TwoReports

section Splitting

variable [DecidableEq Y] {s : Z → Y} {c : Z → ℝ} {p q : Y → ℝ}

/-- Summing over refinements of a word preserves any statistic on the grouped word
when each label is split with total weight one. -/
private lemma sum_split (hc : ∀ y, mass s c y = 1) (n : ℕ) (f : (Fin n → Y) → ℝ) :
    ∑ z, iid c n z * f (s ∘ z) = ∑ y, f y := by
  rw [← sum_fiberwise univ (fun z : Fin n → Z => s ∘ z)]
  refine sum_congr rfl fun y _ => ?_
  have hw : mass (fun z : Fin n → Z => s ∘ z) (iid c n) y = 1 := by
    rw [← iid_mass]
    simp [iid, hc]
  calc
    _ = ∑ z ∈ univ.filter (fun z : Fin n → Z => s ∘ z = y), iid c n z * f y := by
      refine sum_congr rfl fun z hz => ?_
      rw [(mem_filter.mp hz).2]
    _ = f y := by
      rw [← sum_mul]
      exact (congrArg (· * f y) hw).trans (one_mul _)

private lemma iid_split (ha : ∀ i, a i = c i * p (s i)) (n : ℕ) (z : Fin n → Z) :
    iid a n z = iid c n z * iid p n (s ∘ z) := by
  simp only [iid, ha, prod_mul_distrib, Function.comp_apply]

theorem v_split (h0 : ∀ i, 0 ≤ c i) (hc : ∀ y, mass s c y = 1)
    (ha : ∀ i, a i = c i * p (s i)) (hb : ∀ i, b i = c i * q (s i)) (n : ℕ) :
    v a b n = v p q n := by
  unfold v tv
  rw [← sum_split hc n (fun y => max (iid p n y - iid q n y) 0)]
  refine sum_congr rfl fun z _ => ?_
  have hz : 0 ≤ iid c n z := prod_nonneg fun _ _ => h0 _
  rw [iid_split ha, iid_split hb, mul_max_of_nonneg _ _ hz, mul_zero, mul_sub]

private lemma peak_scale {I : Type} [Fintype I] [Nonempty I] {w : ℝ} (hw : 0 ≤ w)
    (f : I → ℝ) : peak (fun i => w * f i) = w * peak f := by
  unfold peak
  apply le_antisymm
  · exact sup'_le _ _ fun i hi => mul_le_mul_of_nonneg_left (le_sup' f hi) hw
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' univ_nonempty f
    rw [he]
    exact le_sup' (fun j => w * f j) hi

/-- The factor of the refined word is independent of the candidate switch time.
This proof concerns the actual maximum over all switch times. -/
theorem R_split (h0 : ∀ i, 0 ≤ c i) (hc : ∀ y, mass s c y = 1)
    (ha : ∀ i, a i = c i * p (s i)) (hb : ∀ i, b i = c i * q (s i)) (n : ℕ) :
    R a b n = R p q n := by
  unfold R
  rw [← sum_split hc n (fun y => peak fun k : Fin (n+1) => law p q n k.val y)]
  refine sum_congr rfl fun z _ => ?_
  have hz : 0 ≤ iid c n z := prod_nonneg fun _ _ => h0 _
  rw [← peak_scale hz]
  apply congrArg peak
  funext k
  rw [law, iid, law, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [ha, hb, Function.comp_apply, mul_ite]

end Splitting

section Flip

/-- Each grouped symbol uses the same conditional weights in both rows. -/
theorem flip_split (ha : Prob a) (hb : Prob b) (hd : tv a b = d) (hd0 : 0 < d)
    (hr : Refines a b d) :
    (∀ y, mass (positive a b) (fun i => a i + b i) y = 1) ∧
    (∀ i, a i = (a i + b i) * bern ((1+d)/2) (positive a b i)) ∧
    (∀ i, b i = (a i + b i) * bern ((1-d)/2) (positive a b i)) := by
  let c := fun i => a i + b i
  let s := positive a b
  have ht : mass s c true = 1 := by
    apply mul_left_cancel₀ hd0.ne'
    rw [mul_one, mass, mul_sum]
    calc
      _ = ∑ i ∈ univ.filter (fun i => s i = true), (a i - b i) := by
        refine sum_congr rfl fun i hi => ?_
        have hp : b i < a i := of_decide_eq_true (mem_filter.mp hi).2
        exact (hr i).symm.trans (abs_of_nonneg (sub_nonneg.mpr hp.le))
      _ = d := (sum_positive a b).trans hd
  constructor
  · have hsum := mass_total s c
    rw [Fintype.sum_bool, ht] at hsum
    have htot : ∑ i, c i = 1 + 1 := by
      dsimp only [c]
      rw [sum_add_distrib, ha.total, hb.total]
    change ∀ y, mass s c y = 1
    rintro (_ | _)
    · linarith only [hsum, htot]
    · exact ht
  · have both (i : Z) :
        a i = (a i + b i) * bern ((1+d)/2) (positive a b i) ∧
        b i = (a i + b i) * bern ((1-d)/2) (positive a b i) := by
      have hi := hr i
      by_cases h : b i < a i
      · rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at hi
        simp [positive, h, bern]
        constructor <;> linarith only [hi]
      · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))] at hi
        simp [positive, h, bern]
        constructor <;> linarith only [hi]
    exact ⟨fun i => (both i).1, fun i => (both i).2⟩

theorem v_eq_fv (ha : Prob a) (hb : Prob b) (hd : tv a b = d) (hd0 : 0 < d)
    (hr : Refines a b d) (n : ℕ) : v a b n = fv d n := by
  obtain ⟨hc, ea, eb⟩ := flip_split ha hb hd hd0 hr
  exact v_split (fun i => add_nonneg (ha.nn i) (hb.nn i)) hc ea eb n

theorem R_eq_fr (ha : Prob a) (hb : Prob b) (hd : tv a b = d) (hd0 : 0 < d)
    (hr : Refines a b d) (n : ℕ) : R a b n = fr d n := by
  obtain ⟨hc, ea, eb⟩ := flip_split ha hb hd hd0 hr
  exact R_split (fun i => add_nonneg (ha.nn i) (hb.nn i)) hc ea eb n

theorem fv_two (hd0 : 0 ≤ d) : fv d 2 = d := by
  let p := (1+d)/2
  let q := (1-d)/2
  have hp : 1 - p = q := by dsimp only [p, q]; ring
  have hq : 1 - q = p := by dsimp only [p, q]; ring
  have hpp : p * p - q * q = d := by dsimp only [p, q]; ring
  have hqq : q * q - p * p = -d := by linarith only [hpp]
  change v (bern p) (bern q) 2 = d
  rw [two_sum]
  simp only [Fintype.sum_bool, rowPayoff, bern, Bool.false_eq_true, if_true, if_false,
    hp, hq, hpp, hqq, mul_comm q p, sub_self, max_self, max_eq_left hd0,
    max_eq_right (neg_nonpos.mpr hd0), add_zero, zero_add]

theorem v_two_eq_iff_refines (ha : Prob a) (hb : Prob b) (hd : tv a b = d)
    (hd0 : 0 < d) : v a b 2 = d ↔ Refines a b d :=
  ⟨refines_of_v_two ha hb hd hd0, fun hr => (v_eq_fv ha hb hd hd0 hr 2).trans
    (fv_two hd0.le)⟩

end Flip

section Erasure

theorem sum_iid (a : Z → ℝ) (n : ℕ) : ∑ z, iid a n z = (∑ i, a i) ^ n := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (i : Z) => a i)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  exact h.symm

theorem prob_iid (ha : Prob a) (n : ℕ) : Prob (iid a n) := by
  refine ⟨fun _ => prod_nonneg fun _ _ => ha.nn _, ?_⟩
  rw [sum_iid, ha.total, one_pow]

theorem overlap (ha : Prob a) (b : Z → ℝ) :
    ∑ i, min (a i) (b i) = 1 - tv a b := by
  have h : tv a b = ∑ i, (a i - min (a i) (b i)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← max_sub_sub_left, sub_self, max_comm]
  rw [h, sum_sub_distrib, ha.total, sub_sub_cancel]

private lemma overlap_le (ha : Prob a) (hb : Prob b) (n : ℕ) (z : Fin n → Z) :
    iid (fun i => min (a i) (b i)) n z ≤ min (iid a n z) (iid b n z) := by
  have h (j : Fin n) (_ : j ∈ univ) : 0 ≤ min (a (z j)) (b (z j)) :=
    le_min (ha.nn _) (hb.nn _)
  exact le_min (prod_le_prod h fun _ _ => min_le_left _ _)
    (prod_le_prod h fun _ _ => min_le_right _ _)

/-- Independent erasures give the greatest possible variation at every length. -/
theorem v_le_erasure (ha : Prob a) (hb : Prob b) (hd : tv a b = d) (n : ℕ) :
    v a b n ≤ 1 - (1-d)^n := by
  have h := sum_le_sum (s := univ) (fun z _ => overlap_le ha hb n z)
  rw [sum_iid, overlap ha, hd, overlap (prob_iid ha n)] at h
  exact le_sub_comm.mp h

/-- No cancellation between words is possible in the overlap bound. -/
theorem v_eq_erasure_iff_words (ha : Prob a) (hb : Prob b) (hd : tv a b = d) (n : ℕ) :
    v a b n = 1 - (1-d)^n ↔
      ∀ z, iid (fun i => min (a i) (b i)) n z = min (iid a n z) (iid b n z) := by
  have h := sum_eq_sum_iff_of_le (s := univ) (fun z _ => overlap_le ha hb n z)
  rw [sum_iid, overlap ha, hd, overlap (prob_iid ha n)] at h
  simp only [mem_univ, forall_true_left] at h
  rw [← h, v]
  constructor <;> intro he <;> linarith only [he]

private lemma overlap_ordered (ha : Prob a) (hb : Prob b)
    (ho : ∀ i, 0 < a i → 0 < b i → a i ≤ b i) (n : ℕ) (z : Fin n → Z) :
    iid (fun i => min (a i) (b i)) n z = min (iid a n z) (iid b n z) := by
  by_cases hz : ∃ j, b (z j) = 0
  · obtain ⟨j, hj⟩ := hz
    have he : iid b n z = 0 := prod_eq_zero (mem_univ j) hj
    refine le_antisymm (overlap_le ha hb n z) ?_
    rw [he]
    exact (min_le_right _ _).trans (prod_nonneg fun _ _ => le_min (ha.nn _) (hb.nn _))
  · have h (j : Fin n) : a (z j) ≤ b (z j) := by
      have hp := lt_of_le_of_ne (hb.nn (z j)) (Ne.symm (not_exists.mp hz j))
      rcases lt_or_eq_of_le (ha.nn (z j)) with hpos | hzero
      · exact ho _ hpos hp
      · exact hzero.ge.trans hp.le
    rw [min_eq_left (show iid a n z ≤ iid b n z from
      prod_le_prod (fun _ _ => ha.nn _) (fun j _ => h j))]
    exact prod_congr rfl fun j _ => min_eq_left (h j)

theorem v_eq_erasure_of_ordered (ha : Prob a) (hb : Prob b) (hd : tv a b = d)
    (ho : OrderedSupport a b) (n : ℕ) : v a b n = 1 - (1-d)^n := by
  rw [v_eq_erasure_iff_words ha hb hd]
  intro z
  rcases ho with h | h
  · exact overlap_ordered ha hb h n z
  · simpa only [min_comm] using
      overlap_ordered hb ha (fun i hbi hai => h i hai hbi) n z

/-- Opposite strict inequalities on the common positive support give a single
strict witness at every length at least two. -/
theorem v_eq_erasure_iff_ordered (ha : Prob a) (hb : Prob b) (hd : tv a b = d)
    {n : ℕ} (hn : 2 ≤ n) : v a b n = 1 - (1-d)^n ↔ OrderedSupport a b := by
  refine ⟨fun he => ?_, fun ho => v_eq_erasure_of_ordered ha hb hd ho n⟩
  by_contra h
  simp only [OrderedSupport, not_or, not_forall, _root_.not_imp, not_le] at h
  obtain ⟨⟨i, hai, hbi, hi⟩, ⟨j, haj, hbj, hj⟩⟩ := h
  let k₀ : Fin n := ⟨0, lt_trans Nat.zero_lt_one hn⟩
  let k₁ : Fin n := ⟨1, hn⟩
  let z : Fin n → Z := fun k => if k.val = 0 then i else j
  have hpos (k : Fin n) (_ : k ∈ univ) : 0 < min (a (z k)) (b (z k)) := by
    dsimp only [z]
    split
    · exact lt_min hai hbi
    · exact lt_min haj hbj
  have hlt : iid (fun x => min (a x) (b x)) n z < min (iid a n z) (iid b n z) := by
    apply lt_min
    · refine prod_lt_prod hpos (fun _ _ => min_le_left _ _) ⟨k₀, mem_univ _, ?_⟩
      exact (min_le_right (a i) (b i)).trans_lt hi
    · refine prod_lt_prod hpos (fun _ _ => min_le_right _ _) ⟨k₁, mem_univ _, ?_⟩
      exact (min_le_left (a j) (b j)).trans_lt hj
  exact hlt.ne ((v_eq_erasure_iff_words ha hb hd n).mp he z)

theorem v_two_eq_erasure_iff (ha : Prob a) (hb : Prob b) (hd : tv a b = d) :
    v a b 2 = 1 - (1-d)^2 ↔ OrderedSupport a b :=
  v_eq_erasure_iff_ordered ha hb hd le_rfl

theorem ordered_iff_all (ha : Prob a) (hb : Prob b) (hd : tv a b = d) :
    OrderedSupport a b ↔ ∀ n, v a b n = 1 - (1-d)^n :=
  ⟨v_eq_erasure_of_ordered ha hb hd, fun h => (v_two_eq_erasure_iff ha hb hd).mp (h 2)⟩

/-- The shared output is none. With probability d the output discloses the flag. -/
def erasure (d : ℝ) (flag : Bool) : Option Bool → ℝ
  | none => 1 - d
  | some x => if flag = x then d else 0

theorem prob_erasure (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (flag : Bool) :
    Prob (erasure d flag) := by
  constructor
  · rintro (_ | x)
    · exact sub_nonneg.mpr hd1
    · simp only [erasure]
      split
      · exact hd0
      · exact le_rfl
  · rw [Fintype.sum_option]
    simp [erasure]

theorem v_erasure (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ) :
    v (erasure d true) (erasure d false) n = 1 - (1-d)^n := by
  have hgap : tv (erasure d true) (erasure d false) = d := by
    simp [tv, Fintype.sum_option, Fintype.sum_bool, erasure, max_eq_left hd0,
      max_eq_right (neg_nonpos.mpr hd0)]
  apply v_eq_erasure_of_ordered (prob_erasure hd0 hd1 true)
    (prob_erasure hd0 hd1 false) hgap _ n
  left
  rintro (_ | (_ | _)) <;> simp [erasure]

/-- Sharpness does not force agreement on the common positive support.
Only the first row has a private symbol in this example. -/
theorem one_sided (hd0 : 0 < d) (hd1 : d < 1) :
    Prob (bern d) ∧ Prob (bern 0) ∧ tv (bern d) (bern 0) = d ∧
    0 < bern d false ∧ bern d false < bern 0 false ∧
    ∀ n, v (bern d) (bern 0) n = 1 - (1-d)^n := by
  have hp (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : Prob (bern x) := by
    constructor
    · rintro (_ | _)
      · exact sub_nonneg.mpr h₁
      · exact h₀
    · simp [Fintype.sum_bool, bern]
  have ha := hp d hd0.le hd1.le
  have hb := hp 0 le_rfl zero_le_one
  have he : tv (bern d) (bern 0) = d := by
    simp [tv, Fintype.sum_bool, bern, max_eq_left hd0.le, max_eq_right (neg_nonpos.mpr hd0.le)]
  refine ⟨ha, hb, he, sub_pos.mpr hd1, sub_lt_sub_left hd0 1, ?_⟩
  apply v_eq_erasure_of_ordered ha hb he
  left
  rintro (_ | _) <;> simp [bern, hd0.le]

end Erasure

/- Audit every public theorem, including the two concrete devices. -/
#print axioms mass_total
#print axioms prob_mass
#print axioms tv_mass_le
#print axioms iid_mass
#print axioms v_mass_le
#print axioms positive_gap
#print axioms positive_grouping
#print axioms v_one
#print axioms v_two_ge
#print axioms refines_of_v_two
#print axioms v_split
#print axioms R_split
#print axioms flip_split
#print axioms v_eq_fv
#print axioms R_eq_fr
#print axioms fv_two
#print axioms v_two_eq_iff_refines
#print axioms sum_iid
#print axioms prob_iid
#print axioms overlap
#print axioms v_le_erasure
#print axioms v_eq_erasure_iff_words
#print axioms v_eq_erasure_of_ordered
#print axioms v_eq_erasure_iff_ordered
#print axioms v_two_eq_erasure_iff
#print axioms ordered_iff_all
#print axioms prob_erasure
#print axioms v_erasure
#print axioms one_sided

end Switch.Repeat.Equality
