import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Appendix G, Theorem 2

All integrals use Lebesgue measure on the open positive half-line.
The proofs concern a fixed answer, with any finite number of active rival pages.

* row_test relates (5) to every alternating coefficient of (1).
* masked_failure tests an incorrect choice of the final set.
* corner_test relates (10) to every coefficient at every permitted reference.
  Its finite-difference argument is independent of the reader construction.
-/

open MeasureTheory Finset Real
open scoped BigOperators
noncomputable section
namespace LastTest

variable {w l W V a : ℝ}

/-- Compare at the crossing. The multiplier need not be integrable or bounded. -/
theorem compare_at_crossing {f g q : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0))
    (ha : 0 < a)
    (hleft : ∀ t, 0 < t → t ≤ a → 0 ≤ f t)
    (hright : ∀ t, a ≤ t → f t ≤ 0)
    (hq : AntitoneOn q (Set.Ioi 0))
    (heq : ∀ t, 0 < t → g t = f t * q t) :
    q a * (∫ t in Set.Ioi 0, f t) ≤ ∫ t in Set.Ioi 0, g t := by
  rw [← integral_mul_left]
  apply setIntegral_mono_on (hf.integrable.const_mul _) hg measurableSet_Ioi
  intro t ht
  rw [heq t ht, mul_comm]
  rcases le_total t a with h | h
  · exact mul_le_mul_of_nonneg_left (hq ht ha h) (hleft t ht h)
  · exact mul_le_mul_of_nonpos_left (hq ha ht h) (hright t h)

def decay (W t : ℝ) := exp (-(W * t))

theorem decay_pos (W t : ℝ) : 0 < decay W t := exp_pos _

theorem decay_le_one (hW : 0 ≤ W) {t : ℝ} (ht : 0 ≤ t) : decay W t ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hW ht))

theorem decay_integral (hW : 0 < W) : (∫ t in Set.Ioi 0, decay W t) = W⁻¹ := by
  simpa only [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one, decay]
    using integral_comp_mul_left_Ioi (fun x : ℝ => exp (-x)) 0 hW

theorem decay_integrable (hW : 0 < W) : IntegrableOn (decay W) (Set.Ioi 0) := by
  by_contra hn
  exact (inv_pos.mpr hW).ne' ((decay_integral hW).symm.trans (integral_undef hn))

def signal (w l W V t : ℝ) := w * decay W t - l * decay V t

def crossing (w l W V : ℝ) := log (w / l) / (W - V)

theorem signal_nonneg (hl : 0 < l) (hw : l ≤ w) (hv : W ≤ V)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ signal w l W V t := by
  apply sub_nonneg.mpr
  exact mul_le_mul hw (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hv ht)))
    (decay_pos _ _).le (hl.le.trans hw)

/-- The root and both strict signs, including uniqueness on the whole real line. -/
theorem signal_crossing (hl : 0 < l) (hw : l < w) (hv : V < W) :
    0 < crossing w l W V ∧ ∀ t,
      (0 < signal w l W V t ↔ t < crossing w l W V) ∧
      (signal w l W V t = 0 ↔ t = crossing w l W V) ∧
      (signal w l W V t < 0 ↔ crossing w l W V < t) := by
  have hd := sub_pos.mpr hv
  have hwl := div_pos (hl.trans hw) hl
  refine ⟨div_pos (log_pos ((one_lt_div hl).mpr hw)) hd, fun t => ?_⟩
  have factor : signal w l W V t =
      l * decay W t * (exp (log (w / l)) - exp (t * (W - V))) := by
    rw [exp_log hwl, mul_sub, show l * decay W t * (w / l) = w * decay W t by
      rw [mul_comm l, mul_assoc, mul_div_cancel₀ _ hl.ne', mul_comm]]
    unfold signal decay
    rw [mul_assoc l, ← exp_add, show -(W * t) + t * (W - V) = -(V * t) by ring]
  have hp := mul_pos hl (decay_pos W t)
  rw [factor, crossing]
  exact ⟨by rw [mul_pos_iff_of_pos_left hp, sub_pos, exp_lt_exp, lt_div_iff hd],
    by rw [mul_eq_zero, or_iff_right hp.ne', sub_eq_zero, exp_injective.eq_iff,
      eq_div_iff hd.ne', eq_comm],
    by rw [← mul_zero (l * decay W t), mul_lt_mul_left hp, sub_neg, exp_lt_exp, div_lt_iff hd]⟩

variable {ι : Type*} [DecidableEq ι] {r : ι → ℝ} {R T : Finset ι}

/-- The two parts of the rival kernel are kept separate, including when empty. -/
def gaps (r : ι → ℝ) (T : Finset ι) (t : ℝ) := ∏ p ∈ T, (1 - decay (r p) t)

def survival (r : ι → ℝ) (T : Finset ι) (t : ℝ) := ∏ p ∈ T, decay (r p) t

def kernel (r : ι → ℝ) (R T : Finset ι) (t : ℝ) :=
  gaps r T t * survival r (R \ T) t

theorem kernel_full (r : ι → ℝ) (R : Finset ι) : kernel r R R = gaps r R := by
  funext t
  simp [kernel, survival]

theorem gap_pos (ha : 0 < a) {t : ℝ} (ht : 0 < t) : 0 < 1 - decay a t :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha ht)))

theorem gaps_pos (hr : ∀ p ∈ R, 0 < r p) {t : ℝ} (ht : 0 < t) :
    0 < gaps r R t := prod_pos fun p hp => gap_pos (hr p hp) ht

theorem kernel_pos (hr : ∀ p ∈ R, 0 < r p) (hT : T ⊆ R) {t : ℝ} (ht : 0 < t) :
    0 < kernel r R T t :=
  mul_pos (gaps_pos (fun p hp => hr p (hT hp)) ht) (prod_pos fun _ _ => decay_pos _ _)

theorem kernel_le_one (hr : ∀ p ∈ R, 0 < r p) (hT : T ⊆ R) {t : ℝ} (ht : 0 < t) :
    kernel r R T t ≤ 1 := by
  have hg : gaps r T t ≤ 1 := prod_le_one (fun p hp => (gap_pos (hr p (hT hp)) ht).le)
    (fun _ _ => sub_le_self _ (decay_pos _ _).le)
  have hs : survival r (R \ T) t ≤ 1 := prod_le_one (fun _ _ => (decay_pos _ _).le)
    (fun p hp => decay_le_one (hr p (mem_sdiff.mp hp).1).le ht.le)
  exact (mul_le_mul hg hs (prod_pos (fun _ _ => decay_pos _ _)).le zero_le_one).trans_eq
    (one_mul _)

theorem weighted_integrable (hW : 0 < W) (w : ℝ)
    (hr : ∀ p ∈ R, 0 < r p) (hT : T ⊆ R) :
    IntegrableOn (fun t => w * decay W t * kernel r R T t) (Set.Ioi 0) := by
  have h : IntegrableOn (fun t => decay W t * kernel r R T t) (Set.Ioi 0) := by
    apply (decay_integrable hW).integrable.mono'
    · apply Continuous.aestronglyMeasurable
      unfold kernel gaps survival decay
      fun_prop
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (decay_pos W t) (kernel_pos hr hT ht))]
    exact mul_le_of_le_one_right (decay_pos W t).le (kernel_le_one hr hT ht)
  simpa only [mul_assoc] using h.integrable.const_mul w

theorem signed_integrable (w l : ℝ) (hW : 0 < W) (hV : 0 < V)
    (hr : ∀ p ∈ R, 0 < r p) (hT : T ⊆ R) :
    IntegrableOn (fun t => signal w l W V t * kernel r R T t) (Set.Ioi 0) := by
  simp only [signal, sub_mul]
  exact (weighted_integrable hW w hr hT).sub (weighted_integrable hV l hr hT)

/-- The factor is singular at zero. No ratio at the endpoint is used. -/
def missing (r : ι → ℝ) (S : Finset ι) (t : ℝ) :=
  ∏ p ∈ S, 1 / (exp (r p * t) - 1)

theorem missing_pos (hr : ∀ p ∈ R, 0 < r p) {t : ℝ} (ht : 0 < t) :
    0 < missing r R t := prod_pos fun p hp =>
  one_div_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (hr p hp) ht)))

theorem missing_antitone (hr : ∀ p ∈ R, 0 < r p) :
    AntitoneOn (missing r R) (Set.Ioi 0) := by
  intro x hx y hy hxy
  apply prod_le_prod
  · exact fun p hp => (one_div_pos.mpr
      (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (hr p hp) hy)))).le
  intro p hp
  exact one_div_le_one_div_of_le (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (hr p hp) hx)))
    (sub_le_sub_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy (hr p hp).le)) _)

theorem kernel_factor (hr : ∀ p ∈ R, 0 < r p) (hT : T ⊆ R) {t : ℝ} (ht : 0 < t) :
    kernel r R T t = gaps r R t * missing r (R \ T) t := by
  have h : survival r (R \ T) t = gaps r (R \ T) t * missing r (R \ T) t := by
    unfold survival gaps missing
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hpos := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (hr p (mem_sdiff.mp hp).1) ht))
    rw [← mul_div_assoc, mul_one, eq_div_iff hpos.ne', mul_sub, mul_one]
    unfold decay
    rw [← exp_add, neg_add_self, exp_zero]
  rw [kernel, h, ← mul_assoc, mul_comm (gaps r T t)]
  unfold gaps
  rw [prod_sdiff hT]

theorem kernel_ratio (hr : ∀ p ∈ R, 0 < r p) (hT : T ⊆ R) {t : ℝ} (ht : 0 < t) :
    kernel r R T t / kernel r R R t = missing r (R \ T) t := by
  rw [kernel_full, div_eq_iff (gaps_pos hr ht).ne', mul_comm, kernel_factor hr hT ht]

/-- A quantitative bound even when the integral being tested is negative. -/
theorem subset_bound (hl : 0 < l) (hw : l < w) (hv : V < W) (hV : 0 < V)
    (hr : ∀ p ∈ R, 0 < r p) (hT : T ⊆ R) :
    missing r (R \ T) (crossing w l W V) *
      (∫ t in Set.Ioi 0, signal w l W V t * gaps r R t) ≤
      ∫ t in Set.Ioi 0, signal w l W V t * kernel r R T t := by
  obtain ⟨ha, hs⟩ := signal_crossing hl hw hv
  have hi := signed_integrable w l (hV.trans hv) hV hr (Subset.refl R)
  rw [kernel_full] at hi
  refine compare_at_crossing hi (signed_integrable w l (hV.trans hv) hV hr hT) ha
    ?_ ?_ (missing_antitone (fun p hp => hr p (mem_sdiff.mp hp).1)) ?_
  · intro t ht ht'
    exact mul_nonneg (le_of_not_gt (mt (hs t).2.2.mp (not_lt.mpr ht'))) (gaps_pos hr ht).le
  · intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt (mt (hs t).1.mp (not_lt.mpr ht)))
      (gaps_pos hr (ha.trans_le ht)).le
  · intro t ht
    rw [kernel_factor hr hT ht, mul_assoc]

/-- In (4) the same-page rival slack is nonnegative. This also covers equal weights. -/
theorem subset_test (hl : 0 < l) (hw : l ≤ w) (hW : w ≤ W)
    (hv : W - (w - l) ≤ V) (hr : ∀ p ∈ R, 0 < r p) :
    (0 ≤ ∫ t in Set.Ioi 0, signal w l W V t * gaps r R t) ↔
    ∀ T ⊆ R, 0 ≤ ∫ t in Set.Ioi 0, signal w l W V t * kernel r R T t := by
  constructor
  · intro h T hT
    rcases le_or_lt W V with hle | hlt
    · exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (signal_nonneg hl hw hle (Set.mem_Ioi.mp ht).le) (kernel_pos hr hT ht).le
    have hstrict : l < w := by linarith
    have hV : 0 < V := by linarith
    have hp : 0 < missing r (R \ T) (crossing w l W V) :=
      missing_pos (fun p hp => hr p (mem_sdiff.mp hp).1) (signal_crossing hl hstrict hlt).1
    exact (mul_nonneg hp.le h).trans (subset_bound hl hstrict hlt hV hr hT)
  · intro h
    simpa only [kernel_full] using h R (Subset.refl R)

section Coefficients

/-- The rational value before using the Laplace integral. -/
def price (w W : ℝ) (r : ι → ℝ) (R A : Finset ι) :=
  w / (W + ∑ p ∈ R \ A, r p)

def envelope (g : ι) (w l W V : ℝ) (r : ι → ℝ) (R A : Finset ι) :=
  if g ∈ A then price w W r R A else price l V r R A

/-- The literal alternating sum in (3), with the same exponents as PageFlow.mob. -/
def coefficient (b : Finset ι → ℝ) (S : Finset ι) :=
  ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * b A

theorem decay_survival (W : ℝ) (r : ι → ℝ) (S : Finset ι) (t : ℝ) :
    decay W t * survival r S t = decay (W + ∑ p ∈ S, r p) t := by
  unfold survival decay
  rw [← exp_sum, ← exp_add, sum_neg_distrib, ← sum_mul, add_mul, neg_add]

/-- Equation (6) for either choice of the distinguished page. -/
theorem price_integral (w : ℝ) (hW : 0 < W) (hr : ∀ p ∈ R, 0 < r p) (A : Finset ι) :
    IntegrableOn (fun t => w * decay W t * survival r (R \ A) t) (Set.Ioi 0) ∧
    price w W r R A = ∫ t in Set.Ioi 0, w * decay W t * survival r (R \ A) t := by
  have hq : 0 < W + ∑ p ∈ R \ A, r p :=
    add_pos_of_pos_of_nonneg hW (sum_nonneg fun p hp => (hr p (mem_sdiff.mp hp).1).le)
  simp only [mul_assoc, decay_survival]
  refine ⟨(decay_integrable hq).integrable.const_mul w, ?_⟩
  rw [integral_mul_left, decay_integral hq, price, div_eq_mul_inv]

/-- Only pages in R can change the survival factor. Off R the multiplier is one. -/
private theorem split_survival (r : ι → ℝ) (R : Finset ι) {A : Finset ι} (hA : A ⊆ T)
    (t : ℝ) :
    survival r (R \ A) t = survival r (R \ T) t *
      ∏ p ∈ T \ A, if p ∈ R then decay (r p) t else 1 := by
  have hs : R \ T ⊆ R \ A := sdiff_subset_sdiff (Subset.refl R) hA
  have he : (R \ A) \ (R \ T) = (T \ A).filter (· ∈ R) := by
    ext p
    simp only [mem_filter, mem_sdiff]
    tauto
  unfold survival
  rw [← prod_filter, ← he, mul_comm, prod_sdiff hs]

/-- Expand before integrating. An inactive page gives a zero product factor. -/
theorem alternating_survival (r : ι → ℝ) (R T : Finset ι) (t : ℝ) :
    (∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) * survival r (R \ A) t) =
    if T ⊆ R then kernel r R T t else 0 := by
  let z := fun p => if p ∈ R then decay (r p) t else 1
  calc
    _ = (∏ p ∈ T, (1 + (-1) * z p)) * survival r (R \ T) t := by
      rw [prod_add (fun _ => (1 : ℝ)) (fun p => (-1) * z p), sum_mul]
      refine sum_congr rfl fun A h => ?_
      have hA := mem_powerset.mp h
      rw [prod_const_one, one_mul, prod_mul_distrib, prod_const, card_sdiff hA,
        split_survival r R hA, mul_assoc, mul_comm (survival r (R \ T) t)]
    _ = _ := by
      split
      next hT =>
        unfold kernel gaps
        congr 1
        exact prod_congr rfl fun p hp => by simp [z, hT hp, sub_eq_add_neg]
      next hT =>
        obtain ⟨p, hp, hpr⟩ := not_subset.mp hT
        rw [prod_eq_zero hp (by simp [z, hpr]), zero_mul]

theorem price_coefficient (w : ℝ) (hW : 0 < W) (hr : ∀ p ∈ R, 0 < r p) (T : Finset ι) :
    coefficient (price w W r R) T =
      if T ⊆ R then ∫ t in Set.Ioi 0, w * decay W t * kernel r R T t else 0 := by
  let F := fun (A : Finset ι) (t : ℝ) =>
    (-1 : ℝ) ^ (T.card - A.card) * (w * decay W t * survival r (R \ A) t)
  have hF : ∀ A ∈ T.powerset, IntegrableOn (F A) (Set.Ioi 0) :=
    fun A _ => (price_integral w hW hr A).1.integrable.const_mul _
  calc
    _ = ∑ A ∈ T.powerset, ∫ t in Set.Ioi 0, F A t := by
      refine sum_congr rfl fun A _ => ?_
      dsimp only [F]
      rw [integral_mul_left, (price_integral w hW hr A).2]
    _ = ∫ t in Set.Ioi 0, w * decay W t *
        (if T ⊆ R then kernel r R T t else 0) := by
      rw [← integral_finset_sum T.powerset (f := F) hF]
      apply setIntegral_congr measurableSet_Ioi
      intro t _
      dsimp only
      rw [← alternating_survival, mul_sum]
      exact sum_congr rfl fun A _ => mul_left_comm _ _ _
    _ = _ := by by_cases h : T ⊆ R <;> simp [h]

variable {g : ι}

/-- The coefficient for a set omitting the distinguished page. -/
theorem without_page (w W l : ℝ) (hV : 0 < V) (hr : ∀ p ∈ R, 0 < r p)
    (hg : g ∉ T) :
    coefficient (envelope g w l W V r R) T =
      if T ⊆ R then ∫ t in Set.Ioi 0, l * decay V t * kernel r R T t else 0 := by
  rw [← price_coefficient l hV hr]
  refine sum_congr rfl fun A hA => ?_
  have h : g ∉ A := fun ha => hg (mem_powerset.mp hA ha)
  rw [envelope, if_neg h]

/-- Split the powerset according to the distinguished page.
The result also handles inactive pages in T by exact cancellation. -/
theorem with_page (w l : ℝ) (hW : 0 < W) (hV : 0 < V) (hr : ∀ p ∈ R, 0 < r p)
    (hg : g ∉ R) (ht : g ∉ T) :
    coefficient (envelope g w l W V r R) (insert g T) =
      if T ⊆ R then ∫ t in Set.Ioi 0, signal w l W V t * kernel r R T t else 0 := by
  calc
    _ = coefficient (price w W r R) T - coefficient (price l V r R) T := by
      unfold coefficient
      rw [sum_powerset_insert ht, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun A h => ?_
      have hA := mem_powerset.mp h
      have ha : g ∉ A := fun hga => ht (hA hga)
      have he : R \ insert g A = R \ A := by
        ext p
        by_cases hp : p = g
        · simp [hp, hg]
        · simp [hp]
      rw [card_insert_of_not_mem ht, card_insert_of_not_mem ha, Nat.add_sub_add_right,
        Nat.succ_sub (card_le_card hA), pow_succ, envelope, if_neg ha, envelope,
        if_pos (mem_insert_self _ _)]
      unfold price
      rw [he]
      ring
    _ = _ := by
      rw [price_coefficient w hW hr, price_coefficient l hV hr]
      split
      next h =>
        simp only [signal, sub_mul]
        rw [integral_sub (weighted_integrable hW w hr h) (weighted_integrable hV l hr h)]
      next => exact sub_self _

/-- Theorem 2 at the level of (3). The left side is exactly the single test (5). -/
theorem one_test (hl : 0 < l) (hw : l ≤ w) (hW : w ≤ W)
    (hv : W - (w - l) ≤ V) (hr : ∀ p ∈ R, 0 < r p) (hg : g ∉ R) :
    (0 ≤ ∫ t in Set.Ioi 0, signal w l W V t * gaps r R t) ↔
    ∀ S, 0 ≤ coefficient (envelope g w l W V r R) S := by
  have hW' := (hl.trans_le hw).trans_le hW
  have hV : 0 < V := by linarith
  constructor
  · intro h S
    by_cases hs : g ∈ S
    · rw [← insert_erase hs, with_page w l hW' hV hr hg (not_mem_erase _ _)]
      split
      next ht => exact (subset_test hl hw hW hv hr).mp h _ ht
      next => exact le_rfl
    rw [without_page w W l hV hr hs]
    split
    next ht =>
      exact setIntegral_nonneg measurableSet_Ioi fun t h' =>
        (mul_pos (mul_pos hl (decay_pos V t)) (kernel_pos hr ht h')).le
    next => exact le_rfl
  · intro h
    have hfull := h (insert g R)
    rwa [with_page w l hW' hV hr hg hg, if_pos (Subset.refl R), kernel_full] at hfull

end Coefficients

section Rows

variable {J : Type*} [Fintype J] [DecidableEq J] [Fintype ι]
variable {x lo u : J → ℝ} {D : Set (J → ℝ)}

/-- No assumption on combinations of additional interior points. -/
structure Domain (D : Set (J → ℝ)) (x lo u : J → ℝ) : Prop where
  positive : ∀ j, 0 < lo j
  bounds : ∀ z ∈ D, ∀ j, lo j ≤ z j ∧ z j ≤ u j
  mixed : ∀ z, (∀ j, z j = x j ∨ z j = lo j ∨ z j = u j) → z ∈ D

theorem Domain.reference (h : Domain D x lo u) (j : J) : lo j ≤ x j ∧ x j ≤ u j :=
  h.bounds x (h.mixed x fun _ => Or.inl rfl) j

def lower (D : Set (J → ℝ)) (page : J → ι) (x : J → ℝ) (i : J) (A : Finset ι) :=
  sInf {q | ∃ z ∈ D, (∀ j, page j ∈ A → z j = x j) ∧ z i / (∑ j, z j) = q}

def worst (page : J → ι) (x lo u : J → ℝ) (i : J) (A : Finset ι) (j : J) :=
  if page j ∈ A then x j else if j = i then lo j else u j

/-- Lower the free target, raise the free competitors. The table is attainable. -/
theorem lower_attained (h : Domain D x lo u) (page : J → ι) (i : J) (A : Finset ι) :
    lower D page x i A = worst page x lo u i A i / ∑ j, worst page x lo u i A j := by
  let y := worst page x lo u i A
  have hy : y ∈ D := h.mixed y fun j => by
    dsimp only [y, worst]
    split_ifs <;> simp
  have agree : ∀ j, page j ∈ A → y j = x j := fun j hj => if_pos hj
  apply IsLeast.csInf_eq
  refine ⟨⟨y, hy, agree, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, hag, rfl⟩
  have pos : ∀ v ∈ D, ∀ j, 0 < v j :=
    fun v hv j => (h.positive j).trans_le (h.bounds v hv j).1
  have total : ∀ v ∈ D, 0 < ∑ j, v j := fun v hv =>
    (pos v hv i).trans_le (single_le_sum (fun j _ => (pos v hv j).le) (mem_univ i))
  have hi : y i ≤ z i := by
    by_cases ha : page i ∈ A
    · rw [agree _ ha, hag _ ha]
    · simpa [y, worst, ha] using (h.bounds z hz i).1
  apply (div_le_div_iff (total y hy) (total z hz)).mpr
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases he : j = i
  · subst j
    exact (mul_comm _ _).le
  have hj : z j ≤ y j := by
    by_cases ha : page j ∈ A
    · rw [agree _ ha, hag _ ha]
    · simpa [y, worst, ha, he] using (h.bounds z hz j).2
  exact mul_le_mul hi hj (pos z hz j).le (pos z hz i).le

def slack (page : J → ι) (x u : J → ℝ) (p : ι) :=
  ∑ j ∈ univ.filter (fun j => page j = p), (u j - x j)

def rivals (g : ι) (r : ι → ℝ) := (univ.erase g).filter (fun p => 0 < r p)

def freeTotal (page : J → ι) (x lo u : J → ℝ) (i : J) :=
  (∑ j, x j) - (x i - lo i) +
    ∑ j ∈ (univ.filter (fun j => page j = page i)).erase i, (u j - x j)

theorem freeTotal_eq (page : J → ι) (x lo u : J → ℝ) (i : J) :
    freeTotal page x lo u i = (∑ j, x j) + slack page x u (page i) - (u i - lo i) := by
  have h : i ∈ univ.filter (fun j => page j = page i) := by simp
  unfold freeTotal slack
  rw [← sum_erase_add _ (fun j => u j - x j) h]
  ring

theorem slack_nonneg (hu : ∀ j, x j ≤ u j) (page : J → ι) (p : ι) :
    0 ≤ slack page x u p := sum_nonneg fun j _ => sub_nonneg.mpr (hu j)

/-- Split off g and discard exactly the rivals with zero slack. -/
theorem sum_free (g : ι) (hr : ∀ p, 0 ≤ r p) (A : Finset ι) :
    (∑ p, if p ∈ A then 0 else r p) =
    (∑ p ∈ rivals g r \ A, r p) + if g ∈ A then 0 else r g := by
  rw [← sum_erase_add _ _ (mem_univ g)]
  congr 1
  have he : rivals g r \ A = ((univ.erase g).filter (· ∉ A)).filter (fun p => 0 < r p) := by
    ext p
    simp [rivals, and_assoc, and_comm, and_left_comm]
  rw [he, sum_subset (filter_subset _ _) (fun p hp hn => by
    exact le_antisymm (le_of_not_gt (fun ht => hn (mem_filter.mpr ⟨hp, ht⟩))) (hr p)),
    sum_filter]
  simp only [ite_not]

theorem worst_total (hu : ∀ j, x j ≤ u j) (page : J → ι) (lo : J → ℝ)
    (i : J) (A : Finset ι) :
    (∑ j, worst page x lo u i A j) =
      (if page i ∈ A then ∑ j, x j else freeTotal page x lo u i) +
      ∑ p ∈ rivals (page i) (slack page x u) \ A, slack page x u p := by
  let δ := if page i ∈ A then 0 else u i - lo i
  have step (j : J) : worst page x lo u i A j =
      x j + (if page j ∈ A then 0 else u j - x j) - (if j = i then δ else 0) := by
    by_cases he : j = i
    · subst j
      simp only [worst, δ, if_true]
      split <;> ring
    simp [worst, he]
    split <;> ring
  have grouped : (∑ j, if page j ∈ A then 0 else u j - x j) =
      ∑ p, if p ∈ A then 0 else slack page x u p := by
    rw [← sum_fiberwise univ page]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ A
    · rw [if_pos hp]
      exact sum_eq_zero fun j hj => if_pos ((mem_filter.mp hj).2.symm ▸ hp)
    rw [if_neg hp]
    exact sum_congr rfl fun j hj => if_neg (by rwa [(mem_filter.mp hj).2])
  simp_rw [step]
  rw [sum_sub_distrib, sum_add_distrib, grouped, sum_free _ (slack_nonneg hu page),
    sum_ite_eq', if_pos (mem_univ i), freeTotal_eq]
  dsimp only [δ]
  split_ifs <;> first | contradiction | ring

/-- Derive (4) and the rational form of (6) directly from the infimum in (1). -/
theorem lower_eq_envelope (h : Domain D x lo u) (page : J → ι) (i : J) :
    lower D page x i = envelope (page i) (x i) (lo i) (∑ j, x j) (freeTotal page x lo u i)
      (slack page x u) (rivals (page i) (slack page x u)) := by
  funext A
  rw [lower_attained h, worst_total (fun j => (h.reference j).2)]
  by_cases ha : page i ∈ A <;> simp [worst, envelope, ha, price]

/-- A single integral per row for all coefficients of the true lower envelope. -/
theorem row_test (h : Domain D x lo u) (page : J → ι) (i : J) :
    (0 ≤ ∫ t in Set.Ioi 0,
      signal (x i) (lo i) (∑ j, x j) (freeTotal page x lo u i) t *
        gaps (slack page x u) (rivals (page i) (slack page x u)) t) ↔
    ∀ S, 0 ≤ coefficient (lower D page x i) S := by
  rw [lower_eq_envelope h]
  apply one_test (h.positive i) (h.reference i).1
  · exact single_le_sum (fun j _ => (h.positive j).le.trans (h.reference j).1) (mem_univ i)
  · exact le_add_of_nonneg_right (sum_nonneg fun j _ => sub_nonneg.mpr (h.reference j).2)
  · exact fun p hp => (mem_filter.mp hp).2
  · simp [rivals]

end Rows


section InactivePage

variable {b : ℝ}

/-- Evaluate (5) with one active rival and reference mass b outside the target. -/
theorem singleton_test (p : ι) (ha : 0 < r p) (hb : 0 < b) (hl : 0 < l) (hw : l < w) :
    (0 ≤ ∫ t in Set.Ioi 0, signal w l (w+b) (l+b) t * gaps r {p} t) ↔
      w*l ≤ b*(b + r p) := by
  have hr : ∀ j ∈ ({p} : Finset ι), 0 < r j := by simpa
  have term (v : ℝ) (hv : 0 < v) :
      (∫ t in Set.Ioi 0, v * decay (v+b) t * gaps r {p} t) =
        v / (v+b) - v / (v+b + r p) := by
    have h := price_coefficient v (add_pos hv hb) hr {p}
    rw [if_pos (Subset.refl _), kernel_full] at h
    rw [← h]
    rw [coefficient, show ({p} : Finset ι) = insert p ∅ by rfl,
      sum_powerset_insert (not_mem_empty p)]
    simp [price, sub_eq_add_neg, add_comm]
  have hi (v : ℝ) (hv : 0 < v) :
      IntegrableOn (fun t => v * decay (v+b) t * gaps r {p} t) (Set.Ioi 0) := by
    simpa only [kernel_full] using weighted_integrable (add_pos hv hb) v hr (Subset.refl _)
  have hw' := hl.trans hw
  simp only [signal, sub_mul]
  rw [integral_sub (hi w hw') (hi l hl), term w hw', term l hl]
  let d := (w+b) * (w+b+r p) * (l+b) * (l+b+r p)
  have hd : 0 < d := by
    dsimp only [d]
    positivity
  have eq : (w / (w+b) - w / (w+b + r p) - (l / (l+b) - l / (l+b + r p))) * d =
      r p * (w-l) * (b*(b + r p) - w*l) := by
    dsimp only [d]
    field_simp
    ring
  rw [← mul_le_mul_right hd, zero_mul, eq, ← mul_zero (r p * (w-l)),
    mul_le_mul_left (mul_pos ha (sub_pos.mpr hw)), sub_nonneg]

/-- A frozen page can mask a failed test. The coefficient on all pages is
zero while the active coefficient is strictly negative. -/
theorem masked_failure [Fintype ι] {p g z : ι} (hgp : g ≠ p) (hzg : z ≠ g) (hzp : z ≠ p)
    (ha : 0 < r p) (hb : 0 < b) (hl : 0 < l) (hw : l < w) (hbad : b*(b + r p) < w*l) :
    let f := envelope g w l (w+b) (l+b) r {p}
    coefficient f univ = 0 ∧ coefficient f (insert g {p}) < 0 := by
  have hr : ∀ j ∈ ({p} : Finset ι), 0 < r j := by simpa
  have hg : g ∉ ({p} : Finset ι) := by simpa
  have hW := add_pos (hl.trans hw) hb
  have hV := add_pos hl hb
  have hnot : ¬ univ.erase g ⊆ ({p} : Finset ι) :=
    fun h => hzp (mem_singleton.mp (h (mem_erase.mpr ⟨hzg, mem_univ _⟩)))
  constructor
  · rw [← insert_erase (mem_univ g), with_page w l hW hV hr hg (not_mem_erase _ _), if_neg hnot]
  · rw [with_page w l hW hV hr hg hg, if_pos (Subset.refl _), kernel_full]
    exact lt_of_not_ge (mt (singleton_test p ha hb hl hw).mp hbad.not_le)

end InactivePage

section Extreme

variable {b : ℝ}

/-! ## Comparing factors for the extreme table -/

/-- The derivative numerator has the same sign on both open half-lines.
Two supporting lines of exp suffice. -/
private theorem numerator_nonpos (ha : 0 < a) (hab : a ≤ b) (t : ℝ) :
    exp (a*t) * a * (exp (b*t) - 1) - (exp (a*t) - 1) * (exp (b*t) * b) ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a*t - b*t))
    (mul_pos ha (exp_pos (b*t))).le
  rw [mul_assoc a _ (exp _), ← exp_add, add_sub_cancel] at h
  have k := mul_le_mul_of_nonneg_left (add_one_le_exp (a*t))
    (mul_nonneg (sub_nonneg.mpr hab) (exp_pos (b*t)).le)
  linarith only [h, k]

def stretch (a b t : ℝ) := (exp (a*t) - 1) / (exp (b*t) - 1)

theorem stretch_antitone (ha : 0 < a) (hab : a ≤ b)
    {I : Set ℝ} (hc : Convex ℝ I) (hI : ∀ t ∈ I, t ≠ 0) :
    AntitoneOn (stretch a b) I := by
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt (stretch a b)
      ((exp (a*t) * a * (exp (b*t) - 1) - (exp (a*t) - 1) * (exp (b*t) * b)) /
        (exp (b*t) - 1)^2) t := by
    have hn : exp (b*t) - 1 ≠ 0 := sub_ne_zero.mpr fun he =>
      (mul_ne_zero (ha.trans_le hab).ne' (hI t ht)) (exp_injective (he.trans exp_zero.symm))
    have h (c : ℝ) : HasDerivAt (fun s => exp (c*s) - 1) (exp (c*t) * c) t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).const_mul c).exp.sub_const 1)
    exact (h a).div (h b) hn
  apply antitoneOn_of_deriv_nonpos hc
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (numerator_nonpos ha hab t) (sq_nonneg _)

theorem gap_ratio_monotone (ha : 0 < a) (hab : a ≤ b) :
    MonotoneOn (fun t => (1 - decay a t) / (1 - decay b t)) (Set.Ioi 0) := by
  have he (t : ℝ) : (1 - decay a t) / (1 - decay b t) = stretch a b (-t) := by
    unfold decay stretch
    rw [mul_neg, mul_neg, ← neg_sub (exp _) 1, ← neg_sub (exp _) 1, neg_div_neg_eq]
  intro x hx y hy hxy
  dsimp only
  rw [he, he]
  exact stretch_antitone ha hab (convex_Iio 0) (fun _ ht => ne_of_lt ht)
    (neg_neg_of_pos (Set.mem_Ioi.mp hy)) (neg_neg_of_pos (Set.mem_Ioi.mp hx)) (neg_le_neg hxy)

variable {u B U : ℝ} {d : ι → ℝ} {S : Finset ι}

/-- The integrand of (10) or of (11) after the whole distinguished page is raised. -/
def extreme (U u l : ℝ) (r : ι → ℝ) (R : Finset ι) (t : ℝ) :=
  decay U t * (u - l * exp ((u - l)*t)) * ∏ p ∈ R, (exp (r p * t) - 1)

theorem extreme_eq (U u l : ℝ) (r : ι → ℝ) (R : Finset ι) (t : ℝ) :
    extreme U u l r R t =
    signal u l (U - ∑ p ∈ R, r p) (U - ∑ p ∈ R, r p - (u - l)) t * gaps r R t := by
  have he : (∏ p ∈ R, (exp (r p * t) - 1)) =
      exp ((∑ p ∈ R, r p) * t) * gaps r R t := by
    unfold gaps decay
    rw [sum_mul, exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by rw [mul_sub, mul_one, ← exp_add, add_neg_self, exp_zero]
  have h (A C : ℝ) : decay A t * exp (C*t) = decay (A - C) t := by
    unfold decay
    rw [← exp_add, sub_mul, neg_sub, sub_eq_neg_add]
  unfold extreme signal
  rw [he, ← mul_assoc, mul_right_comm (decay U t), h, mul_sub, mul_comm _ u,
    ← mul_assoc _ l, mul_comm _ l, mul_assoc l, h]

theorem extreme_integrable (hl : 0 < l) (hu : l ≤ u) (hU : u ≤ U - ∑ p ∈ R, r p)
    (hr : ∀ p ∈ R, 0 < r p) : IntegrableOn (extreme U u l r R) (Set.Ioi 0) := by
  have hv : 0 < U - ∑ p ∈ R, r p - (u - l) := by linarith
  have h := signed_integrable u l ((hl.trans_le hu).trans_le hU) hv hr (Subset.refl R)
  simp_rw [kernel_full, ← extreme_eq] at h
  exact h

/-- Missing pages and smaller positive gaps are different factors. -/
def shrink (r d : ι → ℝ) (R S : Finset ι) (t : ℝ) :=
  missing d (S \ R) t * ∏ p ∈ R, stretch (r p) (d p) t

theorem shrink_order (hR : R ⊆ S) (hd : ∀ p ∈ S, 0 < d p)
    (hr : ∀ p ∈ R, 0 < r p ∧ r p ≤ d p) :
    (∀ t, 0 < t → 0 < shrink r d R S t) ∧ AntitoneOn (shrink r d R S) (Set.Ioi 0) := by
  have hmis : ∀ p ∈ S \ R, 0 < d p := fun p hp => hd p (mem_sdiff.mp hp).1
  have hp (t : ℝ) (ht : 0 < t) (p : ι) (h : p ∈ R) : 0 < stretch (r p) (d p) t :=
    div_pos (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (hr p h).1 ht)))
      (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (hd p (hR h)) ht)))
  refine ⟨fun t ht => mul_pos (missing_pos hmis ht) (prod_pos (hp t ht)), ?_⟩
  intro x hx y hy hxy
  apply mul_le_mul (missing_antitone hmis hx hy hxy) _
    (prod_pos (hp y hy)).le (missing_pos hmis hx).le
  apply prod_le_prod (fun p h => (hp y hy p h).le)
  intro p h
  exact stretch_antitone (hr p h).1 (hr p h).2 (convex_Ioi 0)
    (fun _ ht => (Set.mem_Ioi.mp ht).ne') hx hy hxy

theorem shrink_factor (U u l : ℝ) (hR : R ⊆ S) (hd : ∀ p ∈ S, 0 < d p)
    (r : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    extreme U u l r R t = extreme U u l d S t * shrink r d R S t := by
  have hn (T : Finset ι) (h : T ⊆ S) : (∏ p ∈ T, (exp (d p*t)-1)) ≠ 0 :=
    (prod_pos (fun p hp => sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (hd p (h hp)) ht)))).ne'
  unfold extreme shrink missing stretch
  rw [prod_div_distrib, prod_div_distrib, prod_const_one, ← prod_sdiff (f :=
    fun p => exp (d p*t)-1) hR, mul_assoc (decay U t * _),
    mul_mul_mul_comm _ _ (1 / _),
    mul_one_div, div_self (hn _ sdiff_subset), one_mul, mul_div_cancel₀ _ (hn _ hR)]

/-- Last comparison in the sufficiency proof for (10). No assumption on the
ratio at zero or on the sign of the smaller-gap integral. -/
theorem shrink_rivals (hl : 0 < l) (hu : l ≤ u) (hR : R ⊆ S)
    (hd : ∀ p ∈ S, 0 < d p) (hr : ∀ p ∈ R, 0 < r p ∧ r p ≤ d p)
    (hU : u ≤ U - ∑ p ∈ S, d p)
    (h : 0 ≤ ∫ t in Set.Ioi 0, extreme U u l d S t) :
    0 ≤ ∫ t in Set.Ioi 0, extreme U u l r R t := by
  rcases hu.eq_or_lt with he | hlt
  · subst u
    simp [extreme]
  have hsum : ∑ p ∈ R, r p ≤ ∑ p ∈ S, d p :=
    (sum_le_sum (fun p hp => (hr p hp).2)).trans
      (sum_le_sum_of_subset_of_nonneg hR fun p hp _ => (hd p hp).le)
  have hU' := hU.trans (sub_le_sub_left hsum U)
  have hv : U - ∑ p ∈ S, d p - (u - l) < U - ∑ p ∈ S, d p :=
    sub_lt_self _ (sub_pos.mpr hlt)
  obtain ⟨ha, hs⟩ := signal_crossing hl hlt hv
  obtain ⟨hp, hq⟩ := shrink_order hR hd hr
  refine (mul_nonneg (hp _ ha).le h).trans (compare_at_crossing
    (extreme_integrable hl hu hU hd)
    (extreme_integrable hl hu hU' fun p h' => (hr p h').1)
    ha ?_ ?_ hq (fun t ht => shrink_factor U u l hR hd r ht))
  · intro t ht ht'
    rw [extreme_eq]
    exact mul_nonneg (le_of_not_gt (mt (hs t).2.2.mp (not_lt.mpr ht'))) (gaps_pos hd ht).le
  · intro t ht
    rw [extreme_eq]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt (mt (hs t).1.mp (not_lt.mpr ht)))
      (gaps_pos hd (ha.trans_le ht)).le

/-! ## Endpoint comparison without differentiating an integral

For positive time, balance is the negative time derivative of the
exponential times the gap product. We only need its finite recurrence.
-/

def rateSum (r : ι → ℝ) (R : Finset ι) (t : ℝ) :=
  ∑ p ∈ R, r p / (exp (r p * t) - 1)

def balance (q : ℝ) (r : ι → ℝ) (R : Finset ι) (t : ℝ) :=
  decay q t * gaps r R t * (q - rateSum r R t)

theorem decay_add (a b t : ℝ) : decay (a+b) t = decay a t * decay b t := by
  unfold decay
  rw [add_mul, neg_add, exp_add]

private theorem balance_insert {p : ι} (hp : p ∉ R) (hr : 0 < r p) (q : ℝ)
    {t : ℝ} (ht : 0 < t) :
    balance q r (insert p R) t = balance q r R t - balance (q + r p) r R t := by
  have cancel : (1 - decay (r p) t) * (r p / (exp (r p * t) - 1)) = r p * decay (r p) t := by
    have hpos := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hr ht))
    rw [← mul_div_assoc, div_eq_iff hpos.ne', mul_assoc, mul_sub, mul_one]
    unfold decay
    rw [← exp_add, neg_add_self, exp_zero, mul_comm]
  unfold balance
  rw [show gaps r (insert p R) t = (1 - decay (r p) t) * gaps r R t from prod_insert hp,
    show rateSum r (insert p R) t = r p / (exp (r p * t) - 1) + rateSum r R t
      from sum_insert hp, decay_add]
  calc
    _ = decay q t * gaps r R t *
        ((1 - decay (r p) t) * (q - rateSum r R t) -
          (1 - decay (r p) t) * (r p / (exp (r p * t) - 1))) := by ring
    _ = _ := by
      rw [cancel]
      ring

/-- A telescoping identity. The empty-set term is one, independent of q. -/
theorem balance_integral {q : ℝ} (hq : 0 < q) (hr : ∀ p ∈ R, 0 < r p) :
    IntegrableOn (balance q r R) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi 0, balance q r R t) = if R = ∅ then 1 else 0 := by
  induction R using Finset.induction_on generalizing q with
  | empty =>
    have he : balance q r ∅ = fun t => q * decay q t := by
      funext t
      simp [balance, gaps, rateSum, mul_comm]
    rw [he, integral_mul_left, decay_integral hq, mul_inv_cancel hq.ne', if_pos rfl]
    exact ⟨(decay_integrable hq).integrable.const_mul q, rfl⟩
  | @insert p R hp ih =>
    have hr' : ∀ j ∈ R, 0 < r j := fun j hj => hr j (mem_insert_of_mem hj)
    have hpos := hr p (mem_insert_self _ _)
    obtain ⟨i₁, e₁⟩ := ih hq hr'
    obtain ⟨i₂, e₂⟩ := ih (add_pos hq hpos) hr'
    have he : Set.EqOn (balance q r (insert p R))
        (fun t => balance q r R t - balance (q + r p) r R t) (Set.Ioi 0) :=
      fun _ ht => balance_insert hp hpos q ht
    rw [integrableOn_congr_fun he measurableSet_Ioi, setIntegral_congr measurableSet_Ioi he,
      integral_sub i₁ i₂, e₁, e₂, sub_self, if_neg (insert_ne_empty _ _)]
    exact ⟨i₁.sub i₂, rfl⟩

def tilt (B v l : ℝ) (r : ι → ℝ) (R : Finset ι) (t : ℝ) :=
  decay (B+l) t * (1 - decay (v-l) t) * gaps r R t * (B - rateSum r R t)

/-- A finite difference in the target weight, with an exact change of integrand. -/
theorem tilt_integral (hB : 0 ≤ B) (hl : 0 < l) (hw : l ≤ w) (hr : ∀ p ∈ R, 0 < r p) :
    IntegrableOn (tilt B w l r R) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, tilt B w l r R t) =
      ∫ t in Set.Ioi 0, signal w l (B+w) (B+l) t * gaps r R t := by
  have hv := add_pos_of_nonneg_of_pos hB (hl.trans_le hw)
  have hq := add_pos_of_nonneg_of_pos hB hl
  obtain ⟨i₁, e₁⟩ := balance_integral hv hr
  obtain ⟨i₂, e₂⟩ := balance_integral hq hr
  have hi := signed_integrable w l hv hq hr (Subset.refl R)
  rw [kernel_full] at hi
  have he : tilt B w l r R = fun t =>
      signal w l (B+w) (B+l) t * gaps r R t - (balance (B+w) r R t - balance (B+l) r R t) := by
    funext t
    have he' : decay (B+w) t = decay (B+l) t * decay (w-l) t := by
      rw [← decay_add, show B + l + (w - l) = B + w by ring]
    unfold tilt signal balance
    rw [he']
    ring
  have hj : IntegrableOn (fun t => balance (B+w) r R t - balance (B+l) r R t)
      (Set.Ioi 0) := i₁.sub i₂
  rw [he, integral_sub hi hj, integral_sub i₁ i₂, e₁, e₂, sub_self, sub_zero]
  exact ⟨hi.sub (i₁.sub i₂), rfl⟩

/-- No need to locate a mode. Separate the two signs by the infimum of the
multiplier on the positive part. The identically nonpositive case allows zero. -/
theorem compare_by_sign {f g q : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0))
    (hq : ∀ t, 0 < t → 0 ≤ q t)
    (horder : ∀ x y, 0 < x → 0 < y → f x < 0 → 0 < f y → q x ≤ q y)
    (he : ∀ t, 0 < t → g t = f t * q t)
    (h : 0 ≤ ∫ t in Set.Ioi 0, f t)
    (hbound : ∀ t, 0 < t → q t ≤ 1) :
    0 ≤ ∫ t in Set.Ioi 0, g t := by
  let E := {v | v = 1 ∨ ∃ t, 0 < t ∧ 0 < f t ∧ q t = v}
  have hn : E.Nonempty := ⟨1, Or.inl rfl⟩
  have hb : ∀ v ∈ E, 0 ≤ v := by
    rintro v (rfl | ⟨t, ht, _, rfl⟩)
    · exact zero_le_one
    · exact hq t ht
  refine (mul_nonneg (le_csInf hn hb) h).trans ?_
  rw [← integral_mul_left]
  apply setIntegral_mono_on (hf.integrable.const_mul _) hg measurableSet_Ioi
  intro t ht
  rw [he t ht, mul_comm]
  rcases lt_trichotomy (f t) 0 with hneg | hz | hpos
  · apply mul_le_mul_of_nonpos_left _ hneg.le
    apply le_csInf hn
    rintro _ (rfl | ⟨s, hs, hs', rfl⟩)
    · exact hbound t ht
    · exact horder t s ht hs hneg hs'
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left
      (csInf_le ⟨0, hb⟩ (Or.inr ⟨t, ht, hpos, rfl⟩)) hpos.le

theorem rateSum_antitone (hr : ∀ p ∈ R, 0 < r p) :
    AntitoneOn (rateSum r R) (Set.Ioi 0) := by
  intro x hx y _ hxy
  apply sum_le_sum
  intro p hp
  exact div_le_div_of_nonneg_left (hr p hp).le
    (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (hr p hp) hx)))
    (sub_le_sub_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy (hr p hp).le)) _)

/-- Sufficiency of the upper endpoint. Includes B = 0 and the empty product. -/
theorem endpoint (hB : 0 ≤ B) (hl : 0 < l) (hw : l ≤ w) (hu : w ≤ u)
    (hr : ∀ p ∈ R, 0 < r p)
    (h : 0 ≤ ∫ t in Set.Ioi 0, signal u l (B+u) (B+l) t * gaps r R t) :
    0 ≤ ∫ t in Set.Ioi 0, signal w l (B+w) (B+l) t * gaps r R t := by
  rcases hw.eq_or_lt with he | hlt
  · subst w
    simp [signal]
  obtain ⟨iw, ew⟩ := tilt_integral hB hl hw hr
  obtain ⟨iu, eu⟩ := tilt_integral hB hl (hw.trans hu) hr
  rw [← ew]
  rw [← eu] at h
  let q := fun t => (1 - decay (w-l) t) / (1 - decay (u-l) t)
  have hp := sub_pos.mpr (hlt.trans_le hu)
  have pre (t : ℝ) (ht : 0 < t) :
      0 < decay (B+l) t * (1 - decay (u-l) t) * gaps r R t :=
    mul_pos (mul_pos (decay_pos _ _) (gap_pos hp ht)) (gaps_pos hr ht)
  apply compare_by_sign (q := q) iu iw _ _ _ h
  · intro t ht
    apply (div_le_one (gap_pos hp ht)).mpr
    exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (sub_le_sub_right hu l) ht.le))) _
  · exact fun t ht => (div_pos (gap_pos (sub_pos.mpr hlt) ht) (gap_pos hp ht)).le
  · intro x y hx hy hn hpos
    have he : x ≤ y := by
      by_contra! hxy
      have hx' : B < rateSum r R x := by
        by_contra! h'
        exact hn.not_le (mul_nonneg (pre x hx).le (sub_nonneg.mpr h'))
      have hy' : rateSum r R y < B := by
        by_contra! h'
        exact hpos.not_le (mul_nonpos_of_nonneg_of_nonpos (pre y hy).le (sub_nonpos.mpr h'))
      exact (hy'.trans hx').not_le (rateSum_antitone hr hy hx hxy.le)
    exact gap_ratio_monotone (sub_pos.mpr hlt) (sub_le_sub_right hu l) hx hy he
  · intro t ht
    dsimp only [tilt, q]
    rw [← mul_div_assoc, eq_div_iff (gap_pos hp ht).ne']
    ring

/-- Complete comparison from (10) to (5). Here V includes the other rows on
the distinguished page at their upper endpoints. Their slack only helps. -/
theorem from_extreme (hl : 0 < l) (hw : l ≤ w) (hu : w ≤ u) (hW : w ≤ W)
    (hv : W - (w - l) ≤ V) (hR : R ⊆ S) (hd : ∀ p ∈ S, 0 < d p)
    (hr : ∀ p ∈ R, 0 < r p ∧ r p ≤ d p)
    (hU : u ≤ U - ∑ p ∈ S, d p) (he : V = U - (∑ p ∈ R, r p) - (u-l))
    (h : 0 ≤ ∫ t in Set.Ioi 0, extreme U u l d S t) :
    0 ≤ ∫ t in Set.Ioi 0, signal w l W V t * gaps r R t := by
  have hs := shrink_rivals hl (hw.trans hu) hR hd hr hU h
  have hB : 0 ≤ V-l := by linarith
  have hV : 0 < V := by linarith
  have hp : ∀ p ∈ R, 0 < r p := fun p h' => (hr p h').1
  have hq : U - (∑ p ∈ R, r p) = V-l+u := by linarith
  have he' : extreme U u l r R = fun t => signal u l (V-l+u) (V-l+l) t * gaps r R t := by
    funext t
    rw [extreme_eq, ← he, hq, sub_add_cancel]
  rw [he'] at hs
  have hlow := endpoint hB hl hw hu hp hs
  rw [sub_add_cancel] at hlow
  have hle : W ≤ V-l+w := by linarith
  have hw' := hl.trans_le hw
  have hi (q : ℝ) (hq : 0 < q) :
      IntegrableOn (fun t => signal w l q V t * gaps r R t) (Set.Ioi 0) := by
    simpa only [kernel_full] using signed_integrable w l hq hV hp (Subset.refl R)
  refine hlow.trans (setIntegral_mono_on (hi _ (hw'.trans_le (hW.trans hle)))
    (hi _ (hw'.trans_le hW)) measurableSet_Ioi ?_)
  intro t ht
  apply mul_le_mul_of_nonneg_right _ (gaps_pos hp ht).le
  apply sub_le_sub_right
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hle (Set.mem_Ioi.mp ht).le))) hw'.le

end Extreme

section ExtremeRows

variable {J : Type*} [Fintype J] [DecidableEq J] [Fintype ι]
variable {x lo u : J → ℝ} {D : Set (J → ℝ)}

theorem total_slack (hu : ∀ j, x j ≤ u j) (page : J → ι) (i : J) :
    (∑ j, x j) + slack page x u (page i) = (∑ j, u j) -
      ∑ p ∈ rivals (page i) (slack page x u), slack page x u p := by
  have h := sum_free (page i) (slack_nonneg hu page) ∅
  simp only [not_mem_empty, if_false, sdiff_empty] at h
  have hs : (∑ p, slack page x u p) = (∑ j, u j) - ∑ j, x j := by
    unfold slack
    rw [sum_fiberwise, sum_sub_distrib]
  linarith only [hs, h]

theorem freeTotal_rivals (hu : ∀ j, x j ≤ u j) (page : J → ι) (lo : J → ℝ) (i : J) :
    freeTotal page x lo u i = (∑ j, u j) -
      (∑ p ∈ rivals (page i) (slack page x u), slack page x u p) - (u i - lo i) := by
  rw [freeTotal_eq, total_slack hu]

theorem rival_room (hlo : ∀ j, 0 < lo j) (hu : ∀ j, lo j ≤ u j) (page : J → ι) (i : J) :
    u i ≤ (∑ j, u j) - ∑ p ∈ rivals (page i) (slack page lo u), slack page lo u p := by
  rw [← total_slack hu]
  have hw : lo i ≤ ∑ j, lo j := single_le_sum (fun j _ => (hlo j).le) (mem_univ i)
  have hs : u i - lo i ≤ slack page lo u (page i) :=
    single_le_sum (fun j _ => sub_nonneg.mpr (hu j)) (by simp)
  linarith only [hw, hs]

/-- All rows on the target page at their upper endpoints, all others at their lower. -/
def corner (page : J → ι) (lo u : J → ℝ) (i j : J) :=
  if page j = page i then u j else lo j

theorem corner_eq (hu : ∀ j, lo j ≤ u j) (page : J → ι) (i : J) (t : ℝ) :
    let z := corner page lo u i
    signal (z i) (lo i) (∑ j, z j) (freeTotal page z lo u i) t *
        gaps (slack page z u) (rivals (page i) (slack page z u)) t =
      extreme (∑ j, u j) (u i) (lo i) (slack page lo u) (rivals (page i) (slack page lo u)) t := by
  intro z
  have hz : ∀ j, z j ≤ u j := fun j => by
    dsimp only [z, corner]
    split
    · exact le_rfl
    · exact hu j
  have he : z i = u i := if_pos rfl
  have h0 : slack page z u (page i) = 0 :=
    sum_eq_zero fun j hj => sub_eq_zero.mpr (if_pos (mem_filter.mp hj).2).symm
  have hsame (p : ι) (hp : p ≠ page i) : slack page z u p = slack page lo u p := by
    refine sum_congr rfl fun j hj => ?_
    have hne : page j ≠ page i := by rwa [(mem_filter.mp hj).2]
    simp [z, corner, hne]
  have hR : rivals (page i) (slack page z u) = rivals (page i) (slack page lo u) := by
    ext p
    by_cases hp : p = page i
    · simp [rivals, hp]
    · simp [rivals, hp, hsame p hp]
  have same (p : ι) (hp : p ∈ rivals (page i) (slack page lo u)) :
      slack page z u p = slack page lo u p :=
    hsame p (mem_erase.mp (mem_filter.mp hp).1).1
  have htot := total_slack hz page i
  rw [h0, add_zero, hR, sum_congr rfl same] at htot
  rw [he, freeTotal_eq, h0, add_zero, htot, hR, extreme_eq]
  congr 1
  exact prod_congr rfl fun p hp => by rw [same p hp]

/-- Sufficiency for an arbitrary legal reference. -/
theorem row_from_corner (h : Domain D x lo u) (page : J → ι) (i : J)
    (htest : 0 ≤ ∫ t in Set.Ioi 0,
      extreme (∑ j, u j) (u i) (lo i) (slack page lo u) (rivals (page i) (slack page lo u)) t) :
    ∀ S, 0 ≤ coefficient (lower D page x i) S := by
  have hle (p : ι) : slack page x u p ≤ slack page lo u p :=
    sum_le_sum fun j _ => sub_le_sub_left (h.reference j).1 _
  apply (row_test h page i).mp
  refine from_extreme (h.positive i) (h.reference i).1 (h.reference i).2 ?_ ?_ ?_ ?_ ?_
    (rival_room h.positive (fun j => (h.reference j).1.trans (h.reference j).2) page i)
    (freeTotal_rivals (fun j => (h.reference j).2) page lo i) htest
  · exact single_le_sum (fun j _ => (h.positive j).le.trans (h.reference j).1) (mem_univ i)
  · exact le_add_of_nonneg_right (sum_nonneg fun j _ => sub_nonneg.mpr (h.reference j).2)
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans_le (hle p)⟩
  · exact fun p hp => (mem_filter.mp hp).2
  · exact fun p hp => ⟨(mem_filter.mp hp).2, hle p⟩

/-- One test (10) per output is equivalent to (3) on every table.
The domain may be infinite and must allow independent endpoint replacements. -/
theorem corner_test (hne : D.Nonempty) (h : ∀ z ∈ D, Domain D z lo u) (page : J → ι) (i : J) :
    (0 ≤ ∫ t in Set.Ioi 0,
      extreme (∑ j, u j) (u i) (lo i) (slack page lo u) (rivals (page i) (slack page lo u)) t) ↔
    ∀ z ∈ D, ∀ S, 0 ≤ coefficient (lower D page z i) S := by
  refine ⟨fun ht z hz => row_from_corner (h z hz) page i ht, ?_⟩
  intro hall
  obtain ⟨x, hx⟩ := hne
  have hc : corner page lo u i ∈ D := (h x hx).mixed _ fun j => by
    unfold corner
    split <;> simp
  have hu : ∀ j, lo j ≤ u j :=
    fun j => ((h x hx).reference j).1.trans ((h x hx).reference j).2
  have ht := (row_test (h _ hc) page i).mpr (hall _ hc)
  simp_rw [← corner_eq hu page i]
  exact ht

end ExtremeRows

#print axioms compare_at_crossing
#print axioms signal_crossing
#print axioms decay_integrable
#print axioms signed_integrable
#print axioms kernel_ratio
#print axioms missing_antitone
#print axioms subset_bound
#print axioms subset_test
#print axioms price_integral
#print axioms price_coefficient
#print axioms without_page
#print axioms with_page
#print axioms one_test
#print axioms lower_eq_envelope
#print axioms row_test
#print axioms singleton_test
#print axioms masked_failure
#print axioms extreme_integrable
#print axioms stretch_antitone
#print axioms shrink_rivals
#print axioms balance_integral
#print axioms tilt_integral
#print axioms compare_by_sign
#print axioms endpoint
#print axioms from_extreme
#print axioms row_from_corner
#print axioms corner_test

end LastTest
