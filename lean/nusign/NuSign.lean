import PmSum

/-!
Exact suppression in a pair of finite sampling prices.

All measures used below are finite normalized sums. The physical hypotheses
are the simulation and implementation maps of PmSum and a numerical budget.
No dominance assumption is made on the collection of residual targets.
-/

noncomputable section
open Finset PmSum
open scoped Classical
namespace NuSign

variable {Y : Type} [Fintype Y] {ρ : Rows Y} {a : Y → ℝ}

/-! ## The law of signed posterior means -/

/-- A test integral. The theorems evaluate functionals only at `nu ρ`. -/
abbrev Law := (ℝ → ℝ) → ℝ
abbrev Profile := Law → ℝ

def delta (ρ : Rows Y) (y : Y) := ρ true y - ρ false y

def posterior (ρ : Rows Y) (y : Y) :=
  delta ρ y / (ρ true y + ρ false y)

def weight (ρ : Rows Y) (y : Y) :=
  (|delta ρ y| / 2) / variation ρ

def nu (ρ : Rows Y) : Law := fun f => ∑ y, weight ρ y * f (posterior ρ y)

/-- The fair mass times the absolute posterior is half the absolute
row difference, even when the whole column vanishes. -/
theorem fair_column (h : Valid ρ) (y : Y) :
    |delta ρ y| / 2 = (ρ true y + ρ false y) / 2 * |posterior ρ y| := by
  have ht := h.nn true y
  have hf := h.nn false y
  rcases (add_nonneg ht hf).eq_or_lt with he | he
  · have hd : delta ρ y = 0 := by unfold delta; linarith
    simp [hd, ← he]
  rw [posterior, abs_div, abs_of_pos he, div_mul_eq_mul_div, mul_div_cancel₀ _ he.ne']

/-- Absolute column differences give precisely PmSum's overlap convention. -/
theorem variation_eq (h : Valid ρ) :
    variation ρ = ∑ y, |delta ρ y| / 2 := by
  have col (y : Y) :
      |delta ρ y| / 2 = (ρ true y + ρ false y) / 2 - overlap ρ y := by
    unfold delta overlap
    rcases le_total (ρ true y) (ρ false y) with he | he
    · rw [min_eq_left he, abs_of_nonpos (sub_nonpos.mpr he)]
      ring
    · rw [min_eq_right he, abs_of_nonneg (sub_nonneg.mpr he)]
      ring
  simp_rw [col]
  rw [sum_sub_distrib, ← sum_div, sum_add_distrib, h.total, h.total]
  unfold variation rest
  ring

theorem nu_eq (h : Valid ρ) (f : ℝ → ℝ) :
    nu ρ f = (∑ y, (ρ true y + ρ false y) / 2 * |posterior ρ y| * f (posterior ρ y))
      / variation ρ := by
  rw [nu, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [weight, fair_column h, div_mul_eq_mul_div]

theorem weight_sum (h : Valid ρ) (hv : 0 < variation ρ) :
    ∑ y, weight ρ y = 1 := by
  unfold weight
  rw [← sum_div, ← variation_eq h, div_self hv.ne']

theorem posterior_bound (h : Valid ρ) (y : Y) : |posterior ρ y| ≤ 1 := by
  have ht := h.nn true y
  have hf := h.nn false y
  unfold posterior delta
  rcases (add_nonneg ht hf).eq_or_lt with he | he
  · simp [← he]
  rw [abs_div, abs_of_pos he, div_le_iff he, abs_le]
  constructor <;> linarith

theorem rest_pos (ha : Common ρ a) (hv : 0 < variation ρ) : 0 < rest a := by
  have h : ∑ y, a y ≤ ∑ y, overlap ρ y :=
    sum_le_sum fun y _ => le_min (ha.le true y) (ha.le false y)
  exact lt_of_lt_of_le hv (sub_le_sub_left h 1)

theorem delta_residual (ρ : Rows Y) (a : Y → ℝ) (y : Y) :
    delta (residual ρ a) y = delta ρ y / rest a := by
  unfold delta PmSum.residual
  ring

theorem variation_residual (h : Valid ρ) (ha : Common ρ a) (hp : 0 < rest a) :
    rest a * variation (residual ρ a) = variation ρ := by
  rw [variation_eq (h.residual ha hp), variation_eq h, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [delta_residual, abs_div, abs_of_pos hp]
  field_simp
  ring

theorem valid_residual (h : Valid ρ) (ha : Common ρ a) (hv : 0 < variation ρ) :
    Valid (residual ρ a) ∧ 0 < variation (residual ρ a) := by
  have hp := rest_pos ha hv
  refine ⟨h.residual ha hp, pos_of_mul_pos_right ?_ hp.le⟩
  rwa [variation_residual h ha hp]

theorem weight_residual (h : Valid ρ) (ha : Common ρ a) (hv : 0 < variation ρ) (y : Y) :
    weight (residual ρ a) y = weight ρ y := by
  have hp := rest_pos ha hv
  unfold weight
  rw [delta_residual, abs_div, abs_of_pos hp, ← variation_residual h ha hp,
    div_right_comm _ (rest a) 2, div_mul_eq_div_div]

/-- This also covers a column completely erased by the common leaves. -/
theorem posterior_outward (ha : Common ρ a) (hp : 0 < rest a) (y : Y) :
    ∃ k : ℝ, 1 ≤ k ∧ posterior (residual ρ a) y = k * posterior ρ y := by
  have ht := ha.le true y
  have hf := ha.le false y
  have hn := ha.nn y
  have hs : 0 ≤ ρ true y + ρ false y - 2 * a y := by linarith
  rcases hs.eq_or_lt with he | he
  · have hd : delta ρ y = 0 := by unfold delta; linarith
    exact ⟨1, le_rfl, by simp [posterior, delta_residual, hd]⟩
  have hd : 0 < ρ true y + ρ false y := by linarith
  refine ⟨(ρ true y + ρ false y) / (ρ true y + ρ false y - 2 * a y),
    (le_div_iff he).mpr (by linarith), ?_⟩
  have hsum : residual ρ a true y + residual ρ a false y =
      (ρ true y + ρ false y - 2 * a y) / rest a := by unfold PmSum.residual; ring
  rw [posterior, delta_residual, hsum, posterior]
  field_simp
  ring

/-! ## One optimizer and its conditional sampling cost -/

variable {A D F G : Menu Y} {r : Rates} {η S : ℝ} {B I : Profile}

/-- Equation (2), on informative finite rows only. -/
structure Fit (A : Menu Y) (S η : ℝ) (H : Profile) : Prop where
  feasible : ∀ ρ, Valid ρ → 0 < variation ρ → Feasible A ρ
  error : ∀ ρ, Valid ρ → 0 < variation ρ →
    |price A ρ / S - variation ρ * H (nu ρ)| ≤ η * variation ρ

def Bounded (Y : Type) [Fintype Y] (H : Profile) :=
  ∀ ρ : Rows Y, Valid ρ → 0 < variation ρ → H (nu ρ) ≤ 2

theorem Fit.bounds (fit : Fit A S η B) (h : Valid ρ) (hv : 0 < variation ρ) :
    B (nu ρ) - η ≤ price A ρ / S / variation ρ ∧
    price A ρ / S / variation ρ ≤ B (nu ρ) + η := by
  obtain ⟨hl, hu⟩ := abs_le.mp (fit.error ρ h hv)
  rw [le_div_iff hv, div_le_iff hv]
  constructor <;> linarith only [hl, hu]

/-- A strict excess forces a strictly dearer auxiliary on the residual of
a fee optimizer. The witness z is the conditional worst cost, not the
optimal residual price. -/
theorem optimizer_residual (b : Bridge A D F G r) (h : Budget r η 1)
    (ha : Feasible A ρ) (hd : ∀ τ, Valid τ → 0 < variation τ → Feasible D τ)
    (hv : 0 < variation ρ) (hg : price F ρ < price G ρ) :
    ∃ a, Common ρ a ∧ 0 < rest a ∧ ∃ z : ℝ, 1 ≤ z ∧
      price A (residual ρ a) ≤ z ∧ z < price D (residual ρ a) ∧
      rest a * z ≤ price F ρ / r.w := by
  obtain ⟨q, hq, he, _⟩ := fee_min ha r.w r.s
  have hf := (comparison b h ha (hd ρ hq.valid hv)).1
  have hk : Common ρ q.1 := ⟨hq.leaf, hq.below⟩
  have hp := rest_pos hk hv
  have kt := hq.trim (a := q.1) (fun _ => le_rfl) hp
  have hz := hq.conditional_one hp
  refine ⟨q.1, hk, hp, _, hz, kt.upper, ?_, ?_⟩
  · apply lt_of_not_ge
    intro hle
    obtain ⟨ht, hv'⟩ := valid_residual hq.valid hk hv
    obtain ⟨u, hu, eu, _⟩ := price_min (hd _ ht hv')
    obtain ⟨v, hvv, hc⟩ := choice_bound b.choose h.wp.le h.ln kt hu
    have hact := h.active hz (hu.start_nn.trans hu.start_le)
      (by rw [one_mul, ← eu]; exact hle)
    apply not_le_of_gt hg
    refine (hvv.blend hk hp).upper.trans ?_
    rw [worst_blend _ hp.le, hf, he, charge]
    refine (mul_le_mul_of_nonneg_left (hc.trans hact) hp.le).trans_eq ?_
    rw [mul_add, mul_left_comm (rest q.1) r.w, worst_trim q hp, hq.rest_eq]
    ring
  · rw [worst_trim q hp, le_div_iff h.wp, hf, he, charge, mul_comm]
    exact le_add_of_nonneg_right (mul_nonneg h.sn hq.start_nn)

/-- Normalize the optimizer's inequalities with the *same* v on both
sides. This step does not use any continuity or monotonicity of B or I. -/
theorem residual_bounds (b : Bridge A D F G r) (h : Budget r η 1)
    (hs : 0 < S) (fa : Fit A S η B) (fd : Fit D S η I) (hb : Bounded Y B)
    (hr : Valid ρ) (hv : 0 < variation ρ) (hg : price F ρ < price G ρ) :
    ∃ a, Common ρ a ∧ 0 < rest a ∧
      B (nu (residual ρ a)) - 2 * η < I (nu (residual ρ a)) ∧
      B (nu (residual ρ a)) ≤ B (nu ρ) + 5 * η := by
  have ha := fa.feasible ρ hr hv
  obtain ⟨a, hk, hp, z, _, hlo, hhi, hz⟩ := optimizer_residual b h ha fd.feasible hv hg
  obtain ⟨ht, hv'⟩ := valid_residual hr hk hv
  have hl := (fa.bounds ht hv').1
  have hu := (fd.bounds ht hv').2
  refine ⟨a, hk, hp, ?_, ?_⟩
  · have hlt := div_lt_div_of_pos_right
      (div_lt_div_of_pos_right (hlo.trans_lt hhi) hs) hv'
    linarith only [hl, hu, hlt]
  · have hf := (price_maximum b h ha (fd.feasible ρ hr hv)).2.1
    have hc := (mul_le_mul_of_nonneg_left hlo hp.le).trans (hz.trans hf)
    have hn : price A (residual ρ a) / S / variation (residual ρ a) ≤
        (1 + η) * (price A ρ / S / variation ρ) := by
      rw [← variation_residual hr hk hp, ← mul_div_assoc, ← mul_div_assoc,
        div_mul_eq_div_div, div_right_comm _ S (rest a)]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        ((le_div_iff hp).mpr (by rw [mul_comm]; exact hc)) hs.le) hv'.le
    have he := h.ep
    have hq := mul_le_mul_of_nonneg_left (fa.bounds hr hv).2 (by positivity : 0 ≤ 1 + η)
    linarith only [hl, hn, hq, mul_le_mul_of_nonneg_left (hb ρ hr hv) he.le,
      mul_le_mul_of_nonneg_left h.half he.le, he]

/-! ## Approximate maxima and exact suppression -/

def scaled (G : Menu Y) (r : Rates) (S : ℝ) (ρ : Rows Y) :=
  price G ρ / r.w / S / variation ρ

theorem sandwich (b : Bridge A D F G r) (h : Budget r η 1)
    (hs : 0 < S) (fa : Fit A S η B) (fd : Fit D S η I)
    (hr : Valid ρ) (hv : 0 < variation ρ) :
    price F ρ ≤ price G ρ ∧
    (1 - η) * (max (B (nu ρ)) (I (nu ρ)) - η) ≤ scaled G r S ρ ∧
    scaled G r S ρ ≤ (1 + η) * (max (B (nu ρ)) (I (nu ρ)) + η) := by
  have ha := fa.feasible ρ hr hv
  have hd := fd.feasible ρ hr hv
  obtain ⟨hl, _, hlo, hu⟩ := price_maximum b h ha hd
  rw [mul_one] at hlo
  rw [one_mul] at hu
  obtain ⟨hf, hd'⟩ := max_le_iff.mp hlo
  have he := h.ep
  have hn : 0 ≤ 1 - η := by linarith [h.half]
  have step (x y k : ℝ) (hh : k * x ≤ y) :
      k * (x / S / variation ρ) ≤ y / S / variation ρ := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hs.le) hv.le
  have ha' : (1 - η) * price A ρ ≤ price G ρ / r.w := by
    linarith only [hl.trans hf, mul_nonneg he.le (price_nn ha)]
  refine ⟨(max_le_iff.mp (comparison b h ha hd).2.2.2).1, ?_, ?_⟩
  · rcases le_total (B (nu ρ)) (I (nu ρ)) with hi | hi
    · rw [max_eq_right hi]
      exact (mul_le_mul_of_nonneg_left (fd.bounds hr hv).1 hn).trans (step _ _ _ hd')
    · rw [max_eq_left hi]
      exact (mul_le_mul_of_nonneg_left (fa.bounds hr hv).1 hn).trans (step _ _ _ ha')
  · have hi : max (price A ρ) (price D ρ) / S / variation ρ ≤
        max (B (nu ρ)) (I (nu ρ)) + η := by
      rcases le_total (price A ρ) (price D ρ) with hx | hx
      · rw [max_eq_right hx]
        exact (fd.bounds hr hv).2.trans (add_le_add_right (le_max_right _ _) _)
      · rw [max_eq_left hx]
        exact (fa.bounds hr hv).2.trans (add_le_add_right (le_max_left _ _) _)
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hu hs.le) hv.le).trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem maximum_error (b : Bridge A D F G r) (h : Budget r η 1)
    (hs : 0 < S) (fa : Fit A S η B) (fd : Fit D S η I)
    (hb : Bounded Y B) (hi : Bounded Y I) (hr : Valid ρ) (hv : 0 < variation ρ) :
    price F ρ ≤ price G ρ ∧
    |scaled G r S ρ - max (B (nu ρ)) (I (nu ρ))| ≤ 4 * η := by
  obtain ⟨hf, hl, hu⟩ := sandwich b h hs fa fd hr hv
  have he := h.ep
  have hm := mul_le_mul_of_nonneg_left (max_le (hb ρ hr hv) (hi ρ hr hv)) he.le
  refine ⟨hf, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hl, hm, he, sq_nonneg η]
  · linarith only [hu, hm, he, mul_le_mul_of_nonneg_left h.half he.le]

/-- If the auxiliary rises at most (1+k) times as much as the base,
only k times the base rise can help erase the original deficit. -/
def Rise (Y : Type) [Fintype Y] (B I : Profile) (k : ℝ) :=
  ∀ (ρ : Rows Y) (a : Y → ℝ), Valid ρ → 0 < variation ρ → Common ρ a →
    I (nu (residual ρ a)) - I (nu ρ) ≤
      (1 + k) * (B (nu (residual ρ a)) - B (nu ρ))

theorem strict_gap (b : Bridge A D F G r) (h : Budget r η 1)
    (hs : 0 < S) (fa : Fit A S η B) (fd : Fit D S η I) (hb : Bounded Y B)
    {k : ℝ} (hk : 0 ≤ k) (rise : Rise Y B I k)
    (hr : Valid ρ) (hv : 0 < variation ρ) (hg : price F ρ < price G ρ) :
    B (nu ρ) - (2 + 5 * k) * η < I (nu ρ) := by
  obtain ⟨a, hc, _, hlo, hu⟩ := residual_bounds b h hs fa fd hb hr hv hg
  linarith only [hlo, rise ρ a hr hv hc, mul_le_mul_of_nonneg_left hu hk]

theorem suppress (b : Bridge A D F G r) (h : Budget r η 1)
    (hs : 0 < S) (fa : Fit A S η B) (fd : Fit D S η I) (hb : Bounded Y B)
    {k : ℝ} (hk : 0 ≤ k) (rise : Rise Y B I k)
    (hr : Valid ρ) (hv : 0 < variation ρ)
    (gap : I (nu ρ) ≤ B (nu ρ) - (2 + 5 * k) * η) :
    price G ρ = price F ρ := by
  have hf := (sandwich b h hs fa fd hr hv).1
  exact le_antisymm (le_of_not_gt fun hg =>
    not_lt_of_ge gap (strict_gap b h hs fa fd hb hk rise hr hv hg)) hf

/-! ## Moving a finite law outward -/

def Outward (f : ℝ → ℝ) :=
  ∀ x k : ℝ, |x| ≤ 1 → 1 ≤ k → |k * x| ≤ 1 → f x ≤ f (k * x)

def Increasing (Y : Type) [Fintype Y] (H : Profile) :=
  ∀ (ρ : Rows Y) (a : Y → ℝ), Valid ρ → 0 < variation ρ → Common ρ a →
    H (nu ρ) ≤ H (nu (residual ρ a))

theorem integral_increasing {f : ℝ → ℝ} (hf : Outward f) :
    Increasing Y (fun μ => μ f) := by
  intro ρ a h hv ha
  have hp := rest_pos ha hv
  apply sum_le_sum
  intro y _
  obtain ⟨k, hk, he⟩ := posterior_outward ha hp y
  have ht := posterior_bound (h.residual ha hp) y
  rw [he] at ht
  rw [weight_residual h ha hv, he]
  exact mul_le_mul_of_nonneg_left (hf _ _ (posterior_bound h y) hk ht)
    (div_nonneg (by positivity) hv.le)

/-- A finite upper envelope, with an actual maximizing index. -/
def envelope {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) :=
  univ.sup' univ_nonempty f

theorem envelope_le {J : Type} [Fintype J] [Nonempty J] {f g : J → ℝ} {c : ℝ}
    (h : ∀ j, f j ≤ g j + c) : envelope f ≤ envelope g + c := by
  refine sup'_le _ _ fun j hj => (h j).trans ?_
  exact add_le_add_right (le_sup' g hj) c

/-- The signed strike test, including its zero value at a neutral letter. -/
structure Strike where
  positive : Bool
  t : ℝ
  lower : 0 < t
  upper : t < 1

def Strike.test (s : Strike) (x : ℝ) :=
  s.t * max ((if s.positive then x else -x) - s.t) 0 / |x|

theorem Strike.outward (s : Strike) : Outward s.test := by
  intro x k _ hk _
  have hp : 0 < k := by linarith
  have hs := s.lower
  have hi : (if s.positive then k * x else -(k * x)) =
      k * (if s.positive then x else -x) := by split <;> ring
  have hj (z : ℝ) : k * max (z - s.t) 0 ≤ max (k * z - s.t) 0 := by
    rcases le_total (z - s.t) 0 with he | he
    · rw [max_eq_right he, mul_zero]
      exact le_max_right _ _
    rw [max_eq_left he]
    exact le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_right hk hs.le])
  unfold Strike.test
  rw [hi, abs_mul, abs_of_pos hp, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg x)
  rw [le_div_iff hp, mul_comm _ k, mul_left_comm k]
  exact mul_le_mul_of_nonneg_left (hj _) hs.le

/-- The affine lists after adding the common linear function D. The offset
is unrestricted. Only nonnegative slopes matter for the residual argument. -/
structure Threshold where
  Row : Type
  Test : Type
  [rows : Fintype Row]
  [someRow : Nonempty Row]
  [tests : Fintype Test]
  strike : Test → Strike
  offset : Row → ℝ
  slope : Row → Test → ℝ
  nonneg : ∀ i j, 0 ≤ slope i j

attribute [instance] Threshold.rows Threshold.someRow Threshold.tests

def Threshold.eval (U : Threshold) (μ : Law) :=
  envelope fun i => U.offset i + ∑ j, U.slope i j * μ (U.strike j).test

theorem Threshold.increasing (U : Threshold) : Increasing Y U.eval := by
  intro ρ a h hv ha
  unfold Threshold.eval
  apply le_of_le_of_eq _ (add_zero _)
  refine envelope_le fun i => ?_
  rw [add_zero]
  refine add_le_add_left (sum_le_sum fun j _ => ?_) _
  exact mul_le_mul_of_nonneg_left
    (integral_increasing (U.strike j).outward ρ a h hv ha) (U.nonneg i j)

/-- Only the opposite charge needs to be monotone to control one side. -/
theorem midpoint_rise {P N : Profile} {d : ℝ}
    (hm : ∀ μ, B μ = (P μ + N μ) / 2 + d) (hn : Increasing Y N) :
    Rise Y B P 1 := by
  intro ρ a h hv ha
  rw [hm, hm]
  linarith only [hn ρ a h hv ha]

/-! ## The smooth proof at the price level

It suffices to compare the two envelopes on the explicit matching of
letters. Its mean outward displacement bounds both changes at once. -/

theorem integral_increment {f g : ℝ → ℝ} (hfg : Outward fun x => f x - g x)
    (h : Valid ρ) (hv : 0 < variation ρ) (ha : Common ρ a) :
    nu (residual ρ a) g - nu ρ g ≤ nu (residual ρ a) f - nu ρ f := by
  have hi := integral_increasing hfg ρ a h hv ha
  simp only [nu, mul_sub, sum_sub_distrib] at hi
  unfold nu
  linarith only [hi]

theorem integral_mul (ρ : Rows Y) (d : ℝ) (f : ℝ → ℝ) :
    nu ρ (fun x => d * f x) = d * nu ρ f := by
  unfold nu
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The scaled perturbation p is λh. Only its Lipschitz bound on the
posterior interval enters, so polynomials are unnecessary here. -/
structure Smooth (c : ℝ) where
  J : Type
  [finite : Fintype J]
  [inhabitedJ : Nonempty J]
  p : J → ℝ → ℝ
  lip : ∀ j x y, |x| ≤ 1 → |y| ≤ 1 → |p j y - p j x| ≤ c / 2 * |y - x|

attribute [instance] Smooth.finite Smooth.inhabitedJ

variable {c : ℝ}

def Smooth.score (U : Smooth c) (j : U.J) (x : ℝ) := 1 + c * |x| + U.p j x
def Smooth.eval (U : Smooth c) (μ : Law) :=
  envelope fun j => μ (U.score j)

theorem Smooth.increment (U : Smooth c) (j : U.J)
    (x k : ℝ) (hx : |x| ≤ 1) (hk : 1 ≤ k) (hy : |k * x| ≤ 1) :
    c / 2 * (|k * x| - |x|) ≤ U.score j (k * x) - U.score j x ∧
    U.score j (k * x) - U.score j x ≤ 3 * c / 2 * (|k * x| - |x|) := by
  have ht := U.lip j x (k * x) hx hy
  have he : |k * x - x| = |k * x| - |x| := by
    rw [show k * x - x = (k - 1) * x by ring, abs_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hk), abs_of_nonneg (zero_le_one.trans hk)]
    ring
  rw [he, abs_le] at ht
  unfold Smooth.score
  constructor <;> linarith only [ht.1, ht.2]

theorem Smooth.change (U : Smooth c) (h : Valid ρ) (hv : 0 < variation ρ)
    (ha : Common ρ a) :
    c / 2 * (nu (residual ρ a) abs - nu ρ abs) ≤
      U.eval (nu (residual ρ a)) - U.eval (nu ρ) ∧
    U.eval (nu (residual ρ a)) - U.eval (nu ρ) ≤
      3 * c / 2 * (nu (residual ρ a) abs - nu ρ abs) := by
  constructor
  · rw [le_sub_comm, sub_eq_add_neg]
    refine envelope_le fun j => ?_
    have hm : Outward (fun x => U.score j x - c / 2 * |x|) := by
      intro x k hx hk hy
      dsimp only
      linarith only [(U.increment j x k hx hk hy).1]
    have hu := integral_increment (f := U.score j) (g := fun x => c / 2 * |x|) hm h hv ha
    rw [integral_mul, integral_mul] at hu
    linarith only [hu]
  · rw [sub_le_iff_le_add']
    refine envelope_le fun j => ?_
    have hm : Outward (fun x => 3 * c / 2 * |x| - U.score j x) := by
      intro x k hx hk hy
      dsimp only
      linarith only [(U.increment j x k hx hk hy).2]
    have hu := integral_increment (f := fun x => 3 * c / 2 * |x|) (g := U.score j) hm h hv ha
    rw [integral_mul, integral_mul] at hu
    linarith only [hu]

theorem smooth_rise (U V : Smooth c) : Rise Y U.eval V.eval 2 := by
  intro ρ a h hv ha
  linarith only [(U.change h hv ha).1, (V.change h hv ha).2]

/-- Equation (4) with 12 in place of 17. We retain the rise of the base
when transporting the gap, and use the same coupling for both charges. -/
theorem smooth_gap (U V : Smooth c) (b : Bridge A D F G r) (h : Budget r η 1)
    (hs : 0 < S) (fa : Fit A S η U.eval) (fd : Fit D S η V.eval)
    (hb : Bounded Y U.eval) (hr : Valid ρ) (hv : 0 < variation ρ)
    (hg : price F ρ < price G ρ) :
    U.eval (nu ρ) - 12 * η < V.eval (nu ρ) := by
  have hh := strict_gap b h hs fa fd hb (by linarith : (0 : ℝ) ≤ 2) (smooth_rise U V) hr hv hg
  linarith only [hh]

/-! ## Signed differences -/

def center (W U V : Profile) (l : ℝ) : Profile :=
  fun μ => W μ + l * ((U μ + V μ) / 2)

def side (W U : Profile) (l t : ℝ) : Profile :=
  fun μ => W μ + l * (U μ - t)

def soft (x t : ℝ) := max (x - 2 * t) 0 - max (-x - 2 * t) 0

theorem soft_sign (x t : ℝ) (ht : 0 < t) :
    soft x t = (if x < 0 then -1 else if x = 0 then 0 else (1 : ℝ)) *
      max (|x| - 2 * t) 0 := by
  unfold soft
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [if_pos hx, abs_of_neg hx, max_eq_right (by linarith : x - 2 * t ≤ 0)]
    ring
  · subst x
    simp
  · rw [if_neg (not_lt_of_ge hx.le), if_neg hx.ne', abs_of_pos hx,
      max_eq_right (by linarith : -x - 2 * t ≤ 0)]
    ring

theorem soft_error (x t : ℝ) (ht : 0 < t) : |soft x t - x| ≤ 2 * t := by
  unfold soft
  rcases le_total (x - 2 * t) 0 with h | h
  · rw [max_eq_right h]
    rcases le_total (-x - 2 * t) 0 with g | g
    · rw [max_eq_right g]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [max_eq_left g]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left h, max_eq_right (by linarith : -x - 2 * t ≤ 0)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem lift_max (b x k : ℝ) (hk : 0 ≤ k) :
    max b (b + k * x) = b + k * max x 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith [mul_nonpos_of_nonneg_of_nonpos hk h])]
    ring
  · rw [max_eq_left h, max_eq_right (le_add_of_nonneg_right (mul_nonneg hk h))]

variable {l t : ℝ} {W U V : Profile}

theorem soft_identity (hl : 0 < l) (μ : Law) :
    2 / l * (max (center W U V l μ) (side W U l t μ) -
      max (center W U V l μ) (side W V l t μ)) = soft (U μ - V μ) t := by
  have hp : side W U l t μ = center W U V l μ + l / 2 * (U μ - V μ - 2 * t) := by
    unfold side center
    ring
  have hn : side W V l t μ = center W U V l μ + l / 2 * (-(U μ - V μ) - 2 * t) := by
    unfold side center
    ring
  have hh : 0 ≤ l / 2 := by positivity
  rw [hp, hn, lift_max _ _ _ hh, lift_max _ _ _ hh, soft]
  field_simp
  ring

/-- The factor 16 accounts for two independent errors of 4η and the
normalization 2/l. -/
theorem difference_error {p n g : ℝ} (hl : 0 < l) (ht : 0 < t) (μ : Law)
    (hp : |p - max (center W U V l μ) (side W U l t μ)| ≤ 4 * η)
    (hn : |n - max (center W U V l μ) (side W V l t μ)| ≤ 4 * η)
    (hg : |U μ - V μ - g| < t) :
    |2 / l * (p - n) - g| ≤ t + 2 * t + 16 * η / l := by
  let mp := max (center W U V l μ) (side W U l t μ)
  let mn := max (center W U V l μ) (side W V l t μ)
  have he : |(p - n) - (mp - mn)| ≤ 8 * η := by
    obtain ⟨hp', hp''⟩ := abs_le.mp hp
    obtain ⟨hn', hn''⟩ := abs_le.mp hn
    dsimp only [mp, mn]
    rw [abs_le]
    constructor <;> linarith only [hp', hp'', hn', hn'']
  have hd := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 / l)
  rw [← abs_of_nonneg (by positivity : 0 ≤ 2 / l), ← abs_mul,
    mul_sub, show |2 / l| * (8 * η) = 16 * η / l by
      rw [abs_of_pos (by positivity : 0 < 2 / l)]; ring] at hd
  dsimp only [mp, mn] at hd
  rw [soft_identity hl] at hd
  obtain ⟨h₁, h₂⟩ := abs_le.mp hd
  obtain ⟨h₃, h₄⟩ := abs_le.mp (soft_error (U μ - V μ) t ht)
  obtain ⟨h₅, h₆⟩ := abs_lt.mp hg
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

theorem tolerance (hl : 0 < l) (ht : 0 < t) (hsmall : 7 * η < l * t / 2) :
    t + 2 * t + 16 * η / l < 10 * t := by
  have hh : 16 * η / l < 7 * t := (div_lt_iff hl).mpr (by
    linarith only [hsmall, mul_pos hl ht])
  linarith only [hh]

/-! ## One base price shared by the two labels -/

/-- All three fits share S. Both bridges share the same primary, base,
rates and alphabet. A bridge contains maps on samplers, not cost bounds. -/
structure Pair (Y : Type) [Fintype Y] (r : Rates) (S η : ℝ) (B P N : Profile) where
  primary : Menu Y
  auxP : Menu Y
  auxN : Menu Y
  base : Menu Y
  plus : Menu Y
  minus : Menu Y
  bridgeP : Bridge primary auxP base plus r
  bridgeN : Bridge primary auxN base minus r
  fitB : Fit primary S η B
  fitP : Fit auxP S η P
  fitN : Fit auxN S η N
  boundB : Bounded Y B
  boundP : Bounded Y P
  boundN : Bounded Y N

/-- s is independent of the experiment. -/
def scale (r : Rates) (S l : ℝ) := r.w * S * l / 2

structure Guarantee (p n f s v g ε : ℝ) : Prop where
  error : |(p - n) / (s * v) - g| < ε
  nonpos : g ≤ 0 → p = f ∧ f ≤ n
  nonneg : 0 ≤ g → n = f ∧ f ≤ p
  zero : g = 0 → p = n
  tie : p = n → |g| < ε

theorem normalize_difference (P N : Menu Y) (r : Rates) (ρ : Rows Y) (S l : ℝ) :
    (price P ρ - price N ρ) / (scale r S l * variation ρ) =
      2 / l * (scaled P r S ρ - scaled N r S ρ) := by
  unfold scaled scale
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem deficit {k g : ℝ} (hl : 0 < l) (hsmall : k * η < l * t / 2)
    (μ : Law) (hg : U μ - V μ - g < t) (h : g ≤ 0) :
    side W U l t μ ≤ center W U V l μ - k * η := by
  unfold side center
  linarith only [hsmall, mul_lt_mul_of_pos_left (show U μ - V μ < t by linarith) hl]

theorem signed_prices {k g : ℝ}
    (p : Pair Y r S η (center W U V l) (side W U l t) (side W V l t))
    (h : Budget r η 1) (hs : 0 < S) (hl : 0 < l) (ht : 0 < t)
    (hk : 1 ≤ k) (hsmall : (2 + 5 * k) * η < l * t / 2)
    (hp : Rise Y (center W U V l) (side W U l t) k)
    (hn : Rise Y (center W U V l) (side W V l t) k)
    (hr : Valid ρ) (hv : 0 < variation ρ) (hg : |U (nu ρ) - V (nu ρ) - g| < t) :
    Guarantee (price p.plus ρ) (price p.minus ρ) (price p.base ρ)
      (scale r S l) (variation ρ) g (10 * t) := by
  have he : 7 * η < l * t / 2 := by
    linarith only [hsmall, mul_le_mul_of_nonneg_right hk h.ep.le]
  have hk' := zero_le_one.trans hk
  obtain ⟨hfp, hmp⟩ := maximum_error p.bridgeP h hs p.fitB p.fitP p.boundB p.boundP hr hv
  obtain ⟨hfn, hmn⟩ := maximum_error p.bridgeN h hs p.fitB p.fitN p.boundB p.boundN hr hv
  have herr : |(price p.plus ρ - price p.minus ρ) / (scale r S l * variation ρ) - g| <
      10 * t := by
    rw [normalize_difference]
    exact (difference_error hl ht (nu ρ) hmp hmn hg).trans_lt (tolerance hl ht he)
  have pos : g ≤ 0 → price p.plus ρ = price p.base ρ := by
    intro hsign
    exact suppress p.bridgeP h hs p.fitB p.fitP p.boundB hk' hp hr hv
      (deficit hl hsmall (nu ρ) (abs_lt.mp hg).2 hsign)
  have neg : 0 ≤ g → price p.minus ρ = price p.base ρ := by
    intro hsign
    have hh := deficit (W := W) (U := V) (V := U) (g := -g) hl hsmall (nu ρ)
      (by linarith only [(abs_lt.mp hg).1]) (by linarith only [hsign])
    rw [show center W V U l = center W U V l by
      funext μ; unfold center; rw [add_comm (V μ)]] at hh
    exact suppress p.bridgeN h hs p.fitB p.fitN p.boundB hk' hn hr hv hh
  refine ⟨herr, fun hx => ⟨pos hx, hfn⟩, fun hx => ⟨neg hx, hfp⟩,
    fun hx => (pos hx.le).trans (neg hx.ge).symm, ?_⟩
  intro heq
  simpa [heq] using herr

/-! ## The threshold construction

U and V below include the same shift D, which cancels in the difference.
No upper bound on the number of experiments or their alphabet sizes occurs.
-/

def one : Profile := fun _ => 1

theorem threshold_rise (P N : Threshold) (hl : 0 < l) :
    Rise Y (center one P.eval N.eval l) (side one P.eval l t) 1 := by
  apply midpoint_rise (N := side one N.eval l t) (d := l * t)
  · intro μ
    unfold center side
    ring
  intro ρ a hr hv ha
  unfold side one
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (N.increasing ρ a hr hv ha) t) hl.le) 1

/-- Threshold-prices (3). No lower bound on the strength of a letter
and no strict increase of either threshold envelope is needed. -/
theorem threshold_gap (P N : Threshold) (hl : 0 < l)
    (b : Bridge A D F G r) (h : Budget r η 1) (hs : 0 < S)
    (fa : Fit A S η (center one P.eval N.eval l))
    (fd : Fit D S η (side one P.eval l t))
    (hb : Bounded Y (center one P.eval N.eval l))
    (hr : Valid ρ) (hv : 0 < variation ρ) (hg : price F ρ < price G ρ) :
    center one P.eval N.eval l (nu ρ) - 7 * η < side one P.eval l t (nu ρ) := by
  linarith only [strict_gap b h hs fa fd hb zero_le_one (threshold_rise P N hl) hr hv hg]

abbrev ThresholdPair (Y : Type) [Fintype Y] (r : Rates) (S η l t : ℝ) (P N : Threshold) :=
  Pair Y r S η (center one P.eval N.eval l) (side one P.eval l t) (side one N.eval l t)

/-- The same scale works for every informative finite experiment. The
family supplies the physical constructions, not their price comparisons. -/
theorem threshold_uniform (P N : Threshold) (g : Profile)
    (family : ∀ (Y : Type) [Fintype Y], ThresholdPair Y r S η l t P N)
    (h : Budget r η 1) (hs : 0 < S) (hl : 0 < l) (ht : 0 < t)
    (hsmall : 7 * η < l * t / 2)
    (approx : ∀ (Y : Type) [Fintype Y] (ρ : Rows Y), Valid ρ → 0 < variation ρ →
      |P.eval (nu ρ) - N.eval (nu ρ) - g (nu ρ)| < t) :
    0 < scale r S l ∧ ∀ (Y : Type) [Fintype Y] (ρ : Rows Y),
      Valid ρ → ρ true ≠ ρ false →
      Guarantee (price (family Y).plus ρ) (price (family Y).minus ρ)
        (price (family Y).base ρ) (scale r S l) (variation ρ) (g (nu ρ)) (10 * t) := by
  constructor
  · have hw := h.wp
    unfold scale
    positivity
  intro Y _ ρ hr hd
  have hv := hr.variation_pos hd
  have hn := threshold_rise (Y := Y) (t := t) N P hl
  rw [show center one N.eval P.eval l = center one P.eval N.eval l by
    funext μ; unfold center; rw [add_comm (N.eval μ)]] at hn
  exact signed_prices (family Y) h hs hl ht (le_refl 1)
    (by linarith only [hsmall]) (threshold_rise P N hl) hn hr hv
    (approx Y ρ hr hv)

/-- A counterexample to deducing exact zeros from the numerical sandwiches.
Take g = 0, both ideal maxima and the normalized base equal to one, but
the two normalized prices equal to 1+η and 1. This is a scalar example.
It makes no assertion about realizability by a common pair of bridges. -/
theorem sandwiches_allow_false_sign (he : 0 < η) (hh : η ≤ 1 / 2) :
    ∃ p n : ℝ, n < p ∧ ∀ z ∈ ({p, n} : Set ℝ), 1 ≤ z ∧
      (1 - η) * (1 - η) ≤ z ∧ z ≤ (1 + η) * (1 + η) ∧ |z - 1| ≤ 4 * η := by
  have hl : (1 - η) * (1 - η) ≤ 1 := by
    linarith only [he, mul_le_mul_of_nonneg_left hh he.le]
  have hu : 1 + η ≤ (1 + η) * (1 + η) := by linarith [sq_nonneg η]
  refine ⟨1 + η, 1, by linarith, ?_⟩
  intro z hz
  have hz' : z = 1 + η ∨ z = 1 := hz
  rw [abs_le]
  rcases hz' with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## Fixed problem indices, before any alphabet or target is given -/

variable {J : Type*} {M : Model J} {R : J → J → J → Prop}

/-- A joint instance of the physical construction. R may record a shared
input promise. Two separate uses of Model.Uniform would not supply the
same f and r. -/
def Joint (M : Model J) (R : J → J → J → Prop) :=
  ∀ (i j k : J) (η : ℝ), 0 < η → η ≤ 1 / 4 →
    ∃ (f p n : J) (r : Rates), R f p n ∧ Budget r η 1 ∧
      ∀ (Y : Type) [Fintype Y],
        Bridge (M.menu i Y) (M.menu j Y) (M.menu f Y) (M.menu p Y) r ∧
        Bridge (M.menu i Y) (M.menu k Y) (M.menu f Y) (M.menu n Y) r

def Accurate (M : Model J) (i : J) (S η : ℝ) (H : Profile) :=
  ∀ e : Experiment, 0 < variation e.rows →
    |M.cost i e / S - variation e.rows * H (nu e.rows)| ≤ η * variation e.rows

/-- The three individual realizations of equation (2), at a common scale. -/
def Realizable (M : Model J) (B P N : Profile) :=
  ∀ η : ℝ, 0 < η → ∃ (S : ℝ) (i j k : J), 0 < S ∧
    Accurate M i S η B ∧ Accurate M j S η P ∧ Accurate M k S η N

theorem Accurate.fit {i : J} (hf : Accurate M i S η B) :
    Fit (M.menu i Y) S η B where
  feasible _ hr _ := (full_bounds (M.full i Y) hr).1
  error ρ hr hv := hf ⟨Y, ρ, hr⟩ hv

/-- Conditional on the two earlier constructions, the resulting indices,
promise relation and scalar are chosen once for all finite experiments. -/
theorem threshold_model (P N : Threshold) (g : Profile) (joint : Joint M R)
    (hl : 0 < l) (ht : 0 < t)
    (realize : Realizable M (center one P.eval N.eval l)
      (side one P.eval l t) (side one N.eval l t))
    (bounds : ∀ (Y : Type) [Fintype Y],
      Bounded Y (center one P.eval N.eval l) ∧
      Bounded Y (side one P.eval l t) ∧ Bounded Y (side one N.eval l t))
    (approx : ∀ e : Experiment, 0 < variation e.rows →
      |P.eval (nu e.rows) - N.eval (nu e.rows) - g (nu e.rows)| < t) :
    ∃ (f p n : J) (s : ℝ), R f p n ∧ 0 < s ∧ ∀ e : Experiment, Distinct e →
      Guarantee (M.cost p e) (M.cost n e) (M.cost f e) s
        (variation e.rows) (g (nu e.rows)) (10 * t) := by
  let η := min (1 / 4) (l * t / 28)
  have he : 0 < η := lt_min (by positivity) (by positivity)
  have hsmall : 7 * η < l * t / 2 := by
    have hh : η ≤ l * t / 28 := min_le_right _ _
    linarith only [hh, mul_pos hl ht]
  obtain ⟨S, i, j, k, hs, ha, hd, hd'⟩ := realize η he
  obtain ⟨f, p, n, r, hrel, h, hb⟩ := joint i j k η he (min_le_left _ _)
  let family : ∀ (Y : Type) [Fintype Y], ThresholdPair Y r S η l t P N :=
    fun Y _ => ⟨M.menu i Y, M.menu j Y, M.menu k Y, M.menu f Y, M.menu p Y, M.menu n Y,
      (hb Y).1, (hb Y).2, ha.fit, hd.fit, hd'.fit,
      (bounds Y).1, (bounds Y).2.1, (bounds Y).2.2⟩
  obtain ⟨hscale, hu⟩ := threshold_uniform P N g family h hs hl ht hsmall
    (fun Y _ ρ hr hv => approx ⟨Y, ρ, hr⟩ hv)
  exact ⟨f, p, n, scale r S l, hrel, hscale, fun e hne => hu e.Alphabet e.rows e.valid hne⟩

end NuSign

#print axioms NuSign.nu_eq
#print axioms NuSign.weight_sum
#print axioms NuSign.variation_residual
#print axioms NuSign.weight_residual
#print axioms NuSign.posterior_outward
#print axioms NuSign.optimizer_residual
#print axioms NuSign.residual_bounds
#print axioms NuSign.sandwich
#print axioms NuSign.maximum_error
#print axioms NuSign.strict_gap
#print axioms NuSign.suppress
#print axioms NuSign.Smooth.change
#print axioms NuSign.smooth_gap
#print axioms NuSign.soft_sign
#print axioms NuSign.soft_identity
#print axioms NuSign.difference_error
#print axioms NuSign.signed_prices
#print axioms NuSign.threshold_gap
#print axioms NuSign.threshold_uniform
#print axioms NuSign.sandwiches_allow_false_sign
#print axioms NuSign.threshold_model
