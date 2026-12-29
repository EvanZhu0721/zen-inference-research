import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

noncomputable section
namespace CubeProd

/-!
# Inverting independent refresh on a product channel

An action is either `none` (retain) or `some v` (replace by v). The same
finite sum makes sense with signed weights. We use it on the entire table
to prove normalization, and only the forward sum is a probability mixture.
-/

section OneAxis

variable {V : Type*} [Fintype V]

/-- A full-support replacement law. -/
structure Base (V : Type*) [Fintype V] where
  mass : V → ℝ
  pos : ∀ v, 0 < mass v
  total : ∑ v, mass v = 1

def mean (μ : Base V) (f : V → ℝ) : ℝ := ∑ v, μ.mass v * f v

def mix (μ : Base V) (c : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  c * f x + (1 - c) * mean μ f

/-- A zero retention rate has no global inverse. Use the identity on that
axis. The floor condition below forces those factors to be constant. -/
def reverseRate (c : ℝ) : ℝ := if c = 0 then 1 else c⁻¹

def undo (μ : Base V) (c : ℝ) (f : V → ℝ) : V → ℝ :=
  mix μ (reverseRate c) f

def Fits (μ : Base V) (c : ℝ) (f : V → ℝ) : Prop :=
  ∀ v, (1 - c) * mean μ f ≤ f v

variable (μ : Base V) (c : ℝ) (f : V → ℝ)

theorem mean_mix : mean μ (mix μ c f) = mean μ f := by
  calc
    _ = c * mean μ f + (∑ v, μ.mass v) * ((1 - c) * mean μ f) := by
      have each (v : V) : μ.mass v * mix μ c f v =
          c * (μ.mass v * f v) + μ.mass v * ((1 - c) * mean μ f) := by
        unfold mix
        ring
      change (∑ v, μ.mass v * mix μ c f v) = _
      simp_rw [each, sum_add_distrib, ← mul_sum, ← sum_mul]
      rfl
    _ = _ := by rw [μ.total]; ring

theorem undo_formula (hc : c ≠ 0) (x : V) :
    undo μ c f x = (f x - (1 - c) * mean μ f) / c := by
  simp only [undo, mix, reverseRate, if_neg hc]
  field_simp
  ring

theorem inactive (h : Fits μ 0 f) (x : V) : mean μ f = f x := by
  have lower (v : V) : mean μ f ≤ f v := by simpa using h v
  have totalEq : ∑ v, μ.mass v * mean μ f = ∑ v, μ.mass v * f v := by
    rw [← sum_mul, μ.total, one_mul]
    rfl
  have each := (sum_eq_sum_iff_of_le (s := univ) (fun v _ =>
    mul_le_mul_of_nonneg_left (lower v) (μ.pos v).le)).mp totalEq
  exact mul_left_cancel₀ (μ.pos x).ne' (each x (mem_univ x))

theorem undo_nonneg (hc : 0 ≤ c) (hf : ∀ v, 0 ≤ f v) (h : Fits μ c f) (x : V) :
    0 ≤ undo μ c f x := by
  rcases hc.eq_or_lt with e | e
  · subst c
    simpa [undo, mix, reverseRate] using hf x
  rw [undo_formula μ c f e.ne']
  exact div_nonneg (sub_nonneg.mpr (h x)) e.le

/-- The slope is strictly positive, so even ties are preserved. -/
theorem undo_le_iff (hc : 0 ≤ c) (x z : V) :
    undo μ c f x ≤ undo μ c f z ↔ f x ≤ f z := by
  have hr : 0 < reverseRate c := by
    rcases hc.eq_or_lt with e | e
    · subst c; simp [reverseRate]
    simp [reverseRate, e.ne', e]
  unfold undo mix
  rw [add_le_add_iff_right, mul_le_mul_left hr]

theorem undo_mix (hc : c ≠ 0) (x : V) : undo μ c (mix μ c f) x = f x := by
  rw [undo_formula μ c _ hc, mean_mix, mix, add_sub_cancel_right]
  field_simp

theorem mix_undo_active (hc : c ≠ 0) (x : V) : mix μ c (undo μ c f) x = f x := by
  have hm : mean μ (undo μ c f) = mean μ f := mean_mix _ _ _
  change c * undo μ c f x + (1 - c) * mean μ (undo μ c f) = f x
  rw [hm, undo_formula μ c f hc, mul_div_cancel₀ _ hc, sub_add_cancel]

theorem mix_undo (h : Fits μ c f) (x : V) : mix μ c (undo μ c f) x = f x := by
  by_cases hc : c = 0
  · subst c
    simpa [undo, mix, reverseRate, mean_mix] using inactive μ f h x
  exact mix_undo_active _ _ _ hc x

/-- For a positive retention rate the floor is also necessary on every active axis. -/
theorem fits_iff_undo_nonneg (hc : 0 < c) :
    Fits μ c f ↔ ∀ v, 0 ≤ undo μ c f v := by
  unfold Fits
  apply forall_congr'
  intro v
  rw [undo_formula μ c f hc.ne', le_div_iff hc, zero_mul, sub_nonneg]

def act (x : V) : Option V → V
  | none => x
  | some v => v

def weight (μ : Base V) (c : ℝ) : Option V → ℝ
  | none => c
  | some v => (1 - c) * μ.mass v

theorem weight_total : ∑ a, weight μ c a = 1 := by
  rw [Fintype.sum_option]
  simp only [weight, ← mul_sum, μ.total]
  ring

theorem weight_action (x : V) :
    ∑ a, weight μ c a * f (act x a) = mix μ c f x := by
  rw [Fintype.sum_option]
  simp only [weight, act, mul_assoc, ← mul_sum, mean, mix]

end OneAxis

section Product

variable {I Y : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)]

/-- All the randomness that selects the restricted table. -/
abbrev Tape {I : Type*} (V : I → Type*) := ∀ i, Option (V i)

def fill (t : Tape V) (x : ∀ i, V i) : ∀ i, V i := fun i => act (x i) (t i)

def law (w : Y → ℝ) (F : ∀ i, Y → V i → ℝ) (x : ∀ i, V i) (y : Y) : ℝ :=
  w y * ∏ i, F i y (x i)

variable (μ : ∀ i, Base (V i)) (c : I → ℝ)
  (w : Y → ℝ) (F : ∀ i, Y → V i → ℝ)

def mass (t : Tape V) : ℝ := ∏ i, weight (μ i) (c i) (t i)

def average (g : Tape V → ℝ) : ℝ := ∑ t, mass μ c t * g t

def inverse : ∀ i, Y → V i → ℝ := fun i y => undo (μ i) (c i) (F i y)

def branch (t : Tape V) (x : ∀ i, V i) (y : Y) : ℝ :=
  law w (inverse μ c F) (fill t x) y

theorem sum_tensor (g : ∀ i, Option (V i) → ℝ) :
    ∑ t : Tape V, ∏ i, g i (t i) = ∏ i, ∑ a, g i a := by
  rw [prod_univ_sum (fun i => (univ : Finset (Option (V i)))) g, Fintype.piFinset_univ]

theorem mass_total : ∑ t, mass μ c t = 1 := by
  unfold mass
  rw [sum_tensor (V := V) (fun i => weight (μ i) (c i))]
  simp only [weight_total, prod_const_one]

theorem mass_nonneg (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (t : Tape V) : 0 ≤ mass μ c t := by
  apply prod_nonneg
  intro i _
  cases t i with
  | none => exact (hc i).1
  | some v => exact mul_nonneg (sub_nonneg.mpr (hc i).2) ((μ i).pos v).le

/-- Tensor action, including signed coefficients. The weight w is unchanged. -/
theorem average_law (x : ∀ i, V i) (y : Y) :
    average μ c (fun t => law w F (fill t x) y) =
      law w (fun i z => mix (μ i) (c i) (F i z)) x y := by
  let g : ∀ i, Option (V i) → ℝ :=
    fun i a => weight (μ i) (c i) a * F i y (act (x i) a)
  calc
    _ = w y * ∑ t : Tape V, ∏ i, g i (t i) := by
      unfold average
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      dsimp only [g, mass, law, fill]
      rw [prod_mul_distrib, mul_left_comm]
    _ = _ := by
      rw [sum_tensor g]
      simp only [g, weight_action, law]

/-- One common signed mixture for every output. -/
theorem inverse_law (x : ∀ i, V i) (y : Y) :
    law w (inverse μ c F) x y =
      average μ (fun i => reverseRate (c i)) (fun t => law w F (fill t x) y) :=
  (average_law μ (fun i => reverseRate (c i)) w F x y).symm

theorem restore (hfit : ∀ i y, Fits (μ i) (c i) (F i y)) (x : ∀ i, V i) (y : Y) :
    average μ c (fun t => branch μ c w F t x y) = law w F x y := by
  unfold branch
  rw [average_law]
  unfold law
  congr 1
  exact prod_congr rfl fun i _ => mix_undo _ _ _ (hfit i y) (x i)

theorem inverse_nonneg (hc : ∀ i, 0 ≤ c i) (hw : ∀ y, 0 ≤ w y)
    (hf : ∀ i y v, 0 ≤ F i y v) (hfit : ∀ i y, Fits (μ i) (c i) (F i y))
    (x : ∀ i, V i) (y : Y) : 0 ≤ law w (inverse μ c F) x y :=
  mul_nonneg (hw y) (prod_nonneg fun i _ => undo_nonneg _ _ _ (hc i) (hf i y) (hfit i y) _)

variable [Fintype Y]

theorem average_sum (g : Tape V → Y → ℝ) :
    average μ c (fun t => ∑ y, g t y) = ∑ y, average μ c (fun t => g t y) := by
  unfold average
  simp only [mul_sum]
  rw [sum_comm]

theorem average_const (a : ℝ) : average μ c (fun _ => a) = a := by
  unfold average
  rw [← sum_mul, mass_total, one_mul]

/-- Normalization uses neither positivity nor the width condition. -/
theorem inverse_total (hn : ∀ x, ∑ y, law w F x y = 1) (x : ∀ i, V i) :
    ∑ y, law w (inverse μ c F) x y = 1 := by
  simp_rw [inverse_law]
  rw [← average_sum]
  simp_rw [hn, average_const]

/-- Completions may change precisely the coordinates in A. -/
def agrees (A : Finset I) (x z : ∀ i, V i) : Prop := ∀ i, i ∉ A → z i = x i

def fiberMin (P : (∀ i, V i) → Y → ℝ) (A : Finset I) (x : ∀ i, V i) (y : Y) : ℝ :=
  sInf {a | ∃ z, agrees A x z ∧ P z y = a}

def hit (P : (∀ i, V i) → Y → ℝ) (A : Finset I) (x : ∀ i, V i) : ℝ :=
  1 - ∑ y, fiberMin P A x y

/-- The part of a group still present on a particular tape. -/
def live (A : Finset I) (t : Tape V) : Finset I :=
  A.filter fun i => (t i).isNone

theorem fiberMin_attained (P : (∀ i, V i) → Y → ℝ) (A : Finset I)
    (x z : ∀ i, V i) (y : Y) (hz : agrees A x z)
    (h : ∀ u, agrees A x u → P z y ≤ P u y) :
    fiberMin P A x y = P z y := by
  apply IsLeast.csInf_eq
  refine ⟨⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- Every branch ignores all discarded inputs, even if a replacement
happens to equal the input value. -/
theorem live_fiber (A : Finset I) (x : ∀ i, V i) (y : Y) (t : Tape V) :
    fiberMin (branch μ c w F t) (live A t) x y =
      fiberMin (branch μ c w F t) A x y := by
  unfold fiberMin
  congr 1
  ext a
  constructor
  · rintro ⟨z, hz, e⟩
    exact ⟨z, fun i hi => hz i (fun h => hi (mem_filter.mp h).1), e⟩
  · rintro ⟨z, hz, e⟩
    let u : ∀ i, V i := fun i => if (t i).isNone then z i else x i
    have hu : agrees (live A t) x u := by
      intro i hi
      dsimp [u]
      split
      · exact hz i (fun h => hi (mem_filter.mpr ⟨h, by assumption⟩))
      rfl
    have he : fill t u = fill t z := by
      funext i
      dsimp [fill, u]
      cases t i <;> rfl
    refine ⟨u, hu, ?_⟩
    unfold branch at e ⊢
    rwa [he]

/-- The completion may depend on y. It is chosen before the tape is known
and attains even the minima of branches of probability zero. -/
theorem common_min (hc : ∀ i, 0 ≤ c i) (hw : ∀ y, 0 ≤ w y)
    (hf : ∀ i y v, 0 ≤ F i y v) (hfit : ∀ i y, Fits (μ i) (c i) (F i y))
    (A : Finset I) (x : ∀ i, V i) (y : Y) :
    ∃ z, agrees A x z ∧ (∀ i ∈ A, ∀ v, F i y (z i) ≤ F i y v) ∧
      fiberMin (law w F) A x y = law w F z y ∧
      ∀ t, fiberMin (branch μ c w F t) A x y = branch μ c w F t z y := by
  have pick (i : I) : ∃ v, ∀ b, F i y v ≤ F i y b := by
    obtain ⟨v, _, hv⟩ := exists_min_image univ (F i y) ⟨x i, mem_univ _⟩
    exact ⟨v, fun b => hv b (mem_univ b)⟩
  let z : ∀ i, V i := fun i => if i ∈ A then (pick i).choose else x i
  have hz : agrees A x z := fun i hi => if_neg hi
  have hmin (i : I) (hi : i ∈ A) (v : V i) : F i y (z i) ≤ F i y v := by
    dsimp only [z]
    rw [if_pos hi]
    exact (pick i).choose_spec v
  have hle (u : ∀ i, V i) (hu : agrees A x u) (i : I) : F i y (z i) ≤ F i y (u i) := by
    by_cases hi : i ∈ A
    · exact hmin i hi _
    rw [hz i hi, hu i hi]
  refine ⟨z, hz, hmin, fiberMin_attained _ _ _ _ _ hz ?_, fun t =>
    fiberMin_attained _ _ _ _ _ hz ?_⟩
  · intro u hu
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod (fun i _ => hf i y _) (fun i _ => hle u hu i)) (hw y)
  · intro u hu
    apply mul_le_mul_of_nonneg_left _ (hw y)
    apply prod_le_prod (fun i _ => undo_nonneg _ _ _ (hc i) (hf i y) (hfit i y) _)
    intro i _
    apply (undo_le_iff _ _ _ (hc i) _ _).mpr
    dsimp only [fill]
    cases t i with
    | none => exact hle u hu i
    | some _ => exact le_rfl

theorem average_fiber (hc : ∀ i, 0 ≤ c i) (hw : ∀ y, 0 ≤ w y)
    (hf : ∀ i y v, 0 ≤ F i y v) (hfit : ∀ i y, Fits (μ i) (c i) (F i y))
    (A : Finset I) (x : ∀ i, V i) (y : Y) :
    average μ c (fun t => fiberMin (branch μ c w F t) (live A t) x y) =
      fiberMin (law w F) A x y := by
  obtain ⟨z, _, _, h, ht⟩ := common_min μ c w F hc hw hf hfit A x y
  simp_rw [live_fiber, ht, h]
  exact restore _ _ _ _ hfit z y

theorem average_sub (g k : Tape V → ℝ) :
    average μ c (fun t => g t - k t) = average μ c g - average μ c k := by
  simp only [average, mul_sub, sum_sub_distrib]

/-- Equation (3) commutes with the refresh mixture, for each fixed x and A. -/
theorem average_hit (hc : ∀ i, 0 ≤ c i) (hw : ∀ y, 0 ≤ w y)
    (hf : ∀ i y v, 0 ≤ F i y v) (hfit : ∀ i y, Fits (μ i) (c i) (F i y))
    (A : Finset I) (x : ∀ i, V i) :
    average μ c (fun t => hit (branch μ c w F t) (live A t) x) = hit (law w F) A x := by
  unfold hit
  rw [average_sub, average_const, average_sum]
  simp_rw [average_fiber μ c w F hc hw hf hfit]

end Product

section Bits

def fair : Base Bool where
  mass := fun _ => 1 / 2
  pos := fun _ => by norm_num
  total := by rw [Fintype.sum_bool]; norm_num

def logWidth (f : Bool → ℝ) : ℝ :=
  Real.log (max (f true) (f false) / min (f true) (f false))

def retain (d : ℝ) : ℝ := Real.tanh (d / 2)

theorem retain_eq (d : ℝ) :
    retain d = (Real.exp d - 1) / (Real.exp d + 1) := by
  have hd : Real.exp d = Real.exp (d / 2) * Real.exp (d / 2) := by
    rw [← Real.exp_add, add_halves]
  have hs : 0 < Real.exp d + 1 := add_pos (Real.exp_pos _) zero_lt_one
  have hp := (Real.exp_pos (d / 2)).ne'
  rw [retain, Real.tanh_eq_sinh_div_cosh,
    div_eq_div_iff (Real.cosh_pos _).ne' hs.ne', Real.sinh_eq, Real.cosh_eq, hd, Real.exp_neg]
  field_simp

theorem retain_range {d : ℝ} (hd : 0 ≤ d) : 0 ≤ retain d ∧ retain d ≤ 1 := by
  have h := Real.one_le_exp_iff.mpr hd
  have hs : 0 < Real.exp d + 1 := add_pos (Real.exp_pos _) zero_lt_one
  rw [retain_eq]
  exact ⟨div_nonneg (sub_nonneg.mpr h) hs.le, (div_le_iff hs).mpr (by linarith)⟩

theorem fair_mean (f : Bool → ℝ) : mean fair f = (f true + f false) / 2 := by
  rw [mean, Fintype.sum_bool]
  dsimp [fair]
  ring

/-- A two-point identity. It is this identity that gives the sharper
binary constant compared with a bound using only the maximum. -/
theorem fair_floor (f : Bool → ℝ) (d : ℝ) :
    (1 - retain d) * mean fair f =
      (max (f true) (f false) + min (f true) (f false)) / (Real.exp d + 1) := by
  rw [fair_mean, max_add_min, retain_eq]
  field_simp
  ring

theorem width_nonneg (f : Bool → ℝ) (hf : ∀ b, 0 < f b) : 0 ≤ logWidth f := by
  have hmin := lt_min (hf true) (hf false)
  apply Real.log_nonneg
  rw [le_div_iff hmin, one_mul]
  exact min_le_max

/-- For positive binary factors the paper's width cap is exactly the floor
condition, in both directions, even at d = 0. -/
theorem width_iff_fits (f : Bool → ℝ) (hf : ∀ b, 0 < f b) (d : ℝ) :
    logWidth f ≤ d ↔ Fits fair (retain d) f := by
  have hmin := lt_min (hf true) (hf false)
  have hmax := lt_of_lt_of_le (hf true) (le_max_left (f true) (f false))
  have hs : 0 < Real.exp d + 1 := add_pos (Real.exp_pos _) zero_lt_one
  have hflo : Fits fair (retain d) f ↔
      (1 - retain d) * mean fair f ≤ min (f true) (f false) := by
    constructor
    · exact fun h => le_min (h true) (h false)
    intro h b
    cases b
    · exact h.trans (min_le_right _ _)
    · exact h.trans (min_le_left _ _)
  rw [hflo, fair_floor, div_le_iff hs, logWidth,
    Real.log_le_iff_le_exp (div_pos hmax hmin), div_le_iff hmin]
  constructor <;> intro h <;> linarith

theorem retain_zero : retain 0 = 0 := by simp [retain]

theorem width_iff_undo_nonneg (f : Bool → ℝ) (hf : ∀ b, 0 < f b)
    {d : ℝ} (hd : 0 < d) :
    logWidth f ≤ d ↔ ∀ b, 0 ≤ undo fair (retain d) f b := by
  have hc : 0 < retain d := by
    rw [retain_eq]
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hd)) (add_pos (Real.exp_pos _) zero_lt_one)
  rw [width_iff_fits _ hf, fits_iff_undo_nonneg _ _ _ hc]

end Bits

section LeastRate

variable {V Y : Type*} [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y]

/-- The maximum over (output, value) is the maximum over outputs of
one minus the minimum factor divided by its mean. -/
def leastRate (μ : Base V) (G : Y → V → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun p : Y × V => 1 - G p.1 p.2 / mean μ (G p.1))

theorem mean_pos (μ : Base V) (f : V → ℝ) (hf : ∀ v, 0 < f v) : 0 < mean μ f :=
  sum_pos (fun v _ => mul_pos (μ.pos v) (hf v)) univ_nonempty

theorem leastRate_le_iff (μ : Base V) (G : Y → V → ℝ) (hg : ∀ y v, 0 < G y v)
    (c : ℝ) : leastRate μ G ≤ c ↔ ∀ y, Fits μ c (G y) := by
  rw [leastRate, sup'_le_iff]
  constructor
  · intro h y v
    exact (le_div_iff (mean_pos μ _ (hg y))).mp
      (sub_le_comm.mp (h (y, v) (mem_univ _)))
  · rintro h ⟨y, v⟩ _
    exact sub_le_comm.mpr ((le_div_iff (mean_pos μ _ (hg y))).mpr (h y v))

theorem leastRate_range (μ : Base V) (G : Y → V → ℝ) (hg : ∀ y v, 0 < G y v) :
    0 ≤ leastRate μ G ∧ leastRate μ G ≤ 1 := by
  constructor
  · obtain ⟨y⟩ := ‹Nonempty Y›
    have h := (leastRate_le_iff μ G hg _).mp le_rfl y
    have bound : (1 - leastRate μ G) * mean μ (G y) ≤ mean μ (G y) := by
      calc
        _ = (∑ v, μ.mass v) * ((1 - leastRate μ G) * mean μ (G y)) := by rw [μ.total, one_mul]
        _ ≤ _ := by
          rw [sum_mul]
          exact sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (h v) (μ.pos v).le)
    have : 1 - leastRate μ G ≤ 1 :=
      (mul_le_mul_right (mean_pos μ _ (hg y))).mp (by rwa [one_mul])
    exact (sub_le_self_iff 1).mp this
  · apply (leastRate_le_iff μ G hg _).mpr
    intro y v
    simpa using (hg y v).le

end LeastRate

section Channel

variable {I Y : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [Fintype Y]

/-- Conclusions of the channel construction. In particular, the order
statement concerns factors. A zero elsewhere may add minimizers of a row. -/
structure Refresh (μ : ∀ i, Base (V i)) (c : I → ℝ) (w : Y → ℝ)
    (F : ∀ i, Y → V i → ℝ) : Prop where
  rates : ∀ i, 0 ≤ c i ∧ c i ≤ 1
  tape_nonneg : ∀ t, 0 ≤ mass μ c t
  tape_total : ∑ t, mass μ c t = 1
  factors : ∀ i y v, 0 ≤ inverse μ c F i y v
  order : ∀ i y u v, inverse μ c F i y u ≤ inverse μ c F i y v ↔ F i y u ≤ F i y v
  nonneg : ∀ x y, 0 ≤ law w (inverse μ c F) x y
  normalized : ∀ x, ∑ y, law w (inverse μ c F) x y = 1
  recovery : ∀ x y, average μ c (fun t => branch μ c w F t x y) = law w F x y
  minimizer : ∀ A x y, ∃ z, agrees A x z ∧ (∀ i ∈ A, ∀ v, F i y (z i) ≤ F i y v) ∧
    fiberMin (law w F) A x y = law w F z y ∧
    ∀ t, fiberMin (branch μ c w F t) A x y = branch μ c w F t z y
  price : ∀ A x, average μ c (fun t => hit (branch μ c w F t) (live A t) x) =
    hit (law w F) A x

theorem independent_refresh (μ : ∀ i, Base (V i)) (c : I → ℝ)
    (w : Y → ℝ) (F : ∀ i, Y → V i → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hw : ∀ y, 0 ≤ w y)
    (hf : ∀ i y v, 0 ≤ F i y v) (hn : ∀ x, ∑ y, law w F x y = 1)
    (hfit : ∀ i y, Fits (μ i) (c i) (F i y)) : Refresh μ c w F := by
  have hlo (i : I) := (hc i).1
  exact {
    rates := hc
    tape_nonneg := mass_nonneg μ c hc
    tape_total := mass_total μ c
    factors := fun i y => undo_nonneg _ _ _ (hlo i) (hf i y) (hfit i y)
    order := fun i y => undo_le_iff _ _ _ (hlo i)
    nonneg := inverse_nonneg μ c w F hlo hw hf hfit
    normalized := inverse_total μ c w F hn
    recovery := restore μ c w F hfit
    minimizer := common_min μ c w F hlo hw hf hfit
    price := average_hit μ c w F hlo hw hf hfit
  }

variable [Nonempty Y]

/-- Review §4, with arbitrary finite full-support replacement laws. -/
theorem finite_refresh [∀ i, Nonempty (V i)] (μ : ∀ i, Base (V i))
    (w : Y → ℝ) (F : ∀ i, Y → V i → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hf : ∀ i y v, 0 < F i y v)
    (hn : ∀ x, ∑ y, law w F x y = 1) :
    Refresh μ (fun i => leastRate (μ i) (F i)) w F :=
  independent_refresh μ _ w F (fun i => leastRate_range _ _ (hf i)) hw
    (fun i y v => (hf i y v).le) hn
    (fun i => (leastRate_le_iff _ _ (hf i) _).mp le_rfl)

/-- Chapter 6, Theorem 4, width reduction. The dimension is unrestricted.
Only factor positivity, the log caps and the original channel are inputs. -/
theorem bit_refresh (d : I → ℝ) (w : Y → ℝ) (F : I → Y → Bool → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hf : ∀ i y b, 0 < F i y b)
    (hn : ∀ x, ∑ y, law w F x y = 1) (hd : ∀ i y, logWidth (F i y) ≤ d i) :
    Refresh (V := fun _ => Bool) (fun _ => fair) (fun i => retain (d i)) w F := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact independent_refresh _ _ _ _
    (fun i => retain_range ((width_nonneg _ (hf i y)).trans (hd i y))) hw
    (fun i z b => (hf i z b).le) hn
    (fun i z => (width_iff_fits _ (hf i z) _).mp (hd i z))

end Channel

section Excess

open scoped Classical

variable {I Y : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [Fintype Y]

def keepAll {I : Type*} {V : I → Type*} : Tape V := fun _ => none

theorem mass_keepAll (μ : ∀ i, Base (V i)) (c : I → ℝ) :
    mass μ c keepAll = ∏ i, c i := rfl

variable {μ : ∀ i, Base (V i)} {c : I → ℝ} {w : Y → ℝ} {F : ∀ i, Y → V i → ℝ}

/-- Exact accounting at a fixed input and group, for any conditional costs.
There is no tree assumption here. -/
theorem Refresh.split_excess (h : Refresh μ c w F) (A : Finset I) (x : ∀ i, V i)
    (cost : Tape V → ℝ) :
    average μ c cost - hit (law w F) A x =
      (∏ i, c i) * (cost keepAll - hit (law w (inverse μ c F)) A x) +
      ∑ t ∈ univ.erase (keepAll (V := V)), mass μ c t *
        (cost t - hit (branch μ c w F t) (live A t) x) := by
  have hlive : live A (keepAll (V := V)) = A := by simp [live, keepAll]
  rw [← h.price A x, ← average_sub]
  unfold average
  rw [← add_sum_erase _ _ (mem_univ (keepAll (V := V))), mass_keepAll]
  simp only [hlive]
  rfl

/-- Interface to an external base construction. On three bits, every tape
other than keepAll retains at most two coordinates. No tree is postulated
in the channel theorem. -/
theorem Refresh.transfer (h : Refresh μ c w F) (A : Finset I) (x : ∀ i, V i)
    (cost : Tape V → ℝ) (δ : ℝ)
    (hfull : cost keepAll - hit (law w (inverse μ c F)) A x ≤ δ)
    (hrest : ∀ t, t ≠ keepAll → cost t ≤ hit (branch μ c w F t) (live A t) x) :
    average μ c cost - hit (law w F) A x ≤ (∏ i, c i) * δ := by
  rw [h.split_excess]
  apply add_le_of_le_of_nonpos
  · exact mul_le_mul_of_nonneg_left hfull (prod_nonneg fun i _ => (h.rates i).1)
  · exact sum_nonpos fun t ht =>
      mul_nonpos_of_nonneg_of_nonpos (h.tape_nonneg t)
        (sub_nonpos.mpr (hrest t (mem_erase.mp ht).1))

theorem fewer_live (t : Tape V) (ht : t ≠ keepAll) :
    (live univ t).card < Fintype.card I := by
  rw [← card_univ]
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ht ?_⟩
  funext i
  have hi : (t i).isNone := (mem_filter.mp (h (mem_univ i))).2
  cases e : t i with
  | none => rfl
  | some _ => simp [e] at hi

/-- Conditional cost transfer for Chapter 6. Only the two bounds on
the supplied branch costs are delegated to the decision-tree analysis. -/
theorem three_bit_transfer [Nonempty Y] (d : Fin 3 → ℝ) (w : Y → ℝ)
    (F : Fin 3 → Y → Bool → ℝ) (hw : ∀ y, 0 ≤ w y) (hf : ∀ i y b, 0 < F i y b)
    (hn : ∀ x, ∑ y, law w F x y = 1) (hd : ∀ i y, logWidth (F i y) ≤ d i)
    (A : Finset (Fin 3)) (x : Fin 3 → Bool) (cost : (Fin 3 → Option Bool) → ℝ) :
    let μ : Fin 3 → Base Bool := fun _ => fair
    let c := fun i => retain (d i)
    cost keepAll - hit (law w (inverse μ c F)) A x ≤ 1 / 3 →
    (∀ t, (live univ t).card ≤ 2 → cost t ≤ hit (branch μ c w F t) (live A t) x) →
    average μ c cost - hit (law w F) A x ≤ (∏ i, Real.tanh (d i / 2)) / 3 := by
  intro μ c hfull hsmall
  have h := bit_refresh d w F hw hf hn hd
  rw [← mul_one_div]
  apply h.transfer A x cost _ hfull
  intro t ht
  apply hsmall t
  have hlt := fewer_live t ht
  rw [Fintype.card_fin] at hlt
  exact Nat.le_of_lt_succ hlt

end Excess

section Checks

/-- The signed inverse can take a positive factor outside the nonnegative cone. -/
theorem too_little_retention :
    undo fair (1 / 2) (fun b => if b then 4 else 1) false = -(1 / 2) := by
  rw [undo_formula _ _ _ (by norm_num), fair_mean]
  norm_num

/-- A single bit, two outputs. Each output separately has a nonnegative
inverse, but using different slopes loses normalization. -/
theorem output_dependent_rates :
    let F : Bool → Bool → ℝ := fun y b => if y = b then 3 / 4 else 1 / 4
    let c : Bool → ℝ := fun y => if y then 1 / 2 else 1
    (∀ b, ∑ y, F y b = 1) ∧
    (∀ y b, 0 ≤ undo fair (c y) (F y) b) ∧
    (∑ y, undo fair (c y) (F y) true) = 5 / 4 := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro b
    cases b <;> norm_num [Fintype.sum_bool]
  · intro y b
    cases y <;> cases b <;> norm_num [undo, mix, reverseRate, fair_mean]
  · norm_num [Fintype.sum_bool, undo, mix, reverseRate, fair_mean]

end Checks

end CubeProd

#print axioms CubeProd.undo_mix
#print axioms CubeProd.mix_undo_active
#print axioms CubeProd.width_iff_fits
#print axioms CubeProd.width_iff_undo_nonneg
#print axioms CubeProd.retain_zero
#print axioms CubeProd.leastRate_le_iff
#print axioms CubeProd.inverse_total
#print axioms CubeProd.common_min
#print axioms CubeProd.restore
#print axioms CubeProd.average_hit
#print axioms CubeProd.independent_refresh
#print axioms CubeProd.finite_refresh
#print axioms CubeProd.bit_refresh
#print axioms CubeProd.Refresh.split_excess
#print axioms CubeProd.Refresh.transfer
#print axioms CubeProd.three_bit_transfer
#print axioms CubeProd.too_little_retention
#print axioms CubeProd.output_dependent_rates
