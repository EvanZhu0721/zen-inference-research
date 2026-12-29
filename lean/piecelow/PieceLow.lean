import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Overlap from single-coordinate terms and local corrections

Lower sides of (1) and (2) in `derivations/log-pieces.md`.
The correction index need not be finite. Every use of a real infinite sum
in a comparison is justified by summability.
-/

noncomputable section
open Finset
open scoped Classical

namespace PieceLow

section Extrema

variable {D : Type*} [Fintype D] [Nonempty D]

def argLow (f : D → ℝ) : D := (univ.exists_min_image f univ_nonempty).choose

def argHigh (f : D → ℝ) : D := (univ.exists_max_image f univ_nonempty).choose

def low (f : D → ℝ) : ℝ := f (argLow f)

def high (f : D → ℝ) : ℝ := f (argHigh f)

theorem low_le (f : D → ℝ) (d : D) : low f ≤ f d :=
  (univ.exists_min_image f univ_nonempty).choose_spec.2 d (mem_univ d)

theorem le_high (f : D → ℝ) (d : D) : f d ≤ high f :=
  (univ.exists_max_image f univ_nonempty).choose_spec.2 d (mem_univ d)

end Extrema

variable {I Y E : Type*} {V : I → Type*}

abbrev Input (V : I → Type*) := (i : I) → V i

abbrev Singles (V : I → Type*) (Y : Type*) := (i : I) → Y → V i → ℝ

abbrev Corrections (V : I → Type*) (Y E : Type*) := E → Input V → Y → ℝ

/-- A completion agrees with the reference at every address outside A. -/
def Feasible (A : Finset I) (x z : Input V) : Prop := ∀ i, i ∉ A → z i = x i

theorem feasible_self (A : Finset I) (x : Input V) : Feasible A x x :=
  fun _ _ => rfl

/-- The full dependent product permits simultaneous choices at all addresses in A. -/
def splice (A : Finset I) (x choices : Input V) : Input V :=
  fun i => if i ∈ A then choices i else x i

theorem splice_feasible (A : Finset I) (x choices : Input V) :
    Feasible A x (splice A x choices) :=
  fun _ hi => if_neg hi

theorem splice_inside (A : Finset I) (x choices : Input V) {i : I} (hi : i ∈ A) :
    splice A x choices i = choices i := if_pos hi

variable [Fintype I] [∀ i, Fintype (V i)]

/-- Minimum over the actual fiber. The reference itself witnesses nonemptiness. -/
def minMass (P : Input V → Y → ℝ) (A : Finset I) (x : Input V) (y : Y) : ℝ :=
  letI : Nonempty {z // Feasible A x z} := ⟨⟨x, feasible_self A x⟩⟩
  low (fun z : {z // Feasible A x z} => P z.val y)

theorem minMass_le (P : Input V → Y → ℝ) {A : Finset I} {x z : Input V}
    (hz : Feasible A x z) (y : Y) : minMass P A x y ≤ P z y := by
  letI : Nonempty {z // Feasible A x z} := ⟨⟨x, feasible_self A x⟩⟩
  exact low_le (fun t : {z // Feasible A x z} => P t.val y) ⟨z, hz⟩

theorem minMass_attained (P : Input V → Y → ℝ) (A : Finset I) (x : Input V) (y : Y) :
    ∃ z, Feasible A x z ∧ minMass P A x y = P z y := by
  letI : Nonempty {z // Feasible A x z} := ⟨⟨x, feasible_self A x⟩⟩
  let t := argLow (fun t : {z // Feasible A x z} => P t.val y)
  exact ⟨t.val, t.property, rfl⟩

variable [Fintype Y]

/-- The overlap deficit h_A. A different minimizer is allowed at each output. -/
def hA (P : Input V → Y → ℝ) (A : Finset I) (x : Input V) : ℝ :=
  1 - ∑ y, minMass P A x y

theorem hA_congr (P : Input V → Y → ℝ) {A : Finset I} {x x' : Input V}
    (hx : Feasible A x x') : hA P A x = hA P A x' := by
  unfold hA
  congr 1
  apply sum_congr rfl
  intro y _
  obtain ⟨z, hz, he⟩ := minMass_attained P A x y
  obtain ⟨z', hz', he'⟩ := minMass_attained P A x' y
  apply le_antisymm
  · rw [he']
    exact minMass_le P (z := z') (fun i hi => (hz' i hi).trans (hx i hi)) y
  · rw [he]
    exact minMass_le P (z := z) (fun i hi => (hz i hi).trans (hx i hi).symm) y

/-- Only one normalized row is used in this sum. -/
theorem hA_eq_sum (P : Input V → Y → ℝ) (A : Finset I) (x w : Input V)
    (hw : ∑ y, P w y = 1) :
    hA P A x = ∑ y, (P w y - minMass P A x y) := by
  rw [sum_sub_distrib, hw, hA]

variable [∀ i, Nonempty (V i)]

def centered (u : Singles V Y) : Singles V Y :=
  fun i y t => u i y t - low (u i y)

/-- The completion minimizing all designated singles at this particular y. -/
def bottomRow (u : Singles V Y) (A : Finset I) (x : Input V) (y : Y) : Input V :=
  splice A x (fun i => argLow (u i y))

theorem bottomRow_feasible (u : Singles V Y) (A : Finset I) (x : Input V) (y : Y) :
    Feasible A x (bottomRow u A x y) := splice_feasible _ _ _

theorem bottomRow_spec (u : Singles V Y) (A : Finset I) (x : Input V) (y : Y)
    {i : I} (hi : i ∈ A) : u i y (bottomRow u A x y i) = low (u i y) := by
  rw [bottomRow, splice_inside _ _ _ hi]
  rfl

def total (ρ : Y → ℝ) (f : Singles V Y) (i : I) (t : V i) : ℝ :=
  ∑ y, ρ y * f i y t

def price (ρ : Y → ℝ) (f : Singles V Y) (A : Finset I) : ℝ :=
  ∑ i ∈ A, high (total ρ f i)

/-- One input chosen before seeing y. It maximizes each weighted total in A. -/
def topInput (ρ : Y → ℝ) (f : Singles V Y) (A : Finset I) (x : Input V) : Input V :=
  splice A x (fun i => argHigh (total ρ f i))

theorem topInput_feasible (ρ : Y → ℝ) (f : Singles V Y) (A : Finset I) (x : Input V) :
    Feasible A x (topInput ρ f A x) := splice_feasible _ _ _

theorem topInput_spec (ρ : Y → ℝ) (f : Singles V Y) (A : Finset I) (x : Input V)
    {i : I} (hi : i ∈ A) : total ρ f i (topInput ρ f A x i) = high (total ρ f i) := by
  rw [topInput, splice_inside _ _ _ hi]
  rfl

theorem price_eq_sum (ρ : Y → ℝ) (f : Singles V Y) (A : Finset I) (x : Input V) :
    price ρ f A = ∑ y, ρ y * ∑ i ∈ A, f i y (topInput ρ f A x i) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ hi => (topInput_spec ρ f A x hi).symm)

/-! ## Local corrections and their aggregate width -/

/-- The support may overestimate the addresses used, and different e may share it. -/
def LocalAt (S : E → Finset I) (v : Corrections V Y E) (y : Y) : Prop :=
  ∀ e w z, (∀ i ∈ S e, w i = z i) → v e w y = v e z y

/-- Both endpoint series must converge at this output. Keeping y explicit
lets the log theorem impose no such conditions off the support of Q. -/
structure BoundsAt (v : Corrections V Y E) (lo hi : E → Y → ℝ) (y : Y) : Prop where
  range : ∀ e w, lo e y ≤ v e w y ∧ v e w y ≤ hi e y
  lower : Summable (fun e => lo e y)
  upper : Summable (fun e => hi e y)

def width (lo hi : E → Y → ℝ) (y : Y) (e : E) : ℝ := hi e y - lo e y

/-- Charge each intersecting support exactly once. -/
def charge (S : E → Finset I) (A : Finset I) (r : E → ℝ) (e : E) : ℝ :=
  if Disjoint (S e) A then 0 else r e

def jointWidth (S : E → Finset I) (lo hi : E → Y → ℝ) (A : Finset I) (y : Y) : ℝ :=
  ∑' e, charge S A (width lo hi y) e

theorem summable_charge (S : E → Finset I) (A : Finset I) {r : E → ℝ}
    (hr : Summable r) : Summable (charge S A r) := by
  have hc : charge S A r = Set.indicator {e | ¬ Disjoint (S e) A} r := by
    funext e
    by_cases hd : Disjoint (S e) A <;> simp [Set.indicator, charge, hd]
  rw [hc]
  exact hr.indicator _

section Range

variable {v : Corrections V Y E} {lo hi : E → Y → ℝ} {S : E → Finset I} {y : Y}

theorem BoundsAt.summable_width (B : BoundsAt v lo hi y) : Summable (width lo hi y) :=
  B.upper.sub B.lower

theorem BoundsAt.summable_values (B : BoundsAt v lo hi y) (w : Input V) :
    Summable (fun e => v e w y) := by
  have h : Summable (fun e => v e w y - lo e y) :=
    Summable.of_nonneg_of_le (fun e => sub_nonneg.mpr (B.range e w).1)
      (fun e => sub_le_sub_right (B.range e w).2 _) B.summable_width
  simpa only [sub_add_cancel] using h.add B.lower

/-- A disjoint term cancels. All other changes cost at most one width each. -/
theorem corrections_le (B : BoundsAt v lo hi y) (hs : LocalAt S v y)
    {A : Finset I} {x w z : Input V} (hw : Feasible A x w) (hz : Feasible A x z) :
    (∑' e, v e z y) - (∑' e, v e w y) ≤ jointWidth S lo hi A y := by
  rw [← tsum_sub (B.summable_values z) (B.summable_values w)]
  refine tsum_le_tsum ?_ ((B.summable_values z).sub (B.summable_values w))
    (summable_charge S A B.summable_width)
  intro e
  by_cases hd : Disjoint (S e) A
  · have he : v e z y = v e w y := hs e z w (fun i hi' => by
      have h := disjoint_left.mp hd hi'
      exact (hz i h).trans (hw i h).symm)
    rw [charge, if_pos hd, he, sub_self]
  · rw [charge, if_neg hd]
    exact sub_le_sub (B.range e z).2 (B.range e w).1

end Range

/-! ## Comparing one fixed input to the output-dependent completions -/

def score (u : Singles V Y) (v : Corrections V Y E) (w : Input V) (y : Y) : ℝ :=
  (∑ i, u i y (w i)) + ∑' e, v e w y

theorem singles_gap (u : Singles V Y) {A : Finset I} {x w : Input V}
    (hw : Feasible A x w) (y : Y) :
    (∑ i, u i y (w i)) - (∑ i, u i y (bottomRow u A x y i)) =
      ∑ i ∈ A, centered u i y (w i) := by
  rw [← sum_sub_distrib]
  symm
  refine Eq.trans ?_ (sum_subset (subset_univ A) ?_)
  · apply sum_congr rfl
    intro i hi
    rw [bottomRow_spec u A x y hi]
    rfl
  · intro i _ hi
    rw [hw i hi, bottomRow_feasible u A x y i hi, sub_self]

theorem score_gap (u : Singles V Y) {v : Corrections V Y E}
    {S : E → Finset I} {lo hi : E → Y → ℝ} {y : Y} (B : BoundsAt v lo hi y)
    (hs : LocalAt S v y) {A : Finset I} {x w : Input V} (hw : Feasible A x w) :
    (∑ i ∈ A, centered u i y (w i)) - jointWidth S lo hi A y ≤
      score u v w y - score u v (bottomRow u A x y) y := by
  have hc := corrections_le B hs hw (bottomRow_feasible u A x y)
  rw [← singles_gap u hw y, score, score]
  linarith only [hc]

/-- One-sided scalar comparison, verified below for both laws. -/
def Slope (P s : Input V → Y → ℝ) (ρ : Y → ℝ) : Prop :=
  ∀ w z y, ρ y * max (s w y - s z y) 0 ≤ max (P w y - P z y) 0

section Comparison

variable {P : Input V → Y → ℝ} {u : Singles V Y} {v : Corrections V Y E}
    {S : E → Finset I} {lo hi : E → Y → ℝ} {ρ : Y → ℝ}

/-- The fiber minimum dominates the comparison with any particular completion
in the sense that the saving is at least the positive part of the difference. -/
theorem gap_to_minMass {A : Finset I} {x w z : Input V} (hw : Feasible A x w)
    (hz : Feasible A x z) (y : Y) :
    max (P w y - P z y) 0 ≤ P w y - minMass P A x y :=
  max_le (sub_le_sub_left (minMass_le P hz y) _) (sub_nonneg.mpr (minMass_le P hw y))

/-- The stronger, clipped comparison holds at every feasible fixed input w. -/
theorem clipped_lower (hn : ∀ w, ∑ y, P w y = 1) (hρ : ∀ y, 0 ≤ ρ y)
    (B : ∀ y, 0 < ρ y → BoundsAt v lo hi y) (hs : ∀ y, 0 < ρ y → LocalAt S v y)
    (link : Slope P (score u v) ρ)
    {A : Finset I} {x w : Input V} (hw : Feasible A x w) :
    (∑ y, ρ y * max ((∑ i ∈ A, centered u i y (w i)) - jointWidth S lo hi A y) 0)
      ≤ hA P A x := by
  rw [hA_eq_sum P A x w (hn w)]
  apply sum_le_sum
  intro y _
  rcases (hρ y).eq_or_lt with hy | hy
  · rw [← hy, zero_mul]
    exact sub_nonneg.mpr (minMass_le P hw y)
  have hg := score_gap u (B y hy) (hs y hy) hw
  exact (mul_le_mul_of_nonneg_left (max_le_max hg le_rfl) (hρ y)).trans
    ((link w (bottomRow u A x y) y).trans (gap_to_minMass hw (bottomRow_feasible u A x y) y))

/-- Maximization is outside the sum over outputs. Dropping the positive part
gives a difference of two separately computable prices. -/
theorem price_lower (hn : ∀ w, ∑ y, P w y = 1) (hρ : ∀ y, 0 ≤ ρ y)
    (B : ∀ y, 0 < ρ y → BoundsAt v lo hi y) (hs : ∀ y, 0 < ρ y → LocalAt S v y)
    (link : Slope P (score u v) ρ)
    (A : Finset I) (x : Input V) :
    price ρ (centered u) A - (∑ y, ρ y * jointWidth S lo hi A y) ≤ hA P A x := by
  rw [price_eq_sum ρ (centered u) A x, ← sum_sub_distrib]
  refine le_trans ?_ (clipped_lower hn hρ B hs link (topInput_feasible ρ (centered u) A x))
  apply sum_le_sum
  intro y _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hρ y)

end Comparison

/-! ## (1) Nonnegative pieces -/

def gMin (g : Corrections V Y E) (e : E) (y : Y) : ℝ :=
  low (fun w => g e w y)

def gMax (g : Corrections V Y E) (e : E) (y : Y) : ℝ :=
  high (fun w => g e w y)

def oscillation (g : Corrections V Y E) (e : E) : ℝ :=
  ∑ y, (gMax g e y - gMin g e y)

/-- The paper's finite sum of correction prices implies the pointwise
summability used in (1). For finite E, `Summable.of_finite` suffices directly. -/
theorem summable_of_prices {g : Corrections V Y E} (hg : ∀ e w y, 0 ≤ g e w y)
    (hm : Summable (fun e => high (fun w => ∑ y, g e w y))) (w : Input V) (y : Y) :
    Summable (fun e => g e w y) := by
  refine Summable.of_nonneg_of_le (fun e => hg e w y) ?_ hm
  intro e
  exact (single_le_sum (f := g e w) (fun t _ => hg e w t) (mem_univ y)).trans
    (le_high (fun z => ∑ t, g e z t) w)

/-- Pointwise summability suffices since there are only finitely many inputs.
No common maximizer of different correction terms is needed. -/
theorem exact_bounds {g : Corrections V Y E} (hg : ∀ e w y, 0 ≤ g e w y)
    (hsum : ∀ w y, Summable (fun e => g e w y)) (y : Y) :
    BoundsAt g (gMin g) (gMax g) y := by
  have hmax : Summable (fun e => gMax g e y) := by
    have hall : Summable (fun e => ∑ w, g e w y) :=
      summable_sum (f := fun w e => g e w y) (fun w _ => hsum w y)
    refine Summable.of_nonneg_of_le (fun e => hg e (argHigh (fun w => g e w y)) y) ?_ hall
    intro e
    exact single_le_sum (f := fun w => g e w y) (fun w _ => hg e w y)
      (mem_univ (argHigh (fun w => g e w y)))
  refine ⟨fun e w => ⟨low_le (fun t => g e t y) w, le_high (fun t => g e t y) w⟩,
    ?_, hmax⟩
  exact Summable.of_nonneg_of_le (fun e => hg e (argLow (fun w => g e w y)) y)
    (fun e => le_high (fun w => g e w y) (argLow (fun w => g e w y))) hmax

theorem summable_oscillation {g : Corrections V Y E}
    (B : ∀ y, BoundsAt g (gMin g) (gMax g) y) : Summable (oscillation g) :=
  summable_sum (f := width (gMin g) (gMax g)) (fun y _ => (B y).summable_width)

theorem sum_jointWidth {g : Corrections V Y E} (B : ∀ y, BoundsAt g (gMin g) (gMax g) y)
    (S : E → Finset I) (A : Finset I) :
    (∑ y, jointWidth S (gMin g) (gMax g) A y) = ∑' e, charge S A (oscillation g) e := by
  unfold jointWidth
  rw [← tsum_sum (f := fun y => charge S A (width (gMin g) (gMax g) y))
    (fun y _ => summable_charge S A (B y).summable_width)]
  apply tsum_congr
  intro e
  by_cases hd : Disjoint (S e) A <;> simp [charge, hd, width, oscillation]

/-- Adding a common baseline preserves score differences. -/
theorem additive_slope {P : Input V → Y → ℝ} {f : Singles V Y} {g : Corrections V Y E}
    {b : Y → ℝ} (hp : ∀ w y, P w y = b y + (∑ i, f i y (w i)) + ∑' e, g e w y) :
    Slope P (score f g) (fun _ => 1) := by
  intro w z y
  rw [hp w y, hp z y, add_assoc (b y), add_assoc (b y), add_sub_add_left_eq_sub, one_mul]
  exact le_rfl

/-- Equation (1), lower side. Only convergence, locality, nonnegativity of g,
zero minima of f and row normalization are needed. -/
theorem pieces_lower {P : Input V → Y → ℝ} {f : Singles V Y} {g : Corrections V Y E}
    {b : Y → ℝ} {S : E → Finset I}
    (hn : ∀ w, ∑ y, P w y = 1)
    (hp : ∀ w y, P w y = b y + (∑ i, f i y (w i)) + ∑' e, g e w y)
    (hf : ∀ i y, low (f i y) = 0) (hg : ∀ e w y, 0 ≤ g e w y)
    (hsum : ∀ w y, Summable (fun e => g e w y)) (hs : ∀ y, LocalAt S g y)
    (A : Finset I) (x : Input V) :
    (∑ i ∈ A, high (fun t => ∑ y, f i y t)) - (∑' e, charge S A (oscillation g) e)
      ≤ hA P A x := by
  have B := exact_bounds hg hsum
  have h := price_lower hn (fun _ => zero_le_one) (fun y _ => B y) (fun y _ => hs y)
    (additive_slope hp) A x
  rw [← sum_jointWidth B S A]
  have hu (i : I) : total (fun _ => 1) (centered f) i = fun t => ∑ y, f i y t := by
    funext t
    simp only [total, centered, hf, sub_zero, one_mul]
  simpa only [price, hu, one_mul] using h

/-! ## (2) Additive log ratios -/

/-- A lower endpoint for the log score. This is -a(y) and can have either sign. -/
def lowerScore (u : Singles V Y) (lo : E → Y → ℝ) (y : Y) : ℝ :=
  (∑ i, low (u i y)) + ∑' e, lo e y

def logWeight (Q : Y → ℝ) (u : Singles V Y) (lo : E → Y → ℝ) (y : Y) : ℝ :=
  Q y * Real.exp (lowerScore u lo y)

theorem lowerScore_le (u : Singles V Y) {v : Corrections V Y E} {lo hi : E → Y → ℝ}
    {y : Y} (B : BoundsAt v lo hi y) (w : Input V) :
    lowerScore u lo y ≤ score u v w y := by
  refine add_le_add (sum_le_sum (fun i _ => low_le (u i y) (w i))) ?_
  exact tsum_le_tsum (fun e => (B.range e w).1) B.lower (B.summable_values w)

/-- The tangent at t suffices when s ≥ t. For s < t the left side vanishes.
Replacing both positive parts by signed differences would be invalid. -/
theorem exp_slope {L s t : ℝ} (ht : L ≤ t) :
    Real.exp L * max (s - t) 0 ≤ max (Real.exp s - Real.exp t) 0 := by
  rcases le_total t s with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht)
      (sub_nonneg.mpr h)) ?_
    have hk := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s - t)) (Real.exp_pos t).le
    rw [← Real.exp_add, show t + (s - t) = s by ring] at hk
    linarith only [hk]
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact le_max_right _ _

/-- The log hypothesis is needed only where the reference law is positive.
Stating positivity explicitly avoids using the totalized log at zero. -/
def LogRatio (P : Input V → Y → ℝ) (Q : Y → ℝ) (u : Singles V Y)
    (v : Corrections V Y E) : Prop :=
  ∀ w y, 0 < Q y → 0 < P w y ∧ Real.log (P w y / Q y) = score u v w y

theorem LogRatio.factor {P : Input V → Y → ℝ} {Q : Y → ℝ} {u : Singles V Y}
    {v : Corrections V Y E} (hp : LogRatio P Q u v) (w : Input V) {y : Y} (hy : 0 < Q y) :
    P w y = Q y * Real.exp (score u v w y) := by
  obtain ⟨hpos, hlog⟩ := hp w y hy
  rw [← hlog, Real.exp_log (div_pos hpos hy), mul_div_cancel₀ _ hy.ne']

theorem log_slope {P : Input V → Y → ℝ} {Q : Y → ℝ} {u : Singles V Y}
    {v : Corrections V Y E} {lo hi : E → Y → ℝ} (hq : ∀ y, 0 ≤ Q y)
    (hp : LogRatio P Q u v) (B : ∀ y, 0 < Q y → BoundsAt v lo hi y) :
    Slope P (score u v) (logWeight Q u lo) := by
  intro w z y
  rcases (hq y).eq_or_lt with hy | hy
  · rw [logWeight, ← hy, zero_mul, zero_mul]
    exact le_max_right _ _
  · rw [logWeight, mul_assoc, hp.factor w hy, hp.factor z hy, ← mul_sub]
    refine le_trans (mul_le_mul_of_nonneg_left
      (exp_slope (s := score u v w y) (lowerScore_le u (B y hy) z)) hy.le) ?_
    rw [mul_max_of_nonneg _ _ hy.le, mul_zero]

/-- Equation (2), lower side. The same single input maximizes the weighted
totals for all coordinates in A. The penalty counts each touching term once. -/
theorem log_pieces_lower {P : Input V → Y → ℝ} {Q : Y → ℝ} {u : Singles V Y}
    {v : Corrections V Y E} {S : E → Finset I} {lo hi : E → Y → ℝ}
    (hn : ∀ w, ∑ y, P w y = 1) (hq : ∀ y, 0 ≤ Q y)
    (hp : LogRatio P Q u v) (B : ∀ y, 0 < Q y → BoundsAt v lo hi y)
    (hs : ∀ y, 0 < Q y → LocalAt S v y)
    (A : Finset I) (x : Input V) :
    price (logWeight Q u lo) (centered u) A -
      (∑ y, Q y * (Real.exp (lowerScore u lo y) * jointWidth S lo hi A y)) ≤ hA P A x := by
  simp_rw [← mul_assoc]
  have support (y : Y) (h : 0 < logWeight Q u lo y) : 0 < Q y :=
    pos_of_mul_pos_left h (Real.exp_pos _).le
  exact price_lower hn (fun y => mul_nonneg (hq y) (Real.exp_pos _).le)
    (fun y h => B y (support y h)) (fun y h => hs y (support y h)) (log_slope hq hp B) A x

/-! ## Two failure modes -/

/-- For a strictly descending pair, even with a valid common lower endpoint,
the signed inequality goes strictly the wrong way. -/
theorem signed_drop_fails {L s t : ℝ} (hL : L ≤ s) (hst : s < t) :
    Real.exp s - Real.exp t < Real.exp L * (s - t) := by
  have ht := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_pos.mpr hst).ne')
    (Real.exp_pos s)
  rw [← Real.exp_add, show s + (t - s) = t by ring] at ht
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr hL)
    (sub_nonpos.mpr hst.le))
  linarith only [ht]

namespace Copy

variable [Nontrivial Y]

/-- A single private address holds an element of the output alphabet. -/
def piece (y t : Y) : ℝ := if t = y then 1 else 0

def law (w : Unit → Y) (y : Y) : ℝ := piece y (w ())

theorem piece_low (y : Y) : low (piece y) = 0 := by
  obtain ⟨t, ht⟩ := exists_ne y
  apply le_antisymm
  · simpa [piece, ht] using low_le (piece y) t
  · unfold low piece
    split <;> simp

theorem piece_total (t : Y) : ∑ y, piece y t = 1 := by simp [piece]

theorem deficit (x : Unit → Y) : hA (V := fun _ : Unit => Y) law univ x = 1 := by
  have hz (y : Y) : minMass (V := fun _ : Unit => Y) law univ x y = 0 := by
    let z : Unit → Y := fun _ => argLow (piece y)
    have hf : Feasible (V := fun _ : Unit => Y) univ x z :=
      fun i hi => (hi (mem_univ i)).elim
    obtain ⟨w, _, hw⟩ := minMass_attained law univ x y
    apply le_antisymm
    · exact (minMass_le law hf y).trans_eq (piece_low y)
    · rw [hw, ← piece_low y]
      exact low_le (piece y) (w ())
  simp only [hA, hz, sum_const_zero, sub_zero]

/-- Taking a fresh maximum at each output would give the alphabet size
instead of one, even for a normalized law with zero single-term minima. -/
theorem wrong_order (x : Unit → Y) :
    high (fun t => ∑ y : Y, piece y t) = hA (V := fun _ : Unit => Y) law univ x ∧
    hA (V := fun _ : Unit => Y) law univ x < ∑ y : Y, high (piece y) := by
  have hmax (y : Y) : high (piece y) = 1 := by
    apply le_antisymm
    · unfold high piece
      split <;> simp
    · simpa [piece] using le_high (piece y) y
  rw [deficit]
  refine ⟨piece_total _, ?_⟩
  simp only [hmax, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card Y)

end Copy

end PieceLow

#print axioms PieceLow.pieces_lower
#print axioms PieceLow.log_pieces_lower
#print axioms PieceLow.exp_slope
#print axioms PieceLow.clipped_lower
#print axioms PieceLow.signed_drop_fails
#print axioms PieceLow.Copy.wrong_order
