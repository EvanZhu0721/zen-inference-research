import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Representative selection for a finite channel

All expectations use real probabilities and natural logarithms. A label is a
bin, possibly empty. Channel rows and the input prior may have zeros.
-/

open Finset
open scoped BigOperators
noncomputable section

namespace MIRep

variable {A Z Y : Type*} [Fintype A] [Fintype Z] [Fintype Y]

/-- Probability mass on a finite type. -/
structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  nn : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law

instance : CoeFun (Law A) (fun _ => A → ℝ) := ⟨mass⟩

def E (p : Law A) (f : A → ℝ) : ℝ := ∑ a, p a * f a

theorem ext {p q : Law A} (h : ∀ a, p a = q a) : p = q := by
  cases p
  cases q
  congr 1
  exact funext h

variable (p : Law A)

theorem E_const (b : ℝ) : p.E (fun _ => b) = b := by
  rw [E, ← sum_mul, p.total, one_mul]

theorem E_add (f g : A → ℝ) : p.E (fun a => f a + g a) = p.E f + p.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_sub (f g : A → ℝ) : p.E (fun a => f a - g a) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_scale (b : ℝ) (f : A → ℝ) :
    p.E (fun a => b * f a) = b * p.E f := by
  rw [E, E, mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem E_sum (s : Finset Z) (f : Z → A → ℝ) :
    p.E (fun a => ∑ z ∈ s, f z a) = ∑ z ∈ s, p.E (f z) := by
  simp only [E, mul_sum]
  rw [sum_comm]

theorem E_comm (q : Law Z) (f : A → Z → ℝ) :
    p.E (fun a => q.E (f a)) = q.E (fun z => p.E (fun a => f a z)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem E_le {f g : A → ℝ} (h : ∀ a, 0 < p a → f a ≤ g a) : p.E f ≤ p.E g := by
  apply sum_le_sum
  intro a _
  rcases (p.nn a).eq_or_lt with he | ha
  · rw [← he, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h a ha) ha.le

theorem E_congr {f g : A → ℝ} (h : ∀ a, 0 < p a → f a = g a) : p.E f = p.E g :=
  le_antisymm (p.E_le fun a ha => (h a ha).le) (p.E_le fun a ha => (h a ha).ge)

theorem E_nn {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ p.E f :=
  sum_nonneg fun a _ => mul_nonneg (p.nn a) (h a)

theorem has_atom : ∃ a, 0 < p a := by
  by_contra! h
  have ha : ∑ a, p a ≤ 0 := sum_nonpos fun a _ => h a
  rw [p.total] at ha
  exact (not_le_of_gt one_pos) ha

theorem E_pos {f : A → ℝ} (h : ∀ a, 0 < p a → 0 < f a) : 0 < p.E f := by
  obtain ⟨a, ha⟩ := p.has_atom
  refine sum_pos' (fun b _ => ?_) ⟨a, mem_univ a, mul_pos ha (h a ha)⟩
  rcases (p.nn b).eq_or_lt with he | hb
  · rw [← he, zero_mul]
  exact (mul_pos hb (h b hb)).le

theorem exists_ge (f : A → ℝ) : ∃ a, 0 < p a ∧ p.E f ≤ f a := by
  by_contra! h
  have ht := p.E_pos (f := fun a => p.E f - f a) fun a ha => sub_pos.mpr (h a ha)
  rw [E_sub, E_const, sub_self] at ht
  exact lt_irrefl _ ht

end Law

variable [DecidableEq Z]

/-! ## Independent draws, one per label -/

section Draws

variable (q : Z → Law A)

def draws : Law (Z → A) where
  mass r := ∏ z, q z (r z)
  nn r := prod_nonneg fun z _ => (q z).nn (r z)
  total := by
    rw [← Fintype.prod_sum (fun z a => q z a)]
    simp only [Law.total, prod_const_one]

theorem draws_support {r : Z → A} (hr : 0 < draws q r) (z : Z) :
    0 < q z (r z) := by
  refine ((q z).nn _).lt_of_ne ?_
  intro hz
  exact hr.ne' (prod_eq_zero (mem_univ z) hz.symm)

theorem draws_prod (F : Z → A → ℝ) :
    (draws q).E (fun r => ∏ z, F z (r z)) = ∏ z, (q z).E (F z) := by
  simp only [Law.E, draws, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun z a => q z a * F z a)).symm

private def pick (z : Z) (f : A → ℝ) (i : Z) : A → ℝ :=
  fun a => if z = i then f a else 1

private theorem prod_pick (z : Z) (f : A → ℝ) (r : Z → A) :
    (∏ i, pick z f i (r i)) = f (r z) :=
  Fintype.prod_ite_eq z (fun i => f (r i))

private theorem prod_E_pick (z : Z) (f : A → ℝ) :
    (∏ i, (q i).E (pick z f i)) = (q z).E f := by
  refine Eq.trans ?_ (Fintype.prod_ite_eq z (fun i => (q i).E f))
  apply prod_congr rfl
  intro i _
  unfold pick
  by_cases h : z = i <;> simp only [h, if_true, if_false, Law.E_const]

theorem draws_one (z : Z) (f : A → ℝ) :
    (draws q).E (fun r => f (r z)) = (q z).E f := by
  simpa only [prod_pick, prod_E_pick] using draws_prod q (pick z f)

theorem draws_two {z t : Z} (hne : t ≠ z) (f g : A → ℝ) :
    (draws q).E (fun r => f (r z) * g (r t)) = (q z).E f * (q t).E g := by
  have h (i : Z) : (q i).E (fun a => pick z f i a * pick t g i a) =
      (q i).E (pick z f i) * (q i).E (pick t g i) := by
    unfold pick
    by_cases hi : z = i
    · subst i
      simp only [hne, if_false, if_true, mul_one, Law.E_const]
    simp only [hi, if_false, one_mul, Law.E_const]
  simpa only [prod_mul_distrib, prod_pick, h, prod_E_pick] using
    draws_prod q (fun i a => pick z f i a * pick t g i a)

end Draws

/-! ## Channel quantities -/

def output (ν : Law A) (K : A → Law Y) (y : Y) : ℝ :=
  ν.E (fun a => K a y)

def joint (ν : Law A) (K : A → Law Y) (f : A → Y → ℝ) : ℝ :=
  ν.E (fun a => (K a).E (f a))

def independent (ν : Law A) (K : A → Law Y) (f : A → Y → ℝ) : ℝ :=
  ν.E (fun a => ∑ y, f a y * output ν K y)

/-- Information in channel form, with the label as input. -/
def info (w : Law Z) (L : Z → Law Y) : ℝ :=
  joint w L (fun z y => Real.log (L z y / output w L y))

/-- The product-law expectation for a given representative map. -/
def cost (w : Law Z) (K : A → Law Y) (f : A → Y → ℝ) (r : Z → A) : ℝ :=
  independent w (K ∘ r) (f ∘ r)

def rest (w : Law Z) (z : Z) (b : Z → ℝ) : ℝ :=
  ∑ t ∈ univ.erase z, w t * b t

theorem split_E (w : Law Z) (z : Z) (b : Z → ℝ) :
    w z * b z + rest w z b = w.E b :=
  add_sum_erase univ (fun t => w t * b t) (mem_univ z)

theorem rest_le (w : Law Z) (z : Z) (b : Z → ℝ) (hb : 0 ≤ b z) :
    rest w z b ≤ w.E b :=
  (le_add_of_nonneg_left (mul_nonneg (w.nn z) hb)).trans_eq (split_E w z b)


/-! ## Diagonal and off-diagonal terms -/

section Averages

variable (w : Law Z) (q : Z → Law A) (K : A → Law Y) (f : A → Y → ℝ)

def selfTerm (r : Z → A) : ℝ :=
  w.E (fun z => w z * (K (r z)).E (f (r z)))

def crossTerm (r : Z → A) : ℝ :=
  w.E (fun z => ∑ y, f (r z) y * rest w z (fun t => K (r t) y))

theorem cost_split (r : Z → A) :
    cost w K f r = selfTerm w K f r + crossTerm w K f r := by
  unfold cost independent selfTerm crossTerm
  rw [← Law.E_add]
  apply congrArg w.E
  funext z
  simp only [Function.comp_apply, Law.E, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  change f (r z) y * w.E (fun t => K (r t) y) = _
  rw [← split_E w z]
  ring

theorem mean_self :
    (draws q).E (selfTerm w K f) =
      w.E (fun z => w z * (q z).E (fun a => (K a).E (f a))) := by
  unfold selfTerm
  rw [Law.E_comm]
  apply congrArg w.E
  funext z
  rw [Law.E_scale, draws_one q z (fun a => (K a).E (f a))]

/-- Remove the sampled label before factoring the two coordinates. -/
theorem mean_cross_cell (z : Z) (y : Y) :
    (draws q).E (fun r => f (r z) y * rest w z (fun t => K (r t) y)) =
      (q z).E (fun a => f a y) * rest w z (fun t => output (q t) K y) := by
  simp only [rest, mul_sum]
  rw [Law.E_sum]
  apply sum_congr rfl
  intro t ht
  have hne := (mem_erase.mp ht).1
  simp_rw [mul_left_comm (f _ y) (w t)]
  rw [Law.E_scale, draws_two q hne (fun a => f a y) (fun a => K a y)]
  exact mul_left_comm _ _ _

theorem mean_cross :
    (draws q).E (crossTerm w K f) =
      w.E (fun z => ∑ y, (q z).E (fun a => f a y) *
        rest w z (fun t => output (q t) K y)) := by
  unfold crossTerm
  rw [Law.E_comm]
  apply congrArg w.E
  funext z
  rw [Law.E_sum]
  exact sum_congr rfl fun y _ => mean_cross_cell w q K f z y

end Averages

/-- An equality of the original law and the mixture of conditional laws,
tested against every real function on the finite input space. -/
def Mixture (ν : Law A) (w : Law Z) (q : Z → Law A) : Prop :=
  ∀ F : A → ℝ, w.E (fun z => (q z).E F) = ν.E F

section Bounds

variable {ν : Law A} {w : Law Z} {q : Z → Law A}
  (hm : Mixture ν w q) (K : A → Law Y) (f : A → Y → ℝ)

theorem mean_joint :
    (draws q).E (fun r => joint w (K ∘ r) (f ∘ r)) = joint ν K f := by
  unfold joint
  rw [Law.E_comm, ← hm]
  apply congrArg w.E
  funext z
  exact draws_one q z (fun a => (K a).E (f a))

theorem mean_self_le {b : ℝ} (hb : ∀ z, w z ≤ b) (hf : ∀ a y, 0 ≤ f a y) :
    (draws q).E (selfTerm w K f) ≤ b * joint ν K f := by
  rw [mean_self, joint, ← hm, ← Law.E_scale]
  exact w.E_le fun z _ => mul_le_mul_of_nonneg_right (hb z)
    ((q z).E_nn fun a => (K a).E_nn (hf a))

theorem mean_cross_le (hf : ∀ a y, 0 ≤ f a y) :
    (draws q).E (crossTerm w K f) ≤ independent ν K f := by
  rw [mean_cross, independent, ← hm]
  apply w.E_le
  intro z _
  rw [Law.E_sum]
  apply sum_le_sum
  intro y _
  have hout : w.E (fun t => output (q t) K y) = output ν K y :=
    hm (fun a => K a y)
  have hrest := (rest_le w z (fun t => output (q t) K y)
    ((q z).E_nn fun a => (K a).nn y)).trans_eq hout
  simp_rw [mul_comm (f _ y) (output ν K y)]
  rw [Law.E_scale, mul_comm (output ν K y)]
  exact mul_le_mul_of_nonneg_left hrest ((q z).E_nn fun a => hf a y)

theorem mean_cost_le {b : ℝ} (hb : ∀ z, w z ≤ b) (hf : ∀ a y, 0 ≤ f a y) :
    (draws q).E (cost w K f) ≤ b * joint ν K f + independent ν K f := by
  change (draws q).E (fun r => cost w K f r) ≤ _
  simp_rw [cost_split]
  rw [Law.E_add]
  exact add_le_add (mean_self_le hm K f hb hf) (mean_cross_le hm K f hf)

end Bounds

/-! ## The logarithmic bound

Use the supporting line of log at any positive budget C. Multiplication
by the channel mass comes before summation. Thus a zero channel mass
leaves a nonpositive term on the lower-bound side.
-/

theorem log_cell {k m t C : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hC : 0 < C) (hs : 0 < k → 0 < m ∧ 0 < t) :
    k * (Real.log t - Real.log C + 1) - C⁻¹ * (t * m) ≤ k * Real.log (k / m) := by
  rcases hk.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
    exact sub_nonpos.mpr (mul_nonneg (inv_pos.mpr hC).le (mul_nonneg ht hm))
  obtain ⟨hm', ht'⟩ := hs h
  have hl := Real.log_le_sub_one_of_pos (div_pos (div_pos ht' hC) (div_pos h hm'))
  rw [Real.log_div (div_pos ht' hC).ne' (div_pos h hm').ne',
      Real.log_div ht'.ne' hC.ne'] at hl
  have he : k * (t / C / (k / m)) = C⁻¹ * (t * m) := by
    field_simp
    ring
  linarith only [mul_le_mul_of_nonneg_left hl h.le, he]

theorem log_row (p : Law Y) (m t : Y → ℝ) {C : ℝ} (hC : 0 < C)
    (hm : ∀ y, 0 ≤ m y) (ht : ∀ y, 0 ≤ t y)
    (hs : ∀ y, 0 < p y → 0 < m y ∧ 0 < t y) :
    p.E (fun y => Real.log (t y)) - Real.log C + 1 - C⁻¹ * (∑ y, t y * m y) ≤
      p.E (fun y => Real.log (p y / m y)) := by
  have h := sum_le_sum (s := univ) fun y _ => log_cell (p.nn y) (hm y) (ht y) hC (hs y)
  rw [sum_sub_distrib, ← mul_sum] at h
  change p.E (fun y => Real.log (t y) - Real.log C + 1) - _ ≤ _ at h
  rwa [Law.E_add, Law.E_sub, Law.E_const, Law.E_const] at h

theorem output_pos (w : Law Z) (L : Z → Law Y) {z : Z} {y : Y}
    (hz : 0 < w z) (hy : 0 < L z y) : 0 < output w L y :=
  (mul_pos hz hy).trans_le (single_le_sum
    (f := fun t => w t * L t y) (fun t _ => mul_nonneg (w.nn t) ((L t).nn y)) (mem_univ z))

/-- A finite-channel variational inequality with an arbitrary scale. -/
theorem info_tangent (w : Law Z) (L : Z → Law Y) (t : Z → Y → ℝ)
    {C : ℝ} (hC : 0 < C) (ht : ∀ z y, 0 ≤ t z y)
    (hs : ∀ z, 0 < w z → ∀ y, 0 < L z y → 0 < t z y) :
    joint w L (fun z y => Real.log (t z y)) - Real.log C + 1 -
      C⁻¹ * independent w L t ≤ info w L := by
  have h := w.E_le fun z hz => log_row (L z) (output w L) (t z) hC
    (fun y => w.E_nn fun i => (L i).nn y) (ht z)
    (fun y hy => ⟨output_pos w L hz hy, hs z hz y hy⟩)
  rw [Law.E_sub, Law.E_add, Law.E_sub, Law.E_const, Law.E_const, Law.E_scale] at h
  exact h

theorem mean_cost_pos (w : Law Z) (q : Z → Law A) (K : A → Law Y) (f : A → Y → ℝ)
    (hf : ∀ a y, 0 ≤ f a y)
    (hs : ∀ z a, 0 < q z a → ∀ y, 0 < K a y → 0 < f a y) :
    0 < (draws q).E (cost w K f) := by
  apply (draws q).E_pos
  intro r hr
  apply w.E_pos
  intro z hz
  obtain ⟨y, hy⟩ := (K (r z)).has_atom
  exact sum_pos' (fun j _ => mul_nonneg (hf (r z) j)
    (w.E_nn fun i => (K (r i)).nn j)) ⟨y, mem_univ y,
      mul_pos (hs z _ (draws_support q hr z) y hy) (output_pos w (K ∘ r) hz hy)⟩

/-- Jensen's step averaged over the actual product law of the representatives.
The scale can be any positive upper bound on their mean product-law cost. -/
theorem mean_info_ge {ν : Law A} {w : Law Z} {q : Z → Law A}
    (hm : Mixture ν w q) (K : A → Law Y) (f : A → Y → ℝ)
    (hf : ∀ a y, 0 ≤ f a y)
    (hs : ∀ z a, 0 < q z a → ∀ y, 0 < K a y → 0 < f a y)
    {C : ℝ} (hcost : (draws q).E (cost w K f) ≤ C) :
    joint ν K (fun a y => Real.log (f a y)) - Real.log C ≤
      (draws q).E (fun r => info w (K ∘ r)) := by
  have hC := (mean_cost_pos w q K f hf hs).trans_le hcost
  have h := (draws q).E_le fun r hr =>
    info_tangent w (K ∘ r) (f ∘ r) hC (fun z => hf (r z))
      (fun z _ => hs z _ (draws_support q hr z))
  rw [Law.E_sub, Law.E_add, Law.E_sub, Law.E_const, Law.E_const, Law.E_scale] at h
  change (draws q).E (fun r => joint w (K ∘ r) ((fun a y => Real.log (f a y)) ∘ r)) -
    Real.log C + 1 - C⁻¹ * (draws q).E (cost w K f) ≤ _ at h
  rw [mean_joint hm] at h
  have hle := mul_le_mul_of_nonneg_left hcost (inv_pos.mpr hC).le
  rw [inv_mul_cancel hC.ne'] at hle
  exact le_trans (by linarith only [hle]) h

/-! ## Matching the density-ratio expression exactly

With zero channel entries the unmasked product-law cost above can be
strictly larger than the expectation of the ratio in the selection lemma.
Here we compute that expectation and prove the log bound at its exact value.
-/

section Ratio

variable (w : Law Z) (q : Z → Law A) (K : A → Law Y) (f : A → Y → ℝ)

/-- Restrict each row of the test to the support of that channel row. -/
def supported (a : A) (y : Y) : ℝ := if K a y = 0 then 0 else f a y

theorem E_supported (a : A) (F : ℝ → ℝ) :
    (K a).E (fun y => F (supported K f a y)) = (K a).E (fun y => F (f a y)) :=
  (K a).E_congr fun y hy => by rw [supported, if_neg hy.ne']

/-- Both orientations of the density ratio on a sampled cell.
In particular, the logarithm sees two strictly positive densities. -/
theorem density_ratios (ν : Law A) (r : Z → A) {z : Z} {y : Y}
    (hz : 0 < w z) (ha : 0 < ν (r z)) (hy : 0 < K (r z) y) :
    let μ := output ν K y
    let k := fun a => K a y / μ
    let m := w.E (fun t => k (r t))
    0 < μ ∧ 0 < k (r z) ∧ 0 < m ∧
      m / k (r z) = output w (K ∘ r) y / K (r z) y ∧
      k (r z) / m = K (r z) y / output w (K ∘ r) y := by
  have hμ := output_pos ν K ha hy
  have hm := output_pos w (K ∘ r) hz hy
  have he : w.E (fun t => K (r t) y / output ν K y) =
      output w (K ∘ r) y / output ν K y := by
    simp only [Law.E, output, Function.comp_apply, ← mul_div_assoc, ← sum_div]
  dsimp only
  rw [he]
  refine ⟨hμ, div_pos hy hμ, div_pos hm hμ, ?_, ?_⟩
  · field_simp
  field_simp

/-- In the finite model the common reference mass cancels from the two
densities on every sampled cell. The expectation uses the selected joint law. -/
def ratioCost (r : Z → A) : ℝ :=
  joint w (K ∘ r) (fun z y => f (r z) y * output w (K ∘ r) y / K (r z) y)

theorem ratio_cost_eq (r : Z → A) :
    ratioCost w K f r = cost w K (supported K f) r := by
  unfold ratioCost joint cost independent
  apply congrArg w.E
  funext z
  apply sum_congr rfl
  intro y _
  simp only [Function.comp_apply, supported]
  by_cases h : K (r z) y = 0
  · simp only [h, if_true, zero_mul]
  rw [if_neg h, mul_div_cancel₀ _ h]

/-- The exact diagonal has no support correction. The off-diagonal term
uses the masked test, even for a deterministic channel. -/
theorem mean_ratio :
    (draws q).E (ratioCost w K f) =
      w.E (fun z => w z * (q z).E (fun a => (K a).E (f a))) +
      w.E (fun z => ∑ y, (q z).E (fun a => supported K f a y) *
        rest w z (fun t => output (q t) K y)) := by
  change (draws q).E (fun r => ratioCost w K f r) = _
  simp_rw [ratio_cost_eq, cost_split]
  rw [Law.E_add, mean_self, mean_cross]
  have he (a : A) : (K a).E (supported K f a) = (K a).E (f a) :=
    E_supported K f a id
  simp_rw [he]

end Ratio

theorem mean_info_ratio {ν : Law A} {w : Law Z} {q : Z → Law A}
    (hm : Mixture ν w q) (K : A → Law Y) (f : A → Y → ℝ)
    (hf : ∀ a y, 0 ≤ f a y)
    (hs : ∀ z a, 0 < q z a → ∀ y, 0 < K a y → 0 < f a y) :
    joint ν K (fun a y => Real.log (f a y)) -
      Real.log ((draws q).E (ratioCost w K f)) ≤
        (draws q).E (fun r => info w (K ∘ r)) := by
  have hnn (a : A) (y : Y) : 0 ≤ supported K f a y := by
    unfold supported
    split <;> [exact le_rfl; exact hf a y]
  have hpos (z : Z) (a : A) (ha : 0 < q z a) (y : Y) (hy : 0 < K a y) :
      0 < supported K f a y := by
    rw [supported, if_neg hy.ne']
    exact hs z a ha y hy
  have he : ratioCost w K f = cost w K (supported K f) := funext (ratio_cost_eq w K f)
  have h := mean_info_ge hm K (supported K f) hnn hpos le_rfl
  rw [he]
  unfold joint at h
  simp_rw [fun a => E_supported K f a Real.log] at h
  exact h

/-! ## Deriving the mixture from the input prior and label map -/

namespace Law

variable (ν : Law A) (g : A → Z)

/-- The pushforward of a finite prior. -/
def map : Law Z where
  mass z := ∑ a, if g a = z then ν a else 0
  nn z := sum_nonneg fun a _ => by split <;> [exact ν.nn a; exact le_rfl]
  total := by
    rw [sum_comm]
    simpa using ν.total

theorem E_map (F : Z → ℝ) :
    (ν.map g).E F = ν.E (fun a => F (g a)) := by
  simp only [E, map, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem map_apply (z : Z) :
    ν.map g z = ν.E (fun a => if g a = z then 1 else 0) := by
  simp only [map, E, mul_ite, mul_one, mul_zero]

theorem mass_le_map (a : A) : ν a ≤ ν.map g (g a) := by
  have h := single_le_sum (s := univ) (f := fun b => if g b = g a then ν b else 0)
    (fun b _ => by dsimp only; split <;> [exact ν.nn b; exact le_rfl]) (mem_univ a)
  simp only [if_true] at h
  exact h

/-- A conditional law on each occupied bin. On an unused coordinate
the original law is a convenient choice of a probability distribution. -/
def givenLabel (z : Z) : Law A :=
  if hz : 0 < ν.map g z then
    { mass := fun a => (if g a = z then ν a else 0) / ν.map g z
      nn := fun a => div_nonneg (by split <;> [exact ν.nn a; exact le_rfl]) hz.le
      total := by
        rw [← sum_div]
        exact div_self hz.ne' }
  else ν

theorem givenLabel_support {z : Z} {a : A} (ha : 0 < ν.givenLabel g z a) :
    (0 < ν.map g z → g a = z) ∧ 0 < ν a := by
  unfold givenLabel at ha
  split at ha
  · rename_i hz
    change 0 < (if g a = z then ν a else 0) / ν.map g z at ha
    rw [lt_div_iff hz, zero_mul] at ha
    split at ha
    · exact ⟨fun _ => by assumption, ha⟩
    exact (lt_irrefl _ ha).elim
  exact ⟨fun hz => by contradiction, ha⟩

theorem map_mixture : Mixture ν (ν.map g) (ν.givenLabel g) := by
  intro F
  unfold E
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have h (z : Z) : ν.map g z * (ν.givenLabel g z a * F a) =
      if g a = z then ν a * F a else 0 := by
    rcases ((ν.map g).nn z).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
      split
      · rename_i he
        have hle : ν a ≤ ν.map g z := he ▸ ν.mass_le_map g a
        rw [le_antisymm (hle.trans_eq hz.symm) (ν.nn a), zero_mul]
      rfl
    rw [givenLabel, dif_pos hz]
    change ν.map g z * (((if g a = z then ν a else 0) / ν.map g z) * F a) = _
    rw [← mul_assoc, mul_div_cancel₀ _ hz.ne']
    simp only [ite_mul, zero_mul]
  simp_rw [h]
  simp

end Law

/-! ## Information of the selected prior in joint-distribution form -/

/-- The probability of the event (label = z, output = y). -/
def labelJoint (ν : Law A) (g : A → Z) (K : A → Law Y) (z : Z) (y : Y) : ℝ :=
  ν.E (fun a => if g a = z then K a y else 0)

/-- Mutual information as the finite KL sum of the joint law against
the product of its marginals. Zero joint mass has zero contribution. -/
def labelInfo (ν : Law A) (g : A → Z) (K : A → Law Y) : ℝ :=
  ∑ z, ∑ y, labelJoint ν g K z y *
    Real.log (labelJoint ν g K z y / (ν.map g z * output ν K y))

section Selected

variable [DecidableEq A] (w : Law Z) (g : A → Z) (K : A → Law Y)
    (r : Z → A) (hr : ∀ z, 0 < w z → g (r z) = z)

theorem selected_mass (a : A) :
    (w.map r) a = if r (g a) = a then w (g a) else 0 := by
  change (∑ z, if r z = a then w z else 0) = _
  apply sum_eq_single (g a)
  · intro z _ hne
    rcases (w.nn z).eq_or_lt with hz | hz
    · simp [← hz]
    exact if_neg (fun he => hne ((hr z hz).symm.trans (congrArg g he)))
  simp

theorem selected_weights (z : Z) : (w.map r).map g z = w z := by
  rw [Law.map_apply, Law.E_map]
  refine Eq.trans (w.E_congr (g := fun i => if i = z then 1 else 0)
    (fun i hi => by rw [hr i hi])) ?_
  simp [Law.E]

theorem selected_joint (z : Z) (y : Y) : labelJoint (w.map r) g K z y =
    w z * K (r z) y := by
  rw [labelJoint, Law.E_map]
  refine Eq.trans (w.E_congr (g := fun i => if i = z then K (r i) y else 0)
    (fun i hi => by rw [hr i hi])) ?_
  simp [Law.E, mul_ite]

theorem selected_info :
    labelInfo (w.map r) g K = info w (K ∘ r) := by
  have hout (y : Y) : output (w.map r) K y = output w (K ∘ r) y :=
    w.E_map r (fun a => K a y)
  unfold labelInfo info joint Law.E
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [selected_joint w g K r hr, selected_weights w g r hr, hout, ← mul_assoc]
  rcases (w.nn z).eq_or_lt with hz | hz
  · simp only [← hz, zero_mul]
  rw [mul_div_mul_left _ _ hz.ne']
  rfl

end Selected

/-- Probability of equal labels in two independent draws. -/
def Law.collision (w : Law Z) : ℝ := w.E w.mass

theorem Law.collision_le (w : Law Z) {b : ℝ} (hb : ∀ z, w z ≤ b) :
    w.collision ≤ b :=
  (w.E_le (g := fun _ => b) (fun z _ => hb z)).trans_eq (w.E_const _)

theorem mean_self_collision_le (w : Law Z) (q : Z → Law A)
    (K : A → Law Y) (f : A → Y → ℝ) (hf1 : ∀ a y, f a y ≤ 1) :
    (draws q).E (selfTerm w K f) ≤ w.collision := by
  rw [mean_self]
  apply w.E_le
  intro z _
  apply mul_le_of_le_one_right (w.nn z)
  refine le_trans (b := (q z).E (fun _ => 1)) ?_ ((q z).E_const 1).le
  exact (q z).E_le fun a _ =>
    ((K a).E_le (g := fun _ => 1) fun y _ => hf1 a y).trans_eq ((K a).E_const 1)

def Law.largest (w : Law Z) : ℝ :=
  univ.sup' (by obtain ⟨z, _⟩ := w.has_atom; exact ⟨z, mem_univ z⟩) w.mass

theorem Law.le_largest (w : Law Z) (z : Z) : w z ≤ w.largest :=
  le_sup' w.mass (mem_univ z)

/-! ## Selection -/

section Selection

variable [DecidableEq A] (ν : Law A) (g : A → Z) (K : A → Law Y)
    (f : A → Y → ℝ)

/-- The selected prior is the pushforward of the *original* bin weights.
Exactly one original support point represents each occupied label. -/
def Represents (ξ : Law A) : Prop :=
  ∃ r : Z → A, (∀ z, 0 < ν.map g z → g (r z) = z ∧ 0 < ν (r z)) ∧ ξ = (ν.map g).map r

variable (hf : ∀ a y, 0 ≤ f a y)
    (hs : ∀ a, 0 < ν a → ∀ y, 0 < K a y → 0 < f a y)

theorem select_of_budget {C : ℝ}
    (hc : (draws (ν.givenLabel g)).E (cost (ν.map g) K f) ≤ C) :
    ∃ ξ : Law A, Represents ν g ξ ∧
      joint ν K (fun a y => Real.log (f a y)) - Real.log C ≤ labelInfo ξ g K := by
  let q := ν.givenLabel g
  let w := ν.map g
  have hq (z : Z) (a : A) (ha : 0 < q z a) : (0 < w z → g a = z) ∧ 0 < ν a :=
    ν.givenLabel_support g ha
  have havg := mean_info_ge (ν.map_mixture g) K f hf
    (fun z a ha => hs a (hq z a ha).2) hc
  obtain ⟨r, hr, hi⟩ := (draws q).exists_ge (fun r => info w (K ∘ r))
  have hrep (z : Z) := hq z (r z) (draws_support q hr z)
  refine ⟨w.map r, ⟨r, fun z hz => ⟨(hrep z).1 hz, (hrep z).2⟩, rfl⟩, ?_⟩
  rw [selected_info w g K r (fun z => (hrep z).1)]
  exact havg.trans hi

/-- General form with no upper bound on the nonnegative test. -/
theorem selection_general {b η : ℝ} (hb : ∀ z, ν.map g z ≤ b)
    (hη : independent ν K f ≤ η) :
    ∃ ξ : Law A, Represents ν g ξ ∧
      joint ν K (fun a y => Real.log (f a y)) - Real.log (b * joint ν K f + η) ≤
        labelInfo ξ g K := by
  exact select_of_budget ν g K f hf hs
    ((mean_cost_le (ν.map_mixture g) K f hb hf).trans (add_le_add_left hη _))

/-- For a bounded test the collision probability suffices in place of the
largest bin weight. The bound can be applied with hb = le_rfl. -/
theorem selection_collision {b η : ℝ} (hb : (ν.map g).collision ≤ b)
    (hη : independent ν K f ≤ η) (hf1 : ∀ a y, f a y ≤ 1) :
    ∃ ξ : Law A, Represents ν g ξ ∧
      joint ν K (fun a y => Real.log (f a y)) - Real.log (b + η) ≤
        labelInfo ξ g K := by
  apply select_of_budget ν g K f hf hs
  change (draws (ν.givenLabel g)).E (fun r => cost (ν.map g) K f r) ≤ _
  simp_rw [cost_split]
  rw [Law.E_add]
  exact add_le_add ((mean_self_collision_le _ _ K f hf1).trans hb)
    ((mean_cross_le (ν.map_mixture g) K f hf).trans hη)

/-- The bounded selection lemma, for any uniform upper bound on bin mass. -/
theorem selection {b η : ℝ} (hb : ∀ z, ν.map g z ≤ b)
    (hη : independent ν K f ≤ η) (hf1 : ∀ a y, f a y ≤ 1) :
    ∃ ξ : Law A, Represents ν g ξ ∧
      joint ν K (fun a y => Real.log (f a y)) - Real.log (b + η) ≤
        labelInfo ξ g K :=
  selection_collision ν g K f hf hs ((ν.map g).collision_le hb) hη hf1

/-- The statement with w_* computed directly from the input prior. -/
theorem selection_max {η : ℝ} (hη : independent ν K f ≤ η) (hf1 : ∀ a y, f a y ≤ 1) :
    ∃ ξ : Law A, Represents ν g ξ ∧
      joint ν K (fun a y => Real.log (f a y)) - Real.log ((ν.map g).largest + η) ≤
        labelInfo ξ g K :=
  selection ν g K f hf hs (ν.map g).le_largest hη hf1

end Selection

/-! ## Why changing the prior matters

Take independent coordinates (label, index), reveal the index, and test
whether the revealed value matches the input index. A fixed prior makes the
label and output independent. A representative prior can correlate them.
-/

namespace FixedPrior

variable [DecidableEq Y] (w : Law Z) (p : Law Y)

def pair : Law (Z × Y) where
  mass a := w a.1 * p a.2
  nn a := mul_nonneg (w.nn _) (p.nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, p.total, mul_one, w.total]

def reveal (a : Z × Y) : Law Y where
  mass y := if a.2 = y then 1 else 0
  nn y := by dsimp only; split <;> simp
  total := by simp

def hit (a : Z × Y) (y : Y) : ℝ := if a.2 = y then 1 else 0

theorem pair_E (F : Z × Y → ℝ) :
    (pair w p).E F = w.E (fun z => p.E (fun i => F (z, i))) := by
  simp only [Law.E, pair, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem labels (z : Z) : (pair w p).map Prod.fst z = w z := by
  rw [Law.map_apply, pair_E]
  simp [Law.E, p.total]

theorem revealed (y : Y) : output (pair w p) reveal y = p y := by
  rw [output, pair_E]
  simp only [reveal, Law.E, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [← sum_mul, w.total, one_mul]

theorem cells (z : Z) (y : Y) :
    labelJoint (pair w p) Prod.fst reveal z y = w z * p y := by
  rw [labelJoint, pair_E]
  have h (t : Z) : p.E (fun i => if (t, i).1 = z then reveal (t, i) y else 0) =
      if t = z then p y else 0 := by
    by_cases ht : t = z
    · simp [ht, reveal, Law.E]
    simp [ht, Law.E_const]
  simp_rw [h]
  simp [Law.E, mul_ite]

theorem info_zero : labelInfo (pair w p) Prod.fst reveal = 0 := by
  unfold labelInfo
  apply sum_eq_zero
  intro z _
  apply sum_eq_zero
  intro y _
  rw [cells, labels, revealed]
  by_cases h : w z * p y = 0
  · rw [h, zero_mul]
  rw [div_self h, Real.log_one, mul_zero]

theorem product_hit : independent (pair w p) reveal hit = p.collision := by
  rw [independent, pair_E]
  simp only [hit, revealed, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  exact w.E_const _

theorem joint_log : joint (pair w p) reveal (fun a y => Real.log (hit a y)) = 0 := by
  have h (a : Z × Y) : (reveal a).E (fun y => Real.log (hit a y)) = 0 := by
    simp [Law.E, hit, reveal, ite_mul]
  rw [joint]
  simp_rw [h]
  exact Law.E_const _ _

/-- The stated threshold strictly separates the original prior from
a selected prior. All quantities in the threshold use the original prior. -/
theorem gap (h : w.largest + p.collision < 1) :
    let ν := pair w p
    let B := joint ν reveal (fun a y => Real.log (hit a y)) -
      Real.log ((ν.map Prod.fst).largest + independent ν reveal hit)
    labelInfo ν Prod.fst reveal < B ∧
      ∃ ξ, Represents ν Prod.fst ξ ∧ B ≤ labelInfo ξ Prod.fst reveal := by
  dsimp only
  constructor
  · have he : (pair w p).map Prod.fst = w := Law.ext (labels w p)
    rw [info_zero, joint_log, product_hit, he]
    obtain ⟨z, hz⟩ := w.has_atom
    have hpos := add_pos_of_pos_of_nonneg (hz.trans_le (w.le_largest z))
      (p.E_nn (f := p.mass) p.nn)
    exact sub_pos.mpr (Real.log_neg hpos h)
  apply selection_max (pair w p) Prod.fst reveal hit
  · intro a y
    unfold hit
    split <;> simp
  · intro a _ y hy
    exact hy
  · exact le_rfl
  intro a y
  unfold hit
  split <;> simp

/-- With three equiprobable labels and indices the threshold is log(3/2). -/
def thirds : Law (Fin 3) where
  mass _ := 1 / 3
  nn _ := by norm_num
  total := by norm_num

theorem thirds_gap :
    let ν := pair thirds thirds
    labelInfo ν Prod.fst reveal < 0 - Real.log (2 / 3) ∧
      ∃ ξ, Represents ν Prod.fst ξ ∧ 0 - Real.log (2 / 3) ≤ labelInfo ξ Prod.fst reveal := by
  have hmax : thirds.largest = 1 / 3 := by
    apply le_antisymm
    · exact sup'_le _ _ (fun _ _ => le_rfl)
    exact thirds.le_largest 0
  have hcol : thirds.collision = 1 / 3 := thirds.E_const _
  have hs : thirds.largest + thirds.collision = 2 / 3 := by
    rw [hmax, hcol]
    norm_num
  have hgap := gap thirds thirds (by rw [hs]; norm_num)
  have he : (pair thirds thirds).map Prod.fst = thirds := Law.ext (labels thirds thirds)
  dsimp only at hgap
  rw [he, product_hit, joint_log, hs] at hgap
  exact hgap

end FixedPrior

-- Kernel dependency audit for the averages, information bounds and example.
#print axioms draws_two
#print axioms mean_joint
#print axioms mean_self
#print axioms mean_cross_cell
#print axioms mean_cross
#print axioms mean_self_le
#print axioms mean_cross_le
#print axioms mean_cost_le
#print axioms density_ratios
#print axioms mean_ratio
#print axioms info_tangent
#print axioms mean_info_ratio
#print axioms mean_info_ge
#print axioms Law.map_mixture
#print axioms selected_mass
#print axioms selected_weights
#print axioms selected_joint
#print axioms selected_info
#print axioms select_of_budget
#print axioms selection_general
#print axioms selection_collision
#print axioms selection
#print axioms selection_max
#print axioms FixedPrior.gap
#print axioms FixedPrior.thirds_gap

end MIRep
