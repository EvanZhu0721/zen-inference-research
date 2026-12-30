import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
One step of the smoothed majority price (equation (2) in smoothed-price.md).
All measures are functions giving the mass of a single atom. The sample at a
parent is a triple of child samples, with no extra random label attached.
-/

noncomputable section
open Finset

namespace SmoothVariance

variable {α β : Type*}

/-- Integration against a finite, possibly signed, mass function. -/
def expect [Fintype α] (p f : α → ℝ) : ℝ := ∑ x, p x * f x

def variance [Fintype α] (p f : α → ℝ) : ℝ :=
  expect p fun x => (f x - expect p f) ^ 2

/-- The normalized signed density. Division assigns zero off the support. -/
def density (p Y : α → ℝ) (A : ℝ) (x : α) : ℝ := Y x / (A * p x)

/-- A probability and an absolutely continuous signed price of mass A. -/
structure IsPrice [Fintype α] (p Y : α → ℝ) (A : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  mass : ∑ x, p x = 1
  ac : ∀ x, p x = 0 → Y x = 0
  total : ∑ x, Y x = A

section Moments

variable [Fintype α] [Fintype β] {p Y : α → ℝ} {q : β → ℝ} {A : ℝ}

theorem expect_congr {f g : α → ℝ} (h : ∀ x, p x ≠ 0 → f x = g x) :
    expect p f = expect p g := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : p x = 0
  · rw [hx, zero_mul, zero_mul]
  · rw [h x hx]

theorem expect_const (hp : ∑ x, p x = 1) (a : ℝ) :
    expect p (fun _ => a) = a := by
  rw [expect, ← sum_mul, hp, one_mul]

theorem expect_add (p f g : α → ℝ) :
    expect p (fun x => f x + g x) = expect p f + expect p g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_sub (p f g : α → ℝ) :
    expect p (fun x => f x - g x) = expect p f - expect p g := by
  simp only [expect, mul_sub, sum_sub_distrib]

theorem expect_scale (p : α → ℝ) (a : ℝ) (f : α → ℝ) :
    expect p (fun x => a * f x) = a * expect p f := by
  rw [expect, expect, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expect_div (p f : α → ℝ) (a : ℝ) :
    expect p (fun x => f x / a) = expect p f / a := by
  simp only [expect, ← mul_div_assoc, ← sum_div]

theorem IsPrice.recover (h : IsPrice p Y A) (ha : A ≠ 0) (x : α) :
    Y x = A * p x * density p Y A x := by
  by_cases hx : p x = 0
  · rw [h.ac x hx, hx, mul_zero, zero_mul]
  · exact (mul_div_cancel₀ _ (mul_ne_zero ha hx)).symm

theorem IsPrice.mean (h : IsPrice p Y A) (ha : A ≠ 0) :
    expect p (density p Y A) = 1 := by
  apply mul_left_cancel₀ ha
  rw [mul_one, expect, mul_sum]
  calc
    _ = ∑ x, Y x := sum_congr rfl fun x _ => by rw [← mul_assoc, ← h.recover ha]
    _ = A := h.total

/-- Independent sampling is built from the atom weights. -/
def tensor (p : α → ℝ) (q : β → ℝ) (t : α × β) : ℝ := p t.1 * q t.2

theorem tensor_mass (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) :
    ∑ z, tensor p q z = 1 := by
  simp only [tensor, Fintype.sum_prod_type, ← mul_sum, hq, mul_one, hp]

/-- The cross moment factors by two finite sums. -/
theorem tensor_moment (p f : α → ℝ) (q g : β → ℝ) :
    expect (tensor p q) (fun t => f t.1 * g t.2) = expect p f * expect q g := by
  unfold expect tensor
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem tensor_mean (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1)
    (f : α → ℝ) (g : β → ℝ) :
    expect (tensor p q) (fun t => f t.1 + g t.2) = expect p f + expect q g := by
  have left := tensor_moment p f q (fun _ => 1)
  have right := tensor_moment p (fun _ => 1) q g
  simp only [expect_const hp, expect_const hq, mul_one, one_mul] at left right
  rw [expect_add, left, right]

theorem tensor_variance (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1)
    (f : α → ℝ) (g : β → ℝ) :
    variance (tensor p q) (fun t => f t.1 + g t.2) = variance p f + variance q g := by
  let u x := f x - expect p f
  let v y := g y - expect q g
  have hu : expect p u = 0 := by
    dsimp only [u]
    rw [expect_sub, expect_const hp, sub_self]
  have cross := tensor_moment p u q v
  rw [hu, zero_mul] at cross
  unfold variance
  rw [tensor_mean hp hq]
  calc
    _ = expect (tensor p q) (fun t =>
          (u t.1 ^ 2 + v t.2 ^ 2) + 2 * (u t.1 * v t.2)) := by
        apply expect_congr
        intro t _
        dsimp only [u, v]
        ring
    _ = _ := by
        rw [expect_add, expect_scale, cross, mul_zero, add_zero]
        exact tensor_mean hp hq (fun x => u x ^ 2) (fun y => v y ^ 2)

/-- Conditional square around any fixed number, before averaging the labels. -/
theorem expect_square (hp : ∑ x, p x = 1) (f : α → ℝ) (a : ℝ) :
    expect p (fun x => (f x - a) ^ 2) = variance p f + (expect p f - a) ^ 2 := by
  have expand (b : ℝ) :
      expect p (fun x => (f x - b) ^ 2) =
        expect p (fun x => f x ^ 2) - (2 * b) * expect p f + b ^ 2 := by
    calc
      _ = expect p (fun x => f x ^ 2 - (2 * b) * f x + b ^ 2) := by
        exact expect_congr fun _ _ => by ring
      _ = _ := by rw [expect_add, expect_sub, expect_scale, expect_const hp]
  rw [variance, expand, expand]
  ring

end Moments

theorem variance_congr [Fintype α] {p f g : α → ℝ}
    (h : ∀ x, p x ≠ 0 → f x = g x) : variance p f = variance p g := by
  rw [variance, variance, expect_congr h]
  exact expect_congr fun x hx => by rw [h x hx]

abbrev Triple (α : Type*) := α × α × α

/-- The two sides live on the same space. On a positive atom the sample
determines its side. Zero-mass atoms may have arbitrary labels. -/
structure Sides [Fintype α] (side : α → Bool) (p Y : Bool → α → ℝ) (A : ℝ) : Prop where
  child : ∀ i, IsPrice (p i) (Y i) A
  label : ∀ i x, p i x ≠ 0 → side x = i

def labels (side : α → Bool) (t : Triple α) : Triple Bool :=
  (side t.1, side t.2.1, side t.2.2)

def conditional (p : Bool → α → ℝ) (b : Triple Bool) : Triple α → ℝ :=
  tensor (p b.1) (tensor (p b.2.1) (p b.2.2))

def score (side : α → Bool) (p Y : Bool → α → ℝ) (A : ℝ) (x : α) : ℝ :=
  density (p (side x)) (Y (side x)) A x

def sumThree (f : α → ℝ) (t : Triple α) : ℝ := f t.1 + (f t.2.1 + f t.2.2)

def childVar [Fintype α] (p Y : Bool → α → ℝ) (A : ℝ) (i : Bool) : ℝ :=
  variance (p i) (density (p i) (Y i) A)

variable [Fintype α] {side : α → Bool} {p Y : Bool → α → ℝ} {A C e : ℝ}

section Conditional

theorem Sides.recover (h : Sides side p Y A) (ha : A ≠ 0) (i : Bool) (x : α) :
    Y i x = A * p i x * score side p Y A x := by
  by_cases hx : p i x = 0
  · rw [(h.child i).ac x hx, hx, mul_zero, zero_mul]
  · rw [score, h.label i x hx]
    exact (h.child i).recover ha x

theorem Sides.mean (h : Sides side p Y A) (ha : A ≠ 0) (i : Bool) :
    expect (p i) (score side p Y A) = 1 := by
  refine Eq.trans (expect_congr ?_) ((h.child i).mean ha)
  intro x hx
  rw [score, h.label i x hx]

theorem Sides.score_variance (h : Sides side p Y A) (i : Bool) :
    variance (p i) (score side p Y A) = childVar p Y A i := by
  apply variance_congr
  intro x hx
  rw [score, h.label i x hx]

theorem Sides.conditional_mass (h : Sides side p Y A) (b : Triple Bool) :
    ∑ t, conditional p b t = 1 :=
  tensor_mass (h.child b.1).mass (tensor_mass (h.child b.2.1).mass (h.child b.2.2).mass)

theorem Sides.conditional_nonneg (h : Sides side p Y A) (b : Triple Bool) (t : Triple α) :
    0 ≤ conditional p b t :=
  mul_nonneg ((h.child b.1).nonneg t.1)
    (mul_nonneg ((h.child b.2.1).nonneg t.2.1) ((h.child b.2.2).nonneg t.2.2))

theorem Sides.labels_of_conditional (h : Sides side p Y A) (b : Triple Bool) (t : Triple α)
    (ht : conditional p b t ≠ 0) : labels side t = b := by
  simp only [conditional, tensor, ne_eq, mul_eq_zero, not_or] at ht
  rw [labels, h.label _ _ ht.1, h.label _ _ ht.2.1, h.label _ _ ht.2.2]

/-- Any of the eight fixed triples gives the same conditional mean. -/
theorem Sides.conditional_mean (h : Sides side p Y A) (ha : A ≠ 0) (b : Triple Bool) :
    expect (conditional p b) (sumThree (score side p Y A)) = 3 := by
  let f := score side p Y A
  change expect (tensor (p b.1) (tensor (p b.2.1) (p b.2.2)))
    (fun t => f t.1 + (f t.2.1 + f t.2.2)) = _
  rw [tensor_mean (h.child _).mass (tensor_mass (h.child _).mass (h.child _).mass)
        f (fun s => f s.1 + f s.2),
      tensor_mean (h.child _).mass (h.child _).mass f f]
  simp only [f, h.mean ha]
  ring

/-- Applying the product calculation twice expands the law on three children. -/
theorem Sides.conditional_variance (h : Sides side p Y A) (b : Triple Bool) :
    variance (conditional p b) (sumThree (score side p Y A)) =
      sumThree (childVar p Y A) b := by
  let f := score side p Y A
  change variance (tensor (p b.1) (tensor (p b.2.1) (p b.2.2)))
    (fun t => f t.1 + (f t.2.1 + f t.2.2)) = _
  rw [tensor_variance (h.child _).mass (tensor_mass (h.child _).mass (h.child _).mass)
        f (fun s => f s.1 + f s.2),
      tensor_variance (h.child _).mass (h.child _).mass f f]
  simp only [f, h.score_variance, sumThree]

end Conditional

/-- An all-i triple or one dissenting child, with its position uniform. -/
def mix (i : Bool) (e : ℝ) (w : Triple Bool → ℝ) : ℝ :=
  e * w (i, i, i) +
    (1 - e) / 3 * (w (!i, i, i) + w (i, !i, i) + w (i, i, !i))

def gateLaw (p : Bool → α → ℝ) (e : ℝ) (i : Bool) (t : Triple α) : ℝ :=
  mix i e fun b => conditional p b t

/-- Replace each of the three factors in turn by the signed price. -/
def replacements (p Y : Bool → α → ℝ) (b : Triple Bool) (t : Triple α) : ℝ :=
  Y b.1 t.1 * p b.2.1 t.2.1 * p b.2.2 t.2.2 +
  p b.1 t.1 * Y b.2.1 t.2.1 * p b.2.2 t.2.2 +
  p b.1 t.1 * p b.2.1 t.2.1 * Y b.2.2 t.2.2

/-- Equation (2). The last product has no factor e. -/
def gatePrice (p Y : Bool → α → ℝ) (A C e : ℝ) (i : Bool) (t : Triple α) : ℝ :=
  (mix i e fun b => replacements p Y b t) - (3 - C) * A * conditional p (i, i, i) t

def majority (b : Triple Bool) : Bool := if b.1 = b.2.1 then b.1 else b.2.2

def gateSide (side : α → Bool) (t : Triple α) : Bool := majority (labels side t)

def charge (C e : ℝ) (i : Bool) (b : Triple Bool) : ℝ :=
  if b = (i, i, i) then (3 - C) / e else 0

/-- Candidate density as a function only of the observed three samples. -/
def adjusted (side : α → Bool) (f : α → ℝ) (C e : ℝ) (i : Bool) (t : Triple α) : ℝ :=
  (sumThree f t - charge C e i (labels side t)) / C

section GateLaw

theorem gate_expect (p : Bool → α → ℝ) (e : ℝ) (i : Bool) (f : Triple α → ℝ) :
    expect (gateLaw p e i) f = mix i e (fun b => expect (conditional p b) f) := by
  simp only [expect, gateLaw, mix, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

theorem Sides.gate_mass (h : Sides side p Y A) (e : ℝ) (i : Bool) :
    ∑ t, gateLaw p e i t = 1 := by
  simp only [gateLaw, mix, sum_add_distrib, ← mul_sum, h.conditional_mass]
  ring

theorem Sides.gate_nonneg (h : Sides side p Y A) (he : 0 ≤ e) (he' : e ≤ 1)
    (i : Bool) (t : Triple α) : 0 ≤ gateLaw p e i t := by
  have hn := fun b => h.conditional_nonneg b t
  exact add_nonneg (mul_nonneg he (hn _))
    (mul_nonneg (div_nonneg (sub_nonneg.mpr he') (by norm_num))
      (add_nonneg (add_nonneg (hn _) (hn _)) (hn _)))

theorem Sides.gate_label (h : Sides side p Y A) (e : ℝ) (i : Bool) (t : Triple α)
    (ht : gateLaw p e i t ≠ 0) : gateSide side t = i := by
  by_contra hi
  have vanish (b : Triple Bool) (hb : majority b = i) : conditional p b t = 0 := by
    by_contra hn
    exact hi (by rw [gateSide, h.labels_of_conditional b t hn, hb])
  apply ht
  simp only [gateLaw, mix]
  rw [vanish (i, i, i) (by simp [majority]),
      vanish (!i, i, i) (by cases i <;> rfl), vanish (i, !i, i) (by cases i <;> rfl),
      vanish (i, i, !i) (by simp [majority])]
  ring

/-- On the unanimous event the mixture puts weight e on precisely the product
being debited. On the other branches the debit has zero mass. -/
theorem Sides.gate_charge (h : Sides side p Y A) (he : e ≠ 0)
    (C : ℝ) (i : Bool) (t : Triple α) :
    gateLaw p e i t * charge C e i (labels side t) = (3 - C) * conditional p (i, i, i) t := by
  have fixLabels (b : Triple Bool) :
      conditional p b t * charge C e i (labels side t) = conditional p b t * charge C e i b := by
    by_cases ht : conditional p b t = 0
    · rw [ht, zero_mul, zero_mul]
    · rw [h.labels_of_conditional b t ht]
  simp only [gateLaw, mix, add_mul, mul_assoc, fixLabels]
  cases i <;> simp [charge] <;> field_simp <;> ring

theorem Sides.replacements_eq (h : Sides side p Y A) (ha : A ≠ 0)
    (b : Triple Bool) (t : Triple α) :
    replacements p Y b t = A * conditional p b t * sumThree (score side p Y A) t := by
  simp only [replacements, conditional, tensor, sumThree, h.recover ha]
  ring

theorem Sides.mixed_replacements (h : Sides side p Y A) (ha : A ≠ 0)
    (e : ℝ) (i : Bool) (t : Triple α) :
    (mix i e fun b => replacements p Y b t) =
      A * gateLaw p e i t * sumThree (score side p Y A) t := by
  simp only [h.replacements_eq ha, gateLaw, mix]
  ring

/-- Recover the original signed measure on *every* atom, including null atoms. -/
theorem Sides.gate_recover (h : Sides side p Y A) (ha : A ≠ 0) (hc : C ≠ 0) (he : e ≠ 0)
    (i : Bool) (t : Triple α) :
    gatePrice p Y A C e i t =
      (C * A) * gateLaw p e i t * adjusted side (score side p Y A) C e i t := by
  rw [gatePrice, h.mixed_replacements ha, show (3 - C) * A * conditional p (i, i, i) t =
      A * (gateLaw p e i t * charge C e i (labels side t)) by rw [h.gate_charge he]; ring]
  unfold adjusted
  field_simp
  ring

theorem Sides.gate_density (h : Sides side p Y A) (ha : A ≠ 0) (hc : C ≠ 0) (he : e ≠ 0)
    (i : Bool) (t : Triple α) (ht : gateLaw p e i t ≠ 0) :
    density (gateLaw p e i) (gatePrice p Y A C e i) (C * A) t =
      adjusted side (score side p Y A) C e i t := by
  rw [density, h.gate_recover ha hc he]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero hc ha) ht)

end GateLaw

section GateMoments

theorem Sides.adjusted_mean (h : Sides side p Y A) (ha : A ≠ 0) (hc : C ≠ 0)
    (he : e ≠ 0) (i : Bool) :
    expect (gateLaw p e i) (adjusted side (score side p Y A) C e i) = 1 := by
  have branch (b : Triple Bool) :
      expect (conditional p b) (adjusted side (score side p Y A) C e i) =
        (3 - charge C e i b) / C := by
    have fixed : expect (conditional p b) (fun t => charge C e i (labels side t)) =
        charge C e i b := by
      refine Eq.trans (expect_congr ?_) (expect_const (h.conditional_mass b) _)
      exact fun t ht => by rw [h.labels_of_conditional b t ht]
    unfold adjusted
    rw [expect_div, expect_sub, h.conditional_mean ha, fixed]
  rw [gate_expect]
  simp only [branch, mix]
  cases i <;> simp [charge] <;> field_simp <;> ring

theorem Sides.gate_total (h : Sides side p Y A) (ha : A ≠ 0) (hc : C ≠ 0)
    (he : e ≠ 0) (i : Bool) : ∑ t, gatePrice p Y A C e i t = C * A := by
  calc
    _ = C * A * expect (gateLaw p e i) (adjusted side (score side p Y A) C e i) := by
      rw [expect, mul_sum]
      exact sum_congr rfl fun t _ => by rw [h.gate_recover ha hc he, mul_assoc (C * A)]
    _ = C * A := by rw [h.adjusted_mean ha hc he, mul_one]

/-- Both gate outputs again meet the input hypotheses, with majority as label. -/
theorem Sides.gate_sides (h : Sides side p Y A) (ha : A ≠ 0) (hc : C ≠ 0)
    (he : 0 < e) (he' : e ≤ 1) :
    Sides (gateSide side) (gateLaw p e) (gatePrice p Y A C e) (C * A) where
  child i := {
    nonneg := h.gate_nonneg he.le he' i
    mass := h.gate_mass e i
    ac := fun t ht => by rw [h.gate_recover ha hc he.ne', ht, mul_zero, zero_mul]
    total := h.gate_total ha hc he.ne' i
  }
  label := h.gate_label e

/-- Mean of the actual normalized price, computed with the parent law. -/
theorem Sides.gate_mean (h : Sides side p Y A) (ha : A ≠ 0) (hc : C ≠ 0)
    (he : 0 < e) (he' : e ≤ 1) (i : Bool) :
    expect (gateLaw p e i) (density (gateLaw p e i) (gatePrice p Y A C e i) (C * A)) = 1 :=
  ((h.gate_sides ha hc he he').child i).mean (mul_ne_zero hc ha)

/-- Once labels are fixed, the entire debit is constant. This accounts for
the mixed term with the child fluctuations without a covariance assumption. -/
theorem Sides.conditional_square (h : Sides side p Y A) (ha : A ≠ 0) (hc : C ≠ 0)
    (e : ℝ) (i : Bool) (b : Triple Bool) :
    expect (conditional p b) (fun t => (adjusted side (score side p Y A) C e i t - 1) ^ 2) =
      (sumThree (childVar p Y A) b + (3 - (charge C e i b + C)) ^ 2) / C ^ 2 := by
  calc
    _ = expect (conditional p b) (fun t =>
        (sumThree (score side p Y A) t - (charge C e i b + C)) ^ 2 / C ^ 2) := by
      apply expect_congr
      intro t ht
      rw [adjusted, h.labels_of_conditional b t ht, ← div_pow]
      congr 1
      field_simp
      ring
    _ = _ := by
      rw [expect_div, expect_square (h.conditional_mass b) (sumThree (score side p Y A)),
          h.conditional_variance, h.conditional_mean ha]

/-- The four-point mixture calculation allows unequal variances on the two sides. -/
theorem mix_square (hc : C ≠ 0) (he : e ≠ 0) (i : Bool) (V : Bool → ℝ) :
    (mix i e fun b => (sumThree V b + (3 - (charge C e i b + C)) ^ 2) / C ^ 2) =
      (e * (3 * V i) + (1 - e) * (2 * V i + V (!i)) +
        (3 - C) ^ 2 * (1 - e) / e) / C ^ 2 := by
  cases i <;> simp [mix, sumThree, charge] <;> field_simp <;> ring

/-- Exact parent variance, with no symmetry hypothesis. -/
theorem Sides.gate_variance_general (h : Sides side p Y A) (ha : A ≠ 0) (hc : C ≠ 0)
    (he : 0 < e) (he' : e ≤ 1) (i : Bool) :
    variance (gateLaw p e i) (density (gateLaw p e i) (gatePrice p Y A C e i) (C * A)) =
      (e * (3 * childVar p Y A i) + (1 - e) * (2 * childVar p Y A i + childVar p Y A (!i)) +
        (3 - C) ^ 2 * (1 - e) / e) / C ^ 2 := by
  rw [variance, h.gate_mean ha hc he he']
  calc
    _ = expect (gateLaw p e i) (fun t => (adjusted side (score side p Y A) C e i t - 1) ^ 2) := by
      exact expect_congr fun t ht => by rw [h.gate_density ha hc he.ne' i t ht]
    _ = _ := by
      rw [gate_expect]
      simp only [h.conditional_square ha hc]
      exact mix_square hc he.ne' i (childVar p Y A)

/-- The recurrence from "A bounded second moment" for a common child variance. -/
theorem Sides.gate_variance (h : Sides side p Y A) (ha : A ≠ 0) (hc : C ≠ 0)
    (he : 0 < e) (he' : e ≤ 1) (i : Bool) {V : ℝ} (hv : ∀ j, childVar p Y A j = V) :
    variance (gateLaw p e i) (density (gateLaw p e i) (gatePrice p Y A C e i) (C * A)) =
      (3 * V + (3 - C) ^ 2 * (1 - e) / e) / C ^ 2 := by
  rw [h.gate_variance_general ha hc he he' i, hv, hv]
  ring

end GateMoments

/-- A bijection carrying both mass functions from one side to the other
suffices for equal variances. No action on off-support labels is required. -/
theorem childVar_reflection (A : ℝ) (ρ : α ≃ α)
    (hp : ∀ x, p true (ρ x) = p false x) (hy : ∀ x, Y true (ρ x) = Y false x) :
    childVar p Y A true = childVar p Y A false := by
  have transport (f : ℝ → ℝ) :
      expect (p true) (fun x => f (density (p true) (Y true) A x)) =
      expect (p false) (fun x => f (density (p false) (Y false) A x)) := by
    unfold expect
    rw [← Equiv.sum_comp ρ]
    simp only [density, hp, hy]
  have hm := transport (fun z => z)
  unfold childVar variance
  rw [hm]
  exact transport (fun z => (z - expect (p false) (density (p false) (Y false) A)) ^ 2)

/-- The reflection version needs no moment hypothesis at all. -/
theorem Sides.gate_variance_of_reflection (h : Sides side p Y A) (ha : A ≠ 0) (hc : C ≠ 0)
    (he : 0 < e) (he' : e ≤ 1) (i : Bool) (ρ : α ≃ α)
    (hp : ∀ x, p true (ρ x) = p false x) (hy : ∀ x, Y true (ρ x) = Y false x) :
    variance (gateLaw p e i) (density (gateLaw p e i) (gatePrice p Y A C e i) (C * A)) =
      (3 * childVar p Y A false + (3 - C) ^ 2 * (1 - e) / e) / C ^ 2 := by
  apply h.gate_variance ha hc he he' i
  intro j
  cases j
  · rfl
  · exact childVar_reflection A ρ hp hy

/-- Failure at the unsmoothed endpoint. A nonzero debit leaves a nonzero
signed price on an atom to which the parent law assigns zero probability. -/
theorem Sides.zero_smoothing (h : Sides side p Y A) (hd : (3 - C) * A ≠ 0) (i : Bool) :
    ∃ t, gateLaw p 0 i t = 0 ∧ gatePrice p Y A C 0 i t ≠ 0 := by
  have hm : ∑ t, conditional p (i, i, i) t ≠ 0 := by
    rw [h.conditional_mass]
    exact one_ne_zero
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero hm
  have vanish (b : Triple Bool) (hb : b ≠ (i, i, i)) : conditional p b t = 0 := by
    by_contra hn
    exact hb ((h.labels_of_conditional b t hn).symm.trans (h.labels_of_conditional _ t ht))
  have hz : gateLaw p 0 i t = 0 := by
    simp only [gateLaw, mix]
    rw [vanish (!i, i, i) (by cases i <;> simp), vanish (i, !i, i) (by cases i <;> simp),
        vanish (i, i, !i) (by cases i <;> simp)]
    ring
  refine ⟨t, hz, ?_⟩
  have ha : A ≠ 0 := fun h0 => hd (by rw [h0, mul_zero])
  rw [gatePrice, h.mixed_replacements ha, hz, mul_zero, zero_mul, zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero hd ht)

/-- A single observed bit, with price equal to its conditional law. -/
def leaf (i x : Bool) : ℝ := if x = i then 1 else 0

theorem leaf_sides : Sides id leaf leaf 1 := by
  have hm (i : Bool) : ∑ x, leaf i x = 1 := by simp [leaf]
  refine ⟨fun i => ⟨?_, hm i, fun _ hx => hx, hm i⟩, ?_⟩
  · intro x
    unfold leaf
    split <;> norm_num
  · intro i x hx
    by_contra hn
    exact hx (if_neg hn)

theorem leaf_variance (i : Bool) : childVar leaf leaf 1 i = 0 := by
  rw [childVar, variance, (leaf_sides.child i).mean one_ne_zero]
  refine Eq.trans (expect_congr ?_) (expect_const (leaf_sides.child i).mass 0)
  intro x hx
  simp [density, div_self hx]

#print axioms IsPrice.mean
#print axioms tensor_variance
#print axioms Sides.conditional_variance
#print axioms Sides.gate_charge
#print axioms Sides.gate_density
#print axioms Sides.gate_sides
#print axioms Sides.gate_mean
#print axioms Sides.gate_variance_general
#print axioms Sides.gate_variance
#print axioms Sides.gate_variance_of_reflection
#print axioms Sides.zero_smoothing
#print axioms leaf_sides
#print axioms leaf_variance

end SmoothVariance
