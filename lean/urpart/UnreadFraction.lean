import Unread

/-!
# Unread bits on overlapping cylinders

A report is an index into a finite list of masks. Multiple indices can have
the same mask. Exact split additivity represents a correction by its values
on points, even if those values have either sign. Positivity enters only
when a pointwise equality is relaxed to a one-sided bound.
-/

noncomputable section
namespace Unread
open Finset

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  {w : Law I} {μ : Law Q} {K : Mask Q → V} {D : (I → V) → V}
  {F G : Price} {t s : ℝ}

namespace Fraction

def point (x : Bits Q) : Mask Q := fun i a => a == x i

def atoms (K : Mask Q → V) : Law Q := fun b x => K (point x) b

private theorem inside_pin_iff (M : Mask Q) (i : Q) (a : Bool) (x : Bits Q) :
    inside (pin M i a) x = true ↔ inside M x = true ∧ x i = a := by
  simp only [inside, decide_eq_true_eq]
  constructor
  · intro h
    have hi : M i (x i) = true ∧ x i = a := by simpa [pin] using h i
    refine ⟨fun j => ?_, hi.2⟩
    by_cases e : j = i
    · subst j
      exact hi.1
    · simpa [pin, e] using h j
  · rintro ⟨h, e⟩ j
    by_cases hj : j = i
    · subst j
      simp [pin, h, ← e]
    · simp [pin, hj, h]

private theorem mass_additive (ν : Law Q) : Additive (mass ν) := by
  intro M i b
  unfold mass M3Paid.mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases h : x i <;> simp [inside_pin_iff, h]

private theorem empty_zero (ha : Additive K) (M : Mask Q) (i : Q)
    (h₀ : M i false = false) (h₁ : M i true = false) (b : Bool) : K M b = 0 := by
  have e (a : Bool) : pin M i a = M := by
    funext j c
    by_cases hj : j = i
    · subst j
      cases c <;> simp [pin, h₀, h₁]
    · simp [pin, hj]
  have h := ha M i b
  rw [e, e] at h
  linarith only [h]

/-- Point expansion, including inconsistent records. No positivity is used. -/
theorem additive_expansion (ha : Additive K) (M : Mask Q) (b : Bool) :
    K M b = mass (atoms K) M b := by
  suffices aux : ∀ S : Finset Q, ∀ N : Mask Q,
      (∀ i ∉ S, N i false = false ∨ N i true = false) →
      K N b = mass (atoms K) N b from aux univ M (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro N h
    by_cases missing : ∃ i, N i false = false ∧ N i true = false
    · obtain ⟨i, h₀, h₁⟩ := missing
      rw [empty_zero ha N i h₀ h₁, empty_zero (mass_additive _) N i h₀ h₁]
    let x : Bits Q := fun i => N i true
    have eq : N = point x := by
      funext i a
      have hi := h i (not_mem_empty _)
      have hn : ¬ (N i false = false ∧ N i true = false) :=
        fun z => missing ⟨i, z⟩
      cases a <;> cases e₀ : N i false <;> cases e₁ : N i true <;>
        simp_all [point, x]
    have test (y : Bits Q) : inside (point x) y = true ↔ y = x := by
      simp [inside, point]
      exact ⟨fun e => funext e, fun e i => congrFun e i⟩
    rw [eq]
    simp [mass, M3Paid.mass, test, atoms]
  | @insert i S _ ih =>
    intro N h
    have step (a : Bool) : K (pin N i a) b = mass (atoms K) (pin N i a) b := by
      refine ih _ fun j hj => ?_
      by_cases e : j = i
      · subst j
        cases a <;> simp [pin]
      · simpa [pin, e] using h j (by simp [e, hj])
    rw [← ha N i, step, step, mass_additive]

theorem atoms_total (hc : Certificate μ K F t) (ha : Additive K) (b : Bool) :
    ∑ x, atoms K b x = (Fintype.card Q : ℝ) - t := by
  have h := hc.initial b
  rw [additive_expansion ha] at h
  simpa [mass, M3Paid.mass, inside, full] using h

variable {M : I → Mask Q} {a : I → ℝ} {p : ℝ}

/-- A conical combination of conjunctions when the coefficients are nonnegative. -/
def polynomial (M : I → Mask Q) (a : I → ℝ) (x : Bits Q) : ℝ :=
  ∑ i, if inside (M i) x then a i else 0

/-- The law of the report index when the polynomial equals one. -/
def report (μ : Law Q) (M : I → Mask Q) (a : I → ℝ) (b : Bool) (i : I) : ℝ :=
  a i * mass μ (M i) b

theorem report_eq_output (μ : Law Q) (M : I → Mask Q) (a : I → ℝ) (b : Bool) :
    report μ M a b =
      M3Coins.output (μ b) (fun x i => if inside (M i) x then a i else 0) := by
  funext i
  unfold report mass M3Paid.mass M3Coins.output
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  cases h : inside (M i) x <;> simp [h, mul_comm]

/-- Finite interchange, valid for signed laws and coefficients. -/
theorem integrate (ν : Law Q) (M : I → Mask Q) (a : I → ℝ) (b : Bool) :
    ∑ i, a i * mass ν (M i) b = ∑ x, ν b x * polynomial M a x := by
  change (∑ i, report ν M a b i) = _
  rw [report_eq_output]
  unfold M3Coins.output polynomial
  rw [sum_comm]
  simp only [mul_sum]

theorem integrate_correction (ha : Additive K) (M : I → Mask Q) (a : I → ℝ) (b : Bool) :
    ∑ i, a i * K (M i) b = ∑ x, atoms K b x * polynomial M a x := by
  simp_rw [additive_expansion ha]
  exact integrate _ _ _ _

private theorem mass_nn (hμ : Probability μ) (N : Mask Q) : NN (mass μ N) := by
  intro b
  unfold mass M3Paid.mass
  refine sum_nonneg fun x _ => ?_
  split
  · exact hμ.nn b x
  · exact le_rfl

theorem report_nonneg (hμ : Probability μ) (hn : ∀ i, 0 ≤ a i) (b : Bool) (i : I) :
    0 ≤ report μ M a b i := mul_nonneg (hn i) (mass_nn hμ _ b)

theorem report_total (hμ : Probability μ)
    (h : ∀ x, 0 < μ false x ∨ 0 < μ true x → polynomial M a x = 1) (b : Bool) :
    ∑ i, report μ M a b i = 1 := by
  unfold report
  rw [integrate, ← hμ.total b]
  refine sum_congr rfl fun x _ => ?_
  rcases (hμ.nn b x).eq_or_lt with he | hl
  · rw [← he, zero_mul]
  · have hx : 0 < μ false x ∨ 0 < μ true x := by
      cases b
      · exact Or.inl hl
      · exact Or.inr hl
    rw [h x hx, mul_one]

variable {Y : Type} [Fintype Y]

/-- Finite total variation in its half-L1 convention. -/
def tv (P R : Y → ℝ) : ℝ := (∑ y, |P y - R y|) / 2

theorem tv_eq_gap (P R : Y → ℝ) (hP : ∑ y, P y = 1) (hR : ∑ y, R y = 1) :
    tv P R = 1 - ∑ y, min (P y) (R y) := by
  have e (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [tv, e, sum_sub_distrib, sum_add_distrib, ← mul_sum, hP, hR]
  ring

/-- Both hypotheses use the same stochastic readout of the report. -/
theorem tv_readout_le (P R : I → ℝ) (L : I → Y → ℝ)
    (hn : ∀ i y, 0 ≤ L i y) (ht : ∀ i, ∑ y, L i y = 1) :
    tv (M3Coins.output P L) (M3Coins.output R L) ≤ tv P R := by
  unfold tv M3Coins.output
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ i, |P i - R i| * L i y := by
      refine sum_le_sum fun y _ => ?_
      rw [← sum_sub_distrib]
      simp_rw [← sub_mul]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun i _ => le_of_eq (by rw [abs_mul, abs_of_nonneg (hn i y)])
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum, ht, mul_one]

/-- Expected width under prior probability p of label true. -/
def cost (μ : Law Q) (M : I → Mask Q) (a : I → ℝ) (p : ℝ) : ℝ :=
  ∑ i, width (M i) * ((1-p) * report μ M a false i + p * report μ M a true i)

private theorem charge (hc : Certificate μ K F t) (hv : Visible F t p)
    (M : I → Mask Q) (hn : ∀ i, 0 ≤ a i) (i : I) :
    (Fintype.card Q : ℝ) * ((1-p) * report μ M a false i + p * report μ M a true i) -
      ((1-p) * (a i * K (M i) false) + p * (a i * K (M i) true)) ≤
    width (M i) * ((1-p) * report μ M a false i + p * report μ M a true i) +
      t * min (report μ M a false i) (report μ M a true i) := by
  have hcvec : NN (vec (1-p) p) := by
    intro b
    cases b
    · exact sub_nonneg.mpr hv.2.2.1
    · exact hv.2.1
  have h := mul_le_mul_of_nonneg_left
    ((hc.fits _ _ hcvec).trans (hv.2.2.2 (mass μ (M i)) (mass_nn hc.prob _))) (hn i)
  simp only [inner, vec, credit, Bool.false_eq_true, ↓reduceIte] at h
  unfold report width
  rw [← mul_min_of_nonneg _ _ (hn i)]
  linarith only [h]

/-- The pricing argument only needs normalized report laws and an upper
bound on each integrated correction. -/
theorem of_totals (hc : Certificate μ K F t) (hv : Visible F t p) (hn : ∀ i, 0 ≤ a i)
    (ht : ∀ b, ∑ i, report μ M a b i = 1)
    (hk : ∀ b, ∑ i, a i * K (M i) b ≤ (Fintype.card Q : ℝ) - t) :
    t * tv (report μ M a false) (report μ M a true) ≤ cost μ M a p := by
  have h := sum_le_sum (s := univ) (fun i _ => charge hc hv M hn i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ht, mul_one] at h
  have h₀ := mul_le_mul_of_nonneg_left (hk false) (sub_nonneg.mpr hv.2.2.1)
  have h₁ := mul_le_mul_of_nonneg_left (hk true) hv.2.1
  rw [tv_eq_gap _ _ (ht false) (ht true)]
  unfold cost
  linarith only [h, h₀, h₁]

/-- A promise version. The two hard supports need equality, while the
nonnegative correction needs only an upper bound on its own supports. -/
theorem of_support (hc : Certificate μ K F t) (ha : Additive K) (hk : Componentwise K)
    (hv : Visible F t p) (hn : ∀ i, 0 ≤ a i)
    (h : ∀ x, 0 < μ false x ∨ 0 < μ true x → polynomial M a x = 1)
    (hcap : ∀ b x, 0 < atoms K b x → polynomial M a x ≤ 1) :
    t * tv (report μ M a false) (report μ M a true) ≤ cost μ M a p := by
  refine of_totals hc hv hn (report_total hc.prob h) fun b => ?_
  rw [integrate_correction ha, ← atoms_total hc ha b]
  refine sum_le_sum fun x _ => ?_
  have hx : 0 ≤ atoms K b x := hk _ _
  rcases hx.eq_or_lt with he | hl
  · rw [← he, zero_mul]
  · exact mul_le_of_le_one_right hx (hcap b x hl)

end Fraction

open Fraction
variable {M : I → Mask Q} {a : I → ℝ} {p : ℝ}

/-- Fractional partitions on the whole cube. No sign assumption on K. -/
theorem fraction_bound (hc : Certificate μ K F t) (ha : Additive K)
    (hv : Visible F t p) (hn : ∀ i, 0 ≤ a i) (h : ∀ x, polynomial M a x = 1) :
    t * tv (report μ M a false) (report μ M a true) ≤ cost μ M a p := by
  refine of_totals hc hv hn (report_total hc.prob fun x _ => h x) fun b => ?_
  rw [integrate_correction ha]
  simp only [h, mul_one, atoms_total hc ha, le_refl]

/-- An arbitrary finite stochastic channel shared by both labels is free. -/
theorem fraction_readout_bound {Y : Type} [Fintype Y]
    (hc : Certificate μ K F t) (ha : Additive K) (hv : Visible F t p)
    (hn : ∀ i, 0 ≤ a i) (h : ∀ x, polynomial M a x = 1)
    (L : I → Y → ℝ) (hL : ∀ i y, 0 ≤ L i y) (ht : ∀ i, ∑ y, L i y = 1) :
    t * tv (M3Coins.output (report μ M a false) L)
      (M3Coins.output (report μ M a true) L) ≤ cost μ M a p :=
  (mul_le_mul_of_nonneg_left (tv_readout_le _ _ L hL ht) hv.1).trans
    (fraction_bound hc ha hv hn h)

namespace Fraction

/-! ## A single conical junta -/

variable {c d u ε δ η : ℝ} {f : Bits Q → Bool}

/-- Uniform two-sided approximation of a Boolean target, on the entire cube. -/
def Approximation (M : I → Mask Q) (a : I → ℝ) (f : Bits Q → Bool) (ε : ℝ) : Prop :=
  ∀ x, |polynomial M a x - (if f x then (1 : ℝ) else 0)| ≤ ε

/-- An integral bound before imposing any degree or error restriction.
Only the test in the direction (0,1) is used. -/
theorem conical_integral (hc : Certificate μ K F t) (ha : Additive K)
    (hprice : ∀ m, NN m → F (vec 0 1) m ≤ c * m false)
    (M : I → Mask Q) (hn : ∀ i, 0 ≤ a i) :
    (Fintype.card Q : ℝ) * (∑ x, μ true x * polynomial M a x) ≤
      (∑ i, width (M i) * report μ M a true i) +
      (∑ x, atoms K true x * polynomial M a x) + c * ∑ x, μ false x * polynomial M a x := by
  have term (i : I) :
      (Fintype.card Q : ℝ) * (a i * mass μ (M i) true) ≤
        width (M i) * report μ M a true i + a i * K (M i) true +
          c * (a i * mass μ (M i) false) := by
    have e : NN (vec 0 1) := by
      intro b
      cases b <;> simp [vec]
    have h := mul_le_mul_of_nonneg_left
      ((hc.fits _ _ e).trans (hprice _ (mass_nn hc.prob (M i)))) (hn i)
    simp [inner, vec, credit] at h
    unfold width report
    linarith only [h]
  have h := sum_le_sum (s := univ) (fun i _ => term i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, integrate, integrate,
    integrate_correction ha] at h
  exact h

private theorem upper {X : Type} [Fintype X] (v g : X → ℝ) (b : ℝ)
    (hv : ∀ x, 0 ≤ v x) (h : ∀ x, 0 < v x → g x ≤ b) :
    (∑ x, v x * g x) ≤ (∑ x, v x) * b := by
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rcases (hv x).eq_or_lt with he | hl
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h x hl) hl.le

private theorem lower {X : Type} [Fintype X] (v g : X → ℝ) (b : ℝ)
    (hv : ∀ x, 0 ≤ v x) (h : ∀ x, 0 < v x → b ≤ g x) :
    (∑ x, v x) * b ≤ ∑ x, v x * g x := by
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rcases (hv x).eq_or_lt with he | hl
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h x hl) hl.le

/-- The false side and correction support have separate upper-error budgets.
The true side still appears with its actual integral. -/
theorem conical_estimate (hc : Certificate μ K F t) (ha : Additive K) (hk : Componentwise K)
    (hprice : ∀ m, NN m → F (vec 0 1) m ≤ c * m false) (hc₀ : 0 ≤ c)
    (hn : ∀ i, 0 ≤ a i)
    (hneg : ∀ x, 0 < μ false x → polynomial M a x ≤ ε)
    (hcap : ∀ x, 0 < atoms K true x → polynomial M a x ≤ 1 + η) :
    (Fintype.card Q : ℝ) * (∑ x, μ true x * polynomial M a x) ≤
      (∑ i, width (M i) * report μ M a true i) +
      ((Fintype.card Q : ℝ) - t) * (1 + η) + c * ε := by
  have h₀ := upper _ _ _ (hc.prob.nn false) hneg
  have h₁ := upper (atoms K true) _ _ (fun x => hk (point x) true) hcap
  rw [hc.prob.total, one_mul] at h₀
  rw [atoms_total hc ha] at h₁
  exact (conical_integral hc ha hprice M hn).trans
    (add_le_add (add_le_add_left h₁ _) (mul_le_mul_of_nonneg_left h₀ hc₀))

/-- A width bound need only hold for terms with positive coefficients. -/
theorem conical_width (hc : Certificate μ K F t) (ha : Additive K) (hk : Componentwise K)
    (hprice : ∀ m, NN m → F (vec 0 1) m ≤ c * m false) (hc₀ : 0 ≤ c)
    (hn : ∀ i, 0 ≤ a i) (hd : d ≤ (Fintype.card Q : ℝ))
    (hw : ∀ i, 0 < a i → width (M i) ≤ d)
    (hpos : ∀ x, 0 < μ true x → 1 - δ ≤ polynomial M a x)
    (hneg : ∀ x, 0 < μ false x → polynomial M a x ≤ ε)
    (hcap : ∀ x, 0 < atoms K true x → polynomial M a x ≤ 1 + η) :
    ((Fintype.card Q : ℝ) - d) * (1 - δ) ≤
      ((Fintype.card Q : ℝ) - t) * (1 + η) + c * ε := by
  have h₁ := lower _ _ _ (hc.prob.nn true) hpos
  rw [hc.prob.total, one_mul] at h₁
  have h₂ : (∑ i, width (M i) * report μ M a true i) ≤
      d * ∑ x, μ true x * polynomial M a x := by
    rw [← integrate, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases (hn i).eq_or_lt with he | hl
    · simp [report, ← he]
    · exact mul_le_mul_of_nonneg_right (hw i hl) (report_nonneg hc.prob hn true i)
  have h := conical_estimate hc ha hk hprice hc₀ hn hneg hcap
  linarith only [h, h₂, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hd)]

end Fraction

variable {c d u ε : ℝ} {f : Bits Q → Bool}

/-- Equation (F) with exactly the three one-sided support conditions used
in the proof. There is no normalization assumption on the polynomial. -/
theorem conical_support_bound (hc : Certificate μ K F t) (ha : Additive K)
    (hk : Componentwise K) (hprice : ∀ m, NN m → F (vec 0 1) m ≤ (1 + u) * t * m false)
    (hscale : 0 ≤ (1 + u) * t) (hn : ∀ i, 0 ≤ a i)
    (hd : d ≤ (Fintype.card Q : ℝ)) (hw : ∀ i, 0 < a i → width (M i) ≤ d)
    (hpos : ∀ x, 0 < μ true x → 1 - ε ≤ polynomial M a x)
    (hneg : ∀ x, 0 < μ false x → polynomial M a x ≤ ε)
    (hcap : ∀ x, 0 < atoms K true x → polynomial M a x ≤ 1 + ε) :
    t - (2 * (Fintype.card Q : ℝ) + u * t) * ε ≤ d * (1 - ε) := by
  linarith only [conical_width hc ha hk hprice hscale hn hd hw hpos hneg hcap]

/-- Equation (F) for a uniform approximant. The target has to agree with
each hidden label on the support of the corresponding hard law. -/
theorem conical_bound (hc : Certificate μ K F t) (ha : Additive K) (hk : Componentwise K)
    (hprice : ∀ m, NN m → F (vec 0 1) m ≤ (1 + u) * t * m false)
    (hscale : 0 ≤ (1 + u) * t) (hn : ∀ i, 0 ≤ a i)
    (hd : d ≤ (Fintype.card Q : ℝ)) (hw : ∀ i, 0 < a i → width (M i) ≤ d)
    (hs : ∀ b x, 0 < μ b x → f x = b) (hap : Approximation M a f ε) :
    t - (2 * (Fintype.card Q : ℝ) + u * t) * ε ≤ d * (1 - ε) := by
  refine conical_support_bound hc ha hk hprice hscale hn hd hw ?_ ?_ ?_
  · intro x hx
    have h := (abs_le.mp (hap x)).1
    rw [hs true x hx, if_pos rfl] at h
    linarith only [h]
  · intro x hx
    have h := (abs_le.mp (hap x)).2
    simpa [hs false x hx] using h
  · intro x _
    have h := (abs_le.mp (hap x)).2
    cases e : f x <;> simp [e] at h <;> linarith only [h]

/-- The zero-error conclusion before passing to maximum width. -/
theorem conical_exact_cost (hc : Certificate μ K F t) (ha : Additive K) (hk : Componentwise K)
    (hprice : ∀ m, NN m → F (vec 0 1) m ≤ c * m false) (hc₀ : 0 ≤ c)
    (hn : ∀ i, 0 ≤ a i)
    (hpos : ∀ x, 0 < μ true x → 1 ≤ polynomial M a x)
    (hneg : ∀ x, 0 < μ false x → polynomial M a x ≤ 0)
    (hcap : ∀ x, 0 < atoms K true x → polynomial M a x ≤ 1) :
    t ≤ ∑ i, width (M i) * report μ M a true i := by
  have h := conical_estimate (η := 0) hc ha hk hprice hc₀ hn hneg (by simpa using hcap)
  have h₁ := Fraction.lower _ _ _ (hc.prob.nn true) hpos
  rw [hc.prob.total, one_mul] at h₁
  have hnq : (0 : ℝ) ≤ Fintype.card Q := Nat.cast_nonneg _
  linarith only [h, mul_le_mul_of_nonneg_left h₁ hnq]

namespace Fraction

/-! ## Can the correction support be discarded?

On two bits put the negative mass at 00, the positive mass equally on
10 and 01, and both corrections at 11 with weight one half.
-/

namespace TwoBits

private def origin : Bits Bool := fun _ => false
private def top : Bits Bool := fun _ => true
private def axis (i : Bool) : Bits Bool := fun j => j == i
private def dirac (z : Bits Bool) (r : ℝ) (x : Bits Bool) : ℝ :=
  if x = z then r else 0

private def ν : Law Bool := fun b x =>
  if b then dirac (axis false) (1/2) x + dirac (axis true) (1/2) x else dirac origin 1 x

private def κ : Mask Bool → V := mass (fun _ => dirac top (1/2))

private def price : Price := fun c m =>
  (2 * c false + (3/2) * c true) * min (m false) (m true)

private theorem dirac_mass (z : Bits Bool) (r : ℝ) (N : Mask Bool) :
    M3Paid.mass (dirac z r) (inside N) = if inside N z then r else 0 := by
  unfold M3Paid.mass
  rw [sum_eq_single z]
  · simp [dirac]
  · intro y _ hy
    simp [dirac, hy]
  · simp

private theorem neg_mass (N : Mask Bool) :
    mass ν N false = if inside N origin then 1 else 0 :=
  dirac_mass _ _ _

private theorem pos_mass (N : Mask Bool) :
    mass ν N true = (if inside N (axis false) then 1/2 else 0) +
                    (if inside N (axis true) then 1/2 else 0) := by
  rw [← dirac_mass, ← dirac_mass]
  unfold mass M3Paid.mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases e : inside N x <;> simp [e, ν]

private theorem corr (N : Mask Bool) (b : Bool) :
    κ N b = if inside N top then 1/2 else 0 := dirac_mass _ _ _

private theorem entry (N : Mask Bool) (x : Bits Bool) :
    inside N x = true ↔ N false (x false) = true ∧ N true (x true) = true := by
  simp [inside, Bool.forall_bool, and_comm]

private theorem test (N : Mask Bool) :
    credit ν κ N false ≤ 2 * min (mass ν N false) (mass ν N true) ∧
    credit ν κ N true ≤ (3/2) * min (mass ν N false) (mass ν N true) := by
  simp only [credit, neg_mass, pos_mass, corr, free, Fintype.sum_bool, entry, origin, axis, top]
  simp only [beq_self_eq_true, show (false == true) = false from rfl,
    show (true == false) = false from rfl]
  cases h₀ : N false false <;> cases h₁ : N false true <;>
    cases h₂ : N true false <;> cases h₃ : N true true <;> norm_num [min_def, h₀, h₁, h₂, h₃]

private theorem cert : Certificate ν κ price (3/2) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b x
    unfold ν dirac
    split_ifs <;> norm_num
  · intro b
    cases b <;> norm_num [ν, dirac, sum_add_distrib]
  · intro b
    rw [corr]
    norm_num [inside, full]
  · intro N i b
    exact (mass_additive _ N i b).le
  · intro N c hc
    obtain ⟨hl, hr⟩ := test N
    unfold inner price
    linarith only [mul_le_mul_of_nonneg_left hl (hc false),
      mul_le_mul_of_nonneg_left hr (hc true)]

private def yes (i : Bool) : Mask Bool := pin (full Bool) i true

private def family : Option Bool → Mask Bool
  | none => point origin
  | some i => yes i

private theorem support (b : Bool) (x : Bits Bool) (h : 0 < ν b x) :
    (b = false ∧ x = origin) ∨
      (b = true ∧ (x = axis false ∨ x = axis true)) := by
  cases b
  · by_cases hz : x = origin
    · exact Or.inl ⟨rfl, hz⟩
    · simp [ν, dirac, hz] at h
  · by_cases hf : x = axis false
    · exact Or.inr ⟨rfl, Or.inl hf⟩
    by_cases ht : x = axis true
    · exact Or.inr ⟨rfl, Or.inr ht⟩
    · simp [ν, dirac, hf, ht] at h

private theorem unit_width (i : Bool) : width (yes i) = 1 := by
  cases i <;> norm_num [width, free, Fintype.sum_bool, yes, pin, full]

private theorem reports (b : Bool) (i : Option Bool) :
    report ν family (fun _ => 1) b i =
      match i with
      | none => if b then 0 else 1
      | some _ => if b then 1/2 else 0 := by
  cases i with
  | none =>
    cases b <;> norm_num [report, neg_mass, pos_mass, family, entry, point, origin, axis]
  | some i =>
    cases b <;> cases i <;>
      norm_num [report, neg_mass, pos_mass, family, entry, yes, pin, full, origin, axis]

/-- Discarding the correction support would break both bounds. The two
positive reports give a width-one polynomial exact on both hard supports.
Adding a report for 00 normalizes those supports. The variation is one
and the cost with prior one is one, strictly below the scale 3/2. -/
theorem hard_only_fails :
    ∃ (μ : Law Bool) (K : Mask Bool → V) (F : Price)
      (M : Option Bool → Mask Bool) (A : Bool → Mask Bool),
      Certificate μ K F (3/2) ∧ Additive K ∧ Componentwise K ∧ Visible F (3/2) 1 ∧
      (∀ m, NN m → F (vec 0 1) m ≤ (3/2) * m false) ∧
      (∀ b x, 0 < μ b x → polynomial M (fun _ => 1) x = 1 ∧
        polynomial A (fun _ => 1) x = (if b then 1 else 0)) ∧
      (∀ i, width (A i) = 1) ∧ cost μ M (fun _ => 1) 1 = 1 ∧
      tv (report μ M (fun _ => 1) false) (report μ M (fun _ => 1) true) = 1 ∧
      ∃ x, 0 < atoms K true x ∧ polynomial M (fun _ => 1) x = 2 ∧
        polynomial A (fun _ => 1) x = 2 := by
  refine ⟨ν, κ, price, family, yes, cert, mass_additive _, ?_, ?_, ?_, ?_, unit_width,
    ?_, ?_, top, ?_⟩
  · intro N b
    rw [corr]
    split <;> norm_num
  · refine ⟨by norm_num, by norm_num, le_rfl, ?_⟩
    intro m _
    norm_num [price, vec]
  · intro m _
    simp only [price, vec, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  · intro b x hx
    simp only [polynomial, Fintype.sum_option, Fintype.sum_bool]
    rcases support b x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      norm_num [family, yes, entry, point, pin, full, origin, axis]
  · norm_num [cost, Fintype.sum_option, Fintype.sum_bool, reports, family, unit_width]
  · norm_num [tv, Fintype.sum_option, Fintype.sum_bool, reports,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  · simp only [polynomial, Fintype.sum_option, Fintype.sum_bool]
    norm_num [atoms, corr, family, yes, entry, point, pin, full, origin, top]

end TwoBits
end Fraction
end Unread

#print axioms Unread.Fraction.additive_expansion
#print axioms Unread.Fraction.atoms_total
#print axioms Unread.Fraction.report_eq_output
#print axioms Unread.Fraction.integrate
#print axioms Unread.Fraction.integrate_correction
#print axioms Unread.Fraction.report_nonneg
#print axioms Unread.Fraction.report_total
#print axioms Unread.Fraction.tv_eq_gap
#print axioms Unread.Fraction.tv_readout_le
#print axioms Unread.Fraction.of_totals
#print axioms Unread.Fraction.of_support
#print axioms Unread.fraction_bound
#print axioms Unread.fraction_readout_bound
#print axioms Unread.Fraction.conical_integral
#print axioms Unread.Fraction.conical_estimate
#print axioms Unread.Fraction.conical_width
#print axioms Unread.conical_support_bound
#print axioms Unread.conical_bound
#print axioms Unread.conical_exact_cost
#print axioms Unread.Fraction.TwoBits.hard_only_fails
