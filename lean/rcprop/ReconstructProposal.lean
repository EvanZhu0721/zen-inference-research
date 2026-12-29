import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite proposal and reconstruction in §2 of reconstruct.md.
Signs are Booleans. All sums and products use counting measure.
-/

open scoped BigOperators
noncomputable section
namespace ReconstructProposal

/-- A coordinate of the unnormalised column kernel. -/
def factor (s : ℝ) (b a : Bool) : ℝ := if a = b then 1 else s

/-- Law of the coarse observation u at input a. -/
def noise (r : ℝ) (a u : Bool) : ℝ := factor r a u / (1 + r)

def mix (r : ℝ) (f : Bool → ℝ) (a : Bool) : ℝ := ∑ u, noise r a u * f u

def unmix (r : ℝ) (f : Bool → ℝ) (u : Bool) : ℝ := (f u - r * f (!u)) / (1 - r)

/-- The two branches of the proposed table, including the tie in the first. -/
def beta (r s : ℝ) (b u : Bool) : ℝ :=
  if r ≤ s then
    if u = b then (1 - r * s) / (1 - r) else (s - r) / (1 - r)
  else if u = b then 1 + r else 0

/-- Mismatch factor of the verification step. -/
def extra (r s : ℝ) : ℝ := if r ≤ s then 1 else s / r

/-- Success probability of the verification step on an aligned input. -/
def pay (r s : ℝ) : ℝ := if r ≤ s then 1 else (1 - r) / (1 - s)

section Coordinate

variable {r s : ℝ} (b a u : Bool)

theorem factor_pos (hs : 0 < s) : 0 < factor s b a := by
  unfold factor
  split <;> first | exact one_pos | exact hs

theorem noise_pos (hr : 0 < r) : 0 < noise r a u :=
  div_pos (factor_pos a u hr) (by linarith)

theorem noise_sum (hr : 0 < r) : ∑ u, noise r a u = 1 := by
  have h : 1 + r ≠ 0 := by linarith
  cases a <;> simp [Fintype.sum_bool, noise, factor] <;> field_simp [h]
  ring

theorem mix_apply (r : ℝ) (f : Bool → ℝ) :
    mix r f a = (f a + r * f (!a)) / (1 + r) := by
  cases a <;> simp [mix, noise, factor, Fintype.sum_bool, div_mul_eq_mul_div,
    ← add_div, add_comm]

/-- Invert the full channel before imposing signs on the coefficients. -/
theorem mix_unmix (hr : 0 < r) (hr1 : r < 1) (f : Bool → ℝ) :
    mix r (unmix r f) = f := by
  have hp : 1 + r ≠ 0 := by linarith
  have hm : 1 - r ≠ 0 := by linarith
  funext x
  rw [mix_apply]
  simp only [unmix, Bool.not_not]
  field_simp [hm, hp]
  ring

theorem unmix_mix (hr : 0 < r) (hr1 : r < 1) (f : Bool → ℝ) :
    unmix r (mix r f) = f := by
  have hp : 1 + r ≠ 0 := by linarith
  have hm : 1 - r ≠ 0 := by linarith
  funext x
  simp only [unmix, mix_apply, Bool.not_not]
  field_simp [hm, hp]
  ring

/-- The clipped mismatch factor is max r s. The inverse on a deep
coordinate reduces to a single nonzero entry. -/
theorem beta_eq_unmix (hr1 : r < 1) (s : ℝ) :
    beta r s b = unmix r (factor (max r s) b) := by
  have hm : 1 - r ≠ 0 := by linarith
  funext x
  by_cases h : r ≤ s
  · cases b <;> cases x <;> simp [beta, unmix, factor, h, max_eq_right h]
  · cases b <;> cases x <;> simp [beta, unmix, factor, h, max_eq_left (le_of_not_ge h)]
    all_goals apply (eq_div_iff hm).2; ring

theorem beta_inverse (hr : 0 < r) (hr1 : r < 1) (s : ℝ) :
    mix r (beta r s b) = factor (max r s) b := by
  rw [beta_eq_unmix b hr1, mix_unmix hr hr1]

theorem beta_unique (hr : 0 < r) (hr1 : r < 1) (f : Bool → ℝ)
    (hf : mix r f = factor (max r s) b) : f = beta r s b := by
  rw [beta_eq_unmix b hr1, ← hf, unmix_mix hr hr1]

theorem beta_shallow (hr : 0 < r) (hr1 : r < 1) (h : r ≤ s) :
    mix r (beta r s b) = factor s b := by
  rw [beta_inverse b hr hr1, max_eq_right h]

theorem beta_deep (hr : 0 < r) (hr1 : r < 1) (h : s < r) :
    mix r (beta r s b) = factor r b := by
  rw [beta_inverse b hr hr1, max_eq_left h.le]

theorem split_factor (hr : 0 < r) (s : ℝ) :
    factor (max r s) b a * factor (extra r s) b a = factor s b a := by
  by_cases h : r ≤ s
  · simp [factor, extra, h, max_eq_right h]
  · by_cases e : a = b
    · simp [factor, e]
    · simp [factor, extra, e, h, max_eq_left (le_of_not_ge h), mul_div_cancel₀ _ hr.ne']

theorem beta_restores (hr : 0 < r) (hr1 : r < 1) (s : ℝ) :
    mix r (beta r s b) a * factor (extra r s) b a = factor s b a := by
  rw [beta_inverse b hr hr1, split_factor b a hr]

/-- Exact support. At the tie s = r even the shallow mismatch vanishes. -/
theorem beta_pos_iff (hr : 0 < r) (hr1 : r < 1) (hs1 : s ≤ 1) :
    0 < beta r s b u ↔ u = b ∨ r < s := by
  have hm := sub_pos.mpr hr1
  have hmul : r * s < 1 := (mul_le_of_le_one_right hr.le hs1).trans_lt hr1
  by_cases h : r ≤ s
  · by_cases e : u = b
    · simp [beta, h, e, div_pos (sub_pos.mpr hmul) hm]
    · simp [beta, h, e, lt_div_iff hm]
  · have hn : ¬r < s := fun he => h he.le
    have hp : 0 < 1 + r := by linarith
    by_cases e : u = b <;> simp [beta, h, e, hn, hp]

theorem beta_nonneg (hr : 0 < r) (hr1 : r < 1) (hs1 : s ≤ 1) :
    0 ≤ beta r s b u := by
  by_cases h : u = b ∨ r < s
  · exact ((beta_pos_iff b u hr hr1 hs1).2 h).le
  · have e : u ≠ b := fun he => h (Or.inl he)
    have hs : s ≤ r := le_of_not_gt (fun hl => h (Or.inr hl))
    rcases hs.eq_or_lt with he | hl
    · simp [beta, e, he]
    · simp [beta, e, not_le.mpr hl]

/-- Even a signed full inverse fails at the singular endpoint, except for
the constant column. -/
theorem endpoint_inverse (s : ℝ) :
    (∃ f : Bool → ℝ, mix 1 f = factor s b) ↔ s = 1 := by
  constructor
  · rintro ⟨f, hf⟩
    have he : mix 1 f (!b) = mix 1 f b := by
      simp only [mix_apply, Bool.not_not, one_mul, add_comm]
    rw [hf] at he
    simpa [factor] using he
  · rintro rfl
    refine ⟨fun _ => 1, ?_⟩
    funext x
    simp [mix_apply, factor]

/-- Exact feasibility criterion for a nonnegative inverse *without*
verification. This also covers r = 1. -/
theorem full_inverse_iff (hr : 0 < r) (hr1 : r ≤ 1) (hs1 : s ≤ 1) :
    (∃ f : Bool → ℝ, (∀ x, 0 ≤ f x) ∧ mix r f = factor s b) ↔ r ≤ s := by
  rcases hr1.eq_or_lt with he | hl
  · subst r
    constructor
    · rintro ⟨f, _, hf⟩
      exact ((endpoint_inverse b s).mp ⟨f, hf⟩).ge
    · intro h
      rw [le_antisymm hs1 h]
      refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
      funext x
      simp [mix_apply, factor]
  constructor
  · rintro ⟨f, hn, hf⟩
    have h := hn (!b)
    rw [← unmix_mix hr hl f, hf] at h
    simp [unmix, factor, le_div_iff (sub_pos.mpr hl)] at h
    exact h
  · exact fun h => ⟨beta r s b, fun x => beta_nonneg b x hr hl hs1, beta_shallow b hr hl h⟩

/-- A pointwise improvement over the inverse-gap bound in the text. -/
theorem beta_le (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    beta r s b u ≤ factor s b u * (1 + r) := by
  have hm := sub_pos.mpr hr1
  by_cases h : r ≤ s
  · by_cases e : u = b
    · simp only [beta, if_pos h, if_pos e, factor, one_mul]
      apply (div_le_iff hm).2
      nlinarith [mul_le_mul_of_nonneg_left h hr.le]
    · simp only [beta, if_pos h, if_neg e, factor]
      apply le_trans (b := s)
      · apply (div_le_iff hm).2
        nlinarith [mul_le_of_le_one_left hr.le hs1]
      · exact le_mul_of_one_le_right hs.le (by linarith)
  · by_cases e : u = b
    · simp [beta, h, factor, e]
    · simp only [beta, h, if_false, if_neg e, factor]
      exact mul_nonneg hs.le (by linarith)

theorem one_add_le_inv (hr1 : r < 1) : 1 + r ≤ (1 - r)⁻¹ := by
  rw [← one_div, le_div_iff (sub_pos.mpr hr1)]
  nlinarith [sq_nonneg r]

theorem extra_bounds (hr : 0 < r) (hs : 0 < s) :
    0 < extra r s ∧ extra r s ≤ 1 := by
  unfold extra
  split
  · exact ⟨one_pos, le_rfl⟩
  · rename_i h
    exact ⟨div_pos hs hr, (div_le_one hr).2 (le_of_not_ge h)⟩

theorem pay_bounds (hr : 0 < r) (hr1 : r < 1) (hs : 0 < s) :
    1 - r ≤ pay r s ∧ pay r s ≤ 1 := by
  unfold pay
  split
  · exact ⟨by linarith, le_rfl⟩
  · rename_i h
    have hl := lt_of_not_ge h
    have hd := sub_pos.mpr (hl.trans hr1)
    rw [le_div_iff hd, div_le_one hd]
    exact ⟨mul_le_of_le_one_right (sub_nonneg.mpr hr1.le) (by linarith), by linarith⟩

end Coordinate

section Product

variable {I C : Type*} [Fintype I] [Fintype C]

def kernel (s : I → ℝ) (b a : I → Bool) : ℝ := ∏ i, factor (s i) (b i) (a i)

def Z (r : I → ℝ) : ℝ := ∏ i, ((1 - r i)⁻¹) ^ 2

def reducedRate (r : I → ℝ) : ℝ := (∏ i, (1 + r i)) / (∏ i, (1 - r i))

/-- Lean totalises division. A zero factor at r = 1 does not give a valid rate. -/
theorem Z_singular {r : I → ℝ} (i : I) (h : r i = 1) : Z r = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])

/-- Input-independent data from (1). The row condition is imposed on
the original columns only. There is no assumption on their proposals. -/
structure Table (I C : Type*) [Fintype I] [Fintype C] where
  r : I → ℝ
  s : C → I → ℝ
  b : C → I → Bool
  α : C → ℝ
  r_pos : ∀ i, 0 < r i
  r_lt : ∀ i, r i < 1
  s_pos : ∀ c i, 0 < s c i
  s_le : ∀ c i, s c i ≤ 1
  α_nonneg : ∀ c, 0 ≤ α c
  row : ∀ a, ∑ c, α c * kernel (s c) (b c) a = 1

namespace Table

variable (T : Table I C)

def K (c : C) (a : I → Bool) : ℝ := kernel (T.s c) (T.b c) a

def coarse (a u : I → Bool) : ℝ := ∏ i, noise (T.r i) (a i) (u i)

def betaProd (c : C) (u : I → Bool) : ℝ := ∏ i, beta (T.r i) (T.s c i) (T.b c i) (u i)

def excess (c : C) (a : I → Bool) : ℝ :=
  kernel (fun i => extra (T.r i) (T.s c i)) (T.b c) a

def p (c : C) : ℝ := ∏ i, pay (T.r i) (T.s c i)

/-- Independent fresh verification outcomes. -/
def verify (c : C) (a : I → Bool) : ℝ :=
  ∏ i, pay (T.r i) (T.s c i) * factor (extra (T.r i) (T.s c i)) (T.b c i) (a i)

theorem K_pos (c : C) (a : I → Bool) : 0 < T.K c a :=
  Finset.prod_pos fun i _ => factor_pos _ _ (T.s_pos c i)

theorem coarse_pos (a u : I → Bool) : 0 < T.coarse a u :=
  Finset.prod_pos fun i _ => noise_pos _ _ (T.r_pos i)

theorem betaProd_nonneg (c : C) (u : I → Bool) : 0 ≤ T.betaProd c u :=
  Finset.prod_nonneg fun i _ => beta_nonneg _ _ (T.r_pos i) (T.r_lt i) (T.s_le c i)

theorem betaProd_support (c : C) (u : I → Bool) :
    0 < T.betaProd c u ↔ ∀ i, T.s c i ≤ T.r i → u i = T.b c i := by
  constructor
  · intro h i hi
    have hn := (Finset.prod_ne_zero_iff.mp h.ne') i (Finset.mem_univ i)
    have hp := lt_of_le_of_ne (beta_nonneg (T.b c i) (u i) (T.r_pos i)
      (T.r_lt i) (T.s_le c i)) (Ne.symm hn)
    exact ((beta_pos_iff _ _ (T.r_pos i) (T.r_lt i) (T.s_le c i)).1 hp).resolve_right
      (not_lt.mpr hi)
  · intro h
    apply Finset.prod_pos
    intro i _
    apply (beta_pos_iff _ _ (T.r_pos i) (T.r_lt i) (T.s_le c i)).2
    exact or_iff_not_imp_left.mpr fun e => lt_of_not_ge fun he => e (h i he)

theorem betaProd_bound (c : C) (u : I → Bool) :
    T.betaProd c u ≤ T.K c u * ∏ i, (1 + T.r i) := by
  unfold K kernel
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod
    (fun i _ => beta_nonneg _ _ (T.r_pos i) (T.r_lt i) (T.s_le c i))
    (fun i _ => beta_le _ _ (T.r_pos i) (T.r_lt i) (T.s_pos c i) (T.s_le c i))

theorem boost_le : (∏ i, (1 + T.r i)) ≤ ∏ i, (1 - T.r i)⁻¹ :=
  Finset.prod_le_prod (fun i _ => add_nonneg zero_le_one (T.r_pos i).le)
    (fun i _ => one_add_le_inv (T.r_lt i))

theorem betaProd_text_bound (c : C) (u : I → Bool) :
    T.betaProd c u ≤ T.K c u * ∏ i, (1 - T.r i)⁻¹ :=
  (T.betaProd_bound c u).trans (mul_le_mul_of_nonneg_left T.boost_le (T.K_pos c u).le)

theorem gap_pos : 0 < ∏ i, (1 - T.r i) :=
  Finset.prod_pos fun i _ => sub_pos.mpr (T.r_lt i)

theorem rate_ge_one : 1 ≤ reducedRate T.r := by
  rw [reducedRate, le_div_iff T.gap_pos, one_mul]
  apply Finset.prod_le_prod (fun i _ => (sub_pos.mpr (T.r_lt i)).le)
  intro i _
  linarith [T.r_pos i]

theorem rate_le_Z : reducedRate T.r ≤ Z T.r := by
  unfold reducedRate Z
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  simp only [pow_two, Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right T.boost_le
    (Finset.prod_nonneg fun i _ => (inv_pos.mpr (sub_pos.mpr (T.r_lt i))).le)

theorem rate_lt_Z [Nonempty I] : reducedRate T.r < Z T.r := by
  unfold reducedRate Z
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  simp only [pow_two, Finset.prod_mul_distrib]
  apply mul_lt_mul_of_pos_right _
    (Finset.prod_pos fun i _ => inv_pos.mpr (sub_pos.mpr (T.r_lt i)))
  apply Finset.prod_lt_prod_of_nonempty (fun i _ => add_pos one_pos (T.r_pos i)) _
    Finset.univ_nonempty
  intro i _
  rw [← one_div, lt_div_iff (sub_pos.mpr (T.r_lt i))]
  nlinarith [mul_pos (T.r_pos i) (T.r_pos i)]

theorem Z_ge_one : 1 ≤ Z T.r := T.rate_ge_one.trans T.rate_le_Z

theorem p_bounds (c : C) : (∏ i, (1 - T.r i)) ≤ T.p c ∧ T.p c ≤ 1 := by
  have h := fun i => pay_bounds (T.r_pos i) (T.r_lt i) (T.s_pos c i)
  have hn := fun i => (sub_pos.mpr (T.r_lt i)).le
  exact ⟨Finset.prod_le_prod (fun i _ => hn i) (fun i _ => (h i).1),
    Finset.prod_le_one (fun i _ => (hn i).trans (h i).1) (fun i _ => (h i).2)⟩

theorem p_pos (c : C) : 0 < T.p c := T.gap_pos.trans_le (T.p_bounds c).1

theorem verify_eq (c : C) (a : I → Bool) : T.verify c a = T.p c * T.excess c a := by
  unfold verify p excess kernel
  rw [Finset.prod_mul_distrib]

theorem verify_bounds (c : C) (a : I → Bool) : 0 < T.verify c a ∧ T.verify c a ≤ 1 := by
  have h := fun i => extra_bounds (T.r_pos i) (T.s_pos c i)
  have hp : 0 < T.excess c a := Finset.prod_pos fun i _ => factor_pos _ _ (h i).1
  have hu : T.excess c a ≤ 1 := by
    apply Finset.prod_le_one (fun i _ => (factor_pos _ _ (h i).1).le)
    intro i _
    unfold factor
    split
    · exact le_rfl
    · exact (h i).2
  rw [T.verify_eq]
  exact ⟨mul_pos (T.p_pos c) hp, (mul_le_of_le_one_right (T.p_pos c).le hu).trans
    (T.p_bounds c).2⟩

section Expectation

variable [DecidableEq I]

/-- Finite Fubini over actual sign vectors, allowing arbitrary test functions. -/
theorem coarse_expectation (a : I → Bool) (f : I → Bool → ℝ) :
    (∑ u, T.coarse a u * ∏ i, f i (u i)) = ∏ i, mix (T.r i) (f i) (a i) := by
  unfold mix coarse
  rw [Fintype.prod_sum (κ := fun _ : I => Bool)]
  exact Finset.sum_congr rfl fun u _ => (Finset.prod_mul_distrib).symm

theorem coarse_sum (a : I → Bool) : ∑ u, T.coarse a u = 1 := by
  unfold coarse
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun i u => noise (T.r i) (a i) u)]
  exact (Finset.prod_congr rfl (fun i _ => noise_sum (a i) (T.r_pos i))).trans
    (Finset.prod_const_one)

theorem betaProd_expectation (c : C) (a : I → Bool) :
    (∑ u, T.coarse a u * T.betaProd c u) =
    kernel (fun i => max (T.r i) (T.s c i)) (T.b c) a := by
  unfold betaProd
  rw [T.coarse_expectation a (fun i => beta (T.r i) (T.s c i) (T.b c i))]
  exact Finset.prod_congr rfl fun i _ => congrFun
    (beta_inverse (T.b c i) (T.r_pos i) (T.r_lt i) (T.s c i)) (a i)

theorem betaProd_restores (c : C) (a : I → Bool) :
    (∑ u, T.coarse a u * T.betaProd c u) * T.excess c a = T.K c a := by
  rw [T.betaProd_expectation]
  unfold excess K kernel
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => split_factor _ _ (T.r_pos i) _

end Expectation

/-- Unnormalised proposal mass after observing u. -/
def charge (u : I → Bool) (c : C) : ℝ := T.α c * T.betaProd c u / T.p c

def proposal (t : ℝ) (u : I → Bool) (c : C) : ℝ :=
  T.α c * T.betaProd c u / (t * T.p c)

/-- Unused mass is assigned to restarting immediately. -/
def Legal (t : ℝ) : Prop :=
  1 ≤ t ∧ ∀ u, (∀ c, 0 ≤ T.proposal t u c) ∧ ∑ c, T.proposal t u c ≤ 1

theorem charge_le (u : I → Bool) (c : C) :
    T.charge u c ≤ T.α c * T.K c u * reducedRate T.r := by
  unfold charge reducedRate
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_left (mul_nonneg (T.α_nonneg c) (T.betaProd_nonneg c u))
    T.gap_pos (T.p_bounds c).1).trans ?_
  apply div_le_div_of_nonneg_right _ T.gap_pos.le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.betaProd_bound c u) (T.α_nonneg c)

theorem sum_charge_le (u : I → Bool) : ∑ c, T.charge u c ≤ reducedRate T.r := by
  calc
    _ ≤ ∑ c, T.α c * T.K c u * reducedRate T.r :=
      Finset.sum_le_sum fun c _ => T.charge_le u c
    _ = reducedRate T.r := by rw [← Finset.sum_mul, show ∑ c, T.α c * T.K c u = 1 from
      T.row u, one_mul]

theorem proposal_nonneg {t : ℝ} (ht : 0 < t) (u : I → Bool) (c : C) :
    0 ≤ T.proposal t u c :=
  div_nonneg (mul_nonneg (T.α_nonneg c) (T.betaProd_nonneg c u)) (mul_pos ht (T.p_pos c)).le

theorem proposal_support {t : ℝ} (ht : 0 < t) (u : I → Bool) (c : C) :
    0 < T.proposal t u c ↔
      0 < T.α c ∧ ∀ i, T.s c i ≤ T.r i → u i = T.b c i := by
  rw [proposal, lt_div_iff (mul_pos ht (T.p_pos c)), zero_mul, mul_pos_iff, T.betaProd_support]
  simp [not_lt.mpr (T.α_nonneg c)]

theorem legal_of_rate {t : ℝ} (ht : reducedRate T.r ≤ t) : T.Legal t := by
  have ht1 := T.rate_ge_one.trans ht
  have hp := one_pos.trans_le ht1
  refine ⟨ht1, fun u => ⟨T.proposal_nonneg hp u, ?_⟩⟩
  calc
    ∑ c, T.proposal t u c = (∑ c, T.charge u c) / t := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro c _
      rw [charge, proposal, div_div, mul_comm (T.p c) t]
    _ ≤ 1 := (div_le_one hp).2 ((T.sum_charge_le u).trans ht)

theorem legal_Z : T.Legal (Z T.r) := T.legal_of_rate T.rate_le_Z

theorem legal_reduced : T.Legal (reducedRate T.r) := T.legal_of_rate le_rfl

section Trial

variable [DecidableEq I]

/-- Joint mass of selecting c and passing every test in a single trial. -/
def delivered (t : ℝ) (a : I → Bool) (c : C) : ℝ :=
  ∑ u, T.coarse a u * (T.proposal t u c * T.verify c a)

theorem delivered_eq {t : ℝ} (ht : 0 < t) (a : I → Bool) (c : C) :
    T.delivered t a c = T.α c * T.K c a / t := by
  have h (u : I → Bool) :
      T.coarse a u * (T.proposal t u c * T.verify c a) =
      (T.coarse a u * T.betaProd c u) * (T.α c * T.excess c a / t) := by
    rw [proposal, T.verify_eq]
    field_simp [ht.ne', (T.p_pos c).ne']
    ring
  unfold delivered
  simp_rw [h]
  rw [← Finset.sum_mul, ← T.betaProd_restores c a]
  ring

theorem success {t : ℝ} (ht : 0 < t) (a : I → Bool) :
    ∑ c, T.delivered t a c = 1 / t := by
  simp_rw [T.delivered_eq ht]
  unfold K
  rw [← Finset.sum_div, T.row]

/-- Weights may be arbitrary real functions of the complete column label. -/
theorem weighted {t : ℝ} (ht : 0 < t) (a : I → Bool) (w : C → ℝ) :
    ∑ c, T.delivered t a c * w c = (∑ c, T.α c * T.K c a * w c) / t := by
  simp_rw [T.delivered_eq ht, div_mul_eq_mul_div]
  rw [Finset.sum_div]

theorem weighted_given_success {t : ℝ} (ht : 0 < t) (a : I → Bool) (w : C → ℝ) :
    (∑ c, T.delivered t a c * w c) / (∑ c, T.delivered t a c) =
      ∑ c, T.α c * T.K c a * w c := by
  rw [T.weighted ht, T.success ht]
  field_simp [ht.ne']

theorem answer_given_success {Y : Type*} [DecidableEq Y] (label : C → Y)
    {t : ℝ} (ht : 0 < t) (a : I → Bool) (y : Y) :
    (∑ c ∈ Finset.univ.filter (fun c => label c = y), T.delivered t a c) /
      (∑ c, T.delivered t a c) =
    ∑ c ∈ Finset.univ.filter (fun c => label c = y), T.α c * T.K c a := by
  simpa [Finset.sum_filter] using
    T.weighted_given_success ht a (fun c => if label c = y then 1 else 0)

theorem reconstruction_Z :
    T.Legal (Z T.r) ∧ ∀ a,
      (∀ c, T.delivered (Z T.r) a c = T.α c * T.K c a / Z T.r) ∧
      (∑ c, T.delivered (Z T.r) a c) = 1 / Z T.r ∧
      ∀ w : C → ℝ, (∑ c, T.delivered (Z T.r) a c * w c) /
        (∑ c, T.delivered (Z T.r) a c) = ∑ c, T.α c * T.K c a * w c := by
  have hz := one_pos.trans_le T.Z_ge_one
  exact ⟨T.legal_Z, fun a =>
    ⟨T.delivered_eq hz a, T.success hz a, T.weighted_given_success hz a⟩⟩

/-- Sum of the reach probabilities for fresh trials. -/
theorem reach_series {t : ℝ} (ht : T.Legal t) (a : I → Bool) :
    HasSum (fun n : ℕ => (1 - ∑ c, T.delivered t a c) ^ n) t := by
  have hp := one_pos.trans_le ht.1
  have h0 := sub_nonneg.mpr ((div_le_one hp).2 ht.1)
  have h1 := sub_lt_self (1 : ℝ) (div_pos one_pos hp)
  rw [T.success hp a]
  simpa using hasSum_geometric_of_lt_one h0 h1

/-- Fresh restarts, grouped by the number of preceding failed trials. -/
theorem restart_weighted {t : ℝ} (ht : T.Legal t) (a : I → Bool) (w : C → ℝ) :
    HasSum (fun n : ℕ => (1 - ∑ c, T.delivered t a c) ^ n *
      (∑ c, T.delivered t a c * w c)) (∑ c, T.α c * T.K c a * w c) := by
  have hp := one_pos.trans_le ht.1
  have h := (T.reach_series ht a).mul_right (∑ c, T.delivered t a c * w c)
  rw [T.weighted hp, mul_div_cancel₀ _ hp.ne'] at h
  rw [T.weighted hp]
  exact h

theorem restart_mass {t : ℝ} (ht : T.Legal t) (a : I → Bool) :
    HasSum (fun n : ℕ => (1 - ∑ c, T.delivered t a c) ^ n *
      (∑ c, T.delivered t a c)) 1 := by
  simpa [K, T.row] using T.restart_weighted ht a (fun _ => 1)

theorem restart_answer {Y : Type*} [DecidableEq Y] (label : C → Y)
    {t : ℝ} (ht : T.Legal t) (a : I → Bool) (y : Y) :
    HasSum (fun n : ℕ => (1 - ∑ c, T.delivered t a c) ^ n *
      (∑ c ∈ Finset.univ.filter (fun c => label c = y), T.delivered t a c))
      (∑ c ∈ Finset.univ.filter (fun c => label c = y), T.α c * T.K c a) := by
  simpa [Finset.sum_filter] using
    T.restart_weighted ht a (fun c => if label c = y then 1 else 0)

/-- A one-coordinate marginal obtained by taking every other observable to be 1. -/
theorem coarse_marginal (a : I → Bool) (i : I) (g : Bool → ℝ) :
    ∑ u, T.coarse a u * g (u i) = mix (T.r i) g (a i) := by
  let f : I → Bool → ℝ := fun j => if j = i then g else fun _ => 1
  have h (u : I → Bool) : (∏ j, f j (u j)) = g (u i) := by
    rw [Finset.prod_eq_single i]
    · simp [f]
    · intro j _ hj
      simp [f, hj]
    · simp
  have hm (j : I) (hj : j ≠ i) : mix (T.r j) (f j) (a j) = 1 := by
    simpa [mix, f, hj] using noise_sum (a j) (T.r_pos j)
  have he := T.coarse_expectation a f
  simp_rw [h] at he
  rw [he, Finset.prod_eq_single i (fun j _ hj => hm j hj) (by simp)]
  simp [f]

def misaligned (a : I → Bool) (i : I) : Finset C :=
  Finset.univ.filter fun c => T.s c i < T.r i ∧ T.b c i ≠ a i

/-- Sum over all proposals, before conditioning on which one was drawn. -/
theorem misaligned_le {t : ℝ} (ht : T.Legal t) (a : I → Bool) (i : I) :
    ∑ u, T.coarse a u * (∑ c ∈ T.misaligned a i, T.proposal t u c) ≤
      T.r i / (1 + T.r i) := by
  let g : Bool → ℝ := fun v => if v = a i then 0 else 1
  have he : mix (T.r i) g (a i) = T.r i / (1 + T.r i) := by
    simp [mix_apply, g]
  rw [← he, ← T.coarse_marginal a i g]
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (T.coarse_pos a u).le
  by_cases h : u i = a i
  · have hz : ∀ c ∈ T.misaligned a i, T.proposal t u c = 0 := by
      intro c hc
      obtain ⟨_, hs, hb⟩ := Finset.mem_filter.mp hc
      apply le_antisymm _ ((ht.2 u).1 c)
      apply le_of_not_gt
      intro H
      have hu := ((T.proposal_support (one_pos.trans_le ht.1) u c).1 H).2 i hs.le
      exact hb (hu.symm.trans h)
    simp [Finset.sum_eq_zero hz, g, h]
  · simp only [g, if_neg h]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun c _ _ => (ht.2 u).1 c)).trans (ht.2 u).2

end Trial

theorem proposal_le_one {t : ℝ} (ht : T.Legal t) (u : I → Bool) (c : C) :
    T.proposal t u c ≤ 1 :=
  (Finset.single_le_sum (f := T.proposal t u) (fun j _ => (ht.2 u).1 j)
    (Finset.mem_univ c)).trans (ht.2 u).2

theorem proposal_le_one_iff {t : ℝ} (ht : 0 < t) (u : I → Bool) (c : C) :
    T.proposal t u c ≤ 1 ↔ T.charge u c ≤ t := by
  rw [proposal, charge, div_le_one (mul_pos ht (T.p_pos c)), div_le_iff (T.p_pos c)]

end Table

/-! ## A matching obstruction for this proposal formula

Take every centre once and set each goal to (n + 2) times the coarse goal.
Even the individual proposal at the observed centre forces the limiting rate.
-/

section Sharpness

open Filter
open scoped Topology

variable [DecidableEq I]

theorem cube_row (s : I → ℝ) (hs : ∀ i, 0 < s i) (a : I → Bool) :
    ∑ b : I → Bool, (∏ i, (1 + s i))⁻¹ * kernel s b a = 1 := by
  rw [← Finset.mul_sum]
  unfold kernel
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => factor (s i) b (a i))]
  have h (i : I) : ∑ b, factor (s i) b (a i) = 1 + s i := by
    cases a i <;> simp [Fintype.sum_bool, factor, add_comm]
  simp_rw [h]
  exact inv_mul_cancel (Finset.prod_pos (fun i _ => add_pos one_pos (hs i))).ne'

variable (r : I → ℝ) (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)

/-- All columns are deep. The goals are integer multiples of the original
thresholds, so the example requires no zero mismatch probabilities. -/
def powerTable (n : ℕ) : Table I (I → Bool) where
  r := r
  s := fun _ i => r i ^ (n + 2)
  b := id
  α := fun _ => (∏ i, (1 + r i ^ (n + 2)))⁻¹
  r_pos := hr
  r_lt := hr1
  s_pos := fun _ i => pow_pos (hr i) _
  s_le := fun _ i => (pow_lt_one (hr i).le (hr1 i) (Nat.succ_ne_zero _)).le
  α_nonneg := fun _ => (inv_pos.mpr (Finset.prod_pos fun i _ =>
    add_pos one_pos (pow_pos (hr i) _))).le
  row := cube_row _ (fun i => pow_pos (hr i) _)

theorem diagonal_charge (n : ℕ) (u : I → Bool) :
    (powerTable r hr hr1 n).charge u u = reducedRate r *
      ((∏ i, (1 - r i ^ (n + 2))) / (∏ i, (1 + r i ^ (n + 2)))) := by
  have h (i : I) : r i ^ (n + 2) < r i := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_left (hr i)
      (pow_lt_one (hr i).le (hr1 i) (Nat.succ_ne_zero _))
  have hb : (powerTable r hr hr1 n).betaProd u u = ∏ i, (1 + r i) := by
    apply Finset.prod_congr rfl
    intro i _
    simp [powerTable, beta, not_le.mpr (h i)]
  have hp : (powerTable r hr hr1 n).p u =
      (∏ i, (1 - r i)) / (∏ i, (1 - r i ^ (n + 2))) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [powerTable, pay, not_le.mpr (h i)]
  rw [Table.charge, hb, hp, div_div_eq_mul_div]
  simp only [powerTable, reducedRate, div_eq_mul_inv]
  ring

theorem diagonal_limit (u : I → Bool) :
    Tendsto (fun n => (powerTable r hr hr1 n).charge u u) atTop (𝓝 (reducedRate r)) := by
  have h (i : I) : Tendsto (fun n : ℕ => r i ^ (n + 2)) atTop (𝓝 0) := by
    simpa only [pow_add, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hr i).le (hr1 i)).mul_const (r i ^ 2)
  have hn : Tendsto (fun n : ℕ => ∏ i, (1 - r i ^ (n + 2))) atTop (𝓝 1) := by
    have hsub (i : I) : Tendsto (fun n : ℕ => 1 - r i ^ (n + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h i)
    simpa using tendsto_finset_prod Finset.univ (fun i _ => hsub i)
  have hd : Tendsto (fun n : ℕ => ∏ i, (1 + r i ^ (n + 2))) atTop (𝓝 1) := by
    have hadd (i : I) : Tendsto (fun n : ℕ => 1 + r i ^ (n + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (h i)
    simpa using tendsto_finset_prod Finset.univ (fun i _ => hadd i)
  simp_rw [diagonal_charge]
  simpa using (hn.div hd one_ne_zero).const_mul (reducedRate r)

/-- A strictly smaller positive rate makes one entry exceed 1, even
before summing the row. Any fixed observation can witness the failure. -/
theorem smaller_rate_overflows {t : ℝ} (ht : 0 < t) (h : t < reducedRate r)
    (u : I → Bool) : ∃ n : ℕ, 1 < (powerTable r hr hr1 n).proposal t u u := by
  by_contra hn
  apply (not_le.mpr h)
  refine le_of_tendsto (diagonal_limit r hr hr1 u) (eventually_of_forall fun n => ?_)
  apply ((powerTable r hr hr1 n).proposal_le_one_iff ht u u).mp
  exact le_of_not_gt fun hp => hn ⟨n, hp⟩

/-- Lower bound within the fixed proposal rule. The upper bound
`Table.legal_of_rate` applies to every finite column type. -/
theorem power_legal_iff (t : ℝ) :
    (∀ n : ℕ, (powerTable r hr hr1 n).Legal t) ↔ reducedRate r ≤ t := by
  constructor
  · intro h
    let u : I → Bool := fun _ => false
    apply le_of_not_gt
    intro hl
    obtain ⟨n, hn⟩ := smaller_rate_overflows r hr hr1 (one_pos.trans_le (h 0).1) hl u
    exact not_lt.mpr ((powerTable r hr hr1 n).proposal_le_one (h n) u u) hn
  · exact fun h n => (powerTable r hr hr1 n).legal_of_rate h

end Sharpness

end Product

#print axioms mix_unmix
#print axioms unmix_mix
#print axioms beta_unique
#print axioms beta_shallow
#print axioms beta_deep
#print axioms beta_pos_iff
#print axioms beta_le
#print axioms endpoint_inverse
#print axioms full_inverse_iff
#print axioms Z_singular
#print axioms Table.coarse_sum
#print axioms Table.betaProd_support
#print axioms Table.betaProd_text_bound
#print axioms Table.betaProd_restores
#print axioms Table.verify_bounds
#print axioms Table.legal_Z
#print axioms Table.reconstruction_Z
#print axioms Table.answer_given_success
#print axioms Table.misaligned_le
#print axioms Table.restart_weighted
#print axioms Table.restart_mass
#print axioms Table.restart_answer
#print axioms Table.legal_reduced
#print axioms Table.rate_lt_Z
#print axioms smaller_rate_overflows
#print axioms power_legal_iff

end ReconstructProposal
