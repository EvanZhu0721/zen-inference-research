import PriceColumns
import VanishDiag
import PriceMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact mixtures for the rounded price columns

Sections 2 and 3 of *Iterated logarithms in the cost of exact sampling*.
PriceColumns takes the centre first. Matrix multiplication takes the outcome
first. The equality of the two scaled row errors is the key interface.
-/

noncomputable section

open PriceColumns Finset Matrix Real

namespace ColumnSolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (c : Channel ι) (t : Cube ι → ι → ℝ) (ρ : Cube ι → ℝ)

/-- Column x is the law of the rounded experiment centred at x. -/
def kernel : Matrix (Cube ι) (Cube ι) ℝ := fun z x => c.column t x z

/-- Only used with a proof of invertibility. -/
def weights : Cube ι → ℝ := (kernel c t)⁻¹ *ᵥ ρ

theorem solves_iff (α : Cube ι → ℝ) :
    c.Solves t ρ α ↔ kernel c t *ᵥ α = ρ := by
  rw [Function.funext_iff]
  apply forall_congr'
  intro z
  change (∑ x, α x * c.column t x z) = ρ z ↔ (∑ x, c.column t x z * α x) = ρ z
  simp only [mul_comm (α _)]

theorem rowError_eq (z : Cube ι) :
    VanishDiag.rowError (VanishDiag.scaled (kernel c t) ρ) z = c.rowError t ρ z := by
  unfold VanishDiag.rowError Channel.rowError
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.sub_apply, Matrix.one_apply, VanishDiag.scaled_apply, div_mul_eq_mul_div]
  simp only [kernel, eq_comm (a := z)]

/-- The fixed columns determine the weights uniquely even among signed vectors. -/
structure Solution (α : Cube ι → ℝ) : Prop where
  law : c.Solves t ρ α
  unique : ∀ β, c.Solves t ρ β → β = α
  positive : ∀ x, 0 < α x
  total : ∑ x, α x = 1
  relative : ∀ x, |α x / ρ x - 1| < 1 / 2

variable {c t ρ} {α v : Cube ι → ℝ}

/-- A unique preimage at a single target already excludes a nonzero kernel. -/
theorem Solution.unit (h : Solution c t ρ α) : IsUnit (kernel c t) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b hab
  have he : a - b + α = α := by
    apply h.unique
    rw [solves_iff, mulVec_add, mulVec_sub, hab, sub_self, zero_add]
    exact (solves_iff _ _ _ _).mp h.law
  exact sub_eq_zero.mp (add_right_cancel (he.trans (zero_add α).symm))

theorem Solution.weights_eq (h : Solution c t ρ α) : weights c t ρ = α := by
  apply h.unique
  rw [solves_iff, weights, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.unit), one_mulVec]

theorem inverse_of_rowError (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1)
    (hrow : ∀ z, c.rowError t ρ z < 1 / 3) :
    Solution c t ρ (weights c t ρ) := by
  have hr : ∀ z, VanishDiag.rowError (VanishDiag.scaled (kernel c t) ρ) z < 1 / 3 :=
    fun z => (rowError_eq c t ρ z).trans_lt (hrow z)
  obtain ⟨a, ha, hu, hp, hs, he, _⟩ :=
    VanishDiag.positive_mixture hpos hρ (c.column_sum t) hr
  have h : Solution c t ρ a :=
    ⟨(solves_iff _ _ _ _).mpr ha, fun b hb => hu b ((solves_iff _ _ _ _).mp hb), hp, hs, he⟩
  rwa [h.weights_eq]

variable [Nonempty ι]

/-- Feasibility is sufficient for inversion. No objective bound is needed here. -/
theorem inverse_of_feasible (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1)
    (ht : ∀ x, c.Feasible ρ v x (t x)) :
    Solution c t ρ (weights c t ρ) :=
  inverse_of_rowError hpos hρ (c.rowError_lt_third hpos ht)

/-- Every column of the inverse has a negative entry. Applying it to the
prescribed full-support law is a strictly weaker positivity statement. -/
theorem inverse_has_negative (hu : IsUnit (kernel c t)) (z : Cube ι) :
    ∃ x, (kernel c t)⁻¹ x z < 0 := by
  obtain ⟨y, hy⟩ := exists_ne z
  have hprod := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have off := congrArg (fun M => M y z) hprod
  have diag := congrArg (fun M => M z z) hprod
  simp only [Matrix.mul_apply, Matrix.one_apply, if_neg hy, if_pos rfl] at off diag
  by_contra! hn
  have hp (x : Cube ι) : 0 < kernel c t y x := K_pos _ _ _
  have hzero := (sum_eq_zero_iff_of_nonneg
    (fun x _ => mul_nonneg (hp x).le (hn x))).mp off
  have hz (x : Cube ι) : (kernel c t)⁻¹ x z = 0 :=
    (mul_eq_zero.mp (hzero x (mem_univ _))).resolve_left (hp x).ne'
  simp [hz] at diag

/-- Any feasible family has an exact mixture, with its own objective gaps. -/
theorem signed_gap_upper (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1)
    (ht : ∀ x, c.Feasible ρ v x (t x)) :
    Solution c t ρ (weights c t ρ) ∧
    c.mixtureCost t (weights c t ρ) ≤ mean ρ v +
      mean (weights c t ρ) (fun x => c.linear (t x) - v x) +
      c.overhead + c.gamma * (exp (1 / 8) - 1) := by
  have h := inverse_of_feasible hpos hρ ht
  exact ⟨h, c.feasible_bound ht (fun x => (h.positive x).le) h.law hρ⟩

variable (c ρ v)

/-- Right side of (6), with a separate argument for the residual. -/
def upper (η : ℝ) : ℝ :=
  mean ρ v + c.W * c.entropy + Fintype.card ι +
    c.W * (log 8 + 2 / exp 1 + 4 * (exp (1 / 8) - 1)) + η

/-- Theorem 2, upper construction. Both the LP minimizers and the positive
inverse weights are obtained from the channel, target and trial prices. -/
theorem rounded_upper (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1) :
    ∃ t : Cube ι → ι → ℝ,
      (∀ x, c.Feasible ρ v x (t x) ∧ c.linear (t x) = c.F ρ v x) ∧
      Solution c t ρ (weights c t ρ) ∧
      c.mixtureCost t (weights c t ρ) ≤ upper c ρ v ‖v - c.F ρ v‖ := by
  obtain ⟨t, ht, hr, hb⟩ := c.section_three ρ v hpos hρ
  have h := inverse_of_rowError hpos hρ hr
  exact ⟨t, ht, h, (hb _ (fun x => (h.positive x).le) h.law).2⟩

/-- Both LP definitions have identical feasible objectives. The maxima in
the logarithm have different parentheses. -/
theorem F_eq : c.F ρ v = PriceMap.F PriceMap.diff c.weight ρ v := by
  funext x
  unfold Channel.F PriceMap.F PriceMap.value PriceMap.costs
  congr 1
  ext a
  simp only [Set.mem_image, Set.mem_setOf_eq, PriceMap.Feasible, PriceMap.rhs,
    PriceMap.diff, PriceMap.cost, PriceMap.W, Channel.Feasible, Channel.barrier,
    Channel.gamma, Channel.W, Channel.linear, diff, max_assoc]

/-- The unique self-consistent price removes the residual in (6). -/
theorem fixed_upper (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1) :
    ∃ p, c.F ρ p = p ∧ (∀ u, c.F ρ u = u → u = p) ∧
      ∃ t : Cube ι → ι → ℝ,
        (∀ x, c.Feasible ρ p x (t x) ∧ c.linear (t x) = p x) ∧
        Solution c t ρ (weights c t ρ) ∧
        c.mixtureCost t (weights c t ρ) ≤ upper c ρ p 0 := by
  obtain ⟨p, hp, hu⟩ := (PriceMap.cube_price c.weight_pos ρ).2.2
  have hfix : c.F ρ p = p := (F_eq c ρ p).trans hp
  obtain ⟨t, ht, hs, hb⟩ := rounded_upper c ρ p hpos hρ
  rw [hfix, sub_self, norm_zero] at hb
  simp only [hfix] at ht
  exact ⟨p, hfix, fun u h => hu u ((F_eq c ρ u).symm.trans h), t, ht, hs, hb⟩

/-! ## The component problem in §2

Use the full lattice, with a weight for each pair of centre and tick vector.
HasSum makes the cost finite and rules out the default value of a divergent sum.
-/

abbrev Component (ι : Type*) := Cube ι × (ι → ℕ)

def levels (k : ι → ℕ) (i : ι) : ℝ := (k i : ℝ) * c.step i

def law (a : Component ι) : Cube ι → ℝ := K (levels c a.2) a.1

def charge (a : Component ι) : ℝ := c.cost (levels c a.2)

/-- A possibly infinite mixture on the actual component space of (2). -/
def prices : Set ℝ :=
  {r | ∃ p : Component ι → ℝ, (∀ a, 0 ≤ p a) ∧ HasSum p 1 ∧
    (∀ z, HasSum (fun a => p a * law c a z) (ρ z)) ∧
    HasSum (fun a => p a * charge c a) r}

/-- This obstruction uses no moment condition on the cost. -/
theorem support_required {p : Component ι → ℝ} (hp : ∀ a, 0 ≤ p a) (hm : HasSum p 1)
    (hl : ∀ z, HasSum (fun a => p a * law c a z) (ρ z)) (z : Cube ι) : 0 < ρ z := by
  have he : ∃ a, 0 < p a := by
    by_contra! hn
    have hz : p = 0 := funext fun a => le_antisymm (hn a) (hp a)
    rw [hz] at hm
    exact one_ne_zero (hm.unique hasSum_zero)
  obtain ⟨a, ha⟩ := he
  have hb := sum_le_hasSum {a} (fun b _ => mul_nonneg (hp b) (K_pos _ _ _).le) (hl z)
  rw [sum_singleton] at hb
  exact (mul_pos ha (K_pos _ _ _)).trans_le hb

variable {c ρ} {J : Type*} [Fintype J]

/-- A finite list of experiments may repeat a component. -/
structure Mix (c : Channel ι) (ρ : Cube ι → ℝ) (f : J → Component ι) (p : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ p j
  mass : ∑ j, p j = 1
  output : ∀ z, ∑ j, p j * law c (f j) z = ρ z

variable {f : J → Component ι} {p : J → ℝ}

theorem Mix.mem (h : Mix c ρ f p) :
    (∑ j, p j * charge c (f j)) ∈ prices c ρ := by
  let q (a : Component ι) := ∑ j, if a = f j then p j else 0
  have push (g : Component ι → ℝ) :
      HasSum (fun a => q a * g a) (∑ j, p j * g (f j)) := by
    have hh := hasSum_sum (s := univ) (f := fun j a => if a = f j then p j * g (f j) else 0)
      (a := fun j => p j * g (f j)) (fun j _ => hasSum_ite_eq (f j) _)
    convert hh using 1
    funext a
    change (∑ j, if a = f j then p j else 0) * g a = _
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases e : a = f j <;> simp [e]
  refine ⟨q, fun a => sum_nonneg fun j _ => ?_, ?_, ?_, push (charge c)⟩
  · split
    · exact h.nonneg j
    · exact le_rfl
  · simpa only [mul_one, h.mass] using push (fun _ => 1)
  · intro z
    simpa only [h.output] using push (fun a => law c a z)

/-- Rounded experiments are a special case of the unrestricted lattice. -/
theorem Solution.mem (h : Solution c t ρ α) : c.mixtureCost t α ∈ prices c ρ := by
  have hm : Mix c ρ (fun x => (x, c.ticks (t x))) α :=
    ⟨fun x => (h.positive x).le, h.total, h.law⟩
  exact hm.mem

/-- Every trial vector yields an actual attainable cost below (6). -/
theorem attainable_upper (c : Channel ι) (ρ v : Cube ι → ℝ)
    (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1) :
    ∃ r ∈ prices c ρ, r ≤ upper c ρ v ‖v - c.F ρ v‖ := by
  obtain ⟨t, _, h, hb⟩ := rounded_upper c ρ v hpos hρ
  exact ⟨_, h.mem, hb⟩

/-! ## A common set of replacement columns

Every probability law σ above ρ/2 satisfies σ(x)/σ(z) ≤ 2/ρ(z).
One constant LP witness therefore works for all such σ. This proves
the simultaneous positivity needed for truncation without taking a limit.
-/

/-- A single vector of allowed ticks works for every target above ρ/2. -/
theorem common_ticks (c : Channel ι) (hpos : ∀ z, 0 < ρ z) :
    ∃ k : ι → ℕ, ∀ σ : Cube ι → ℝ, (∀ z, ρ z ≤ 2 * σ z) → ∑ z, σ z = 1 →
      ∃ a : Cube ι → ℝ, (∀ x, 0 < a x) ∧ (∑ x, a x = 1) ∧
        ∀ z, ∑ x, a x * law c (x, k) z = σ z := by
  let L (z : Cube ι) := |log (max 1 (2 / ρ z))|
  let M := ∑ z, L z
  have hM : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  let t : Cube ι → ι → ℝ := fun _ _ => M
  refine ⟨c.ticks (fun _ => M), fun σ hσ hsum => ?_⟩
  have hp (z) : 0 < σ z := by linarith only [hpos z, hσ z]
  have hf (x) : c.Feasible σ 0 x (t x) := by
    refine ⟨fun _ => hM, fun z hzx => ?_⟩
    have hx : σ x ≤ 1 :=
      (single_le_sum (f := σ) (fun y _ => (hp y).le) (mem_univ x)).trans_eq hsum
    have hr : σ x / σ z ≤ 2 / ρ z := by
      rw [div_le_div_iff (hp z) (hpos z)]
      exact (mul_le_of_le_one_left (hpos z).le hx).trans (hσ z)
    have hb : c.barrier σ 0 x z ≤ max 1 (2 / ρ z) := by
      simp only [Channel.barrier, Pi.zero_apply, sub_self, zero_div]
      exact max_le (le_max_left _ _) (max_le (hr.trans (le_max_right _ _))
        (zero_le_one.trans (le_max_left _ _)))
    obtain ⟨i, hi⟩ := PriceMap.diff_separates x z hzx
    calc
      _ ≤ log (max 1 (2 / ρ z)) := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hb
      _ ≤ L z := le_abs_self _
      _ ≤ M := single_le_sum (f := L) (fun _ _ => abs_nonneg _) (mem_univ z)
      _ ≤ _ := single_le_sum (f := t x) (fun _ _ => hM) hi
  have h := inverse_of_feasible hp hsum hf
  exact ⟨_, h.positive, h.total, h.law⟩

/-- For discarded mass b and its unnormalized output d, add bρ+d at
mass 2b. The same ticks work even if b is zero. -/
theorem replacement (c : Channel ι) (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1) :
    ∃ k : ι → ℕ, ∀ (b : ℝ) (d : Cube ι → ℝ), 0 ≤ b → (∀ z, 0 ≤ d z) → ∑ z, d z = b →
      ∃ β : Cube ι → ℝ, (∀ x, 0 ≤ β x) ∧ (∑ x, β x = 2 * b) ∧
        ∀ z, ∑ x, β x * law c (x, k) z = b * ρ z + d z := by
  obtain ⟨k, hk⟩ := common_ticks c hpos
  refine ⟨k, fun b d hb hd hsum => ?_⟩
  rcases hb.eq_or_lt with h | h
  · rw [← h] at hsum ⊢
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp, fun z => ?_⟩
    have hz : d z = 0 := (sum_eq_zero_iff_of_nonneg (fun y _ => hd y)).mp hsum z (mem_univ z)
    simp [hz]
  have h2 : 0 < 2 * b := by linarith
  let σ (z) := (b * ρ z + d z) / (2 * b)
  have hlow (z) : ρ z ≤ 2 * σ z := by
    dsimp only [σ]
    rw [← mul_div_assoc, le_div_iff h2]
    linarith only [hd z]
  have ht : ∑ z, σ z = 1 := by
    dsimp only [σ]
    rw [← sum_div, sum_add_distrib, ← mul_sum, hρ, hsum, div_eq_iff h2.ne']
    ring
  obtain ⟨a, ha, ha1, hl⟩ := hk σ hlow ht
  refine ⟨fun x => (2 * b) * a x, fun x => (mul_pos h2 (ha x)).le, ?_, fun z => ?_⟩
  · rw [← mul_sum, ha1, mul_one]
  · simp only [mul_assoc (2 * b), ← mul_sum, hl, σ, mul_div_cancel₀ _ h2.ne']

/-- Finite-dimensional minimization, with the list of components fixed. -/
theorem Mix.minimize (h : Mix c ρ f p) :
    ∃ q, Mix c ρ f q ∧ ∀ a, Mix c ρ f a →
      ∑ j, q j * charge c (f j) ≤ ∑ j, a j * charge c (f j) := by
  let S := Set.Icc (0 : J → ℝ) 1 ∩
    ({a : J → ℝ | ∑ j, a j = 1} ∩
      ⋂ z, {a : J → ℝ | ∑ j, a j * law c (f j) z = ρ z})
  have iffS (a : J → ℝ) : a ∈ S ↔ Mix c ρ f a := by
    simp only [S, Set.mem_inter_iff, Set.mem_Icc, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · rintro ⟨⟨ha, _⟩, h1, hl⟩
      exact ⟨ha, h1, hl⟩
    · intro ha
      exact ⟨⟨ha.nonneg, fun j => (single_le_sum (f := a)
        (fun i _ => ha.nonneg i) (mem_univ j)).trans_eq ha.mass⟩, ha.mass, ha.output⟩
  have cont (w : J → ℝ) : Continuous (fun a : J → ℝ => ∑ j, a j * w j) :=
    continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  have hc : IsCompact S := by
    apply isCompact_Icc.inter_right
    apply IsClosed.inter
    · exact isClosed_eq (continuous_finset_sum _ fun j _ => continuous_apply j) continuous_const
    · exact isClosed_iInter fun z => isClosed_eq (cont (fun j => law c (f j) z)) continuous_const
  obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn ⟨p, (iffS p).mpr h⟩
    (cont (fun j => charge c (f j))).continuousOn
  exact ⟨q, (iffS q).mp hq, fun a ha => hmin ((iffS a).mpr ha)⟩

theorem charge_nonneg (c : Channel ι) (a : Component ι) : 0 ≤ charge c a := by
  refine sum_nonneg fun i _ => mul_nonneg (mul_nonneg (c.weight_pos i).le ?_) ?_
  · exact mul_nonneg (Nat.cast_nonneg _) (c.step_pos i).le
  · have h : 0 ≤ levels c a.2 i / 2 :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (c.step_pos i).le) (by norm_num)
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      ((neg_nonpos.mpr h).trans h))) (by norm_num)) (Real.cosh_pos _).le

/-- The linear price controls each tick count and differs from (2) by
at most 2W/e. This suffices for finiteness, without a sharp cutoff. -/
theorem finite_cutoff (c : Channel ι) (B : ℝ) :
    ∃ s : Finset (Component ι), ∀ a ∉ s, B ≤ charge c a := by
  let N := ⌈B + c.W * (2 / exp 1)⌉₊
  let g : Cube ι × (ι → Fin (N + 1)) → Component ι := fun y => (y.1, fun i => y.2 i)
  refine ⟨univ.image g, fun a ha => ?_⟩
  by_contra! h
  have hlin := c.linear_le_cost_add (levels c a.2)
  have bound (i : ι) : a.2 i ≤ N := by
    have hterm (j : ι) : 0 ≤ c.weight j * levels c a.2 j :=
      mul_nonneg (c.weight_pos j).le (mul_nonneg (Nat.cast_nonneg _) (c.step_pos j).le)
    have hs : c.weight i * levels c a.2 i ≤ c.linear (levels c a.2) :=
      single_le_sum (f := fun j => c.weight j * levels c a.2 j) (fun j _ => hterm j) (mem_univ i)
    have ht : (a.2 i : ℝ) ≤ c.weight i * levels c a.2 i := by
      rw [levels, mul_left_comm, c.weight_step]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        ((le_div_iff (c.pos i)).mpr (by rw [one_mul]; exact (c.lt_one i).le))
    apply Nat.cast_le (α := ℝ) |>.mp
    exact ((ht.trans hs).trans (hlin.trans (add_le_add h.le le_rfl))).trans (Nat.le_ceil _)
  exact ha (mem_image.mpr ⟨(a.1, fun i => ⟨a.2 i, Nat.lt_succ_of_le (bound i)⟩),
    mem_univ _, rfl⟩)

/-- A tail inequality stated with genuine summability on both sides. -/
theorem tail_bound {A : Type*} {p d : A → ℝ} {C B : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hm : HasSum p 1) (hc : HasSum (fun x => p x * d x) C)
    (s : Finset A) (hs : ∀ x ∉ s, B ≤ d x) :
    B * (1 - ∑ x ∈ s, p x) ≤ C - ∑ x ∈ s, p x * d x := by
  classical
  have head (u : A → ℝ) : HasSum (fun x => if x ∈ s then u x else 0) (∑ x ∈ s, u x) := by
    have h := hasSum_sum_of_ne_finset_zero (s := s)
      (f := fun x => if x ∈ s then u x else 0) (fun x hx => if_neg hx)
    rwa [sum_congr rfl (fun x hx => if_pos hx : ∀ x ∈ s, (if x ∈ s then u x else 0) = u x)] at h
  refine hasSum_le (fun x => ?_) ((hm.sub (head p)).mul_left B) (hc.sub (head _))
  by_cases hx : x ∈ s
  · simp [hx]
  · simp only [if_neg hx, sub_zero]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hs x hx) (hp x)

/-- Keep all components in s and reserve one common experiment per centre. -/
def menu (s : Finset (Component ι)) (k : ι → ℕ) : ↥s ⊕ Cube ι → Component ι :=
  Sum.elim (fun j => j.val) (fun x => (x, k))

def reweight (s : Finset (Component ι)) (a : Component ι → ℝ) (β : Cube ι → ℝ) (b : ℝ) :
    ↥s ⊕ Cube ι → ℝ :=
  Sum.elim (fun j => a j.val / (1 + b)) (fun x => β x / (1 + b))

/-- The same accounting applies to mass, each output, and cost. -/
theorem reweight_sum (s : Finset (Component ι)) (k : ι → ℕ)
    (a : Component ι → ℝ) (β : Cube ι → ℝ) (b : ℝ) (g : Component ι → ℝ) :
    ∑ j, reweight s a β b j * g (menu s k j) =
      ((∑ i ∈ s, a i * g i) + ∑ x, β x * g (x, k)) / (1 + b) := by
  rw [Fintype.sum_sum_type, add_div]
  simp only [reweight, menu, Sum.elim_inl, Sum.elim_inr, div_mul_eq_mul_div, ← sum_div]
  rw [sum_subtype (p := fun i => i ∈ s) s (fun _ => Iff.rfl) (fun i => a i * g i)]

/-- One finite menu suffices for *all* attainable prices at a given target.
No minimizing mixture or finite-support hypothesis enters this statement. -/
theorem truncate (c : Channel ι) (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1) :
    ∃ (s : Finset (Component ι)) (k : ι → ℕ), ∀ r ∈ prices c ρ,
      ∃ q, Mix c ρ (menu s k) q ∧ ∑ j, q j * charge c (menu s k j) ≤ r := by
  obtain ⟨k, hk⟩ := replacement c hpos hρ
  let C₀ := c.cost (levels c k)
  obtain ⟨s, hs⟩ := finite_cutoff c (2 * C₀)
  refine ⟨s, k, ?_⟩
  rintro r ⟨a, ha, hm, hl, hc⟩
  let b := 1 - ∑ i ∈ s, a i
  let d (z) := ρ z - ∑ i ∈ s, a i * law c i z
  have hb : 0 ≤ b := sub_nonneg.mpr (sum_le_hasSum s (fun i _ => ha i) hm)
  have hd (z) : 0 ≤ d z := sub_nonneg.mpr
    (sum_le_hasSum s (fun i _ => mul_nonneg (ha i) (K_pos _ _ _).le) (hl z))
  have hdb : ∑ z, d z = b := by
    dsimp only [d, b]
    rw [sum_sub_distrib, hρ, sum_comm]
    simp only [← mul_sum, law, sum_K, mul_one]
  obtain ⟨β, hβ, hβm, hβl⟩ := hk b d hb hd hdb
  have hden : 0 < 1 + b := add_pos_of_pos_of_nonneg one_pos hb
  refine ⟨reweight s a β b, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (j | x)
    · exact div_nonneg (ha j.val) hden.le
    · exact div_nonneg (hβ x) hden.le
  · have ht := reweight_sum s k a β b (fun _ => 1)
    simp only [mul_one, hβm] at ht
    rw [ht, div_eq_iff hden.ne']
    dsimp only [b]
    ring
  · intro z
    rw [reweight_sum s k a β b (fun i => law c i z), hβl, div_eq_iff hden.ne']
    dsimp only [d]
    ring
  · have hr : 0 ≤ r := by
      simpa using sum_le_hasSum ∅ (fun i _ => mul_nonneg (ha i) (charge_nonneg c i)) hc
    have ht := tail_bound ha hm hc s hs
    have hcost : ∑ x, β x * charge c (x, k) = 2 * b * C₀ := by
      change ∑ x, β x * C₀ = _
      rw [← sum_mul, hβm]
    rw [reweight_sum s k a β b (charge c), hcost, div_le_iff hden]
    change 2 * C₀ * b ≤ _ at ht
    linarith only [ht, mul_nonneg hr hb]

/-- The component price in §2. Its use below comes with an attainment proof. -/
def price (c : Channel ι) (ρ : Cube ι → ℝ) := sInf (prices c ρ)

/-- A finite mixture attains the least cost among all finite-mean mixtures. -/
theorem minimum (c : Channel ι) (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1) :
    IsLeast (prices c ρ) (price c ρ) ∧
      ∃ (s : Finset (Component ι)) (k : ι → ℕ) (q : ↥s ⊕ Cube ι → ℝ),
        Mix c ρ (menu s k) q ∧ ∑ j, q j * charge c (menu s k j) = price c ρ := by
  obtain ⟨s, k, ht⟩ := truncate c hpos hρ
  obtain ⟨r, hr, _⟩ := attainable_upper c ρ 0 hpos hρ
  obtain ⟨p, hp, _⟩ := ht r hr
  obtain ⟨q, hq, hmin⟩ := hp.minimize
  have least : IsLeast (prices c ρ) (∑ j, q j * charge c (menu s k j)) := by
    refine ⟨hq.mem, ?_⟩
    intro u hu
    obtain ⟨a, ha, hle⟩ := ht u hu
    exact (hmin a ha).trans hle
  rw [price, least.csInf_eq]
  exact ⟨least, s, k, q, hq, rfl⟩

/-- Equation (6), upper half for the component price with the exact residual. -/
theorem price_upper (c : Channel ι) (ρ v : Cube ι → ℝ)
    (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1) :
    price c ρ ≤ upper c ρ v ‖v - c.F ρ v‖ := by
  obtain ⟨r, hr, hb⟩ := attainable_upper c ρ v hpos hρ
  exact ((minimum c hpos hρ).1.2 hr).trans hb

/-- The error allowance at the unique fixed price contains no target mass. -/
theorem price_fixed (c : Channel ι) (ρ : Cube ι → ℝ)
    (hpos : ∀ z, 0 < ρ z) (hρ : ∑ z, ρ z = 1) :
    ∃ p, c.F ρ p = p ∧ (∀ u, c.F ρ u = u → u = p) ∧ price c ρ ≤ upper c ρ p 0 := by
  obtain ⟨p, he, hu, _, _, h, hb⟩ := fixed_upper c ρ hpos hρ
  exact ⟨p, he, hu, ((minimum c hpos hρ).1.2 h.mem).trans hb⟩

/-! ## Failure of the unscaled test for the actual channel

Even an invertible common-level family arbitrarily close to the identity
can miss a target produced by a single experiment on the very same channel.
-/

theorem small_unscaled (c : Channel ι) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧
      ∀ z, VanishDiag.rowError (kernel c (fun _ => u)) z < δ := by
  let u : ι → ℝ := fun _ => max 0 (-log δ)
  refine ⟨u, fun _ => le_max_left _ _, fun z => ?_⟩
  have he (i : ι) : exp (-u i) ≤ δ := by
    rw [← Real.le_log_iff_exp_le hδ, neg_le]
    exact le_max_right _ _
  let r (i) := exp (-c.level u i)
  have hsum : ∑ i, r i ≤ δ / 8 := by
    calc
      _ ≤ ∑ i, δ * c.q i := sum_le_sum fun i _ =>
        (c.exp_neg_level u i).trans (mul_le_mul_of_nonneg_right (he i) (c.q_pos i).le)
      _ = _ := by rw [← mul_sum, c.sum_q]; ring
  let P (x) := K (c.level u) z x
  have hd : 1 - δ / 8 ≤ P z := by
    have hr (i) : 0 ≤ r i := (Real.exp_pos _).le
    have hb := (partition_le_exp hr).trans (Real.exp_le_exp.mpr hsum)
    have hp := zero_lt_one.trans_le (partition_ge_one hr)
    have hz : P z = 1 / partition r := by simp [P, K, diff, r]
    rw [hz]
    calc
      _ ≤ exp (-(δ / 8)) := by linarith only [Real.add_one_le_exp (-(δ / 8))]
      _ = 1 / exp (δ / 8) := by rw [Real.exp_neg, one_div]
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one hp hb
  have hs : ∑ x, P x = 1 := sum_K _ _
  let e (x) := |(kernel c (fun _ => u) - 1) z x|
  have diag : e z = 1 - P z := by
    dsimp only [e]
    rw [Matrix.sub_apply, Matrix.one_apply, if_pos rfl]
    change |P z - 1| = _
    rw [abs_of_nonpos (sub_nonpos.mpr (show P z ≤ 1 from K_le_one _ _ _)), neg_sub]
  have off : ∑ x ∈ univ.erase z, e x = ∑ x ∈ univ.erase z, P x := by
    refine sum_congr rfl fun x hx => ?_
    dsimp only [e]
    rw [Matrix.sub_apply, Matrix.one_apply, if_neg (mem_erase.mp hx).1.symm, sub_zero]
    change |K (c.level u) x z| = K (c.level u) z x
    rw [abs_of_pos (K_pos _ _ _), K, K, diff_symm x z]
  change ∑ x, e x < δ
  rw [← add_sum_erase _ _ (mem_univ z)] at hs ⊢
  rw [diag, off]
  linarith only [hd, hs, hδ]

/-- The missed target has full support and is itself one rounded column.
The order of quantifiers matters. Its choice depends on the fixed matrix. -/
theorem unscaled_failure (c : Channel ι) {δ : ℝ} (hδ : 0 < δ) (y : Cube ι) :
    ∃ u w : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ w i) ∧
      IsUnit (kernel c (fun _ => u)) ∧
      (∀ z, VanishDiag.rowError (kernel c (fun _ => u)) z < δ) ∧
      ¬ ∃ a : Cube ι → ℝ, (∀ x, 0 ≤ a x) ∧ c.Solves (fun _ => u) (K (c.level w) y) a := by
  obtain ⟨u, hu, herr⟩ := small_unscaled c hδ
  have h := inverse_of_feasible uniform_pos uniform_sum (c.uniform_feasible hu)
  obtain ⟨z, hzy⟩ := exists_ne y
  let P (x) := c.column (fun _ => u) x z
  obtain ⟨j, _, hj⟩ := exists_min_image univ P univ_nonempty
  obtain ⟨w, hw, hwerr⟩ := small_unscaled c (show 0 < P j from K_pos _ _ _)
  have hsmall : K (c.level w) y z < P j := by
    have he := single_le_sum (f := fun x => |(kernel c (fun _ => w) - 1) z x|)
      (fun _ _ => abs_nonneg _) (mem_univ y)
    have hb : |(kernel c (fun _ => w) - 1) z y| < P j := he.trans_lt (hwerr z)
    rw [Matrix.sub_apply, Matrix.one_apply, if_neg hzy, sub_zero,
      abs_of_pos (show 0 < kernel c (fun _ => w) z y from K_pos _ _ _)] at hb
    exact hb
  refine ⟨u, w, hu, hw, h.unit, herr, ?_⟩
  rintro ⟨a, ha, hl⟩
  have hm := c.alpha_mass hl (sum_K _ _)
  apply hsmall.not_le
  calc
    P j = ∑ x, a x * P j := by rw [← sum_mul, hm, one_mul]
    _ ≤ ∑ x, a x * P x :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hj x hx) (ha x)
    _ = _ := hl z

end ColumnSolution

#print axioms ColumnSolution.solves_iff
#print axioms ColumnSolution.rowError_eq
#print axioms ColumnSolution.Solution.unit
#print axioms ColumnSolution.Solution.weights_eq
#print axioms ColumnSolution.inverse_of_rowError
#print axioms ColumnSolution.inverse_of_feasible
#print axioms ColumnSolution.inverse_has_negative
#print axioms ColumnSolution.signed_gap_upper
#print axioms ColumnSolution.rounded_upper
#print axioms ColumnSolution.F_eq
#print axioms ColumnSolution.fixed_upper
#print axioms ColumnSolution.support_required
#print axioms ColumnSolution.Mix.mem
#print axioms ColumnSolution.Solution.mem
#print axioms ColumnSolution.attainable_upper
#print axioms ColumnSolution.common_ticks
#print axioms ColumnSolution.replacement
#print axioms ColumnSolution.Mix.minimize
#print axioms ColumnSolution.charge_nonneg
#print axioms ColumnSolution.finite_cutoff
#print axioms ColumnSolution.tail_bound
#print axioms ColumnSolution.reweight_sum
#print axioms ColumnSolution.truncate
#print axioms ColumnSolution.minimum
#print axioms ColumnSolution.price_upper
#print axioms ColumnSolution.price_fixed
#print axioms ColumnSolution.small_unscaled
#print axioms ColumnSolution.unscaled_failure
