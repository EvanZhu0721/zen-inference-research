import PriceMap
import PriceRepair
import PriceColumns

/-!
# Exact prices on the sign cube

Theorem 2, equation (6) of *Iterated logarithms in the cost of exact sampling*,
at the mixture interface of Proposition 1. The input data are channel rates,
a full-support law and an arbitrary trial price. The feasible set for the
infimum depends only on the rates and the law.
-/

noncomputable section
open Finset Real PriceColumns

namespace ExactPriceLower

variable {I : Type*} (c : Channel I)

/-- Actual log-likelihood levels. Zero ticks are allowed. -/
def levels (k : I → ℕ) (i : I) : ℝ := (k i : ℝ) * c.step i

def atom (s : Cube I) (k : I → ℕ) : PriceRepair.Component I :=
  ⟨s, levels c k, fun i => mul_nonneg (Nat.cast_nonneg _) (c.step_pos i).le⟩

def prices (ρ v : Cube I → ℝ) (hp : ∀ x, 0 < ρ x) : PriceRepair.Prices I :=
  ⟨c.weight, c.weight_pos, ρ, hp, v⟩

variable [Fintype I]

/-- A countable lottery of actual centres and integer thresholds. -/
def costs (ρ : Cube I → ℝ) : Set ℝ :=
  {r | ∃ (μ : ℕ → ℝ) (s : ℕ → Cube I) (k : ℕ → I → ℕ),
    (∀ j, 0 ≤ μ j) ∧ HasSum μ 1 ∧
    (∀ z, HasSum (fun j => μ j * K (levels c (k j)) (s j) z) (ρ z)) ∧
    HasSum (fun j => μ j * c.cost (levels c (k j))) r}

def price (ρ : Cube I → ℝ) : ℝ := sInf (costs c ρ)

variable (ρ v : Cube I → ℝ) (hp : ∀ x, 0 < ρ x)

/-- No dependence on the trial vector or freedom to choose the lattice spacing. -/
theorem costs_eq_repair :
    costs c ρ = (prices c ρ v hp).latticeCosts c.step := by
  ext r
  constructor
  · rintro ⟨μ, s, k, hn, hμ, hfit, hc⟩
    refine ⟨μ, fun j => atom c (s j) (k j), ?_, hn, hμ, hfit, hc⟩
    exact fun j i => ⟨k j i, mul_comm _ _⟩
  · rintro ⟨μ, a, hl, hn, hμ, hfit, hc⟩
    choose k hk using hl
    have he (j : ℕ) : levels c (k j) = (a j).t := by
      funext i
      rw [hk j i, levels, mul_comm]
    refine ⟨μ, fun j => (a j).centre, k, hn, hμ, ?_, ?_⟩
    · intro z
      simp only [he]
      exact hfit z
    · simp only [he]
      exact hc

/-- Both (5) implementations minimize over exactly the same costs. -/
theorem feasible_iff (x : Cube I) (t : I → ℝ) :
    c.Feasible ρ v x t ↔
      PriceMap.Feasible PriceMap.diff x (PriceMap.rhs ρ (4 * PriceMap.W c.weight) v x) t := by
  simp only [Channel.Feasible, Channel.barrier, PriceMap.Feasible, PriceMap.rhs, max_assoc]
  rfl

theorem F_eq : c.F ρ v = PriceMap.F PriceMap.diff c.weight ρ v := by
  funext x
  unfold Channel.F PriceMap.F PriceMap.value
  apply congrArg sInf
  ext r
  change (∃ t, c.Feasible ρ v x t ∧ c.linear t = r) ↔ _
  simp only [feasible_iff, PriceMap.costs, Set.mem_setOf_eq]
  rfl

variable [DecidableEq I]

/-- The finite maximum in the repair argument is the very same sup norm. -/
theorem eta_eq :
    (prices c ρ v hp).η = PriceMap.residual PriceMap.diff c.weight ρ v := by
  unfold PriceMap.residual
  rw [← F_eq]
  -- The repair LP and the column LP have definitionally equal feasible sets.
  change (univ.sup' univ_nonempty fun x => |v x - c.F ρ v x|) = _
  apply le_antisymm
  · apply sup'_le
    intro x _
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - c.F ρ v) x
  · have h (x : Cube I) := le_sup' (fun y => |v y - c.F ρ v y|) (mem_univ x)
    apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (h (fun _ => false)))).mpr
    intro x
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact h x

def lower : ℝ :=
  mean ρ v - c.W * (c.entropy + 1 + 2 / exp 1) -
    PriceMap.residual PriceMap.diff c.weight ρ v

def upper : ℝ :=
  mean ρ v + c.W * c.entropy + Fintype.card I +
    c.W * (log 8 + 2 / exp 1 + 4 * (exp (1 / 8) - 1)) +
    PriceMap.residual PriceMap.diff c.weight ρ v

theorem lower_eq : (prices c ρ v hp).lower = lower c ρ v := by
  unfold PriceRepair.Prices.lower lower
  rw [eta_eq]
  rfl

variable [Nonempty I]

/-- The likelihood and both cost comparisons (4) for every integer threshold. -/
theorem kernel_bounds (s : Cube I) (k : I → ℕ) :
    (∀ x, 0 < K (levels c k) s x) ∧ (∑ x, K (levels c k) s x = 1) ∧
    (∀ x z, K (levels c k) s x * exp (-(∑ i ∈ PriceMap.diff x z, levels c k i)) ≤
      K (levels c k) s z) ∧
    c.linear (levels c k) - 2 * c.W / exp 1 ≤ c.cost (levels c k) ∧
    c.cost (levels c k) ≤ c.linear (levels c k) := by
  refine ⟨K_pos _ _, sum_K _ _, (atom c s k).likelihood, ?_, c.cost_le_linear (atom c s k).ht⟩
  rw [sub_le_iff_le_add, mul_comm 2, mul_div_assoc]
  exact c.linear_le_cost_add _

/-- Finite lower bound. The exact output equations force the total mixing mass. -/
theorem finite_lower (hm : ∑ z, ρ z = 1) {J : Type*} [Fintype J]
    (μ : J → ℝ) (s : J → Cube I) (k : J → I → ℕ) (hn : ∀ j, 0 ≤ μ j)
    (hf : ∀ z, ∑ j, μ j * K (levels c (k j)) (s j) z = ρ z) :
    lower c ρ v ≤ ∑ j, μ j * c.cost (levels c (k j)) := by
  have hμ := mixture_mass (a := μ) (k := fun j => K (levels c (k j)) (s j))
    (fun _ => sum_K _ _) hf hm
  rw [← lower_eq c ρ v hp]
  exact (prices c ρ v hp).finite_lower μ (fun j => atom c (s j) (k j)) hn hμ hf

/-! ## A dual price valid on each component

The correction charges the alternatives at their probability ratios. Keeping
log Z in the tangent argument gives a slightly stronger lower bound, even for
infinite lotteries. In the following definitions Z = ∏ i, (1 + pᵢ).
-/

def allowance (d : PriceRepair.Prices I) : ℝ :=
  d.W * (d.H + log (PriceRepair.Z d.p) + 2 / exp 1) + d.η

def dual (d : PriceRepair.Prices I) (z : Cube I) : ℝ :=
  d.v z - allowance d -
    d.W / PriceRepair.Z d.p * (d.columnPrice z - (PriceRepair.Z d.p - 1))

theorem dual_mean (d : PriceRepair.Prices I) (q : Cube I → ℝ) (hq : ∑ z, q z = 1) :
    mean q (dual d) = mean q d.v - allowance d -
      d.W / PriceRepair.Z d.p * (mean q d.columnPrice - (PriceRepair.Z d.p - 1)) := by
  unfold mean dual
  simp only [mul_sub, mul_left_comm (q _) (d.W / PriceRepair.Z d.p),
    sum_sub_distrib, ← sum_mul, hq, one_mul, ← mul_sum]

/-- A dual inequality for every centre and even nonnegative real levels. -/
theorem dual_component (d : PriceRepair.Prices I) (a : PriceRepair.Component I) :
    mean a.K (dual d) ≤ d.C a := by
  rw [dual_mean d a.K a.K_sum]
  -- The tangent at Z leaves a linear correction in the column price.
  -- At most half of the nonnegative deficit can be spent on the moment.
  have hm := mul_le_mul_of_nonneg_left (d.component_moment a)
    (div_pos d.W_pos d.normalizer_pos).le
  have hs := mul_le_mul_of_nonneg_right d.slope_bound (d.Y_nonneg a)
  have he := d.excess_sub_Y a
  unfold PriceRepair.Prices.T' at he
  change PriceRepair.Prices.mean d.v a - allowance d -
      d.W / PriceRepair.Z d.p * (PriceRepair.Prices.mean d.columnPrice a -
        (PriceRepair.Z d.p - 1)) ≤ d.C a
  unfold allowance
  rw [mul_add d.W, mul_add d.W, ← mul_div_assoc d.W 2, mul_comm d.W 2]
  linarith only [he, hm, hs, d.Y_nonneg a, d.cost_comparison a,
    d.component_tangent a d.normalizer_pos]

def logLower : ℝ :=
  mean ρ v - c.W * (c.entropy + log (partition c.p) + 2 / exp 1) -
    PriceMap.residual PriceMap.diff c.weight ρ v

/-- A single explicit dual witness works for the entire discrete kernel family. -/
theorem dual_certificate (hm : ∑ z, ρ z = 1) :
    (∀ s k, mean (K (levels c k) s) (dual (prices c ρ v hp)) ≤ c.cost (levels c k)) ∧
    mean ρ (dual (prices c ρ v hp)) = logLower c ρ v := by
  refine ⟨fun s k => dual_component (prices c ρ v hp) (atom c s k), ?_⟩
  rw [dual_mean _ ρ hm]
  have he : mean ρ (prices c ρ v hp).columnPrice =
      PriceRepair.Z (prices c ρ v hp).p - 1 := (prices c ρ v hp).ratio_cancel hm
  rw [he, sub_self, mul_zero, sub_zero, allowance, eta_eq, logLower, ← sub_sub]
  rfl

/-- The linear inequality survives a countable exact lottery without any
summability premise about the auxiliary deficit or exponential moment. -/
theorem weak_duality (f : Cube I → ℝ)
    (h : ∀ s k, mean (K (levels c k) s) f ≤ c.cost (levels c k))
    {r : ℝ} (hr : r ∈ costs c ρ) : mean ρ f ≤ r := by
  obtain ⟨μ, s, k, hn, _, hf, hc⟩ := hr
  have hm : HasSum (fun j => μ j * mean (K (levels c (k j)) (s j)) f) (mean ρ f) := by
    simpa only [mean, mul_sum, ← mul_assoc] using
      hasSum_sum (s := univ) (fun z _ => (hf z).mul_right (f z))
  exact hasSum_le (fun j => mul_le_mul_of_nonneg_left (h _ _) (hn j)) hm hc

/-- Finite dimensions always give strict slack in the use of log Z ≤ 1. -/
theorem lower_lt_logLower : lower c ρ v < logLower c ρ v := by
  have ht (i) : 1 < 1 + c.p i := lt_add_of_pos_right _ (c.p_pos i)
  have hz : log (partition c.p) < 1 := by
    rw [partition, log_prod _ _ (fun i _ => (zero_lt_one.trans (ht i)).ne')]
    calc
      _ < ∑ i, c.p i := by
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro i _
        simpa using log_lt_sub_one_of_pos (zero_lt_one.trans (ht i)) (ht i).ne'
      _ = 1 := c.sum_p
  unfold lower logLower
  linarith only [mul_lt_mul_of_pos_left hz c.W_pos]

/-! ## Removing the feasibility premise

Write the scaled matrix as Id + E, indexed by output first. Iteration of
u ↦ 1 - E u solves the scaled equations directly in the sup norm.
-/

section Solve

variable {X : Type*} [Fintype X]

def update (E : X → X → ℝ) (u : X → ℝ) (z : X) : ℝ :=
  1 - ∑ x, E z x * u x

theorem update_contracts {E : X → X → ℝ} (he : ∀ z, ∑ x, |E z x| ≤ 1 / 3) :
    ContractingWith (1 / 3) (update E) := by
  refine ⟨NNReal.coe_lt_coe.mp (by norm_num), lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro u v
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro z
  rw [Real.dist_eq, update, update, sub_sub_sub_cancel_left, ← sum_sub_distrib]
  calc
    _ ≤ ∑ x, |E z x * v x - E z x * u x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |E z x| * dist u v := by
      apply sum_le_sum
      intro x _
      rw [← mul_sub, abs_mul, ← Real.dist_eq, dist_comm (v x)]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist u v x) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (he z) dist_nonneg

/-- The constants bound each solved coefficient relative to its target mass. -/
theorem solve_scaled [DecidableEq X] (B : X → X → ℝ)
    (he : ∀ z, ∑ x, |B z x - (if x = z then 1 else 0)| ≤ 1 / 3) :
    ∃ u : X → ℝ, (∀ x, |u x - 1| ≤ 1 / 2) ∧ ∀ z, ∑ x, B z x * u x = 1 := by
  let E (z x : X) := B z x - (if x = z then 1 else 0)
  have h : ContractingWith (1 / 3) (update E) := update_contracts he
  let u := ContractingWith.fixedPoint _ h
  have h1 : dist (1 : X → ℝ) (update E 1) ≤ 1 / 3 := by
    apply (dist_pi_le_iff (by norm_num)).mpr
    intro z
    simp only [Real.dist_eq, Pi.one_apply, update, mul_one, sub_sub_cancel]
    exact (abs_sum_le_sum_abs _ _).trans (he z)
  have hu : dist (1 : X → ℝ) u ≤ 1 / 2 := by
    refine (h.dist_fixedPoint_le 1).trans ?_
    norm_num
    linarith only [h1]
  refine ⟨u, fun x => ?_, fun z => ?_⟩
  · rw [← Real.dist_eq, dist_comm]
    exact (dist_le_pi_dist (1 : X → ℝ) u x).trans hu
  · have hf : update E u z = u z := congrFun h.fixedPoint_isFixedPt z
    simp [update, E, sub_mul, sum_sub_distrib] at hf
    linarith only [hf]

end Solve

theorem positive_solve {t : Cube I → I → ℝ} (he : ∀ z, c.rowError t ρ z < 1 / 3) :
    ∃ α, (∀ x, 0 < α x) ∧ c.Solves t ρ α := by
  obtain ⟨u, hu, hf⟩ := solve_scaled (fun z x => c.column t x z * ρ x / ρ z)
    (fun z => (he z).le)
  refine ⟨fun x => ρ x * u x, fun x => mul_pos (hp x) ?_, fun z => ?_⟩
  · linarith only [(abs_le.mp (hu x)).1]
  · apply (div_eq_one_iff_eq (hp z).ne').mp
    rw [sum_div]
    convert hf z using 1
    apply sum_congr rfl
    intro x _
    unfold joint
    ring

/-- A finite witness for the upper side constructed from the same residual. -/
theorem rounded_solution (hm : ∑ z, ρ z = 1) :
    ∃ (t : Cube I → I → ℝ) (α : Cube I → ℝ),
      (∀ x, 0 < α x) ∧ (∑ x, α x = 1) ∧ c.Solves t ρ α ∧
      c.mixtureCost t α ≤ upper c ρ v := by
  obtain ⟨t, _, he, hb⟩ := c.section_three ρ v hp hm
  obtain ⟨α, hα, hs⟩ := positive_solve c ρ hp he
  obtain ⟨ha, hu⟩ := hb α (fun x => (hα x).le) hs
  refine ⟨t, α, hα, ha, hs, ?_⟩
  rw [F_eq] at hu
  exact hu

/-! ## Exact lotteries and the two price bounds -/

/-- Pad any finite lottery with zero weights, preserving all output and cost sums. -/
theorem finite_mem {J : Type*} [Fintype J] (μ : J → ℝ) (s : J → Cube I)
    (k : J → I → ℕ) (hn : ∀ j, 0 ≤ μ j) (hμ : ∑ j, μ j = 1)
    (hf : ∀ z, ∑ j, μ j * K (levels c (k j)) (s j) z = ρ z) :
    (∑ j, μ j * c.cost (levels c (k j))) ∈ costs c ρ := by
  let e : J → ℕ := Fin.val ∘ Fintype.equivFin J
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin J).injective
  let a := Function.extend e μ 0
  let b := Function.extend e s (fun _ _ => false)
  let l := Function.extend e k 0
  have hz (n : ℕ) (h : n ∉ Set.range e) : a n = 0 := Function.extend_apply' (f := e) μ 0 n h
  have pad (f : Cube I → (I → ℕ) → ℝ) :
      HasSum (fun n => a n * f (b n) (l n)) (∑ j, μ j * f (s j) (k j)) := by
    apply (he.hasSum_iff (f := fun n => a n * f (b n) (l n))
      (fun n h => by simp only [hz n h, zero_mul])).mp
    simpa only [Function.comp_def, a, b, l, he.extend_apply] using
      hasSum_fintype (fun j => μ j * f (s j) (k j))
  refine ⟨a, b, l, ?_, (hasSum_extend_zero he).mpr ?_, ?_, pad (fun _ t => c.cost (levels c t))⟩
  · intro n
    by_cases h : n ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      rw [show a (e j) = μ j from he.extend_apply μ 0 j]
      exact hn j
    · exact (hz n h).ge
  · rw [← hμ]
    exact hasSum_fintype μ
  · intro z
    rw [← hf z]
    exact pad (fun x t => K (levels c t) x z)

/-- Each rounded column is implemented by natural tick counts. -/
theorem upper_witness (hm : ∑ z, ρ z = 1) :
    ∃ r ∈ costs c ρ, r ≤ upper c ρ v := by
  obtain ⟨t, α, hα, ha, hs, hu⟩ := rounded_solution c ρ v hp hm
  exact ⟨c.mixtureCost t α,
    finite_mem c ρ α id (fun x => c.ticks (t x)) (fun x => (hα x).le) ha hs, hu⟩

/-- Strict support follows from exactness alone, without a finite cost hypothesis. -/
theorem lottery_law {J : Type*} (μ : J → ℝ) (s : J → Cube I) (k : J → I → ℕ)
    (hn : ∀ j, 0 ≤ μ j) (hμ : HasSum μ 1)
    (hf : ∀ z, HasSum (fun j => μ j * K (levels c (k j)) (s j) z) (ρ z)) :
    (∀ z, 0 < ρ z) ∧ ∑ z, ρ z = 1 := by
  have hex : ∃ j, 0 < μ j := by
    by_contra h
    have hz : μ = 0 := funext fun j =>
      le_antisymm (le_of_not_gt fun hj => h ⟨j, hj⟩) (hn j)
    rw [hz] at hμ
    exact one_ne_zero (hμ.unique hasSum_zero)
  obtain ⟨j, hj⟩ := hex
  constructor
  · intro z
    exact (mul_pos hj (K_pos _ _ _)).trans_le
      (le_hasSum (hf z) j fun y _ => mul_nonneg (hn y) (K_pos _ _ _).le)
  · have h := hasSum_sum (s := univ) (fun z _ => hf z)
    simp only [← mul_sum, sum_K, mul_one] at h
    exact h.unique hμ

/-- Exact domain of the real infimum. -/
theorem costs_nonempty_iff :
    (costs c ρ).Nonempty ↔ (∀ z, 0 < ρ z) ∧ ∑ z, ρ z = 1 := by
  constructor
  · rintro ⟨_, μ, s, k, hn, hμ, hf, _⟩
    exact lottery_law c ρ μ s k hn hμ hf
  · rintro ⟨hs, hm⟩
    obtain ⟨r, hr, _⟩ := upper_witness c ρ 0 hs hm
    exact ⟨r, hr⟩

/-- Retain the finite product in the lower side, even for the countable infimum. -/
theorem log_bounds (hm : ∑ z, ρ z = 1) :
    logLower c ρ v ≤ price c ρ ∧ price c ρ ≤ upper c ρ v := by
  obtain ⟨r, hr, hu⟩ := upper_witness c ρ v hp hm
  obtain ⟨hd, he⟩ := dual_certificate c ρ v hp hm
  have hl : ∀ y ∈ costs c ρ, logLower c ρ v ≤ y := by
    rw [← he]
    exact fun _ => weak_duality c ρ _ hd
  exact ⟨le_csInf ⟨r, hr⟩ hl, (csInf_le ⟨_, hl⟩ hr).trans hu⟩

/-- Equation (6), with no solvability, optimality or attainment premises. -/
theorem price_bounds (hm : ∑ z, ρ z = 1) :
    lower c ρ v ≤ price c ρ ∧ price c ρ ≤ upper c ρ v := by
  obtain ⟨hl, hu⟩ := log_bounds c ρ v hp hm
  exact ⟨(lower_lt_logLower c ρ v).le.trans hl, hu⟩

/-- A direct specialization at the unique fixed price of the actual cube. -/
theorem fixed_bounds (hm : ∑ z, ρ z = 1) :
    ∃! u : Cube I → ℝ, PriceMap.F PriceMap.diff c.weight ρ u = u ∧
      mean ρ u - c.W * (c.entropy + 1 + 2 / exp 1) ≤ price c ρ ∧
      price c ρ ≤ mean ρ u + c.W * c.entropy + Fintype.card I +
        c.W * (log 8 + 2 / exp 1 + 4 * (exp (1 / 8) - 1)) := by
  obtain ⟨u, hu, huniq⟩ := (PriceMap.cube_price c.weight_pos ρ).2.2
  refine ⟨u, ⟨hu, ?_⟩, fun y hy => huniq y hy.1⟩
  simpa only [lower, upper, PriceMap.residual, hu, sub_self, norm_zero, sub_zero, add_zero]
    using price_bounds c ρ u hp hm

/-! ## Why one cannot apply the averaged bound to each component

Normalize a spike with odds exp h against every other pattern. Its fixed
price is W h at the spike and zero elsewhere. In contrast, a free component
assigns the spike a positive mass independent of h.
-/

theorem spike_fixed (x : Cube I) {h : ℝ} (hh : 0 ≤ h) :
    ∃ σ : Cube I → ℝ, (∀ y, 0 < σ y) ∧ (∑ y, σ y = 1) ∧
      PriceMap.F PriceMap.diff c.weight σ (PriceMap.spike x (c.W * h) 0) =
        PriceMap.spike x (c.W * h) 0 := by
  let q := PriceMap.spike x (exp h) 1
  let m := ∑ y, q y
  have hq (y) : 0 < q y := by
    simp only [q, PriceMap.spike]
    split <;> first | exact exp_pos _ | exact zero_lt_one
  have hm : 0 < m := sum_pos (fun y _ => hq y) univ_nonempty
  let σ (y) := q y / m
  refine ⟨σ, fun y => div_pos (hq y) hm, ?_, ?_⟩
  · exact (sum_div ..).symm.trans (div_self hm.ne')
  have ratio (y z) : σ y / σ z = q y / q z := by
    dsimp [σ]
    field_simp [hm.ne', (hq z).ne']
  have he : 1 ≤ exp h := one_le_exp_iff.mpr hh
  have hw := fun i => (c.weight_pos i).le
  have hγ : 0 < 4 * PriceMap.W c.weight := c.gamma_pos
  funext y
  unfold PriceMap.F
  by_cases hy : y = x
  · subst y
    rw [PriceMap.spike, if_pos rfl]
    apply PriceMap.value_const_rows hw x hh
    intro z hz
    have hg : c.W * h / (4 * PriceMap.W c.weight) ≤ exp h := by
      apply (div_le_iff hγ).mpr
      have hh' : h ≤ 4 * exp h := by linarith only [he, add_one_le_exp h]
      change c.W * h ≤ exp h * (4 * c.W)
      linarith only [mul_le_mul_of_nonneg_left hh' c.W_pos.le]
    simp only [PriceMap.rhs, ratio, q, PriceMap.spike, if_true, if_neg hz,
      div_one, sub_zero, max_eq_right he, max_eq_left hg, log_exp]
  · rw [show PriceMap.spike x (c.W * h) 0 y = 0 by simp [PriceMap.spike, hy]]
    refine Eq.trans ?_ (mul_zero (PriceMap.W c.weight))
    apply PriceMap.value_const_rows hw y le_rfl
    intro z _
    have hqz : 1 ≤ q z := by
      simp only [q, PriceMap.spike]
      split <;> first | exact he | exact le_rfl
    have hr : σ y / σ z ≤ 1 := by
      rw [ratio, div_le_iff (hq z), one_mul, show q y = 1 by simp [q, PriceMap.spike, hy]]
      exact hqz
    have hv : PriceMap.spike x (c.W * h) 0 y ≤ PriceMap.spike x (c.W * h) 0 z := by
      by_cases hz : z = x <;> simp [PriceMap.spike, hy, hz, mul_nonneg c.W_pos.le hh]
    have hg := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hγ.le
    rw [PriceMap.rhs, max_eq_left hr, max_eq_left (hg.trans zero_le_one), log_one]

/-- Even at a fixed point, the gap for a single zero-tick component is unbounded.
Here the component's own law weights the fixed price for the prescribed law. -/
theorem no_component_bound (x : Cube I) (M : ℝ) :
    ∃ σ u : Cube I → ℝ, (∀ y, 0 < σ y) ∧ (∑ y, σ y = 1) ∧
      PriceMap.F PriceMap.diff c.weight σ u = u ∧
      c.cost (levels c 0) + M < mean (K (levels c 0) x) u := by
  let a := K (levels c 0) x x
  have ha : 0 < a * c.W := mul_pos (K_pos _ _ _) c.W_pos
  let h := max 0 ((M + 1) / (a * c.W))
  obtain ⟨σ, hs, hm, hf⟩ := spike_fixed c x (le_max_left 0 ((M + 1) / (a * c.W)))
  refine ⟨σ, PriceMap.spike x (c.W * h) 0, hs, hm, hf, ?_⟩
  have hh : M + 1 ≤ h * (a * c.W) := (div_le_iff ha).mp (le_max_right _ _)
  have hc : c.cost (levels c 0) = 0 := by simp [Channel.cost, levels]
  rw [hc, zero_add]
  simp only [mean, PriceMap.spike, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  change M < a * (c.W * h)
  linarith only [hh]

#print axioms costs_eq_repair
#print axioms eta_eq
#print axioms kernel_bounds
#print axioms finite_lower
#print axioms dual_certificate
#print axioms weak_duality
#print axioms lower_lt_logLower
#print axioms solve_scaled
#print axioms rounded_solution
#print axioms upper_witness
#print axioms costs_nonempty_iff
#print axioms log_bounds
#print axioms price_bounds
#print axioms fixed_bounds
#print axioms no_component_bound

end ExactPriceLower
end
