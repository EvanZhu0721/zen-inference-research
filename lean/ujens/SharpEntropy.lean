import EntropyParity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The sharp entropy lower bound (vanishing-probabilities.md, Proposition 3)

The supporting line at the target bias suffices. Only that affine function
and the actual cost need to be summed, even for infinite discrete mixtures.
-/

open Real Finset Filter EntropyParity
open scoped BigOperators Topology

noncomputable section
namespace SharpEntropy

/-- At zero the product is zero, including with Lean's total logarithm. -/
def f (H q : ℝ) : ℝ := q * (H + log (2 * q / (1 - q)))

def slope (H b : ℝ) : ℝ := H + log (2 * b / (1 - b)) + 1 / (1 - b)

/-- The log tangent at 1 applied to the ratio of the two odds gives
the global support inequality. This also handles an inactive coordinate. -/
theorem support {H b q : ℝ} (hb : 0 < b) (hb' : b < 1) (hq : 0 ≤ q) (hq' : q < 1) :
    f H b + slope H b * (q - b) ≤ f H q := by
  have db := sub_pos.mpr hb'
  rcases hq.eq_or_lt with h | h
  · subst q
    unfold f slope
    linarith only [mul_nonneg (div_nonneg zero_le_one db.le) hb.le]
  have dq := sub_pos.mpr hq'
  have ub : 0 < 2 * b / (1 - b) := by positivity
  have uq : 0 < 2 * q / (1 - q) := by positivity
  have ht := log_le_sub_one_of_pos (div_pos ub uq)
  rw [log_div ub.ne' uq.ne'] at ht
  have hs := mul_le_mul_of_nonneg_left ht h.le
  rw [show q * (2 * b / (1 - b) / (2 * q / (1 - q)) - 1) = (b - q) / (1 - b)
    by field_simp; ring] at hs
  rw [show (b - q) / (1 - b) = 1 / (1 - b) * (b - q) by ring] at hs
  unfold f slope
  linarith only [hs]

theorem slope_nonneg {H b : ℝ} (hH : 0 ≤ H) (hb : 1 / 3 ≤ b) (hb' : b < 1) :
    0 ≤ slope H b := by
  have hd := sub_pos.mpr hb'
  have hl := log_nonneg (show 1 ≤ 2 * b / (1 - b) from
    (one_le_div hd).mpr (by linarith))
  exact add_nonneg (add_nonneg hH hl) (by positivity)

variable {ι : Type*} [Fintype ι] (a : Weights ι)

/-- Each tanh factor dominates their product. -/
theorem cost_ge_QT {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    Q t * a.T t ≤ a.cost t := by
  rw [Weights.T, mul_sum, Weights.cost]
  apply sum_le_sum
  intro i _
  rw [mul_comm (Q t)]
  exact mul_le_mul_of_nonneg_left (Q_le_factor ht i) (mul_nonneg (a.pos i).le (ht i))

variable [Nonempty ι]

/-- Invert the entropy estimate for every positive moment, however small. -/
theorem evidence {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (hq : 0 < Q t) :
    a.H + log (2 * Q t / (1 - Q t)) ≤ a.T t / a.W := by
  have hd := sub_pos.mpr (a.Q_lt_one ht)
  have hu := a.Q_le_entropy ht
  rw [neg_mul, exp_neg, ← one_div, le_div_iff (exp_pos _)] at hu
  have hr := (mul_le_mul_of_nonneg_left
    (add_one_le_exp (2 * exp (a.H - a.T t / a.W))) hq.le).trans hu
  have hi : 2 * Q t / (1 - Q t) ≤ exp (-(a.H - a.T t / a.W)) := by
    rw [exp_neg, ← one_div, le_div_iff (exp_pos _), div_mul_eq_mul_div, div_le_iff hd]
    linarith only [hr]
  have hl := (log_le_iff_le_exp (show 0 < 2 * Q t / (1 - Q t) by positivity)).mpr hi
  linarith only [hl]

/-- Equation preceding the Jensen step, in units of actual cost. -/
theorem component {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) :
    a.W * f a.H (Q t) ≤ a.cost t := by
  apply le_trans _ (cost_ge_QT a ht)
  rcases (Q_nonneg ht).eq_or_lt with h | h
  · simp [← h, f]
  have he := (le_div_iff a.W_pos).mp (evidence a ht h)
  unfold f
  linarith only [mul_le_mul_of_nonneg_left he h.le]

/-- Jensen at a prescribed lower bound on the first moment. No tail cutoff,
finite-support condition or summability hypothesis on f is needed. -/
theorem jensen {Ω : Type*} {μ q c : Ω → ℝ} {b H W r m : ℝ}
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hb : 1 / 3 ≤ b) (hb' : b < 1)
    (hμ : ∀ j, 0 ≤ μ j) (h1 : HasSum μ 1)
    (hq : ∀ j, 0 ≤ q j) (hq' : ∀ j, q j < 1)
    (hr : HasSum (fun j => μ j * q j) r) (hbr : b ≤ r)
    (hc : ∀ j, W * f H (q j) ≤ c j) (hm : HasSum (fun j => μ j * c j) m) :
    W * f H b ≤ m := by
  have hs := ((h1.mul_right (f H b)).add
    ((hr.sub (h1.mul_right b)).mul_left (slope H b))).mul_left W
  refine le_trans ?_ (hasSum_le ?_ hs hm)
  · simp only [one_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (slope_nonneg hH hb hb') (sub_nonneg.mpr hbr))) hW
  · intro j
    have hj := (mul_le_mul_of_nonneg_left
      (support (H := H) (by linarith : 0 < b) hb' (hq j) (hq' j)) hW).trans (hc j)
    linarith only [mul_le_mul_of_nonneg_left hj (hμ j)]

variable [DecidableEq ι]

/-- Exact matching supplies both normalization and the moment bound. -/
theorem mixture {Ω : Type*} {μ : Ω → ℝ} {s : Ω → ι → Bool} {t : Ω → ι → ℝ}
    {b m : ℝ} (hb : 1 / 3 ≤ b) (hb' : b < 1)
    (hμ : ∀ j, 0 ≤ μ j) (ht : ∀ j i, 0 ≤ t j i)
    (hm : Matches μ s t (law b)) (hc : HasSum (fun j => μ j * a.cost (t j)) m) :
    a.W * f a.H b ≤ m := by
  obtain ⟨r, hr, hbr⟩ := hm.mean_Q_ge hμ ht
  exact jensen (q := fun j => Q (t j)) (c := fun j => a.cost (t j))
    a.H_nonneg a.W_pos.le hb hb' hμ hm.mass (fun j => Q_nonneg (ht j))
    (fun j => a.Q_lt_one (ht j)) hr hbr (fun j => component a (ht j)) hc

variable {ℓ : ι → ℝ}

/-- The explicit lower bound on the signed error, divided by W. -/
def gap (H b : ℝ) : ℝ := f H b - (1 + b) / 2 * log (odds b)

theorem parity_gap (hℓ : ∀ i, 0 < ℓ i) {b : ℝ} (hb : 1 / 3 ≤ b) (hb' : b < 1)
    {v : (ι → Bool) → ℝ} (hf : a.Fixed (law b) v) :
    a.W * gap a.H b ≤ sInf (a.costs ℓ (law b)) - ∑ x, law b x * v x := by
  have hb₀ : 0 ≤ b := by linarith
  rw [a.fixed_eq_price hb₀ hb' hf, a.price_mean, le_sub_iff_add_le]
  apply le_csInf (a.costs_nonempty hℓ hb₀ hb')
  rintro m ⟨Ω, μ, s, k, hμ, hm, hc⟩
  unfold gap
  linarith only [mixture a hb hb' hμ (fun j => lattice_nonneg hℓ (k j)) hm hc]

/-- Cancel the two divergent logarithms before taking the one-sided limit. -/
theorem gap_limit (H : ℝ) : Tendsto (gap H) (𝓝[<] 1) (𝓝 H) := by
  have h : Tendsto (fun b : ℝ => b) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).add h
  have h₂ := (tendsto_const_nhds (x := (2 : ℝ))).mul h
  have h₃ := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have ht := (h.mul (tendsto_const_nhds (x := H) |>.add (h₂.log (by norm_num)))).sub
    ((h₁.div_const 2).mul (h₁.log (by norm_num)))
  have hl := ht.add ((continuous_mul_log.continuousAt.tendsto.comp h₃).div_const 2)
  have he : (1 : ℝ) * (H + log (2 * 1)) - (1 + 1) / 2 * log (1 + 1) +
      (1 - 1) * log (1 - 1) / 2 = H := by norm_num
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin]
    with b hb hb'
  change 0 < b at hb
  change b < 1 at hb'
  dsimp only [Function.comp_apply, gap, f, odds]
  rw [log_div (by positivity : 2 * b ≠ 0) (sub_pos.mpr hb').ne',
      log_div (by positivity : 1 + b ≠ 0) (sub_pos.mpr hb').ne']
  ring

/-- Every strict lower target is beaten by a normalized full-support law,
with a realizable cost and an attained, unique covering fixed point. -/
theorem witness (hℓ : ∀ i, 0 < ℓ i) {y : ℝ} (hy : y < a.W * a.H) :
    ∃ ρ : (ι → Bool) → ℝ, (∀ x, 0 < ρ x) ∧ ∑ x, ρ x = 1 ∧
      (a.costs ℓ ρ).Nonempty ∧ (∃! v, a.Fixed ρ v) ∧
      ∀ v, a.Fixed ρ v → y < sInf (a.costs ℓ ρ) - ∑ x, ρ x * v x := by
  have ht := (gap_limit a.H).const_mul a.W
  have h : Tendsto (fun b : ℝ => b) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨b, hb, hb', hby⟩ := ((h.eventually (lt_mem_nhds (by norm_num : (3:ℝ) / 4 < 1))).and
    (eventually_mem_nhdsWithin.and (ht.eventually (lt_mem_nhds hy)))).exists
  change 3 / 4 < b at hb
  change b < 1 at hb'
  have hb₀ : 0 ≤ b := by linarith
  refine ⟨law b, law_pos hb₀ hb', law_total _, a.costs_nonempty hℓ hb₀ hb',
    ⟨a.price b, a.price_fixed hb₀ hb', fun _ => a.fixed_eq_price hb₀ hb'⟩, ?_⟩
  intro v hf
  exact lt_of_lt_of_le hby (parity_gap a hℓ (by linarith) hb' hf)

/-!
## Finiteness of the real supremum

A coarse bound suffices here. Instead of a matrix inverse we use a two-cycle
on the unit cube. The two points average to an exact solution, even when
the bound on a row sum is one.
-/

section Balance

variable {X : Type*} [Fintype X]

/-- A nonnegative matrix A with row sums at most one admits a solution
of (I + A)u = 1 inside the unit cube. -/
theorem balance (A : X → X → ℝ) (ha : ∀ z x, 0 ≤ A z x)
    (hs : ∀ z, ∑ x, A z x ≤ 1) :
    ∃ u : X → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ ∀ z, u z + ∑ x, A z x * u x = 1 := by
  letI := Set.Icc.completeLattice (zero_le_one : (0 : ℝ) ≤ 1)
  let B := X → Set.Icc (0 : ℝ) 1
  let F : B → B := fun u z => ⟨1 - ∑ x, A z x * (u x : ℝ), by
    constructor
    · exact sub_nonneg.mpr ((sum_le_sum fun x _ =>
        mul_le_of_le_one_right (ha z x) (u x).2.2).trans (hs z))
    · exact sub_le_self _ (sum_nonneg fun x _ => mul_nonneg (ha z x) (u x).2.1)⟩
  have hF : Antitone F := by
    intro u v huv z
    exact sub_le_sub_left (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (show (u x : ℝ) ≤ v x from huv x) (ha z x)) 1
  let G : B →o B := ⟨fun u => F (F u), hF.comp hF⟩
  let u := OrderHom.lfp G
  let v := F u
  have hv : F v = u := G.map_lfp
  refine ⟨fun x => ((u x : ℝ) + (v x : ℝ)) / 2, fun x => ?_, fun z => ?_⟩
  · refine ⟨div_nonneg (add_nonneg (u x).2.1 (v x).2.1) (by norm_num), ?_⟩
    exact (div_le_iff (by norm_num : (0 : ℝ) < 2)).mpr
      ((add_le_add (u x).2.2 (v x).2.2).trans (by norm_num))
  · have hu₁ : (v z : ℝ) = 1 - ∑ x, A z x * (u x : ℝ) := rfl
    have hv₁ : (u z : ℝ) = 1 - ∑ x, A z x * (v x : ℝ) :=
      congrArg (fun w : B => (w z : ℝ)) hv.symm
    simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
    linarith only [hu₁, hv₁]

variable [Nonempty X]

theorem sum_le_uniform {g : X → ℝ} {c : ℝ}
    (hg : ∀ x, g x ≤ c / Fintype.card X) : ∑ x, g x ≤ c := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hh := sum_le_sum (s := univ) (fun x _ => hg x)
  rwa [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn] at hh

/-- Scale each kernel column by its own diagonal and the target masses.
An off-diagonal bound gives nonnegative coefficients matching every row. -/
theorem scaled_mix (ρ : X → ℝ) (K : X → X → ℝ) (hρ : ∀ z, 0 < ρ z)
    (hk : ∀ x z, 0 < K x z)
    (hr : ∀ x z, z ≠ x → ρ x * (K x z / K x x) / ρ z ≤ 1 / Fintype.card X) :
    ∃ μ : X → ℝ, (∀ x, 0 ≤ μ x) ∧ ∀ z, ∑ x, μ x * K x z = ρ z := by
  classical
  let A (z x : X) := if x = z then 0 else ρ x * (K x z / K x x) / ρ z
  have ha (z x) : 0 ≤ A z x := by
    dsimp only [A]
    split
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hρ x).le
        (div_nonneg (hk x z).le (hk x x).le)) (hρ z).le
  have hs (z) : ∑ x, A z x ≤ 1 := by
    apply sum_le_uniform
    intro x
    dsimp only [A]
    split
    · positivity
    · next h => exact hr x z (Ne.symm h)
  obtain ⟨u, hu, he⟩ := balance A ha hs
  refine ⟨fun x => u x * ρ x / K x x, fun x =>
    div_nonneg (mul_nonneg (hu x).1 (hρ x).le) (hk x x).le, ?_⟩
  intro z
  have h (x : X) : u x * ρ x / K x x * K x z =
      ρ z * ((if x = z then u x else 0) + A z x * u x) := by
    by_cases hx : x = z
    · subst x
      simp [A, div_mul_cancel₀ _ (hk z z).ne', mul_comm]
    · simp only [A, if_neg hx, zero_add]
      field_simp [(hk x x).ne', (hρ z).ne']
      ring
  simp only [h, ← mul_sum, sum_add_distrib, Fintype.sum_ite_eq', he, mul_one]

end Balance

/-- Rounding a shifted feasible point controls both the cost and every
off-diagonal likelihood ratio. Here d will be log of the cube size. -/
theorem rounded (hℓ : ∀ i, 0 < ℓ i) {d : ℝ} (hd : 0 ≤ d)
    {ρ v : (ι → Bool) → ℝ} (hf : a.Fixed ρ v) (x : ι → Bool) :
    ∃ k : ι → ℕ, a.cost (lattice ℓ k) ≤ v x + a.W * d + a.T ℓ ∧
      ∀ z, z ≠ x → max (ρ x / ρ z) ((v x - v z) / (4 * a.W)) * exp d ≤
        exp (exposure x z (lattice ℓ k)) := by
  obtain ⟨t, ⟨ht, hfeas⟩, he⟩ := (hf x).1
  let k (i : ι) := ⌈(t i + d) / ℓ i⌉₊
  have hlo (i) : t i + d ≤ lattice ℓ k i := by
    rw [EntropyParity.lattice, mul_comm, ← div_le_iff (hℓ i)]
    exact Nat.le_ceil _
  have hhi (i) : lattice ℓ k i ≤ t i + d + ℓ i := by
    have hh := Nat.ceil_lt_add_one (div_nonneg (add_nonneg (ht i) hd) (hℓ i).le)
    have hm := mul_le_mul_of_nonneg_left hh.le (hℓ i).le
    rwa [mul_add, mul_div_cancel₀ _ (hℓ i).ne', mul_one] at hm
  refine ⟨k, ?_, ?_⟩
  · rw [← he, ← a.T_const, Weights.cost, Weights.T, Weights.T, Weights.T,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add, ← mul_add]
    exact (mul_le_of_le_one_right (mul_nonneg (a.pos i).le (lattice_nonneg hℓ k i))
      (tanh_half_le_one _)).trans (mul_le_mul_of_nonneg_left (hhi i) (a.pos i).le)
  intro z hzx
  let M := max (ρ x / ρ z) ((v x - v z) / (4 * a.W))
  have hM : M ≤ exp (exposure x z t) :=
    (le_max_right 1 M).trans ((log_le_iff_le_exp
      (zero_lt_one.trans_le (le_max_left 1 M))).mp (hfeas z hzx))
  apply le_trans (mul_le_mul_of_nonneg_right hM (exp_pos d).le)
  rw [← exp_add, exp_le_exp]
  apply le_trans (add_le_add_left (exposure_const hzx hd) _)
  rw [exposure, exposure, exposure, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : x i ≠ z i
  · simpa only [if_pos hi] using hlo i
  · simp only [if_neg hi, add_zero, le_refl]

theorem kernel_ratio (x z : ι → Bool) (t : ι → ℝ) :
    kernel x t z / kernel x t x = 1 / exp (exposure x z t) := by
  have hp : 0 < ∏ i, (1 + exp (-t i)) := prod_pos (fun _ _ => by positivity)
  rw [kernel_symmetric x z, kernel_eq, kernel_eq, div_div_div_cancel_right _ hp.ne',
      show exposure x x t = 0 from by simp [exposure]]
  simp [exp_neg, one_div]

theorem kernel_upper (x z : ι → Bool) (t : ι → ℝ) :
    kernel x t z ≤ 1 / exp (exposure x z t) := by
  rw [← kernel_ratio, le_div_iff (kernel_pos x t x)]
  apply mul_le_of_le_one_right (kernel_pos x t z).le
  rw [← kernel_total x t]
  exact single_le_sum (fun i _ => (kernel_pos x t i).le) (mem_univ x)

/-- The price-gap comparison controls the expected drop in price for
one column. No lower bound on any target probability enters the result. -/
theorem price_drop {X : Type*} [Fintype X] [Nonempty X]
    {v K : X → ℝ} (x : X) {γ : ℝ} (hγ : 0 < γ)
    (hs : ∑ z, K z = 1)
    (hb : ∀ z, z ≠ x → (v x - v z) / γ * Fintype.card X ≤ 1 / K z)
    (hp : ∀ z, 0 < K z) :
    v x - ∑ z, v z * K z ≤ γ := by
  have h (z) : (v x - v z) * K z ≤ γ / Fintype.card X := by
    by_cases hz : z = x
    · subst z
      rw [sub_self, zero_mul]
      positivity
    have hh := hb z hz
    rw [le_div_iff (hp z), div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff hγ] at hh
    rw [le_div_iff (Nat.cast_pos.mpr Fintype.card_pos)]
    linarith only [hh]
  have hsum := sum_le_uniform h
  simpa only [sub_mul, sum_sub_distrib, ← mul_sum, hs, mul_one] using hsum

/-- A coarse uniform upper bound to ensure that real sSup is meaningful. -/
def overhead (ℓ : ι → ℝ) : ℝ :=
  a.W * log (Fintype.card (ι → Bool)) + a.T ℓ + 4 * a.W

theorem finite_upper (hℓ : ∀ i, 0 < ℓ i) {ρ v : (ι → Bool) → ℝ}
    (hρ : ∀ x, 0 < ρ x) (hs : ∑ x, ρ x = 1) (hf : a.Fixed ρ v) :
    ∃ m ∈ a.costs ℓ ρ, m ≤ (∑ x, ρ x * v x) + overhead a ℓ := by
  let N : ℝ := Fintype.card (ι → Bool)
  have hn : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hn' : 0 < N := zero_lt_one.trans_le hn
  choose k hc he using rounded a hℓ (log_nonneg hn) hf
  let t (x) := lattice ℓ (k x)
  have h (x z) (hz : z ≠ x) :
      max (ρ x / ρ z) ((v x - v z) / (4 * a.W)) * N ≤ exp (exposure x z (t x)) := by
    simpa only [exp_log hn'] using he x z hz
  have hr (x z) (hz : z ≠ x) :
      ρ x * (kernel x (t x) z / kernel x (t x) x) / ρ z ≤ 1 / Fintype.card (ι → Bool) := by
    rw [kernel_ratio, ← mul_div_assoc, mul_one, div_right_comm,
      div_le_div_iff (exp_pos _) hn', one_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hn'.le).trans (h x z hz)
  obtain ⟨μ, hμ, hmix⟩ := scaled_mix ρ (fun x => kernel x (t x)) hρ
    (fun x => kernel_pos x (t x)) hr
  have hm : Matches μ id t ρ := by
    intro z
    rw [← hmix z]
    exact hasSum_fintype _
  have h1 : HasSum μ 1 := by
    simpa only [one_mul, kernel_total, mul_one, hs] using hm.test (fun _ => 1)
  refine ⟨_, ⟨ι → Bool, μ, id, k, hμ, hm, hasSum_fintype (fun x => μ x * a.cost (t x))⟩, ?_⟩
  rw [show (∑ x, ρ x * v x) = ∑ x, v x * ρ x from sum_congr rfl (fun _ _ => mul_comm _ _),
    ← one_mul (overhead a ℓ)]
  apply hasSum_le _ (hasSum_fintype _) ((hm.test v).add (h1.mul_right (overhead a ℓ)))
  intro x
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ x)
  have hd : v x - ∑ z, v z * kernel x (t x) z ≤ 4 * a.W := by
    refine price_drop x (mul_pos (by norm_num) a.W_pos)
      (kernel_total x (t x)) ?_ (kernel_pos x (t x))
    intro z hz
    apply le_trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le).trans (h x z hz))
    rw [le_div_iff (kernel_pos x (t x) z), mul_comm, ← le_div_iff (exp_pos _)]
    exact kernel_upper x z (t x)
  change a.cost (t x) ≤ (∑ z, v z * kernel x (t x) z) + (a.W * log N + a.T ℓ + 4 * a.W)
  have hx : a.cost (t x) ≤ v x + a.W * log N + a.T ℓ := hc x
  linarith only [hx, hd]

/-!
## The covering price on the entire simplex

Construct the price using (5) so that the domain of the final supremum
can be specified by positivity and normalization alone.
-/

/-- All possible objective values at one site of the covering problem. -/
def objectives (ρ v : (ι → Bool) → ℝ) (x : ι → Bool) : Set ℝ :=
  {m | ∃ t, a.feasible ρ v x t ∧ a.T t = m}

def step (ρ v : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ := sInf (objectives a ρ v x)

theorem step_least (ρ v : (ι → Bool) → ℝ) (x : ι → Bool) :
    IsLeast (objectives a ρ v x) (step a ρ v x) := by
  let b (z) := log (max 1 (max (ρ x / ρ z) ((v x - v z) / (4 * a.W))))
  have hb (z) : 0 ≤ b z := log_nonneg (le_max_left _ _)
  let t₀ : ι → ℝ := fun _ => ∑ z, b z
  have ht₀ : a.feasible ρ v x t₀ := by
    have hn := sum_nonneg (s := univ) (fun z _ => hb z)
    exact ⟨fun _ => hn, fun z hz => (single_le_sum (fun i _ => hb i)
      (mem_univ z)).trans (exposure_const hz hn)⟩
  let B := Set.Icc (0 : ι → ℝ) (fun i => a.T t₀ / a.w i)
  have hB {t} (ht : a.feasible ρ v x t) (hle : a.T t ≤ a.T t₀) : t ∈ B := by
    refine ⟨ht.1, fun i => (le_div_iff (a.pos i)).mpr ?_⟩
    rw [mul_comm]
    exact (single_le_sum (f := fun j => a.w j * t j)
      (fun j _ => mul_nonneg (a.pos j).le (ht.1 j)) (mem_univ i)).trans hle
  have hclosed : IsClosed {t | a.feasible ρ v x t} := by
    simp only [Weights.feasible, Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_apply i)) (isClosed_iInter fun z => isClosed_iInter fun _ => ?_)
    apply isClosed_le continuous_const
    unfold exposure
    apply continuous_finset_sum
    intro i _
    by_cases h : x i ≠ z i
    · simpa only [if_pos h] using (continuous_apply i : Continuous fun t : ι → ℝ => t i)
    · simp only [if_neg h, continuous_const]
  have hc : Continuous a.T :=
    continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have hcompact : IsCompact B := isCompact_Icc
  have hmem : t₀ ∈ B ∩ {t | a.feasible ρ v x t} := ⟨hB ht₀ le_rfl, ht₀⟩
  obtain ⟨t, ht, hmin⟩ := (hcompact.inter_right hclosed).exists_isMinOn ⟨_, hmem⟩ hc.continuousOn
  have hl : IsLeast (objectives a ρ v x) (a.T t) := by
    refine ⟨⟨t, ht.2, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rcases le_total (a.T u) (a.T t₀) with h | h
    · exact hmin ⟨hB hu h, hu⟩
    · exact (show a.T t ≤ a.T t₀ from hmin hmem).trans h
  rwa [step, hl.csInf_eq]

/-- The floor at one makes the logarithmic requirement 1-Lipschitz. -/
theorem log_shift {r u v : ℝ} (p : ℝ) (hr : 0 ≤ r) (hu : u ≤ v + r) :
    log (max 1 (max p u)) ≤ log (max 1 (max p v)) + r := by
  let M := max 1 (max p v)
  have hm : 1 ≤ M := le_max_left _ _
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have hh : max 1 (max p u) ≤ M + r := by
    have he : max p v ≤ M := le_max_right _ _
    exact max_le (hm.trans (le_add_of_nonneg_right hr))
      (max_le (((le_max_left _ _).trans he).trans (le_add_of_nonneg_right hr))
        (hu.trans (add_le_add_right ((le_max_right _ _).trans he) _)))
  have ht := log_le_sub_one_of_pos (div_pos
    (zero_lt_one.trans_le (le_max_left 1 (max p u))) hm')
  rw [log_div (zero_lt_one.trans_le (le_max_left _ _)).ne' hm'.ne'] at ht
  have hd : max 1 (max p u) / M ≤ 1 + r := by
    rw [div_le_iff hm', add_mul, one_mul]
    exact hh.trans (add_le_add_left (le_mul_of_one_le_right hr hm) _)
  exact sub_le_iff_le_add'.mp (ht.trans (by linarith only [hd]))

theorem step_le (ρ u v : (ι → Bool) → ℝ) (x : ι → Bool) :
    step a ρ u x ≤ step a ρ v x + 1 / 2 * dist u v := by
  let r := dist u v / (2 * a.W)
  have hw := a.W_pos
  have hr : 0 ≤ r := div_nonneg dist_nonneg (by positivity)
  obtain ⟨t, ht, he⟩ := (step_least a ρ v x).1
  have hnew : a.feasible ρ u x (fun i => t i + r) := by
    refine ⟨fun i => add_nonneg (ht.1 i) hr, fun z hz => ?_⟩
    have hg : (u x - u z) / (4 * a.W) ≤ (v x - v z) / (4 * a.W) + r := by
      have hx := dist_le_pi_dist u v x
      have hz' := dist_le_pi_dist u v z
      rw [Real.dist_eq, abs_le] at hx hz'
      have hr' : r = 2 * dist u v / (4 * a.W) := by
        dsimp only [r]
        field_simp [hw.ne']
        ring
      rw [hr', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hx.2, hz'.1]) (by positivity)
    apply (log_shift _ hr hg).trans
    apply le_trans (add_le_add (ht.2 z hz) (exposure_const hz hr))
    rw [exposure, exposure, exposure, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by by_cases hi : x i ≠ z i <;> simp [hi]
  apply (step_least a ρ u x).2
  refine ⟨_, hnew, ?_⟩
  have he' : a.T (fun i => t i + r) = a.T t + a.W * r := by
    simp only [Weights.T, Weights.W, mul_add, sum_add_distrib, sum_mul]
  rw [he', he]
  congr 1
  dsimp only [r]
  field_simp [hw.ne']
  ring

theorem step_contracts (ρ : (ι → Bool) → ℝ) : ContractingWith (1 / 2) (step a ρ) := by
  refine ⟨(div_lt_one (by norm_num)).mpr (by norm_num),
    lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro u v
  norm_num
  apply (dist_pi_le_iff (by positivity)).mpr
  intro x
  rw [Real.dist_eq, abs_le]
  have h₁ := step_le a ρ u v x
  have h₂ := step_le a ρ v u x
  rw [dist_comm v u] at h₂
  constructor <;> linarith only [h₁, h₂]

def vStar (ρ : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  ContractingWith.fixedPoint (step a ρ) (step_contracts a ρ)

theorem vStar_fixed (ρ : (ι → Bool) → ℝ) : a.Fixed ρ (vStar a ρ) := by
  have h : step a ρ (vStar a ρ) = vStar a ρ := (step_contracts a ρ).fixedPoint_isFixedPt
  intro x
  have hh := step_least a ρ (vStar a ρ) x
  rw [h] at hh
  exact hh

theorem vStar_unique {ρ v : (ι → Bool) → ℝ} (hf : a.Fixed ρ v) : v = vStar a ρ := by
  apply (step_contracts a ρ).fixedPoint_unique
  exact funext (fun x => (hf x).csInf_eq)

/-!
## The supremum over all strictly positive laws
-/

/-- Every admissible mixture has nonnegative cost. -/
theorem costs_nonneg (hℓ : ∀ i, 0 < ℓ i) (ρ : (ι → Bool) → ℝ) :
    0 ∈ lowerBounds (a.costs ℓ ρ) := by
  rintro m ⟨Ω, μ, s, k, hμ, _, hc⟩
  apply hasSum_le _ hasSum_zero hc
  intro j
  have ht := lattice_nonneg hℓ (k j)
  exact mul_nonneg (hμ j) ((mul_nonneg (Q_nonneg ht) (a.T_nonneg ht)).trans
    (cost_ge_QT a ht))

/-- No default value of conditional infimum is used on the domain. -/
theorem cost_glb (hℓ : ∀ i, 0 < ℓ i) {ρ : (ι → Bool) → ℝ}
    (hρ : ∀ x, 0 < ρ x) (hs : ∑ x, ρ x = 1) :
    IsGLB (a.costs ℓ ρ) (sInf (a.costs ℓ ρ)) := by
  obtain ⟨m, hm, _⟩ := finite_upper a hℓ hρ hs (vStar_fixed a ρ)
  exact isGLB_csInf ⟨m, hm⟩ ⟨0, costs_nonneg a hℓ ρ⟩

/-- Signed errors of all strictly positive laws on the sign cube. -/
def errors (ℓ : ι → ℝ) : Set ℝ :=
  {y | ∃ ρ : (ι → Bool) → ℝ, (∀ x, 0 < ρ x) ∧ ∑ x, ρ x = 1 ∧
    y = sInf (a.costs ℓ ρ) - ∑ x, ρ x * vStar a ρ x}

theorem errors_bddAbove (hℓ : ∀ i, 0 < ℓ i) : BddAbove (errors a ℓ) := by
  refine ⟨overhead a ℓ, ?_⟩
  rintro _ ⟨ρ, hρ, hs, rfl⟩
  obtain ⟨m, hm, hle⟩ := finite_upper a hℓ hρ hs (vStar_fixed a ρ)
  exact sub_le_iff_le_add'.mpr (((cost_glb a hℓ hρ hs).1 hm).trans hle)

/-- The uniform law has zero signed error. In particular, a positive WH
cannot lower-bound the error of each individual full-support law. -/
theorem uniform_zero (hℓ : ∀ i, 0 < ℓ i) : 0 ∈ errors a ℓ := by
  let k : ι → ℕ := fun _ => 0
  have hm : Matches (law 0) id (fun _ : ι → Bool => lattice ℓ k) (law 0) := by
    intro z
    have ht := hasSum_fintype (fun x => law 0 x * kernel x (lattice ℓ k) z)
    rw [law_through_kernel, zero_mul] at ht
    exact ht
  have hp := law_pos (ι := ι) le_rfl zero_lt_one
  have hleast : IsLeast (a.costs ℓ (law 0)) 0 := by
    refine ⟨⟨ι → Bool, law 0, id, fun _ => k, fun x => (hp x).le, hm, ?_⟩,
      costs_nonneg a hℓ _⟩
    have hcost : a.cost (lattice ℓ k) = 0 := by simp [Weights.cost, EntropyParity.lattice, k]
    simp only [hcost, mul_zero]
    exact hasSum_zero
  refine ⟨law 0, hp, law_total _, ?_⟩
  rw [hleast.csInf_eq, a.fixed_eq_price le_rfl zero_lt_one (vStar_fixed a _), a.price_mean]
  simp [odds]

theorem errors_lub (hℓ : ∀ i, 0 < ℓ i) : IsLUB (errors a ℓ) (sSup (errors a ℓ)) :=
  isLUB_csSup ⟨0, uniform_zero a hℓ⟩ (errors_bddAbove a hℓ)

/-- Proposition 3, equation (12), in the exact lattice-mixture model. -/
theorem sharp_entropy (hℓ : ∀ i, 0 < ℓ i) : a.W * a.H ≤ sSup (errors a ℓ) := by
  by_contra! h
  obtain ⟨ρ, hρ, hs, _, _, hgt⟩ := witness a hℓ h
  exact (not_lt_of_ge ((errors_lub a hℓ).1 ⟨ρ, hρ, hs, rfl⟩))
    (hgt _ (vStar_fixed a ρ))

/-- The identical-weight lower bound has no additive loss. -/
theorem equal_weights (hℓ : ∀ i, 0 < ℓ i) {w : ℝ} (hw : ∀ i, a.w i = w) :
    a.W * log (Fintype.card ι) ≤ sSup (errors a ℓ) := by
  rw [← a.entropy_of_constant hw]
  exact sharp_entropy a hℓ

theorem channel_step_pos {r : ℝ} (hr : 0 < r ∧ r < 1) : 0 < log (odds r) :=
  log_pos ((one_lt_div (sub_pos.mpr hr.2)).mpr (by linarith [hr.1]))

/-- The physical parametrization in §1, with r the vector of channel biases. -/
def channelWeights (r : ι → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1) : Weights ι :=
  ⟨fun i => 1 / (r i * log (odds (r i))),
    fun i => one_div_pos.mpr (mul_pos (hr i).1 (channel_step_pos (hr i)))⟩

theorem channels (r : ι → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1) :
    (channelWeights r hr).W * (channelWeights r hr).H ≤
      sSup (errors (channelWeights r hr) (fun i => log (odds (r i)))) :=
  sharp_entropy (channelWeights r hr) (fun i => channel_step_pos (hr i))

#print axioms jensen
#print axioms mixture
#print axioms gap_limit
#print axioms witness
#print axioms finite_upper
#print axioms vStar_fixed
#print axioms vStar_unique
#print axioms cost_glb
#print axioms uniform_zero
#print axioms errors_lub
#print axioms sharp_entropy
#print axioms equal_weights
#print axioms channels

end SharpEntropy
