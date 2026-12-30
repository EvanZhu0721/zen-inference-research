import PriorPriceCost
import PathDrop
import PriorPrice

/-!
# Changing the prior of a priced transcript tree

The same uniform threshold is used at every query. The coordinate at the
path depth is the terminal leaf, never another query. We link first failure,
the sum over clipped drops, and its exact minimum to the tree infimum.
-/

noncomputable section

open Set MeasureTheory PriorPriceCost PriorPriceCost.Tree

namespace PriorPriceJoin

variable {n : ℕ} {p q : ℝ}

/-! ## Partition coordinates and price -/

/-- The query threshold and the partition multiplier agree as functions. -/
theorem threshold_eq (p q : ℝ) : R p q = PriorPrice.R p q := by
  funext x
  unfold R PriorPrice.R PriorPrice.mix
  rw [add_comm p, add_comm q]

/-- Step `i` charges the interval from `z i` down to `z (i+1)`.
Both sums include exactly the indices in `range n`, even for repeated knots. -/
theorem price_eq (n : ℕ) (p q : ℝ) (z : ℕ → ℝ) :
    PriorPriceDrop.price (R p q) n z = PriorPrice.cost n p q z := by
  rw [threshold_eq]
  rfl

theorem partition_lower (hn : 0 < n) (h : Priors p q) {z : ℕ → ℝ}
    (hz : PriorPriceDrop.Descending n z) :
    PriorPrice.A n p q ≤ PriorPriceDrop.price (R p q) n z := by
  rw [price_eq]
  exact (PriorPrice.lower_and_eq hn h.hp h.hpq h.hq ⟨hz.start, hz.finish, hz.step⟩).1

/-! ## From the path stop to a tree payoff -/

/-- The path theorem also works at terminal ratio one and at depth zero.
The integral here is on the closed unit interval, exactly as in `PathBound`. -/
theorem path_mean (hn : 0 < n) (h : Priors p q) (P : PriorPriceDrop.Path)
    (hd : P.depth ≤ n) :
    (1 - P.s) * PriorPrice.A n p q ≤
      ∫ u in Icc (0 : ℝ) 1, P.contribution (R p q) u := by
  obtain ⟨hz, hmean⟩ := P.partition_bound (R p q) h.R_mono h.R_maps hn hd
  exact (mul_le_mul_of_nonneg_left (partition_lower hn h hz)
    (sub_nonneg.mpr P.s_mem.2)).trans hmean

/-- The same index tests every earlier query inclusively and fails strictly
at the stop, unless the leaf itself was reached. -/
theorem stop_spec (P : PriorPriceDrop.Path) (f : ℝ → ℝ) (u : ℝ) :
    let k := P.stop f u P.depth
    k ≤ P.depth ∧ (∀ i < k, u ≤ f (P.x i)) ∧ (k < P.depth → f (P.x k) < u) :=
  ⟨P.stop_le f u _, fun _ hi => P.before_stop f u hi, fun hk => P.failed f u hk⟩

/-- Build the path on the given prefix. No monotonicity of `x`, nor any
condition on coordinates past the leaf, is used. -/
theorem pathBound (hn : 0 < n) (h : Priors p q) :
    PathBound n p q (PriorPrice.A n p q) := by
  intro d x hd hroot hx _
  let P : PriorPriceDrop.Path := ⟨d, x, hroot, hx⟩
  exact ⟨fun u => P.stop (R p q) u d, fun u _ => stop_spec P (R p q) u,
    path_mean hn h P hd⟩

/-- Instantiate the prefix construction for the query list and its separate
terminal ratio. The path includes the leaf even when there are no queries. -/
def ofQueries (xs : List ℝ) (s : ℝ) (hr : coord xs s 0 = 1)
    (hx : ∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    PriorPriceDrop.Path :=
  ⟨xs.length, coord xs s, hr, fun i _ => coord_mem hx hs i⟩

theorem query_endpoint (xs : List ℝ) (s : ℝ) (hr : coord xs s 0 = 1)
    (hx : ∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (ofQueries xs s hr hx hs).s = s :=
  coord_end xs s

/-- Pointwise equality, including thresholds exactly equal to the seed. -/
theorem stopped_eq (p q u : ℝ) (xs : List ℝ) (s : ℝ) (hr : coord xs s 0 = 1)
    (hx : ∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    stopped p q u xs s = (ofQueries xs s hr hx hs).contribution (R p q) u := by
  let P := ofQueries xs s hr hx hs
  obtain ⟨hk, hpre, hfail⟩ := stop_spec P (R p q) u
  exact stopped_at p q u xs s (P.stop (R p q) u P.depth) hk hpre hfail

/-! ## Arbitrary finite trees and pruning-closed families -/

/-- Both estimates use the very same deterministic pruning for each seed. -/
theorem tree_averages (hn : 0 < n) (h : Priors p q) {t : Tree}
    (ht : t.Normal) (hd : t.depth ≤ n) :
    (∫ u in Ioc (0 : ℝ) 1, cost q (prune p q u t)) ≤ cost p t ∧
    PriorPrice.A n p q * t.tv ≤ ∫ u in Ioc (0 : ℝ) 1, (prune p q u t).tv :=
  ⟨mean_cost_le h t, mean_tv_ge h (pathBound hn h) ht hd⟩

/-! ## Selecting one informative cut of a single tree -/

/-- On the minimizing grid every summand is nonnegative. The first one
has multiplier one and strictly positive width even when `p = 0`. -/
theorem factor_pos (hn : 0 < n) (h : Priors p q) : 0 < PriorPrice.A n p q := by
  have hq := h.hp.trans_lt h.hpq
  have hz := PriorPrice.grid_descending hn hq h.hq
  rw [← PriorPrice.grid_cost hn h.hp h.hpq h.hq, ← price_eq]
  refine Finset.sum_pos' ?_ ⟨0, Finset.mem_range.mpr hn, ?_⟩
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact mul_nonneg (h.R_mem (hz.bounds hi'.le)).1 (sub_nonneg.mpr (hz.step i hi'))
  · apply mul_pos _ (sub_pos.mpr (PriorPrice.grid_strict hn hq h.hq 0))
    rw [hz.start, R_one]
    exact zero_lt_one

/-- Select a sample with a positive denominator before dividing. Otherwise
the nonnegative gap has integral zero and vanishes almost everywhere,
forcing the denominator to have zero integral too. -/
theorem select_ratio {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Set Ω}
    {c v : Ω → ℝ} {a b : ℝ} (hs : MeasurableSet s)
    (ic : IntegrableOn c s μ) (iv : IntegrableOn v s μ)
    (hc : ∀ u, 0 ≤ c u) (hv : ∀ u, 0 ≤ v u)
    (ca : (∫ u in s, c u ∂μ) ≤ a) (bv : b ≤ ∫ u in s, v u ∂μ) (hb : 0 < b) :
    ∃ u ∈ s, 0 < v u ∧ b * c u ≤ a * v u := by
  by_contra! bad
  let gap := fun u => b * c u - a * v u
  have ig : Integrable gap (μ.restrict s) := (ic.const_mul b).sub (iv.const_mul a)
  have ng : 0 ≤ᵐ[μ.restrict s] gap := by
    filter_upwards [ae_restrict_mem hs] with u hu
    change 0 ≤ b * c u - a * v u
    rcases (hv u).eq_or_lt with he | hp
    · rw [← he, mul_zero, sub_zero]
      exact mul_nonneg hb.le (hc u)
    · exact sub_nonneg.mpr (bad u hu hp).le
  have ha : 0 ≤ a := (integral_nonneg hc).trans ca
  have hg : (∫ u in s, gap u ∂μ) ≤ 0 := by
    dsimp only [gap]
    rw [integral_sub (ic.const_mul b) (iv.const_mul a), integral_mul_left,
      integral_mul_left, sub_nonpos]
    exact (mul_le_mul_of_nonneg_left ca hb.le).trans
      ((mul_comm b a).le.trans (mul_le_mul_of_nonneg_left bv ha))
  have zg := (integral_eq_zero_iff_of_nonneg_ae ng ig).mp
    (le_antisymm hg (integral_nonneg_of_ae ng))
  have zv : v =ᵐ[μ.restrict s] 0 := by
    filter_upwards [zg, ae_restrict_mem hs] with u hu hs'
    exact (hv u).eq_or_lt.elim Eq.symm fun hp =>
      False.elim ((sub_pos.mpr (bad u hs' hp)).ne' hu)
  have hz : (∫ u in s, v u ∂μ) = 0 := (integral_congr_ae zv).trans (integral_zero _ _)
  exact (hb.trans_le bv).ne' hz

/-- One shared seed gives an informative deterministic cut witnessing the
ratio comparison. This conclusion needs no ambient family. -/
theorem informative_pruning (hn : 0 < n) (h : Priors p q) {t : Tree}
    (ht : t.Normal) (hd : t.depth ≤ n) (hv : 0 < t.tv) :
    ∃ u ∈ Ioc (0 : ℝ) 1, Cuts t (prune p q u t) ∧ 0 < (prune p q u t).tv ∧
      PriorPrice.A n p q * (cost q (prune p q u t) / (prune p q u t).tv) ≤
        cost p t / t.tv := by
  obtain ⟨hc, htv⟩ := tree_averages hn h ht hd
  obtain ⟨u, hu, huvar, huprice⟩ := select_ratio measurableSet_Ioc
    (cost_area h t zero_le_one).integrable (tv_area h ht zero_le_one).integrable
    (fun _ => cost_nonneg ⟨h.hp.trans h.hpq.le, h.hq⟩ _) (fun _ => tv_nonneg _)
    hc htv (mul_pos (factor_pos hn h) hv)
  refine ⟨u, hu, prune_cuts p q u t, huvar, ?_⟩
  rw [← mul_div_assoc, div_le_div_iff huvar hv, mul_right_comm]
  exact huprice

/-! ## The two infima and the explicit constants -/

/-- A normalized leaf has zero variation, so informativeness already forces
the depth budget to be positive. -/
theorem depth_pos (F : Family n) : 0 < n := by
  obtain ⟨t, ht, htv⟩ := F.informative
  have hd := F.depth_le t ht
  have hnorm := F.normal t ht
  cases t with
  | leaf w hw =>
    have he : w true = w false := (hnorm true).trans (hnorm false).symm
    simp [tv, leaves, he] at htv
  | ask k fee hf c => exact lt_of_lt_of_le (Nat.succ_pos _) hd

/-- The comparison needs no witness attaining either infimum. -/
theorem comparison (F : Family n) (h : Priors p q) :
    PriorPrice.A n p q * F.price q ≤ F.price p :=
  F.price_comparison h (pathBound (depth_pos F) h)

theorem comparison_lt_one (F : Family n) (hp : 0 ≤ p) (hpq : p < q) (hq : q < 1) :
    ((1 - p) / (1 - q) - (q - p) * n * (1 - q ^ (1 / (n : ℝ))) / (1 - q) ^ 2) *
      F.price q ≤ F.price p := by
  have hc := comparison F ⟨hp, hpq, hq.le⟩
  rw [PriorPrice.A, if_neg hq.ne, PriorPrice.root] at hc
  convert hc using 1
  ring

theorem comparison_one (F : Family n) (hp : 0 ≤ p) (hp1 : p < 1) :
    (p + (1 - p) * ((n : ℝ) + 1) / (2 * n)) * F.price 1 ≤ F.price p := by
  simpa only [PriorPrice.A, if_pos rfl] using comparison F ⟨hp, hp1, le_rfl⟩

/-- Only the multiplier is inverted. Either price can be zero. -/
theorem comparison_reciprocal (F : Family n) (h : Priors p q) :
    F.price q ≤ (PriorPrice.A n p q)⁻¹ * F.price p := by
  rw [← div_eq_inv_mul, le_div_iff (factor_pos (depth_pos F) h), mul_comm]
  exact comparison F h

theorem comparison_opposite (F : Family n) :
    F.price 1 ≤ (2 * n / ((n : ℝ) + 1)) * F.price 0 := by
  have hc := comparison_reciprocal F (p := 0) (q := 1) ⟨le_rfl, zero_lt_one, le_rfl⟩
  rw [PriorPrice.A, if_pos rfl, sub_zero, one_mul, zero_add, inv_div] at hc
  exact hc

theorem comparison_fair (F : Family n) :
    (2 - 2 * n * (1 - (2 : ℝ) ^ (-(1 / (n : ℝ))))) * F.price (1 / 2) ≤ F.price 0 := by
  rw [← PriorPrice.fair_formula]
  exact comparison F ⟨le_rfl, by norm_num, by norm_num⟩

/-! ## Exchange the two laws

The reverse direction must concern the original family. Exchanging sides
preserves fees and reply positions, commutes with cutting, and transports
the entire set of cost-to-variation ratios at the complementary prior.
-/

/-- Exchange the two masses at every leaf, keeping the query tree fixed. -/
def exchange : Tree → Tree
  | .leaf w hw => .leaf (fun b => w (!b)) (fun b => hw (!b))
  | .ask k fee hf c => .ask k fee hf (fun i => exchange (c i))

theorem exchange_twice (t : Tree) : exchange (exchange t) = t := by
  induction t with
  | leaf w hw => simp [exchange]
  | ask k fee hf c ih => simp [exchange, ih]

theorem exchange_mass (t : Tree) : (exchange t).mass = fun b => t.mass (!b) := by
  funext b
  induction t with
  | leaf => rfl
  | ask _ _ _ _ ih => simp only [exchange, mass, ih]

theorem exchange_depth (t : Tree) : (exchange t).depth = t.depth := by
  induction t with
  | leaf => rfl
  | ask _ _ _ _ ih => simp only [exchange, depth, ih]

theorem exchange_cuts {t r : Tree} (h : Cuts t r) :
    Cuts (exchange t) (exchange r) := by
  induction h with
  | stop t =>
    simpa only [exchange, exchange_mass] using Cuts.stop (exchange t)
  | keep _ ih => exact Cuts.keep ih

/-- A leaf statistic depending on total fee and terminal masses can be
transported without any invariance assumption about the path ratios. -/
theorem exchange_leaves (t : Tree) (f : ℝ → Weights → ℝ) :
    (exchange t).leaves (fun _ a w => f a w) =
      t.leaves (fun _ a w => f a (fun b => w (!b))) := by
  induction t generalizing f with
  | leaf => rfl
  | ask k fee hf c ih =>
    simp only [exchange, leaves]
    exact Finset.sum_congr rfl (fun i _ => ih i (fun a w => f (fee + a) w))

theorem exchange_tv (t : Tree) : (exchange t).tv = t.tv := by
  unfold tv
  rw [exchange_leaves t (fun _ w => |w true - w false| / 2)]
  simp only [Bool.not_true, Bool.not_false, abs_sub_comm]

theorem exchange_cost (t : Tree) (p : ℝ) : cost (1 - p) (exchange t) = cost p t := by
  unfold cost
  rw [exchange_leaves t (fun a w => a * mix (1 - p) w)]
  simp only [mix, Bool.not_true, Bool.not_false, sub_sub_cancel, add_comm (p * _)]

def exchangeFamily (F : Family n) : Family n where
  trees := {t | exchange t ∈ F.trees}
  normal := by
    intro t ht b
    have hb := F.normal (exchange t) ht (!b)
    simpa only [exchange_mass, Bool.not_not] using hb
  depth_le := fun t ht => (exchange_depth t).symm.le.trans (F.depth_le _ ht)
  closed := fun _ ht _ hr => F.closed _ ht _ (exchange_cuts hr)
  informative := by
    obtain ⟨t, ht, htv⟩ := F.informative
    refine ⟨exchange t, ?_, by rwa [exchange_tv]⟩
    change exchange (exchange t) ∈ F.trees
    rwa [exchange_twice]

theorem exchange_ratios (F : Family n) (p : ℝ) :
    (exchangeFamily F).ratios (1 - p) = F.ratios p := by
  ext v
  constructor
  · rintro ⟨t, ht, htv, hv⟩
    refine ⟨exchange t, ht, by rwa [exchange_tv], ?_⟩
    rw [exchange_tv, ← exchange_cost (exchange t) p, exchange_twice]
    exact hv
  · rintro ⟨t, ht, htv, hv⟩
    refine ⟨exchange t, ?_, by rwa [exchange_tv], ?_⟩
    · change exchange (exchange t) ∈ F.trees
      rwa [exchange_twice]
    · rwa [exchange_cost, exchange_tv]

theorem exchange_price (F : Family n) (p : ℝ) :
    (exchangeFamily F).price (1 - p) = F.price p :=
  congrArg sInf (exchange_ratios F p)

theorem comparison_reverse (F : Family n) (hq : 0 ≤ q) (hqp : q < p) (hp : p ≤ 1) :
    PriorPrice.A n (1 - p) (1 - q) * F.price q ≤ F.price p := by
  have h : Priors (1 - p) (1 - q) :=
    ⟨sub_nonneg.mpr hp, sub_lt_sub_left hqp 1, sub_le_self 1 hq⟩
  simpa only [exchange_price] using comparison (exchangeFamily F) h

/-- For equal priors both formulas reduce to one, including at zero. -/
theorem diagonal_factor (n : ℕ) (p : ℝ) : PriorPrice.A n p p = 1 := by
  unfold PriorPrice.A
  by_cases hp : p = 1
  · simp [hp]
  · simp [hp, div_self (sub_ne_zero.mpr (Ne.symm hp))]

/-- All prior pairs on the original family, including both endpoints. -/
theorem comparison_all (F : Family n) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    (if p ≤ q then PriorPrice.A n p q else PriorPrice.A n (1 - p) (1 - q)) *
      F.price q ≤ F.price p := by
  rcases lt_trichotomy p q with h | rfl | h
  · rw [if_pos h.le]
    exact comparison F ⟨hp.1, h, hq.2⟩
  · rw [if_pos le_rfl, diagonal_factor, one_mul]
  · rw [if_neg (not_le.mpr h)]
    exact comparison_reverse F hq.1 h hp.2

/-! ## Why the comparison must allow a cut -/

/-- A unit fee at the root reveals the side perfectly. Only side one pays a
second unit fee for a redundant unary query. Keeping this tree unchanged
violates the proposed comparison against prior one for every smaller prior. -/
theorem same_tree_fails :
    ∃ t : Tree, t.Normal ∧ t.depth = 2 ∧ t.tv = 1 ∧ (∀ p, cost p t = 1 + p) ∧
      ∀ p ∈ Ico (0 : ℝ) 1, cost p t / t.tv < PriorPrice.A 2 p 1 * (cost 1 t / t.tv) := by
  let left := Tree.leaf (fun b => if b then 0 else 1) (by intro b; cases b <;> simp)
  let right := Tree.leaf (fun b => if b then 1 else 0) (by intro b; cases b <;> simp)
  let extra := Tree.ask 0 1 zero_le_one (fun _ => right)
  let t := Tree.ask 1 1 zero_le_one (fun i => if i = 0 then left else extra)
  have two : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have one : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have ht : t.Normal := by
    intro b
    cases b <;> norm_num [t, left, right, extra, mass, two, one]
  have hd : t.depth = 2 := by
    norm_num [t, left, right, extra, depth, two, one]
  have hv : t.tv = 1 := by
    norm_num [t, left, right, extra, tv, leaves, two, one]
  have hc (p : ℝ) : cost p t = 1 + p := by
    norm_num [t, left, right, extra, cost, leaves, mix, two, one]
    ring
  refine ⟨t, ht, hd, hv, hc, ?_⟩
  intro p hp
  rw [hc, hc, hv, PriorPrice.A, if_pos rfl]
  norm_num
  linarith only [hp.2]

end PriorPriceJoin

#print axioms PriorPriceJoin.pathBound
#print axioms PriorPriceJoin.stopped_eq
#print axioms PriorPriceJoin.tree_averages
#print axioms PriorPriceJoin.factor_pos
#print axioms PriorPriceJoin.select_ratio
#print axioms PriorPriceJoin.informative_pruning
#print axioms PriorPriceJoin.comparison
#print axioms PriorPriceJoin.comparison_lt_one
#print axioms PriorPriceJoin.comparison_one
#print axioms PriorPriceJoin.comparison_reciprocal
#print axioms PriorPriceJoin.comparison_opposite
#print axioms PriorPriceJoin.comparison_fair
#print axioms PriorPriceJoin.exchange_price
#print axioms PriorPriceJoin.comparison_reverse
#print axioms PriorPriceJoin.comparison_all
#print axioms PriorPriceJoin.same_tree_fails
