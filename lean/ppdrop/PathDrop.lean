import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Tactic.NormNum

/-!
# Random pruning along a single original path

The node at index `depth` is a leaf. Only strict predecessors are queried.
All tests use the same real seed. The original ratios may rebound arbitrarily.
-/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace PriorPriceDrop

/-- A finite path indexed on a prefix. The tail of `x` is unconstrained. -/
structure Path where
  depth : ℕ
  x : ℕ → ℝ
  root : x 0 = 1
  bounds : ∀ i, i ≤ depth → x i ∈ Icc (0 : ℝ) 1

namespace Path

variable (P : Path) (R : ℝ → ℝ) (u : ℝ)

def s : ℝ := P.x P.depth

/-- Stop on a prefix ending at k. Extending a prefix only promotes the
previous endpoint to a query if all earlier queries survived. A failed
test stays failed because the seed never changes. -/
def stop : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let i := stop k
    if u ≤ R (P.x i) then k + 1 else i

def low : ℕ → ℝ
  | 0 => P.x 0
  | k + 1 => min (low k) (P.x (k + 1))

def t (k : ℕ) : ℝ := max P.s (P.low k)

theorem stop_le (k : ℕ) : P.stop R u k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [stop]
    dsimp only
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le ih

theorem failed {k : ℕ} (h : P.stop R u k < k) :
    R (P.x (P.stop R u k)) < u := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k =>
    rw [stop] at h ⊢
    dsimp only at h ⊢
    split at h
    · exact False.elim ((lt_irrefl _) h)
    · rename_i hf
      rw [if_neg hf]
      exact lt_of_not_ge hf

theorem endpoint_of_pass {k : ℕ} (h : u ≤ R (P.x (P.stop R u k))) :
    P.stop R u k = k :=
  (P.stop_le R u k).eq_or_lt.resolve_right (fun hlt => (P.failed R u hlt).not_le h)

/-- The index is the first strict failure, defaulting to the endpoint.
This operational statement requires no monotonicity. -/
theorem before_stop {k i : ℕ} (hi : i < P.stop R u k) : u ≤ R (P.x i) := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ k ih =>
    rw [stop] at hi
    dsimp only at hi
    split at hi
    · rename_i h
      have he := P.endpoint_of_pass R u h
      rw [he] at h
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
      · exact h
      · exact ih (he.symm ▸ hlt)
    · exact ih hi

theorem low_le (k : ℕ) : P.low k ≤ P.x k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact min_le_right _ _

theorem low_anti : Antitone P.low := by
  apply antitone_nat_of_succ_le
  intro k
  exact min_le_left _ _

theorem low_mem {k : ℕ} (hk : k ≤ P.depth) : P.low k ∈ Icc (0 : ℝ) 1 := by
  induction k with
  | zero => exact P.bounds 0 hk
  | succ k ih =>
    exact ⟨le_min (ih (Nat.le_of_succ_le hk)).1 (P.bounds _ hk).1,
      (P.low_le _).trans (P.bounds _ hk).2⟩

theorem s_mem : P.s ∈ Icc (0 : ℝ) 1 := P.bounds _ le_rfl

theorem t_anti : Antitone P.t := fun _ _ h => max_le_max_left _ (P.low_anti h)

theorem t_zero : P.t 0 = 1 := by
  rw [t, low, P.root, max_eq_right P.s_mem.2]

theorem t_end {k : ℕ} (hk : P.depth ≤ k) : P.t k = P.s :=
  max_eq_left ((P.low_anti hk).trans (P.low_le _))

theorem t_mem (k : ℕ) : P.t k ∈ Icc (0 : ℝ) 1 :=
  ⟨P.s_mem.1.trans (le_max_left _ _), (P.t_anti (Nat.zero_le k)).trans_eq P.t_zero⟩


theorem low_attained (k : ℕ) : ∃ i ≤ k, P.low k = P.x i := by
  induction k with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi, he⟩ := ih
    rw [low]
    rcases le_total (P.low k) (P.x (k + 1)) with h | h
    · exact ⟨i, Nat.le_succ_of_le hi, (min_eq_left h).trans he⟩
    · exact ⟨k + 1, le_rfl, min_eq_right h⟩

/-- This describes reaching an index, including the leaf. -/
theorem reaches_iff {j k : ℕ} (hj : j ≤ k) :
    j ≤ P.stop R u k ↔ ∀ i < j, u ≤ R (P.x i) := by
  constructor
  · exact fun h i hi => P.before_stop R u (hi.trans_le h)
  · intro h
    by_contra! he
    exact (P.failed R u (he.trans_le hj)).not_le (h _ he)

variable (hR : MonotoneOn R (Icc 0 1))

theorem low_test {k : ℕ} (hk : k ≤ P.depth) :
    u ≤ R (P.low k) ↔ ∀ i ≤ k, u ≤ R (P.x i) := by
  constructor
  · intro h i hi
    exact h.trans (hR (P.low_mem hk) (P.bounds i (hi.trans hk))
      ((P.low_anti hi).trans (P.low_le i)))
  · intro h
    obtain ⟨i, hi, he⟩ := P.low_attained k
    rw [he]
    exact h _ hi

theorem reach_next {k : ℕ} (hk : k < P.depth) :
    k + 1 ≤ P.stop R u P.depth ↔ u ≤ R (P.low k) := by
  rw [P.reaches_iff R u hk, P.low_test R u hR (Nat.le_of_lt hk)]
  simp only [Nat.lt_succ_iff]

theorem stop_succ {k : ℕ} (hk : k ≤ P.depth) :
    P.stop R u (k + 1) = if u ≤ R (P.low k) then k + 1 else P.stop R u k := by
  have he : u ≤ R (P.x (P.stop R u k)) ↔ u ≤ R (P.low k) := by
    rw [P.low_test R u hR hk]
    constructor
    · intro h i hi
      have hstop := P.endpoint_of_pass R u h
      rcases hi.eq_or_lt with rfl | hlt
      · rwa [hstop] at h
      · exact P.before_stop R u (hstop.symm ▸ hlt)
    · exact fun h => h _ (P.stop_le R u k)
  rw [stop]
  dsimp only
  simp only [he]

theorem unclipped_of_drop {k : ℕ} (hd : P.t (k + 1) < P.t k) :
    P.t k = P.low k := by
  apply max_eq_right
  by_contra! h
  exact hd.not_le ((max_eq_left h.le).le.trans (le_max_left _ _))

/-- A drop in the clipped sequence rules out any previous crossing of s.
So the threshold in the manuscript is even necessary for this reach event. -/
theorem drop_reached_iff {k : ℕ} (hd : P.t (k + 1) < P.t k) :
    k + 1 ≤ P.stop R u P.depth ↔ u ≤ R (P.t k) := by
  have hk : k < P.depth := by
    by_contra! h
    exact hd.not_le ((P.t_end h).le.trans (le_max_left _ _))
  rw [P.reach_next R u hR hk, P.unclipped_of_drop hd]

/-- A failed test at a non-root index must set a strict new low, even
when R has flat pieces. The original leaf need not set a new low. -/
theorem failure_low {k : ℕ} (he : P.stop R u P.depth = k + 1)
    (hk : k + 1 < P.depth) : P.x (k + 1) < P.low k := by
  have hp := (P.reach_next R u hR hk.le).mp he.ge
  have hf := P.failed R u (he.symm ▸ hk : P.stop R u P.depth < P.depth)
  rw [he] at hf
  exact lt_of_not_ge fun h =>
    hf.not_le (hp.trans (hR (P.low_mem (Nat.le_of_lt hk.le)) (P.bounds _ hk.le) h))

theorem clip_at_stop :
    P.t (P.stop R u P.depth) = max P.s (P.x (P.stop R u P.depth)) := by
  rcases (P.stop_le R u P.depth).eq_or_lt with he | hlt
  · rw [he, P.t_end le_rfl, show P.x P.depth = P.s from rfl, max_self]
  · cases he : P.stop R u P.depth with
    | zero => rfl
    | succ k =>
      rw [he] at hlt
      rw [t, low, min_eq_right (P.failure_low R u hR he hlt).le]


/-- The summand from the threshold rule, indexed by the *left* endpoint. -/
def paid (k : ℕ) : ℝ :=
  if u ≤ R (P.t k) then P.t k - P.t (k + 1) else 0

/-- We can replace the clipped threshold with the true running threshold
inside a summand. After a crossing, both drops vanish. -/
theorem paid_eq (k : ℕ) :
    P.paid R u k = if u ≤ R (P.low k) then P.t k - P.t (k + 1) else 0 := by
  rcases (P.t_anti (Nat.le_succ k)).eq_or_lt with he | hd
  · simp [paid, he]
  · rw [paid, P.unclipped_of_drop hd]

/-- Telescoping on every prefix. Its endpoint might have rebounded, so
the right side must still use the running minimum here. -/
theorem telescopes {k : ℕ} (hk : k ≤ P.depth) :
    (∑ j ∈ Finset.range k, P.paid R u j) = 1 - P.t (P.stop R u k) := by
  induction k with
  | zero => simp [stop, P.t_zero]
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    rw [Finset.sum_range_succ, ih hk', P.paid_eq R u, P.stop_succ R u hR hk']
    by_cases hu : u ≤ R (P.low k)
    · have hstop : P.stop R u k = k := by
        apply le_antisymm (P.stop_le R u _)
        exact (P.reaches_iff R u le_rfl).mpr
          (fun i hi => (P.low_test R u hR hk').mp hu i hi.le)
      rw [if_pos hu, if_pos hu, hstop]
      exact sub_add_sub_cancel _ _ _
    · rw [if_neg hu, if_neg hu, add_zero]

/-- The actual contribution at the first failure, or at the original leaf. -/
def contribution : ℝ := 1 - P.x (P.stop R u P.depth)

/-- Pointwise identity. Only the overshoot below the leaf value is discarded. -/
theorem clipped_identity :
    (∑ k ∈ Finset.range P.depth, P.paid R u k) =
      min (1 - P.s) (P.contribution R u) := by
  rw [P.telescopes R u hR le_rfl, P.clip_at_stop R u hR, contribution]
  rcases le_total P.s (P.x (P.stop R u P.depth)) with h | h
  · rw [max_eq_right h, min_eq_right (sub_le_sub_left h _)]
  · rw [max_eq_left h, min_eq_left (sub_le_sub_left h _)]

theorem pathwise :
    (∑ k ∈ Finset.range P.depth, P.paid R u k) ≤ P.contribution R u := by
  rw [P.clipped_identity R u hR]
  exact min_le_right _ _

end Path


/-- Lebesgue probability on the closed unit interval. -/
def uniform : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance uniform_probability : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform, Real.volume_Icc]

theorem uniform_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (uniform (Iic a)).toReal = a := by
  have h : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a := by
    ext y
    exact ⟨fun hy => ⟨hy.2.1, hy.1⟩, fun hy => ⟨hy.2, hy.1, hy.2.trans ha.2⟩⟩
  rw [uniform, Measure.restrict_apply measurableSet_Iic, h, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal ha.1]

theorem threshold_integral {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    (∫ u, (if u ≤ a then b else 0) ∂uniform) = a * b := by
  change (∫ u, (Iic a).indicator (fun _ => b) u ∂uniform) = a * b
  rw [integral_indicator_const _ measurableSet_Iic, uniform_le ha, smul_eq_mul]

/-- Left-endpoint sum on a descending grid. -/
def price (R : ℝ → ℝ) (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, R (z k) * (z k - z (k + 1))

/-- Actual probability of passing a threshold. The endpoint is included,
which matters if the shared seed has atoms. -/
def hit (μ : Measure ℝ) (R : ℝ → ℝ) (x : ℝ) : ℝ := (μ (Iic (R x))).toReal

theorem hit_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ → ℝ)
    (hR : MonotoneOn R (Icc 0 1)) : MonotoneOn (hit μ R) (Icc 0 1) :=
  fun _ ha _ hb h => ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono (Iic_subset_Iic.mpr (hR ha hb h)))

theorem hit_range (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ → ℝ) :
    MapsTo (hit μ R) (Icc 0 1) (Icc 0 1) := by
  intro x _
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.one_ne_top
    (prob_le_one (μ := μ) (s := Iic (R x)))).trans_eq (by simp)

theorem uniform_price (R : ℝ → ℝ) (hr : MapsTo R (Icc 0 1) (Icc 0 1))
    (n : ℕ) (z : ℕ → ℝ) (hz : ∀ k, z k ∈ Icc (0 : ℝ) 1) :
    price (hit uniform R) n z = price R n z := by
  apply Finset.sum_congr rfl
  intro k _
  rw [hit, uniform_le (hr (hz k))]

namespace Path

variable (P : Path) (R : ℝ → ℝ)
  (hR : MonotoneOn R (Icc 0 1)) (hr : MapsTo R (Icc 0 1) (Icc 0 1))
  (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The stopped score is integrable. Even a discontinuous threshold
is evaluated only at finitely many fixed path values. -/
theorem stopped_integrable {k : ℕ} (hk : k ≤ P.depth) :
    Integrable (fun u => P.x (P.stop R u k)) μ := by
  induction k with
  | zero => exact integrable_const (μ := μ) (P.x 0)
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    have he : (fun u => P.x (P.stop R u (k + 1))) =
        (Iic (R (P.low k))).piecewise (fun _ => P.x (k + 1))
          (fun u => P.x (P.stop R u k)) := by
      funext u
      simp only [P.stop_succ R u hR hk', Set.piecewise, mem_Iic]
      split <;> rfl
    rw [he]
    exact Integrable.piecewise measurableSet_Iic
      (integrable_const (μ := μ) (P.x (k + 1))).integrableOn
      (ih hk').integrableOn

theorem contribution_integrable : Integrable (P.contribution R) μ :=
  (integrable_const (μ := μ) (1 : ℝ)).sub (P.stopped_integrable R hR μ le_rfl)

theorem paid_integrable (k : ℕ) : Integrable (fun u => P.paid R u k) μ := by
  exact (integrable_const (P.t k - P.t (k + 1))).indicator
    (measurableSet_Iic (a := R (P.t k)))

theorem expected_paid :
    (∫ u, ∑ k ∈ Finset.range P.depth, P.paid R u k ∂μ) =
      price (hit μ R) P.depth P.t := by
  rw [integral_finset_sum _ (f := fun k u => P.paid R u k)
    (fun k _ => P.paid_integrable R μ k)]
  apply Finset.sum_congr rfl
  intro k _
  change (∫ u, (Iic (R (P.t k))).indicator (fun _ => P.t k - P.t (k + 1)) u ∂μ) = _
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, hit]

theorem expected_clipped :
    (∫ u, min (1 - P.s) (P.contribution R u) ∂uniform) = price R P.depth P.t := by
  simp_rw [← P.clipped_identity R _ hR]
  exact (P.expected_paid R uniform).trans (uniform_price R hr _ _ P.t_mem)

theorem expected_lower :
    price (hit μ R) P.depth P.t ≤ ∫ u, P.contribution R u ∂μ := by
  rw [← P.expected_paid R μ]
  exact integral_mono
    (integrable_finset_sum _ (f := fun k u => P.paid R u k)
      (fun k _ => P.paid_integrable R μ k))
    (P.contribution_integrable R hR μ) (fun u => P.pathwise R u hR)


/-- Zero padding leaves the price unchanged, even if entries of x beyond
the original leaf are outside the unit interval. -/
theorem pad_price {n : ℕ} (hn : P.depth ≤ n) :
    price R P.depth P.t = price R n P.t := by
  apply Finset.sum_subset (Finset.range_mono hn)
  intro k _ hk
  have h : P.depth ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
  rw [P.t_end h, P.t_end (Nat.le_succ_of_le h), sub_self, mul_zero]

end Path

/-- Only the n consecutive intervals matter. Equal endpoints are allowed. -/
structure Descending (n : ℕ) (z : ℕ → ℝ) : Prop where
  start : z 0 = 1
  finish : z n = 0
  step : ∀ k < n, z (k + 1) ≤ z k

namespace Path

variable (P : Path)

/-- Normalize the clipped record lows. For a unit leaf, use the partition
with its full drop in the first interval. Its scale factor will be zero. -/
def z (k : ℕ) : ℝ :=
  if P.s = 1 then (if k = 0 then 1 else 0) else (P.t k - P.s) / (1 - P.s)

theorem z_start : P.z 0 = 1 := by
  by_cases h : P.s = 1
  · simp [z, h]
  · rw [z, if_neg h, P.t_zero, div_self (sub_ne_zero.mpr (Ne.symm h))]

theorem z_finish {n : ℕ} (hn : 0 < n) (hd : P.depth ≤ n) : P.z n = 0 := by
  simp [z, Nat.ne_of_gt hn, P.t_end hd]

theorem z_anti : Antitone P.z := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases h : P.s = 1
  · simp only [z, if_pos h, Nat.succ_ne_zero, if_false]
    split <;> simp
  · rw [z, z, if_neg h, if_neg h]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (P.t_anti (Nat.le_succ k)) _)
      (sub_nonneg.mpr P.s_mem.2)

theorem partition {n : ℕ} (hn : 0 < n) (hd : P.depth ≤ n) : Descending n P.z :=
  ⟨P.z_start, P.z_finish hn hd, fun k _ => P.z_anti (Nat.le_succ k)⟩

theorem z_mem (k : ℕ) : P.z k ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, (P.z_anti (Nat.zero_le k)).trans_eq P.z_start⟩
  rw [z]
  split
  · split <;> simp
  · exact div_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr P.s_mem.2)

theorem scale (k : ℕ) : (1 - P.s) * P.z k = P.t k - P.s := by
  by_cases h : P.s = 1
  · have he : P.t k = 1 := le_antisymm (P.t_mem k).2 (h.ge.trans (le_max_left _ _))
    rw [he, h, sub_self, zero_mul]
  · rw [z, if_neg h, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

theorem z_le_t (k : ℕ) : P.z k ≤ P.t k := by
  have h := mul_le_mul_of_nonneg_left (P.z_mem k).2 P.s_mem.1
  rw [mul_one] at h
  have he := P.scale k
  rw [sub_mul, one_mul] at he
  calc
    P.z k = P.t k - P.s + P.s * P.z k := by rw [← he, sub_add_cancel]
    _ ≤ P.t k - P.s + P.s := add_le_add_left h _
    _ = P.t k := sub_add_cancel _ _

theorem scale_width (k : ℕ) :
    (1 - P.s) * (P.z k - P.z (k + 1)) = P.t k - P.t (k + 1) := by
  rw [mul_sub, P.scale, P.scale, sub_sub_sub_cancel_right]

variable (R : ℝ → ℝ) (hR : MonotoneOn R (Icc 0 1)) (hr : MapsTo R (Icc 0 1) (Icc 0 1))

theorem scale_price (n : ℕ) :
    (1 - P.s) * price R n P.z ≤ price R n P.t := by
  rw [price, price, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_left_comm, P.scale_width]
  exact mul_le_mul_of_nonneg_right (hR (P.z_mem k) (P.t_mem k) (P.z_le_t k))
    (sub_nonneg.mpr (P.t_anti (Nat.le_succ k)))

/-- Any monotone real thresholds and any law for the one shared seed.
The price uses event probabilities, even for thresholds outside [0,1]. -/
theorem event_partition_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (hd : P.depth ≤ n) :
    Descending n P.z ∧
    (1 - P.s) * price (hit μ R) n P.z ≤ ∫ u, P.contribution R u ∂μ := by
  refine ⟨P.partition hn hd, (P.scale_price _ (hit_mono μ R hR) n).trans ?_⟩
  rw [← P.pad_price _ hd]
  exact P.expected_lower R hR μ

/-- For every original path, the explicit normalized partition works for
all nondecreasing [0,1]-valued thresholds on [0,1]. -/
theorem partition_bound {n : ℕ} (hn : 0 < n) (hd : P.depth ≤ n) :
    Descending n P.z ∧
    (1 - P.s) * price R n P.z ≤ ∫ u, P.contribution R u ∂uniform := by
  rw [← uniform_price R hr n P.z P.z_mem]
  exact P.event_partition_bound R hR uniform hn hd


end Path

/-- The set of attainable one-dimensional sums, with no assumption that a
discontinuous R admits a minimizing grid. -/
def prices (R : ℝ → ℝ) (n : ℕ) : Set ℝ :=
  {a | ∃ z, Descending n z ∧ price R n z = a}

theorem Descending.bounds {n : ℕ} {z : ℕ → ℝ} (hz : Descending n z) {k : ℕ}
    (hk : k ≤ n) : z k ∈ Icc (0 : ℝ) 1 := by
  have down : ∀ i j, i ≤ j → j ≤ n → z j ≤ z i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      exact fun hj => (hz.step j hj).trans (ih (Nat.le_of_succ_le hj))
  exact ⟨hz.finish.ge.trans (down k n hk le_rfl),
    (down 0 k (Nat.zero_le k) hk).trans hz.start.le⟩

theorem prices_bounded (R : ℝ → ℝ) (hr : MapsTo R (Icc 0 1) (Icc 0 1)) (n : ℕ) :
    BddBelow (prices R n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  apply Finset.sum_nonneg
  intro k hk
  have h := Finset.mem_range.mp hk
  exact mul_nonneg (hr (hz.bounds h.le)).1 (sub_nonneg.mpr (hz.step _ h))

theorem Descending.inf_le {n : ℕ} {z : ℕ → ℝ} (hz : Descending n z)
    (R : ℝ → ℝ) (hr : MapsTo R (Icc 0 1) (Icc 0 1)) :
    sInf (prices R n) ≤ price R n z :=
  csInf_le (prices_bounded R hr n) ⟨z, hz, rfl⟩

theorem Path.event_inf_bound (P : Path) (R : ℝ → ℝ) (hR : MonotoneOn R (Icc 0 1))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (hd : P.depth ≤ n) :
    (1 - P.s) * sInf (prices (hit μ R) n) ≤ ∫ u, P.contribution R u ∂μ := by
  obtain ⟨hz, h⟩ := P.event_partition_bound R hR μ hn hd
  exact (mul_le_mul_of_nonneg_left (hz.inf_le _ (hit_range μ R))
    (sub_nonneg.mpr P.s_mem.2)).trans h

/-- The pathwise reduction stops at the infimum. No optimizing formula,
continuity, or attainment hypothesis is used. -/
theorem Path.inf_bound (P : Path) (R : ℝ → ℝ) (hR : MonotoneOn R (Icc 0 1))
    (hr : MapsTo R (Icc 0 1) (Icc 0 1)) {n : ℕ} (hn : 0 < n) (hd : P.depth ≤ n) :
    (1 - P.s) * sInf (prices R n) ≤ ∫ u, P.contribution R u ∂uniform := by
  obtain ⟨hz, h⟩ := P.partition_bound R hR hr hn hd
  exact (mul_le_mul_of_nonneg_left (hz.inf_le R hr) (sub_nonneg.mpr P.s_mem.2)).trans h


/-! ## Instantiation on original transcript masses -/

/-- Both arguments are original node masses in side-zero, side-one order. -/
def ratio (a b : ℝ) : ℝ := if b = 0 then 1 else min 1 (a / b)

theorem ratio_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ratio a b ∈ Icc (0 : ℝ) 1 := by
  rw [ratio]
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (div_nonneg ha hb), min_le_left _ _⟩

/-- The zero-denominator convention and the clipping on the opposite
side of one both agree with the positive-part contribution to TV. -/
theorem ratio_loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b * (1 - ratio a b) = max (b - a) 0 := by
  rcases hb.eq_or_lt with he | hb'
  · rw [← he, zero_mul, max_eq_right (sub_nonpos.mpr ha)]
  rw [ratio, if_neg hb'.ne']
  rcases le_total b a with h | h
  · rw [min_eq_left ((one_le_div hb').mpr h), sub_self, mul_zero,
        max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right ((div_le_one hb').mpr h), mul_sub, mul_one,
        mul_div_cancel₀ _ hb'.ne', max_eq_left (sub_nonneg.mpr h)]

/-- No consistency assumptions on siblings are needed for one path. -/
def fromMass (d : ℕ) (a b : ℕ → ℝ) (ha : a 0 = 1) (hb : b 0 = 1)
    (hm : ∀ k ≤ d, 0 ≤ a k ∧ 0 ≤ b k) : Path where
  depth := d
  x := fun k => ratio (a k) (b k)
  root := by simp [ha, hb, ratio]
  bounds := fun k hk => ratio_mem (hm k hk).1 (hm k hk).2

/-- The multiplier on the right is the mass of the *original leaf*, not
the mass of a stopped ancestor, which may have many descendant leaves. -/
theorem weighted_bound (d : ℕ) (a b : ℕ → ℝ) (ha : a 0 = 1) (hb : b 0 = 1)
    (hm : ∀ k ≤ d, 0 ≤ a k ∧ 0 ≤ b k)
    (R : ℝ → ℝ) (hR : MonotoneOn R (Icc 0 1)) (hr : MapsTo R (Icc 0 1) (Icc 0 1))
    {n : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    max (b d - a d) 0 * sInf (prices R n) ≤
      b d * (∫ u, (fromMass d a b ha hb hm).contribution R u ∂uniform) := by
  obtain ⟨ha', hb'⟩ := hm d le_rfl
  rw [← ratio_loss ha' hb', mul_assoc]
  exact mul_le_mul_of_nonneg_left ((fromMass d a b ha hb hm).inf_bound R hR hr hn hd) hb'


/-! ## Falsification test

Take R = id and path values 1, 1/2, 3/4. These occur for original masses
(1, 1/2, 3/8) and (1, 1, 1/2). Replacing t by the raw record low in
the expected lower bound gives a false statement, even on this path.
-/

namespace Rebound

def examplePath : Path :=
  fromMass 2 (fun k => if k = 0 then 1 else if k = 1 then 1/2 else 3/8)
    (fun k => if k = 0 then 1 else if k = 1 then 1 else 1/2)
    rfl rfl (by
      intro k _
      by_cases hk : k = 0
      · norm_num [hk]
      · by_cases h : k = 1 <;> norm_num [hk, h])

theorem scores :
    examplePath.depth = 2 ∧ examplePath.x 0 = 1 ∧
    examplePath.x 1 = 1/2 ∧ examplePath.x 2 = 3/4 := by
  norm_num [examplePath, fromMass, ratio, min_def]

theorem stopped_value (u : ℝ) :
    examplePath.contribution id u =
      (if u ≤ 1 then 1/2 else 0) - (if u ≤ 1/2 then 1/4 else 0) := by
  obtain ⟨hd, h0, h1, h2⟩ := scores
  by_cases h : u ≤ 1/2
  · have hu : u ≤ 1 := h.trans (by norm_num)
    norm_num [Path.contribution, Path.stop, hd, h0, h1, h2, h, hu]
  · by_cases hu : u ≤ 1 <;>
      norm_num [Path.contribution, Path.stop, hd, h0, h1, h2, h, hu]

theorem rebound_mean :
    (∫ u, examplePath.contribution id u ∂uniform) = 3/8 := by
  have hint (a b : ℝ) : Integrable (fun u => if u ≤ a then b else 0) uniform :=
    (integrable_const (μ := uniform) b).indicator (measurableSet_Iic (a := a))
  simp_rw [stopped_value]
  rw [integral_sub (hint 1 (1/2)) (hint (1/2) (1/4)),
    threshold_integral (a := 1) (by norm_num), threshold_integral (a := 1/2) (by norm_num)]
  norm_num

theorem raw_fails :
    price id examplePath.depth examplePath.t = 1/4 ∧
    price id examplePath.depth examplePath.low = 1/2 ∧
    (∫ u, examplePath.contribution id u ∂uniform) < price id examplePath.depth examplePath.low := by
  obtain ⟨hd, h0, h1, h2⟩ := scores
  rw [rebound_mean]
  norm_num [price, Finset.sum_range_succ, Path.t, Path.s, Path.low, hd, h0, h1, h2,
    min_def, max_def]

end Rebound

end PriorPriceDrop


#print axioms PriorPriceDrop.Path.reaches_iff
#print axioms PriorPriceDrop.Path.drop_reached_iff
#print axioms PriorPriceDrop.Path.clipped_identity
#print axioms PriorPriceDrop.Path.pathwise
#print axioms PriorPriceDrop.Path.expected_clipped
#print axioms PriorPriceDrop.Path.event_partition_bound
#print axioms PriorPriceDrop.Path.partition_bound
#print axioms PriorPriceDrop.Path.event_inf_bound
#print axioms PriorPriceDrop.Path.inf_bound
#print axioms PriorPriceDrop.weighted_bound
#print axioms PriorPriceDrop.Rebound.rebound_mean
#print axioms PriorPriceDrop.Rebound.raw_fails
