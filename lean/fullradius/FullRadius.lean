import Passive

/-!
# The full radius in Volume I, Chapter 5, equation (5)

The projection bound uses only comparisons along the segment from the origin
to a candidate. In particular it holds for every minimizer, even at ties.
-/

open Finset
open scoped BigOperators

namespace Passive

variable {S Z : Type} [Fintype S] [Fintype Z]

/-- Convexity of the positive part, followed by dropping the factor on
the old nonnegative term. -/
private lemma growth (u x t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    max (t * u - x) 0 ≤ max (u - x) 0 + (1 - t) * max (-x) 0 := by
  have h := sub_nonneg.mpr ht'
  refine max_le ?_ (add_nonneg (le_max_right _ _) (mul_nonneg h (le_max_right _ _)))
  calc
    t * u - x = t * (u - x) + (1 - t) * (-x) := by ring
    _ ≤ t * max (u - x) 0 + (1 - t) * max (-x) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h)
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_left (le_max_right _ _) ht') _

/-- A positive overshoot yields a strictly better point on the same segment.
The ratio can be zero. -/
private lemma shrink_positive {x u : S → ℝ} (hx : ∑ s, x s = 0) (hu : ∑ s, u s = 0)
    (k : S) (hk : L x / 2 < u k) :
    let t := L x / 2 / u k
    0 ≤ t ∧ t < 1 ∧ L (x - t • u) < L (x - u) := by
  let t := L x / 2 / u k
  have hX : 0 ≤ L x / 2 := div_nonneg (L_nonneg x) zero_le_two
  have hpos := hX.trans_lt hk
  have ht : 0 ≤ t := div_nonneg hX hpos.le
  have ht' : t < 1 := (div_lt_one hpos).mpr hk
  refine ⟨ht, ht', ?_⟩
  -- Allow each term its convexity bound on growth. The unused amount at
  -- k alone exceeds the total allowance.
  let gap (s : S) := max ((u - x) s) 0 + (1 - t) * max ((0 - x) s) 0 -
    max ((t • u - x) s) 0
  have hgap (s : S) : 0 ≤ gap s := by
    apply sub_nonneg.mpr
    simpa only [Pi.sub_apply, Pi.zero_apply, zero_sub, Pi.smul_apply, smul_eq_mul]
      using growth (u s) (x s) t ht ht'.le
  have hdrop : (1 - t) * u k ≤ gap k := by
    have hxt : x k ≤ t * u k := by
      rw [show t * u k = L x / 2 from div_mul_cancel₀ _ hpos.ne']
      exact (le_abs_self _).trans (balanced_coord hx k)
    have hxu := hxt.trans (mul_le_of_le_one_left hpos.le ht'.le)
    simp only [gap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      max_eq_left (sub_nonneg.mpr hxu), max_eq_left (sub_nonneg.mpr hxt)]
    linarith only [mul_nonneg (sub_nonneg.mpr ht'.le) (le_max_right ((0 : S → ℝ) k - x k) 0)]
  have hsum : (1 - t) * (L x / 2) < ∑ s, gap s :=
    (mul_lt_mul_of_pos_left hk (sub_pos.mpr ht')).trans_le
      (hdrop.trans (single_le_sum (fun s _ => hgap s) (mem_univ k)))
  have pos (v : S → ℝ) (hv : ∑ s, v s = 0) :
      (∑ s, max ((v - x) s) 0) = L (x - v) / 2 := by
    have hz : ∑ s, (v - x) s = 0 := by simp [sum_sub_distrib, hv, hx]
    rw [positive_half hz, L_sym]
  have htu : ∑ s, (t • u) s = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hu, mul_zero]
  simp only [gap, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    pos u hu, pos 0 (by simp), pos (t • u) htu, sub_zero] at hsum
  change L (x - t • u) < L (x - u)
  linarith only [hsum]

/-- Shrink to the boundary at either sign of the offending coordinate. -/
theorem shrink_overshoot {x u : S → ℝ} (hx : ∑ s, x s = 0) (hu : ∑ s, u s = 0)
    (k : S) (hk : L x / 2 < |u k|) :
    let t := L x / 2 / |u k|
    0 ≤ t ∧ t < 1 ∧ L (x - t • u) < L (x - u) := by
  rcases le_total 0 (u k) with h | h
  · rw [abs_of_nonneg h] at hk ⊢
    exact shrink_positive hx hu k hk
  rw [abs_of_nonpos h] at hk ⊢
  have hn : L (-x) = L x := by simp [L]
  have hx' : ∑ s, (-x) s = 0 := by simp [sum_neg_distrib, hx]
  have hu' : ∑ s, (-u) s = 0 := by simp [sum_neg_distrib, hu]
  have hb := shrink_positive hx' hu' k (by rw [hn, Pi.neg_apply]; exact hk)
  simp only [hn, Pi.neg_apply, smul_neg, neg_sub_neg] at hb
  rw [L_sym _ x, L_sym u x] at hb
  exact hb

/-- Minimality under contractions suffices. The feasible set can be nonconvex. -/
theorem radial_coord {x u : S → ℝ} (hx : ∑ s, x s = 0) (hu : ∑ s, u s = 0)
    (hmin : ∀ t : ℝ, 0 ≤ t → t < 1 → L (x - u) ≤ L (x - t • u)) (k : S) :
    |u k| ≤ L x / 2 := by
  refine le_of_not_gt fun hk => ?_
  obtain ⟨ht, ht', hlt⟩ := shrink_overshoot hx hu k hk
  exact (hmin _ ht ht').not_lt hlt

/-- Every nearest point in a zero-sum real subspace obeys the coordinate bound. -/
theorem nearest_coord (N : Submodule ℝ (S → ℝ)) (hN : ∀ v ∈ N, ∑ s, v s = 0)
    {x u : S → ℝ} (hx : ∑ s, x s = 0) (hu : u ∈ N)
    (hmin : ∀ v ∈ N, L (x - u) ≤ L (x - v)) (k : S) :
    |u k| ≤ L x / 2 :=
  radial_coord hx (hN u hu) (fun t _ _ => hmin _ (N.smul_mem t hu)) k

/-- The finite maximum form for a nonempty state space. -/
theorem nearest_max [Nonempty S] (N : Submodule ℝ (S → ℝ)) (hN : ∀ v ∈ N, ∑ s, v s = 0)
    {x u : S → ℝ} (hx : ∑ s, x s = 0) (hu : u ∈ N)
    (hmin : ∀ v ∈ N, L (x - u) ≤ L (x - v)) :
    univ.sup' univ_nonempty (fun k => |u k|) ≤ L x / 2 :=
  sup'_le _ _ fun k _ => nearest_coord N hN hx hu hmin k

namespace Probe

variable (E : Channel S Z) (p : Probe S)

/-- Every nearest null vector gives an admissible witness of (4) whose
coordinates are nonnegative and whose loss attains the half-distance. -/
theorem nearest_witness {x u : S → ℝ} (ha : ∀ s, p.a s = p.d * p.m s + x s)
    (hx : ∑ s, x s = 0) (hr : ∀ s, L x ≤ 2 * min p.d (1 - p.d) * p.m s)
    (hu : u ∈ E.nulls) (hval : L (x - u) = distance E x) :
    let δ := fun s => p.d * p.m s + u s
    (∀ s, 0 ≤ δ s ∧ δ s ≤ p.m s) ∧ allowed E p δ ∧ p.loss δ = distance E x / 2 := by
  let δ := fun s => p.d * p.m s + u s
  have hmin (v : S → ℝ) (hv : v ∈ E.nulls) : L (x - u) ≤ L (x - v) :=
    hval.le.trans (distance_le E x hv)
  have box (s : S) : 0 ≤ δ s ∧ δ s ≤ p.m s := by
    have hm := (p.bounds s).1.trans (p.bounds s).2
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left p.d (1 - p.d)) hm
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right p.d (1 - p.d)) hm
    have hb := abs_le.mp (nearest_coord E.nulls (fun _ => E.centered) hx hu hmin s)
    dsimp only [δ]
    constructor <;> linarith only [hr s, h₁, h₂, hb]
  refine ⟨box, ⟨?_, ?_⟩, ?_⟩
  · simpa only [add_sub_cancel_left] using hu
  · intro s
    rw [abs_of_nonneg (box s).1]
    exact (box s).2
  · have hz : ∑ s, (u - x) s = 0 := by simp [sum_sub_distrib, E.centered hu, hx]
    change p.loss δ = _
    rw [← hval, L_sym x u, ← positive_half hz]
    apply sum_congr rfl
    intro s _
    rw [abs_of_nonneg (box s).1, ha]
    simp only [δ, Pi.sub_apply, add_sub_add_left_eq_sub]

/-- Equation (5), with a separate radius inequality for each state. -/
theorem full_radius {x : S → ℝ} (ha : ∀ s, p.a s = p.d * p.m s + x s)
    (hx : ∑ s, x s = 0) (hr : ∀ s, L x ≤ 2 * min p.d (1 - p.d) * p.m s) :
    price p.task E = distance E x / 2 := by
  obtain ⟨u, hu, hval⟩ := (nearest E x).1
  obtain ⟨_, hadm, hloss⟩ := nearest_witness E p ha hx hr hu hval
  refine le_antisymm ?_ (half_lower E p ha hx)
  exact ((binary_price E p).2 ⟨_, hadm, rfl⟩).trans hloss.le

/-- Equation (5) with the literal minimum state mass. Centering makes d
the total read mass, so the coefficient of the minimum is nonnegative. -/
theorem formula_five [Nonempty S] {x : S → ℝ} (ha : ∀ s, p.a s = p.d * p.m s + x s)
    (hx : ∑ s, x s = 0)
    (hr : L x ≤ 2 * min p.d (1 - p.d) * univ.inf' univ_nonempty p.m) :
    price p.task E = distance E x / 2 := by
  have hd : 0 ≤ p.d := by
    have ha₀ : 0 ≤ ∑ s, p.a s := sum_nonneg fun s _ => (p.bounds s).1
    simpa only [ha, sum_add_distrib, ← mul_sum, p.mass, mul_one, hx, add_zero] using ha₀
  have hd' := (le_abs_self p.d).trans p.bias
  have hc := mul_nonneg zero_le_two (le_min hd (sub_nonneg.mpr hd'))
  exact full_radius E p ha hx fun s =>
    hr.trans (mul_le_mul_of_nonneg_left (inf'_le p.m (mem_univ s)) hc)

end Probe
end Passive

#print axioms Passive.shrink_overshoot
#print axioms Passive.radial_coord
#print axioms Passive.nearest_coord
#print axioms Passive.nearest_max
#print axioms Passive.Probe.nearest_witness
#print axioms Passive.Probe.full_radius
#print axioms Passive.Probe.formula_five
