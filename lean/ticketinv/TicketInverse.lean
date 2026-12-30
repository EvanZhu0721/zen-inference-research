import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Log

/-!
# The finite ticket threshold and its inverse

Scalar tests (5) and (7) of *Private coins for a sparse posterior*, §3.
All comparisons before rounding are over the reals. The table partition
problem and its reduction to (5) are outside this file.
-/

noncomputable section

namespace TicketInverse

/-- The width is p + 1. Integrality of p is unnecessary for the algebra. -/
structure Band (p η : ℝ) : Prop where
  width : 1 ≤ p
  pos : 0 < η
  half : η ≤ 1 / 2

variable {p η d n t u : ℝ}

theorem Band.p_pos (h : Band p η) : 0 < p := lt_of_lt_of_le zero_lt_one h.width

def v₀ (p d η : ℝ) := 1 + p * d * (1 - η)

def lam (p d v : ℝ) := 1 - (v - 1) / (p * d)

/-- The active branch of (5), evaluated only for v₀ < t in the proofs. -/
def bound (p d η t : ℝ) :=
  let v := min t (1 + p * d)
  (v - d * lam p d v) / (η - lam p d v)

def lengthTest (p d n η t : ℝ) : Prop :=
  t ≤ v₀ p d η ∨ n ≤ bound p d η t

/-- (7) at a given effective score u. The table cap gives u = min t (n * η). -/
def passes (p d n η u : ℝ) : Prop :=
  u ≤ v₀ p d η ∨ n * η ≤ u + (n - d) * lam p d u

section Length

theorem Band.d_le (h : Band p η) (hd : 0 < d) : d ≤ p * d :=
  le_mul_of_one_le_left hd.le h.width

theorem Band.v₀_bounds (h : Band p η) (hd : 0 < d) :
    d * η < v₀ p d η ∧ v₀ p d η < 1 + p * d := by
  have hm := mul_pos h.p_pos hd
  unfold v₀
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right (h.d_le hd) h.pos.le
    have h₂ := mul_le_mul_of_nonneg_left h.half hm.le
    linarith only [h₁, h₂]
  · linarith only [mul_pos hm h.pos]

theorem lam_identity (h : Band p η) (hd : 0 < d) (v : ℝ) :
    p * d * lam p d v = 1 + p * d - v := by
  unfold lam
  rw [mul_sub, mul_div_cancel₀ _ (mul_pos h.p_pos hd).ne']
  ring

theorem lam_below_mean (h : Band p η) (hd : 0 < d) (hu : v₀ p d η < u) :
    lam p d u < η := by
  apply lt_of_mul_lt_mul_left _ (mul_pos h.p_pos hd).le
  rw [lam_identity h hd]
  unfold v₀ at hu
  linarith only [hu]

theorem lam_nonneg (h : Band p η) (hd : 0 < d) (hu : u ≤ 1 + p * d) :
    0 ≤ lam p d u := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos h.p_pos hd)
  rw [lam_identity h hd]
  exact sub_nonneg.mpr hu

/-- The two affine expressions in the proof of the large-budget case. -/
theorem residual (h : Band p η) (hd : 0 < d) (n u : ℝ) :
    u + (n - d) * lam p d u - n * η =
      1 + p * d - n * η + (n - d - p * d) * lam p d u ∧
    u + (n - d) * lam p d u - n * η =
      v₀ p d η - d * η + (p * d + d - n) * (η - lam p d u) := by
  unfold v₀
  constructor <;> linarith only [lam_identity h hd u]

/-- The whole ray nη ≤ 1 + pd passes. No sign of the quadratic is needed. -/
theorem passes_of_total_le (h : Band p η) (hd : 0 < d)
    (hu : u ≤ n * η) (hs : n * η ≤ 1 + p * d) : passes p d n η u := by
  rcases le_or_lt u (v₀ p d η) with hv | hv
  · exact Or.inl hv
  right
  apply sub_nonneg.mp
  rcases le_total (p * d + d) n with hn | hn
  · rw [(residual h hd n u).1]
    exact add_nonneg (sub_nonneg.mpr hs)
      (mul_nonneg (by linarith only [hn]) (lam_nonneg h hd (hu.trans hs)))
  · rw [(residual h hd n u).2]
    exact add_nonneg (sub_nonneg.mpr (h.v₀_bounds hd).1.le)
      (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (lam_below_mean h hd hv).le))

theorem active_domain (h : Band p η) (hd : 0 < d) (ht : v₀ p d η < t) :
    let v := min t (1 + p * d)
    v₀ p d η < v ∧ 0 ≤ lam p d v ∧ lam p d v < η := by
  have hv := lt_min ht (h.v₀_bounds hd).2
  exact ⟨hv, lam_nonneg h hd (min_le_right ..), lam_below_mean h hd hv⟩

theorem le_bound_iff (h : Band p η) (hd : 0 < d) (ht : v₀ p d η < t) (n : ℝ) :
    n ≤ bound p d η t ↔ n * η ≤ min t (1 + p * d) +
      (n - d) * lam p d (min t (1 + p * d)) := by
  dsimp only [bound]
  rw [le_div_iff (sub_pos.mpr (active_domain h hd ht).2.2)]
  constructor <;> intro hn <;> linarith only [hn]

theorem bound_lower (h : Band p η) (hd : 0 < d) (ht : v₀ p d η < t) :
    min t (1 + p * d) / η ≤ bound p d η t := by
  obtain ⟨hv, hl, _⟩ := active_domain h hd ht
  rw [le_bound_iff h hd ht, div_mul_cancel₀ _ h.pos.ne']
  apply le_add_of_nonneg_right
  exact mul_nonneg (sub_nonneg.mpr ((le_div_iff h.pos).mpr
    ((h.v₀_bounds hd).1.trans hv).le)) hl

theorem bound_at_cap (h : Band p η) (hd : 0 < d) (ht : 1 + p * d ≤ t) :
    bound p d η t = (1 + p * d) / η := by
  have hz : lam p d (1 + p * d) = 0 := by
    unfold lam
    rw [add_sub_cancel_left, div_self (mul_pos h.p_pos hd).ne', sub_self]
  simp only [bound, min_eq_right ht, hz, mul_zero, sub_zero]

/-- Exact equivalence of the two scalar tests, including both truncations. -/
theorem lengthTest_iff (h : Band p η) (hd : 0 < d) (n t : ℝ) :
    lengthTest p d n η t ↔ passes p d n η (min t (n * η)) := by
  rcases le_or_lt t (v₀ p d η) with ht | ht
  · exact iff_of_true (Or.inl ht) (Or.inl ((min_le_left ..).trans ht))
  unfold lengthTest
  rw [or_iff_right ht.not_le]
  rcases le_or_lt (n * η) (min t (1 + p * d)) with hs | hs
  · have hn := (le_div_iff h.pos).mpr hs
    exact iff_of_true (hn.trans (bound_lower h hd ht))
      (passes_of_total_le h hd (min_le_right ..) (hs.trans (min_le_right ..)))
  rcases le_or_lt t (1 + p * d) with hc | hc
  · rw [min_eq_left hc] at hs
    rw [min_eq_left hs.le, le_bound_iff h hd ht, min_eq_left hc, passes,
      or_iff_right ht.not_le]
  · rw [min_eq_right hc.le] at hs
    have hu := lt_min hc hs
    have hv := (h.v₀_bounds hd).2.trans hu
    have hdn : d < n := lt_of_mul_lt_mul_right
      ((h.v₀_bounds hd).1.trans ((h.v₀_bounds hd).2.trans hs)) h.pos.le
    have hl : lam p d (min t (n * η)) < 0 := by
      apply neg_of_mul_neg_right _ (mul_pos h.p_pos hd).le
      rw [lam_identity h hd]
      exact sub_neg.mpr hu
    have hf := add_lt_of_neg_right (min t (n * η)) (mul_neg_of_pos_of_neg (sub_pos.mpr hdn) hl)
    rw [bound_at_cap h hd hc.le, le_div_iff h.pos]
    exact iff_of_false hs.not_le (fun hp => hp.elim hv.not_le
      (hf.trans_le (min_le_right ..)).not_le)

/-- First failing length for the active branch, with the endpoint included
on the passing side even if the real bound is integral. -/
theorem first_failure_iff (h : Band p η) (hd : 0 < d) (ht : v₀ p d η < t) (k : ℕ) :
    ¬ passes p d k η (min t (k * η)) ↔ ⌊bound p d η t⌋₊ + 1 ≤ k := by
  have hv := (h.v₀_bounds hd).1.trans (active_domain h hd ht).1
  have hb := (div_pos ((mul_pos hd h.pos).trans hv) h.pos).le.trans (bound_lower h hd ht)
  rw [← lengthTest_iff h hd, lengthTest, or_iff_right ht.not_le, not_le,
    ← Nat.floor_lt hb]
  rfl

end Length

/-! A concave quadratic with its smaller root in rationalized form. -/

def quad (p a c x : ℝ) := x * (a - p * x) - c

def disc (p a c : ℝ) := a ^ 2 - 4 * p * c

def lower (p a c : ℝ) := 2 * c / (a + Real.sqrt (disc p a c))

def upper (p a c : ℝ) := (a + Real.sqrt (disc p a c)) / (2 * p)

section Quadratic

variable {a c x : ℝ}

theorem complete_square (p a c x : ℝ) :
    disc p a c - (2 * p * x - a) ^ 2 = 4 * p * quad p a c x := by
  unfold disc quad
  ring

theorem disc_pos (hp : 0 < p) (hx : 0 < quad p a c x) : 0 < disc p a c := by
  have h := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hp) hx
  rw [← complete_square] at h
  exact (sq_nonneg _).trans_lt (sub_pos.mp h)

theorem lower_eq (hp : 0 < p) (ha : 0 < a) (hδ : 0 ≤ disc p a c) :
    lower p a c = (a - Real.sqrt (disc p a c)) / (2 * p) := by
  unfold lower
  rw [div_eq_div_iff (add_pos_of_pos_of_nonneg ha (Real.sqrt_nonneg _)).ne'
    (mul_pos two_pos hp).ne']
  have hs := Real.sq_sqrt hδ
  unfold disc at hs ⊢
  linarith only [hs]

theorem quad_nonneg_iff (hp : 0 < p) (ha : 0 < a) (hδ : 0 ≤ disc p a c) (x : ℝ) :
    0 ≤ quad p a c x ↔ lower p a c ≤ x ∧ x ≤ upper p a c := by
  have h₂ := mul_pos two_pos hp
  have h₄ := mul_pos (by norm_num : (0 : ℝ) < 4) hp
  rw [← mul_le_mul_left h₄, mul_zero, ← complete_square, sub_nonneg,
    ← Real.sq_sqrt hδ, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le,
    lower_eq hp ha hδ, upper, div_le_iff h₂, le_div_iff h₂]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith only [hl, hr]

theorem quad_upper (hp : 0 < p) (hδ : 0 ≤ disc p a c) :
    quad p a c (upper p a c) = 0 := by
  have he := complete_square p a c (upper p a c)
  unfold upper at he
  rw [mul_div_cancel₀ _ (mul_pos two_pos hp).ne', add_sub_cancel_left,
    Real.sq_sqrt hδ, sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (mul_pos (by norm_num : (0 : ℝ) < 4) hp).ne'

end Quadratic

/-! Specialization to the effective score u in the nontrivial case. -/

def pivot (p n η : ℝ) := (n * η - 1) / p

def coeff (p n η u : ℝ) := p * (n - n * η + u) + u - 1

abbrev poly (p n η u : ℝ) := quad p (coeff p n η u) (n * (u - 1))

abbrev smallRoot (p n η u : ℝ) := lower p (coeff p n η u) (n * (u - 1))

abbrev largeRoot (p n η u : ℝ) := upper p (coeff p n η u) (n * (u - 1))

/-- The only restrictions for inversion. In particular, u need not equal t. -/
structure Active (p n η u : ℝ) : Prop where
  band : Band p η
  score : 1 < u
  total : u ≤ n * η

theorem poly_identity (h : Band p η) (hd : 0 < d) (n u : ℝ) :
    p * d * (u + (n - d) * lam p d u - n * η) = poly p n η u d := by
  calc
    _ = p * d * (u - n * η) + (n - d) * (p * d * lam p d u) := by ring
    _ = _ := by rw [lam_identity h hd]; unfold poly quad coeff; ring

theorem passes_of_pivot_le (h : Band p η) (hd : 0 < d) (hs : u ≤ n * η)
    (hd₀ : pivot p n η ≤ d) : passes p d n η u := by
  apply passes_of_total_le h hd hs
  rw [pivot, div_le_iff h.p_pos] at hd₀
  linarith only [hd₀]

namespace Active

variable (h : Active p n η u)

theorem n_pos : 0 < n :=
  pos_of_mul_pos_left ((zero_lt_one.trans h.score).trans_le h.total) h.band.pos.le

theorem total_le_rest : n * η ≤ n - n * η := by
  linarith only [mul_le_mul_of_nonneg_left h.band.half h.n_pos.le]

theorem pivot_pos : 0 < pivot p n η :=
  div_pos (sub_pos.mpr (h.score.trans_le h.total)) h.band.p_pos

theorem pivot_eq : p * pivot p n η = n * η - 1 :=
  mul_div_cancel₀ _ h.band.p_pos.ne'

theorem pivot_gap : pivot p n η + 1 ≤ n - n * η := by
  have hd := h.band.d_le h.pivot_pos
  rw [h.pivot_eq] at hd
  linarith only [hd, h.total_le_rest]

theorem room (hd : 0 < d) (hd₀ : d ≤ pivot p n η) : p * d + d < n := by
  have hm := mul_le_mul_of_nonneg_left hd₀ h.band.p_pos.le
  rw [h.pivot_eq] at hm
  linarith only [hm, h.band.d_le hd, h.total_le_rest]

/-- At and below d₀ the first disjunct of (7) implies the second. -/
theorem small_iff (hd : 0 < d) (hd₀ : d ≤ pivot p n η) :
    passes p d n η u ↔ 0 ≤ poly p n η u d := by
  rw [← poly_identity h.band hd, ← mul_zero (p * d),
    mul_le_mul_left (mul_pos h.band.p_pos hd)]
  constructor
  · rintro (hv | hv)
    · have hl : η ≤ lam p d u := by
        apply le_of_mul_le_mul_left _ (mul_pos h.band.p_pos hd)
        rw [lam_identity h.band hd]
        unfold v₀ at hv
        linarith only [hv]
      rw [(residual h.band hd n u).2]
      exact add_nonneg (sub_nonneg.mpr (h.band.v₀_bounds hd).1.le)
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h.room hd hd₀).le)
          (sub_nonpos.mpr hl))
    · exact sub_nonneg.mpr hv
  · exact fun hx => Or.inr (sub_nonneg.mp hx)

/-- One can test rational inputs without evaluating a square root. -/
theorem split_iff (hd : 0 < d) :
    passes p d n η u ↔ pivot p n η ≤ d ∨ 0 ≤ poly p n η u d := by
  rcases le_or_lt (pivot p n η) d with h₀ | h₀
  · exact iff_of_true (passes_of_pivot_le h.band hd h.total h₀) (Or.inl h₀)
  rw [or_iff_right h₀.not_le]
  exact h.small_iff hd h₀.le

theorem at_pivot : poly p n η u (pivot p n η) =
    (n * η - u) * (n - p * pivot p n η - pivot p n η) := by
  unfold poly quad coeff
  rw [h.pivot_eq]
  have he := congrArg (fun x => x * (n - n * η + u)) h.pivot_eq
  dsimp only at he
  linarith only [he]

theorem pivot_nonneg : 0 ≤ poly p n η u (pivot p n η) := by
  rw [h.at_pivot]
  exact mul_nonneg (sub_nonneg.mpr h.total)
    (by linarith only [h.room h.pivot_pos le_rfl])

/-- A strict interior point proves the discriminant is positive even when
u = nη and the polynomial vanishes at d₀. -/
theorem rest_pos : 0 < poly p n η u (n - n * η) := by
  have hs := (zero_lt_one.trans h.score).trans_le h.total
  have hrest := hs.trans_le h.total_le_rest
  have hp := h.total_le_rest.trans (h.band.d_le hrest)
  unfold poly quad coeff
  linarith only [hs, mul_le_mul_of_nonneg_right hp (zero_lt_one.trans h.score).le]

theorem coeff_pos : 0 < coeff p n η u := by
  have hu := zero_lt_one.trans h.score
  have hr := (hu.trans_le h.total).trans_le h.total_le_rest
  unfold coeff
  linarith only [h.score, mul_pos h.band.p_pos (add_pos hr hu)]

theorem discriminant_pos : 0 < disc p (coeff p n η u) (n * (u - 1)) :=
  disc_pos h.band.p_pos h.rest_pos

theorem interval (x : ℝ) :
    0 ≤ poly p n η u x ↔ smallRoot p n η u ≤ x ∧ x ≤ largeRoot p n η u :=
  quad_nonneg_iff h.band.p_pos h.coeff_pos h.discriminant_pos.le x

/-- Every abscissa beyond n makes the polynomial negative. -/
theorem negative_beyond (hd : n < d) : poly p n η u d < 0 := by
  have hd' := h.n_pos.trans hd
  have hpd := h.band.d_le hd'
  have hu : 0 < p * d - (u - 1) := by
    linarith only [h.total, h.total_le_rest, h.n_pos, hd, hpd]
  calc
    poly p n η u d =
        p * d * (u - n * η) + (n - d) * (p * d - (u - 1)) := by
          unfold poly quad coeff
          ring
    _ < 0 := add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (hd'.le.trans hpd) (sub_nonpos.mpr h.total))
      (mul_neg_of_neg_of_pos (sub_neg.mpr hd) hu)

theorem small_pos : 0 < smallRoot p n η u :=
  div_pos (mul_pos two_pos (mul_pos h.n_pos (sub_pos.mpr h.score)))
    (add_pos_of_pos_of_nonneg h.coeff_pos (Real.sqrt_nonneg _))

theorem root_bounds :
    0 < smallRoot p n η u ∧ smallRoot p n η u ≤ pivot p n η ∧
    pivot p n η + 1 ≤ n - n * η ∧ n - n * η < largeRoot p n η u ∧
    largeRoot p n η u ≤ n := by
  have hz : poly p n η u (largeRoot p n η u) = 0 :=
    quad_upper h.band.p_pos h.discriminant_pos.le
  have hl := ((h.interval _).mp h.pivot_nonneg).1
  have hr := ((h.interval _).mp h.rest_pos.le).2
  refine ⟨h.small_pos, hl, h.pivot_gap, hr.lt_of_ne ?_, le_of_not_gt ?_⟩
  · intro he
    have hx := h.rest_pos
    rw [he, hz] at hx
    exact lt_irrefl _ hx
  · intro he
    exact (h.negative_beyond he).ne hz

/-- The original test is a ray, although the polynomial test is an interval. -/
theorem inverse_iff (hd : 0 < d) :
    passes p d n η u ↔ smallRoot p n η u ≤ d := by
  obtain ⟨hl, hr⟩ := (h.interval _).mp h.pivot_nonneg
  rw [h.split_iff hd, h.interval d]
  constructor
  · exact fun hx => hx.elim (hl.trans ·) And.left
  · intro hx
    rcases le_total (pivot p n η) d with h₀ | h₀
    · exact Or.inl h₀
    · exact Or.inr ⟨hx, h₀.trans hr⟩

theorem past_second (hd : largeRoot p n η u < d) :
    passes p d n η u ∧ poly p n η u d < 0 := by
  have h₀ := ((h.interval _).mp h.pivot_nonneg).2.trans hd.le
  exact ⟨passes_of_pivot_le h.band (h.pivot_pos.trans_le h₀) h.total h₀,
    lt_of_not_ge (fun hx => hd.not_le ((h.interval _).mp hx).2)⟩

/-- The precise domain where replacing (7) by the polynomial is valid. -/
theorem polynomial_iff (hd : 0 < d) :
    (passes p d n η u ↔ 0 ≤ poly p n η u d) ↔ d ≤ largeRoot p n η u := by
  constructor
  · intro he
    apply le_of_not_gt
    intro hx
    obtain ⟨hy, hz⟩ := h.past_second hx
    exact hz.not_le (he.mp hy)
  · intro hx
    rw [h.inverse_iff hd, h.interval d, and_iff_left hx]

/-- The bound on the larger root is sharp precisely when the total binds. -/
theorem largeRoot_eq_n_iff : largeRoot p n η u = n ↔ u = n * η := by
  have he : poly p n η u n = p * n * (u - n * η) := by
    unfold poly quad coeff
    ring
  constructor
  · intro hx
    have hz : poly p n η u (largeRoot p n η u) = 0 :=
      quad_upper h.band.p_pos h.discriminant_pos.le
    rw [hx, he] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_pos h.band.p_pos h.n_pos).ne')
  · intro hx
    have hz : 0 ≤ poly p n η u n := by rw [he, hx, sub_self, mul_zero]
    exact h.root_bounds.2.2.2.2.antisymm ((h.interval _).mp hz).2

/-- Even the upper endpoint of the integer search lies inside the roots. -/
theorem search_interval :
    ⌈smallRoot p n η u⌉₊ ≤ ⌈pivot p n η⌉₊ ∧
      (⌈pivot p n η⌉₊ : ℝ) < largeRoot p n η u := by
  obtain ⟨_, hl, hg, hr, _⟩ := h.root_bounds
  exact ⟨Nat.ceil_mono hl, ((Nat.ceil_lt_add_one h.pivot_pos.le).trans_le hg).trans hr⟩

/-- First integer at which the polynomial alone would reject a passing budget. -/
theorem first_mismatch_iff (k : ℕ) :
    (0 < k ∧ passes p k n η u ∧ poly p n η u k < 0) ↔
      ⌊largeRoot p n η u⌋₊ + 1 ≤ k := by
  have hr := h.pivot_pos.trans_le ((h.interval _).mp h.pivot_nonneg).2
  change _ ↔ ⌊largeRoot p n η u⌋₊ < k
  rw [Nat.floor_lt hr.le]
  constructor
  · rintro ⟨hk, hp, hq⟩
    exact lt_of_not_ge (fun hx =>
      hq.not_le (((h.polynomial_iff (Nat.cast_pos.mpr hk)).mpr hx).mp hp))
  · intro hx
    exact ⟨Nat.cast_pos.mp (hr.trans hx), h.past_second hx⟩

end Active

/-- An unbounded family of integer counterexamples to using the polynomial
as the whole test. In particular k = N + 1 always works here. -/
theorem integer_overshoot {N k : ℕ} (h : Active p N η u) (hk : N < k) :
    largeRoot p N η u < k ∧ passes p k N η u ∧ poly p N η u k < 0 := by
  have hh := h.root_bounds.2.2.2.2.trans_lt (Nat.cast_lt.mpr hk)
  exact ⟨hh, h.past_second hh⟩

/-! Natural budgets. Positivity is part of admissibility, also for u ≤ 1. -/

def tickets (p n η u : ℝ) : ℕ :=
  if u ≤ 1 then 1 else ⌈smallRoot p n η u⌉₊

theorem ticket_iff (h : Band p η) (hs : u ≤ n * η) (k : ℕ) :
    (0 < k ∧ passes p k n η u) ↔ tickets p n η u ≤ k := by
  unfold tickets
  split_ifs with hu
  · refine ⟨fun hx => hx.1, fun hk => ⟨hk, Or.inl ?_⟩⟩
    have hg : 0 ≤ 1 - η := by linarith only [h.half]
    exact hu.trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg h.p_pos.le (Nat.cast_nonneg _)) hg))
  · have hw : Active p n η u := ⟨h, lt_of_not_ge hu, hs⟩
    rw [Nat.ceil_le]
    constructor
    · exact fun hx => (hw.inverse_iff (Nat.cast_pos.mpr hx.1)).mp hx.2
    · intro hx
      have hk := hw.small_pos.trans_le hx
      exact ⟨Nat.cast_pos.mp hk, (hw.inverse_iff hk).mpr hx⟩

/-- Direct comparison of the piecewise length threshold and the inverse. -/
theorem length_ticket_iff (h : Band p η) (n t : ℝ) (k : ℕ) :
    (0 < k ∧ lengthTest p k n η t) ↔ tickets p n η (min t (n * η)) ≤ k := by
  rw [← ticket_iff h (min_le_right ..)]
  exact and_congr_right fun hk => lengthTest_iff h (Nat.cast_pos.mpr hk) n t

theorem least_tickets (h : Band p η) (n t : ℝ) :
    IsLeast {k : ℕ | 0 < k ∧ lengthTest p k n η t} (tickets p n η (min t (n * η))) :=
  ⟨(length_ticket_iff h n t _).mpr le_rfl, fun k hk => (length_ticket_iff h n t k).mp hk⟩

/-- Nat.clog 2 is the exact ceiling logarithm for positive integers. -/
theorem bit_iff (h : Band p η) (n t : ℝ) (b : ℕ) :
    lengthTest p (↑(2 ^ b : ℕ)) n η t ↔
      Nat.clog 2 (tickets p n η (min t (n * η))) ≤ b := by
  rw [← Nat.le_pow_iff_clog_le (by decide : 1 < 2), ← length_ticket_iff h n t,
    and_iff_right (pow_pos (by decide : 0 < (2 : ℕ)) b)]

theorem least_bits (h : Band p η) (n t : ℝ) :
    IsLeast {b : ℕ | lengthTest p (↑(2 ^ b : ℕ)) n η t}
      (Nat.clog 2 (tickets p n η (min t (n * η)))) :=
  ⟨(bit_iff h n t _).mpr le_rfl, fun b hb => (bit_iff h n t b).mp hb⟩

/-! Kernel dependency audit for the scalar and rounded results. -/

#print axioms lengthTest_iff
#print axioms first_failure_iff
#print axioms quad_nonneg_iff
#print axioms Active.small_iff
#print axioms Active.split_iff
#print axioms Active.discriminant_pos
#print axioms Active.root_bounds
#print axioms Active.inverse_iff
#print axioms Active.past_second
#print axioms Active.polynomial_iff
#print axioms Active.largeRoot_eq_n_iff
#print axioms Active.search_interval
#print axioms Active.first_mismatch_iff
#print axioms integer_overshoot
#print axioms ticket_iff
#print axioms length_ticket_iff
#print axioms least_tickets
#print axioms bit_iff
#print axioms least_bits

end TicketInverse
end
