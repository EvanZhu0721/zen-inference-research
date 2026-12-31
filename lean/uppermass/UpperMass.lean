import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set
open scoped BigOperators

noncomputable section
namespace UpperMass

variable {ι : Type*} [Fintype ι]

/-!
Finite alphabets, real probabilities. Families may be infinite and need not be
closed. A coordinate envelope is specified by least upper bounds, with no
attainment assumption. See upper.md, equations (1) through (3).
-/

def Law (p : ι → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧ ∑ j, p j = 1

def Cross (t : ℝ) (p q : ι → ℝ) : Prop :=
  ∀ j k, p j * q k ≤ t ^ 2 * (p k * q j)

structure Admissible (t : ℝ) (S : Set (ι → ℝ)) : Prop where
  inhabited : S.Nonempty
  law : ∀ p ∈ S, Law p
  cross : ∀ p ∈ S, ∀ q ∈ S, Cross t p q

def Envelope (S : Set (ι → ℝ)) (M : ι → ℝ) : Prop :=
  ∀ i, IsLUB ((fun p => p i) '' S) (M i)

def Realizable (t : ℝ) (M : ι → ℝ) : Prop :=
  ∃ S, Admissible t S ∧ Envelope S M

def G (t x : ℝ) : ℝ := x / (t - (t - 1) * x)

variable {t s : ℝ} {S : Set (ι → ℝ)} {M p q : ι → ℝ}

theorem Law.le_one (h : Law p) (i : ι) : p i ≤ 1 := by
  rw [← h.2]
  exact Finset.single_le_sum (f := p) (fun j _ => (h.1 j).le) (Finset.mem_univ i)

theorem Envelope.upper (h : Envelope S M) (hp : p ∈ S) (i : ι) : p i ≤ M i :=
  (h i).1 ⟨p, hp, rfl⟩

theorem Envelope.bounds (h : Envelope S M) (a : Admissible t S) :
    (∀ i, M i ∈ Ioc (0 : ℝ) 1) ∧ 1 ≤ ∑ i, M i := by
  obtain ⟨p, hp⟩ := a.inhabited
  have l := a.law p hp
  refine ⟨fun i => ⟨(l.1 i).trans_le (h.upper hp i), (h i).2 ?_⟩, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (a.law q hq).le_one i
  · rw [← l.2]
    exact Finset.sum_le_sum fun i _ => h.upper hp i

/-! ### Passing to the closure without losing strict positivity -/

theorem Cross.bound (h : Cross t p q) (hp : ∑ k, p k = 1) (hq : ∑ k, q k = 1)
    (i : ι) : p i ≤ t ^ 2 * q i := by
  have b := Finset.sum_le_sum (s := Finset.univ) fun k _ => h i k
  simpa only [← Finset.mul_sum, ← Finset.sum_mul, hp, hq, mul_one, one_mul] using b

theorem Admissible.closedFamily (a : Admissible t S) : Admissible t (closure S) := by
  obtain ⟨r, hr⟩ := a.inhabited
  have norm : ∀ p ∈ closure S, ∑ j, p j = (1 : ℝ) := by
    have hc : IsClosed {p : ι → ℝ | ∑ j, p j = 1} :=
      isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
    exact fun _ hp => closure_minimal (fun p h => (a.law p h).2) hc hp
  have first : ∀ p ∈ closure S, ∀ q ∈ S, Cross t p q := by
    intro p hp q hq j k
    have hc : IsClosed {r : ι → ℝ | r j * q k ≤ t ^ 2 * (r k * q j)} :=
      isClosed_le ((continuous_apply j).mul continuous_const)
        (continuous_const.mul ((continuous_apply k).mul continuous_const))
    exact closure_minimal (fun r h => a.cross r h q hq j k) hc hp
  have both : ∀ p ∈ closure S, ∀ q ∈ closure S, Cross t p q := by
    intro p hp q hq j k
    have hc : IsClosed {r : ι → ℝ | p j * r k ≤ t ^ 2 * (p k * r j)} :=
      isClosed_le (continuous_const.mul (continuous_apply k))
        (continuous_const.mul (continuous_const.mul (continuous_apply j)))
    exact closure_minimal (fun r h => first p hp r h j k) hc hq
  refine ⟨⟨r, subset_closure hr⟩, fun p hp => ⟨?_, norm p hp⟩, both⟩
  intro i
  have b := (both r (subset_closure hr) p hp).bound (a.law r hr).2 (norm p hp) i
  exact pos_of_mul_pos_right ((a.law r hr).1 i |>.trans_le b) (sq_nonneg t)

theorem Admissible.compact_closure (a : Admissible t S) : IsCompact (closure S) := by
  have box : IsCompact (Set.univ.pi fun _ : ι => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply box.of_isClosed_subset isClosed_closure
  intro p hp i _
  have h := a.closedFamily.law p hp
  exact ⟨(h.1 i).le, h.le_one i⟩

theorem Envelope.closure_upper (h : Envelope S M) (hp : p ∈ closure S) (i : ι) :
    p i ≤ M i := by
  have hc : IsClosed {q : ι → ℝ | q i ≤ M i} :=
    isClosed_le (continuous_apply i) continuous_const
  exact closure_minimal (fun _ hq => h.upper hq i) hc hp

theorem Envelope.witnesses (h : Envelope S M) (a : Admissible t S) :
    ∃ P : ι → ι → ℝ, (∀ i, P i ∈ closure S) ∧ ∀ i, P i i = M i := by
  have pick (i : ι) : ∃ p ∈ closure S, p i = M i := by
    obtain ⟨p, hp, hmax⟩ := a.compact_closure.exists_isMaxOn
      a.closedFamily.inhabited (continuous_apply i).continuousOn
    refine ⟨p, hp, le_antisymm (h.closure_upper hp i) ((h i).2 ?_)⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hmax (subset_closure hq)
  choose P hm he using pick
  exact ⟨P, hm, he⟩

/-! ### The identity and its equality case

A symmetric sum over all ordered pairs avoids imposing an order on the alphabet.
The next corollary recovers exactly the unordered sum in (3) for any linear order.
-/

section Gap

variable {x : ι → ι → ℝ} {z : ι → ℝ}

def gap (z : ι → ℝ) (x : ι → ι → ℝ) (i j : ι) : ℝ :=
  z i ^ 2 * x i j + z j ^ 2 * x j i - 2 * z i * z j

/-- AM–GM with both sources of slack displayed separately. -/
theorem gap_identity (z : ι → ℝ) (x : ι → ι → ℝ) (i j : ι) :
    gap z x i j * x i j =
      (z i * x i j - z j) ^ 2 + z j ^ 2 * (x i j * x j i - 1) := by
  unfold gap
  ring

theorem gap_nonneg (z : ι → ℝ) {i j : ι} (hx : 0 < x i j)
    (hr : 1 ≤ x i j * x j i) : 0 ≤ gap z x i j := by
  apply nonneg_of_mul_nonneg_left _ hx
  rw [gap_identity]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hr))

theorem gap_sum (hr : ∀ i, z i * (∑ j, x i j) = 1) :
    (∑ i, ∑ j, gap z x i j) = 2 * ((∑ i, z i) - (∑ i, z i) ^ 2) := by
  have h₁ : (∑ i, ∑ j, z i ^ 2 * x i j) = ∑ i, z i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, sq, mul_assoc, hr, mul_one]
  have h₂ : (∑ i, ∑ j, z j ^ 2 * x j i) = ∑ i, z i := by
    rw [Finset.sum_comm]
    exact h₁
  have h₃ : (∑ i, ∑ j, 2 * z i * z j) = 2 * (∑ i, z i) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂, h₃]
  ring

/-- Equation (3), with the sum taken once per unordered pair. -/
theorem unordered_gap_sum [LinearOrder ι] (hd : ∀ i, x i i = 1)
    (hr : ∀ i, z i * (∑ j, x i j) = 1) :
    (∑ i, z i) - (∑ i, z i) ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), gap z x i j := by
  let half (i j : ι) := if i < j then gap z x i j else 0
  have split (i j : ι) : gap z x i j = half i j + half j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp only [half, if_pos h, if_neg (not_lt_of_ge h.le), add_zero]
    · subst j
      simp only [gap, half, hd, if_neg (lt_irrefl i)]
      ring
    · simp only [gap, half, if_pos h, if_neg (not_lt_of_ge h.le)]
      ring
  have swap : (∑ i, ∑ j, half j i) = ∑ i, ∑ j, half i j := Finset.sum_comm
  have e := gap_sum hr
  simp only [split, Finset.sum_add_distrib, swap] at e
  simp only [Finset.sum_filter]
  change _ = ∑ i, ∑ j, half i j
  linarith only [e]

theorem gap_bound (hr : ∀ i, z i * (∑ j, x i j) = 1)
    (hx : ∀ i j, 0 < x i j) (hp : ∀ i j, 1 ≤ x i j * x j i) :
    (∑ i, z i) ≤ 1 := by
  have h : 0 ≤ ∑ i, ∑ j, gap z x i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      gap_nonneg z (hx i j) (hp i j)
  rw [gap_sum hr] at h
  linarith only [h, sq_nonneg ((∑ i, z i) - 1)]

theorem gap_rigidity (hr : ∀ i, z i * (∑ j, x i j) = 1)
    (hx : ∀ i j, 0 < x i j) (hp : ∀ i j, 1 ≤ x i j * x j i)
    (hz : ∀ i, 0 < z i) (he : ∑ i, z i = 1) (i j : ι) :
    x i j = z j / z i := by
  have hn (k l : ι) := gap_nonneg z (hx k l) (hp k l)
  have h : (∑ k, ∑ l, gap z x k l) = 0 := by rw [gap_sum hr, he]; norm_num
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg (s := Finset.univ) (fun l _ => hn k l))).mp h i
    (Finset.mem_univ i)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hn i l)).mp hi j
    (Finset.mem_univ j)
  have e := gap_identity z x i j
  rw [hij, zero_mul] at e
  have slack := mul_nonneg (sq_nonneg (z j)) (sub_nonneg.mpr (hp i j))
  have eq : z i * x i j - z j = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith only [e, slack]) (sq_nonneg _))
  exact (eq_div_iff (hz i).ne').mpr (by rw [mul_comm]; exact sub_eq_zero.mp eq)

end Gap

/-! ### Normalizing a family of coordinate witnesses -/

theorem denom_ge_one (ht : 1 ≤ t) {x : ℝ} (hx : x ≤ 1) :
    1 ≤ t - (t - 1) * x := by
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hx)]

theorem G_pos (ht : 1 ≤ t) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < G t x :=
  div_pos hx.1 (zero_lt_one.trans_le (denom_ge_one ht hx.2))

theorem G_le (ht : 1 ≤ t) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    G t x ≤ x :=
  div_le_self hx.1.le (denom_ge_one ht hx.2)

open scoped Classical

def X (t : ℝ) (M : ι → ℝ) (P : ι → ι → ℝ) (i j : ι) : ℝ :=
  if j = i then 1 else t * P i j / M i

variable {P : ι → ι → ℝ}

/-- Row normalization and pair inequalities used in (3). Only the diagonal
equalities are needed here. The selected rows need not be distinct. -/
theorem witness_data (ht : 1 ≤ t) (hl : ∀ i, Law (P i))
    (hc : ∀ i j, Cross t (P i) (P j)) (hd : ∀ i, P i i = M i) :
    (∀ i, G t (M i) * (∑ j, X t M P i j) = 1) ∧
    (∀ i j, 0 < X t M P i j) ∧ (∀ i j, 1 ≤ X t M P i j * X t M P j i) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hm (i : ι) : 0 < M i := hd i ▸ (hl i).1 i
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have expand (j : ι) :
        X t M P i j = t / M i * P i j + (if j = i then 1 - t else 0) := by
      by_cases e : j = i
      · subst j
        simp only [X, if_true, hd, div_mul_cancel₀ _ (hm i).ne']
        ring
      · simp only [X, if_neg e, add_zero]
        ring
    have d : 0 < t - (t - 1) * M i :=
      zero_lt_one.trans_le (denom_ge_one ht (by rw [← hd i]; exact (hl i).le_one i))
    simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, (hl i).2, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, G]
    field_simp [d.ne', (hm i).ne']
    ring
  · intro i j
    by_cases e : j = i
    · simp [X, e]
    · rw [X, if_neg e]
      exact div_pos (mul_pos ht₀ ((hl i).1 j)) (hm i)
  · intro i j
    by_cases e : j = i
    · simp [X, e]
    · rw [X, X, if_neg e, if_neg (Ne.symm e), div_mul_div_comm,
          le_div_iff (mul_pos (hm i) (hm j)), one_mul]
      have h := hc i j i j
      rw [hd, hd] at h
      exact h.trans_eq (by ring)

/-- Equation (3) on the actual witnesses, including termwise nonnegativity. -/
theorem witness_identity [LinearOrder ι] (ht : 1 ≤ t) (hl : ∀ i, Law (P i))
    (hc : ∀ i j, Cross t (P i) (P j)) (hd : ∀ i, P i i = M i) :
    let z := fun i => G t (M i)
    let x := X t M P
    (∑ i, z i) - (∑ i, z i) ^ 2 =
      (∑ i, ∑ j ∈ Finset.univ.filter (i < ·), gap z x i j) ∧
    ∀ i j, 0 ≤ gap z x i j := by
  obtain ⟨hr, hx, hp⟩ := witness_data ht hl hc hd
  exact ⟨unordered_gap_sum (x := X t M P) (fun i => by simp [X]) hr,
    fun i j => gap_nonneg _ (hx i j) (hp i j)⟩

theorem witness_bound (ht : 1 ≤ t) (hl : ∀ i, Law (P i))
    (hc : ∀ i j, Cross t (P i) (P j)) (hd : ∀ i, P i i = M i) :
    (∑ i, G t (M i)) ≤ 1 := by
  obtain ⟨hr, hx, hp⟩ := witness_data ht hl hc hd
  exact gap_bound (z := fun i => G t (M i)) hr hx hp

theorem Envelope.necessary (h : Envelope S M) (a : Admissible t S) (ht : 1 ≤ t) :
    (∑ i, G t (M i)) ≤ 1 := by
  obtain ⟨P, hm, hd⟩ := h.witnesses a
  have b := a.closedFamily
  exact witness_bound ht (fun i => b.law _ (hm i))
    (fun i j => b.cross _ (hm i) _ (hm j)) hd

theorem witness_rigidity (ht : 1 ≤ t) (hl : ∀ i, Law (P i))
    (hc : ∀ i j, Cross t (P i) (P j)) (hd : ∀ i, P i i = M i)
    (he : ∑ i, G t (M i) = 1) (i j : ι) :
    X t M P i j = G t (M j) / G t (M i) := by
  obtain ⟨hr, hx, hp⟩ := witness_data ht hl hc hd
  have hz (k : ι) : 0 < G t (M k) := by
    rw [← hd]
    exact G_pos ht ⟨(hl k).1 k, (hl k).le_one k⟩
  exact gap_rigidity hr hx hp hz he i j

/-! ### The tilted rows and their common ratio constraints -/

def scale (s : ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  1 + (s - 1) * w i

def factor (s : ℝ) (i j : ι) : ℝ :=
  if j = i then s else 1

def boost (s : ℝ) (w : ι → ℝ) (i j : ι) : ℝ :=
  factor s i j * w j / scale s w i

/-- The two sides of the ratio interval follow by interchanging j and k. -/
def Within (s : ℝ) (w p : ι → ℝ) : Prop :=
  ∀ j k, p j * w k ≤ s * (p k * w j)

variable {w : ι → ℝ}

theorem scale_ge (hs : 1 ≤ s) (hw : 0 < w i) : 1 ≤ scale s w i :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs) hw.le)

theorem factor_bounds (hs : 1 ≤ s) (i j : ι) :
    1 ≤ factor s i j ∧ factor s i j ≤ s := by
  unfold factor
  split <;> simp [hs]

theorem boost_law (hs : 1 ≤ s) (hw : Law w) (i : ι) : Law (boost s w i) := by
  have d := zero_lt_one.trans_le (scale_ge hs (hw.1 i))
  constructor
  · intro j
    exact div_pos (mul_pos (zero_lt_one.trans_le (factor_bounds hs i j).1) (hw.1 j)) d
  · have expand (j : ι) :
        factor s i j * w j = w j + if j = i then (s - 1) * w i else 0 := by
      by_cases e : j = i
      · subst j
        simp only [factor, if_true]
        ring
      · simp [factor, e]
    simp only [boost, ← Finset.sum_div, expand, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hw.2]
    exact div_self d.ne'

theorem boost_within (hs : 1 ≤ s) (hw : Law w) (i : ι) :
    Within s w (boost s w i) := by
  intro j k
  have d := zero_lt_one.trans_le (scale_ge hs (hw.1 i))
  have b : factor s i j ≤ s * factor s i k :=
    (factor_bounds hs i j).2.trans
      (le_mul_of_one_le_right (zero_le_one.trans hs) (factor_bounds hs i k).1)
  calc
    _ = factor s i j * (w j * w k / scale s w i) := by unfold boost; ring
    _ ≤ s * factor s i k * (w j * w k / scale s w i) :=
      mul_le_mul_of_nonneg_right b (div_pos (mul_pos (hw.1 j) (hw.1 k)) d).le
    _ = _ := by unfold boost; ring

theorem Within.cross (hs : 1 ≤ s) (hst : s ≤ t)
    (hw : Law w) (hp : Law p) (hq : Law q) (a : Within s w p) (b : Within s w q) :
    Cross t p q := by
  intro j k
  have hs₀ := zero_le_one.trans hs
  apply le_of_mul_le_mul_right _ (mul_pos (hw.1 k) (hw.1 j))
  calc
    _ = p j * w k * (q k * w j) := by ring
    _ ≤ s * (p k * w j) * (s * (q j * w k)) :=
      mul_le_mul (a j k) (b k j) (mul_pos (hq.1 k) (hw.1 j)).le
        (mul_nonneg hs₀ (mul_pos (hp.1 k) (hw.1 j)).le)
    _ = s ^ 2 * (p k * q j) * (w k * w j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left hs₀ hst 2)
        (mul_pos (hp.1 k) (hq.1 j)).le) (mul_pos (hw.1 k) (hw.1 j)).le

theorem boost_admissible [Nonempty ι] (hs : 1 ≤ s) (hst : s ≤ t) (hw : Law w) :
    Admissible t (Set.range (boost s w)) := by
  refine ⟨Set.range_nonempty _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact boost_law hs hw i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact Within.cross hs hst hw (boost_law hs hw i) (boost_law hs hw j)
      (boost_within hs hw i) (boost_within hs hw j)

theorem boost_diag (hs : 1 ≤ s) (hM : ∀ i, M i ∈ Ioc (0 : ℝ) 1) (i : ι) :
    boost s (fun j => G s (M j)) i i = M i := by
  have d := zero_lt_one.trans_le (scale_ge (w := fun j => G s (M j)) hs (G_pos hs (hM i)))
  have e := zero_lt_one.trans_le (denom_ge_one hs (hM i).2)
  rw [boost, factor, if_pos rfl, div_eq_iff d.ne']
  unfold scale G
  field_simp [e.ne']
  ring

theorem boost_envelope (hs : 1 ≤ s) (hM : ∀ i, M i ∈ Ioc (0 : ℝ) 1) :
    Envelope (Set.range (boost s (fun j => G s (M j)))) M := by
  let w (j : ι) := G s (M j)
  intro j
  constructor
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change boost s w i j ≤ M j
    by_cases e : j = i
    · subst j
      exact (boost_diag hs hM i).le
    · rw [boost, factor, if_neg e, one_mul]
      exact (div_le_self (G_pos hs (hM j)).le
        (scale_ge (w := w) hs (G_pos hs (hM i)))).trans (G_le hs (hM j))
  · intro y hy
    exact hy ⟨boost s w j, Set.mem_range_self j, boost_diag hs hM j⟩

/-! ### A continuous choice of parameter and the two directions of (2) -/

theorem exists_tilt (ht : 1 ≤ t) (hM : ∀ i, M i ∈ Ioc (0 : ℝ) 1)
    (hu : 1 ≤ ∑ i, M i) (hz : (∑ i, G t (M i)) ≤ 1) :
    ∃ s ∈ Icc (1 : ℝ) t, (∑ i, G s (M i)) = 1 := by
  have cont : ContinuousOn (fun s => ∑ i, G s (M i)) (Icc (1 : ℝ) t) := by
    apply continuousOn_finset_sum
    intro i _
    have d : ContinuousOn (fun s => s - (s - 1) * M i) (Icc (1 : ℝ) t) :=
      continuousOn_id.sub ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
    exact (continuousOn_const (c := M i)).div d fun s hs =>
      (zero_lt_one.trans_le (denom_ge_one hs.1 (hM i).2)).ne'
  exact intermediate_value_Icc' ht cont ⟨hz, by simpa [G] using hu⟩

theorem construct [Nonempty ι] (ht : 1 ≤ t) (hM : ∀ i, M i ∈ Ioc (0 : ℝ) 1)
    (hu : 1 ≤ ∑ i, M i) (hz : (∑ i, G t (M i)) ≤ 1) :
    ∃ s ∈ Icc (1 : ℝ) t, ∃ w : ι → ℝ, Law w ∧ (∀ i, w i = G s (M i)) ∧
      Admissible t (Set.range (boost s w)) ∧ Envelope (Set.range (boost s w)) M := by
  obtain ⟨s, hs, he⟩ := exists_tilt ht hM hu hz
  have hw : Law (fun i => G s (M i)) := ⟨fun i => G_pos hs.1 (hM i), he⟩
  exact ⟨s, hs, _, hw, fun _ => rfl, boost_admissible hs.1 hs.2 hw, boost_envelope hs.1 hM⟩

/-- Full finite-alphabet feasibility, including the domain of the vector. -/
theorem realizable_iff [Nonempty ι] (ht : 1 ≤ t) :
    Realizable t M ↔ (∀ i, M i ∈ Ioc (0 : ℝ) 1) ∧
      1 ≤ (∑ i, M i) ∧ (∑ i, G t (M i)) ≤ 1 := by
  constructor
  · rintro ⟨S, a, h⟩
    exact ⟨(h.bounds a).1, (h.bounds a).2, h.necessary a ht⟩
  · rintro ⟨hm, hu, hz⟩
    obtain ⟨s, _, w, _, _, a, h⟩ := construct ht hm hu hz
    exact ⟨_, a, h⟩

/-! ### Rigidity at Z = 1 and the role of additional rows -/

/-- Any selection of diagonal witnesses is forced, entry by entry. -/
theorem witness_eq_boost (ht : 1 ≤ t) (hl : ∀ i, Law (P i))
    (hc : ∀ i j, Cross t (P i) (P j)) (hd : ∀ i, P i i = M i)
    (he : ∑ i, G t (M i) = 1) (i : ι) :
    P i = boost t (fun j => G t (M j)) i := by
  have hm (k : ι) : M k ∈ Ioc (0 : ℝ) 1 := by
    rw [← hd]
    exact ⟨(hl k).1 k, (hl k).le_one k⟩
  let z (k : ι) := G t (M k)
  have d : 0 < scale t z i := zero_lt_one.trans_le (scale_ge ht (G_pos ht (hm i)))
  funext j
  by_cases e : j = i
  · subst j
    exact (hd i).trans (boost_diag ht hm i).symm
  have a := witness_rigidity ht hl hc hd he i j
  rw [X, if_neg e, div_eq_div_iff (hm i).1.ne' (G_pos ht (hm i)).ne'] at a
  have b : boost t z i i = M i := boost_diag ht hm i
  rw [boost, factor, if_pos rfl, div_eq_iff d.ne'] at b
  change P i j = boost t z i j
  rw [boost, factor, if_neg e, one_mul, eq_div_iff d.ne']
  apply mul_right_cancel₀ (hm i).1.ne'
  calc
    _ = P i j * (M i * scale t z i) := by ring
    _ = t * P i j * z i := by rw [← b]; ring
    _ = _ := a

theorem Envelope.forced_rows (h : Envelope S M) (a : Admissible t S) (ht : 1 ≤ t)
    (he : ∑ i, G t (M i) = 1) (i : ι) :
    boost t (fun j => G t (M j)) i ∈ closure S := by
  obtain ⟨P, hm, hd⟩ := h.witnesses a
  have b := a.closedFamily
  rw [← witness_eq_boost ht (fun k => b.law _ (hm k))
    (fun k l => b.cross _ (hm k) _ (hm l)) hd he i]
  exact hm i

theorem within_of_boosts (ht : 1 ≤ t) (hw : Law w) (hp : Law p)
    (h : ∀ k, Cross t p (boost t w k)) : Within t w p := by
  intro j k
  by_cases e : j = k
  · subst j
    exact le_mul_of_one_le_left (mul_pos (hp.1 k) (hw.1 k)).le ht
  have b := h k j k
  have d := zero_lt_one.trans_le (scale_ge ht (hw.1 k))
  rw [boost, boost, factor, factor, if_pos rfl, if_neg e, one_mul] at b
  apply le_of_mul_le_mul_left _ (div_pos (zero_lt_one.trans_le ht) d)
  convert b using 1 <;> ring

/-- Sum the ratio constraints with the exact diagonal term, avoiding
a spurious factor t on that term. -/
theorem Within.upper (ht : 1 ≤ t) (hw : Law w) (hp : Law p) (h : Within t w p)
    (i : ι) : p i ≤ boost t w i i := by
  have b (j : ι) :
      p i * w j + (if j = i then (t - 1) * (p i * w i) else 0) ≤ t * (p j * w i) := by
    by_cases e : j = i
    · subst j
      rw [if_pos rfl]
      exact le_of_eq (by ring)
    · rw [if_neg e, add_zero]
      exact h i j
  have e := Finset.sum_le_sum (s := Finset.univ) fun j _ => b j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← Finset.mul_sum, ← Finset.sum_mul, hw.2, hp.2, mul_one, one_mul] at e
  rw [boost, factor, if_pos rfl, le_div_iff (zero_lt_one.trans_le (scale_ge ht (hw.1 i)))]
  unfold scale
  linarith only [e]

/-- A family with these rows in its closure has exactly the specified envelope. -/
theorem saturated_iff (ht : 1 ≤ t) (a : Admissible t S)
    (hm : ∀ i, M i ∈ Ioc (0 : ℝ) 1) (he : ∑ i, G t (M i) = 1) :
    Envelope S M ↔ ∀ i, boost t (fun j => G t (M j)) i ∈ closure S := by
  refine ⟨fun h => h.forced_rows a ht he, ?_⟩
  intro hb i
  let w (j : ι) := G t (M j)
  have hw : Law w := ⟨fun j => G_pos ht (hm j), he⟩
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    have h := within_of_boosts ht hw (a.law p hp)
      (fun k => a.closedFamily.cross p (subset_closure hp) _ (hb k))
    exact (h.upper ht hw (a.law p hp) i).trans_eq (boost_diag ht hm i)
  · intro y hy
    have hc : IsClosed {p : ι → ℝ | p i ≤ y} :=
      isClosed_le (continuous_apply i) continuous_const
    have b : boost t w i i ≤ y :=
      closure_minimal (fun p hp => hy ⟨p, hp, rfl⟩) hc (hb i)
    exact (boost_diag ht hm i).symm.le.trans b

/-! ### The exact shortfall from the scalar maximum

The tangent at x = t / (t + n - 1) leaves a square after clearing the
denominator. Summation accounts separately for slack in (2) and variation
among the coordinates. No strict convexity lemma or differentiability is needed.
-/

def remainder (t n x : ℝ) : ℝ :=
  (t - 1) * ((t + n - 1) * x - t) ^ 2 / (t - (t - 1) * x)

theorem tangent_identity (ht : 1 ≤ t) {x : ℝ} (hx : x ≤ 1) (n : ℝ) :
    remainder t n x =
      t * n ^ 2 * G t x - (t + n - 1) ^ 2 * x + t * (t - 1) := by
  have d := zero_lt_one.trans_le (denom_ge_one ht hx)
  unfold remainder G
  field_simp [d.ne']
  ring

theorem remainder_nonneg (ht : 1 ≤ t) {x : ℝ} (hx : x ≤ 1) (n : ℝ) :
    0 ≤ remainder t n x :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))
    (zero_le_one.trans (denom_ge_one ht hx))

section Sharp

variable [Nonempty ι]
local notation "N" => (Fintype.card ι : ℝ)

theorem size_ge_one : 1 ≤ N := by
  exact_mod_cast Fintype.card_pos (α := ι)

theorem total_denom_pos (ht : 1 ≤ t) : 0 < t + N - 1 := by
  linarith only [ht, size_ge_one (ι := ι)]

theorem scalar_identity (ht : 1 ≤ t) (hm : ∀ i, M i ≤ 1) :
    (t + N - 1) ^ 2 * (N * t / (t + N - 1) - ∑ i, M i) =
      t * N ^ 2 * (1 - ∑ i, G t (M i)) + ∑ i, remainder t N (M i) := by
  have d := total_denom_pos (ι := ι) ht
  have e (i : ι) := tangent_identity ht (hm i) N
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_sub, sq, mul_assoc, mul_div_cancel₀ _ d.ne']
  ring

theorem scalar_bound (ht : 1 ≤ t) (hm : ∀ i, M i ≤ 1)
    (hz : (∑ i, G t (M i)) ≤ 1) :
    (∑ i, M i) ≤ N * t / (t + N - 1) := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (pow_pos (total_denom_pos (ι := ι) ht) 2)
  rw [scalar_identity ht hm]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (zero_le_one.trans ht) (sq_nonneg N)) (sub_nonneg.mpr hz))
    (Finset.sum_nonneg fun i _ => remainder_nonneg ht (hm i) N)

theorem scalar_eq_iff (ht : 1 < t) (hm : ∀ i, M i ≤ 1)
    (hz : (∑ i, G t (M i)) ≤ 1) :
    (∑ i, M i) = N * t / (t + N - 1) ↔ ∀ i, M i = t / (t + N - 1) := by
  constructor
  · intro he i
    have e := scalar_identity ht.le hm
    rw [he, sub_self, mul_zero] at e
    have q := mul_nonneg (mul_nonneg (zero_le_one.trans ht.le) (sq_nonneg N))
      (sub_nonneg.mpr hz)
    have hn (j : ι) := remainder_nonneg ht.le (hm j) N
    have hsum : (∑ j, remainder t N (M j)) = 0 :=
      le_antisymm (by linarith only [e, q]) (Finset.sum_nonneg fun j _ => hn j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hsum i
      (Finset.mem_univ i)
    have d := zero_lt_one.trans_le (denom_ge_one ht.le (hm i))
    rw [remainder, div_eq_iff d.ne', zero_mul] at hi
    have b := sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (sub_pos.mpr ht).ne')
    rw [eq_div_iff (total_denom_pos (ι := ι) ht.le).ne', mul_comm]
    exact sub_eq_zero.mp b
  · intro h
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

theorem uniform_G (ht : 1 ≤ t) : G t (t / (t + N - 1)) = 1 / N := by
  have d := total_denom_pos (ι := ι) ht
  have hn := zero_lt_one.trans_le (size_ge_one (ι := ι))
  have h : t / (t + N - 1) ≤ 1 :=
    (div_le_one d).mpr (by linarith only [size_ge_one (ι := ι)])
  have e := zero_lt_one.trans_le (denom_ge_one ht h)
  rw [G, div_eq_div_iff e.ne' hn.ne']
  field_simp [d.ne']
  ring

theorem uniform_data (ht : 1 ≤ t) :
    t / (t + N - 1) ∈ Ioc (0 : ℝ) 1 ∧ (∑ _i : ι, G t (t / (t + N - 1))) = 1 := by
  have d := total_denom_pos (ι := ι) ht
  have hn := size_ge_one (ι := ι)
  have h : t / (t + N - 1) ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (zero_lt_one.trans_le ht) d, (div_le_one d).mpr (by linarith only [hn])⟩
  refine ⟨h, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniform_G ht,
    mul_div_cancel₀ _ (zero_lt_one.trans_le hn).ne']

theorem uniform_realizable (ht : 1 ≤ t) :
    Realizable t (fun _ : ι => t / (t + N - 1)) := by
  obtain ⟨h, hz⟩ := uniform_data (ι := ι) ht
  exact (realizable_iff ht).mpr ⟨fun _ => h,
    hz.ge.trans (Finset.sum_le_sum fun _ _ => G_le ht h), hz.le⟩

/-- The bound is a maximum, attained on this very alphabet. -/
theorem scalar_maximum (ht : 1 ≤ t) :
    IsGreatest {u : ℝ | ∃ M : ι → ℝ, Realizable t M ∧ (∑ i, M i) = u}
      (N * t / (t + N - 1)) := by
  constructor
  · refine ⟨_, uniform_realizable (ι := ι) ht, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · rintro _ ⟨M, h, rfl⟩
    obtain ⟨hm, _, hz⟩ := (realizable_iff ht).mp h
    exact scalar_bound ht (fun i => (hm i).2) hz

/-- Equality for an arbitrary admissible family, including nonclosed families. -/
theorem scalar_maximal_iff (ht : 1 < t) (a : Admissible t S) (h : Envelope S M) :
    (∑ i, M i) = N * t / (t + N - 1) ↔
      ∀ i, boost t (fun _ : ι => 1 / N) i ∈ closure S := by
  obtain ⟨hm, hz⟩ := uniform_data (ι := ι) ht.le
  have b := saturated_iff (M := fun _ : ι => t / (t + N - 1))
    ht.le a (fun _ => hm) hz
  simp only [uniform_G ht.le] at b
  rw [scalar_eq_iff ht (fun i => ((h.bounds a).1 i).2) (h.necessary a ht.le), ← b]
  constructor
  · intro he
    exact fun i => he i ▸ h i
  · intro he i
    exact (h i).unique (he i)

end Sharp

/-- At t = 1, scalar maximality does not force a constant envelope. -/
theorem endpoint_counterexample :
    ∃ M : Bool → ℝ, Realizable 1 M ∧
      (∑ i, M i) = (Fintype.card Bool : ℝ) * 1 / (1 + Fintype.card Bool - 1) ∧
      M true ≠ M false := by
  let M (i : Bool) : ℝ := if i then 1 / 3 else 2 / 3
  refine ⟨M, (realizable_iff le_rfl).mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [M]
  all_goals norm_num [M, G, Fintype.sum_bool]

#print axioms Admissible.closedFamily
#print axioms Envelope.witnesses
#print axioms unordered_gap_sum
#print axioms witness_identity
#print axioms witness_rigidity
#print axioms exists_tilt
#print axioms construct
#print axioms realizable_iff
#print axioms witness_eq_boost
#print axioms saturated_iff
#print axioms scalar_identity
#print axioms scalar_bound
#print axioms scalar_eq_iff
#print axioms uniform_realizable
#print axioms scalar_maximum
#print axioms scalar_maximal_iff
#print axioms endpoint_counterexample

end UpperMass
