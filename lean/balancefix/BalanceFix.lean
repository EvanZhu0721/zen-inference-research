import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real Finset

/-!
# Balancing the lengths in Lemma 5 of Shared Inputs

The operator here is the full row average Lh/D. It is distinct from the
skew-symmetric matrix in the manuscript's minimax argument. All norms below
are expressed as finite sums of squares. The two scalar-analysis inputs are
explicit theorem parameters.
-/

noncomputable section
namespace BalanceFix

variable {J : Type*} [Fintype J]

/-- Squared Euclidean norm, with the usual product topology on functions. -/
def energy (x : J → ℝ) : ℝ := ∑ j, (x j) ^ 2

theorem energy_nonneg (x : J → ℝ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_sub_pos {x y : J → ℝ} (hne : x ≠ y) : 0 < energy (x - y) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hp : 0 < ((x - y) j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hj)
  exact hp.trans_le (single_le_sum (f := fun i => ((x - y) i) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j))

/-- The exponent a_j in equation (10). -/
def row (D : ℝ) (L : J → J → ℝ) (x : J → ℝ) (j : J) : ℝ :=
  ∑ k, x k / D * L j k

/-- Squared Frobenius norm of L/D. -/
def cost (D : ℝ) (L : J → J → ℝ) : ℝ := ∑ j, ∑ k, (L j k / D) ^ 2

theorem cost_nonneg (D : ℝ) (L : J → J → ℝ) : 0 ≤ cost D L :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The coefficient c controls the iteration. It is independent of the
common value in the balance equation. -/
def input (D c : ℝ) (L : J → J → ℝ) (h : J → ℝ) (j : J) : ℝ :=
  c * h j - row D L h j

theorem row_energy_le (D : ℝ) (L : J → J → ℝ) (x : J → ℝ) :
    energy (row D L x) ≤ cost D L * energy x := by
  unfold energy cost
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hr : row D L x j = ∑ k, L j k / D * x k := by
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [hr]
  exact sum_mul_sq_le_sq_mul_sq univ (fun k => L j k / D) x

variable {D c : ℝ} {L : J → J → ℝ}

/-- Symmetrizing the quadratic form leaves just the missing diagonal
when the coordinates sum to zero. No sign restriction on L is needed. -/
theorem row_dot_zero_sum (hD : 0 < D) (hd : ∀ j, L j j = 0)
    (hp : ∀ j k, j ≠ k → L j k + L k j = D) (x : J → ℝ)
    (hz : ∑ j, x j = 0) :
    (∑ j, x j * row D L x j) = -energy x / 2 := by
  classical
  let p (j k : J) := x j * (x k / D * L j k)
  have hpair (j k : J) :
      p j k + p k j = x j * x k - (if k = j then (x j) ^ 2 else 0) := by
    by_cases h : k = j
    · subst k
      simp [p, hd, sq]
    · rw [if_neg h, sub_zero]
      calc
        p j k + p k j = x j * x k * ((L j k + L k j) / D) := by
          simp only [p]
          ring
        _ = x j * x k := by rw [hp j k (Ne.symm h), div_self hD.ne', mul_one]
  have hs : (∑ j, x j * row D L x j) = ∑ j, ∑ k, p j k := by
    simp only [row, mul_sum, p]
  have htwice : (∑ j, ∑ k, p j k) + (∑ j, ∑ k, p j k) = -energy x := by
    calc
      _ = (∑ j, ∑ k, p j k) + (∑ j, ∑ k, p k j) := congrArg _ sum_comm
      _ = ∑ j, ∑ k, (p j k + p k j) := by simp only [sum_add_distrib]
      _ = -energy x := by
        simp only [hpair, sum_sub_distrib, ← mul_sum, hz, mul_zero, sum_const_zero,
          sum_ite_eq', mem_univ, if_true, zero_sub, sum_neg_distrib, energy]
  rw [hs]
  linarith only [htwice]

/-- The cross term costs c on the mass hyperplane. The row norm costs at
most another c. The resulting coefficient is one below (1+c)^2. -/
theorem input_energy_le (hD : 0 < D) (hd : ∀ j, L j j = 0)
    (hp : ∀ j k, j ≠ k → L j k + L k j = D) (hc : cost D L ≤ c)
    {h g : J → ℝ} (hm : ∑ j, h j = ∑ j, g j) :
    energy (input D c L h - input D c L g) ≤ (c ^ 2 + 2 * c) * energy (h - g) := by
  have hz : ∑ j, (h - g) j = 0 := by simp only [Pi.sub_apply, sum_sub_distrib, hm, sub_self]
  have hr (j : J) : row D L (h - g) j = row D L h j - row D L g j := by
    simp only [row, Pi.sub_apply, sub_div, sub_mul, sum_sub_distrib]
  have expand (j : J) :
      ((input D c L h - input D c L g) j) ^ 2 =
        c ^ 2 * ((h - g) j) ^ 2 - 2 * c * ((h - g) j * row D L (h - g) j) +
          (row D L (h - g) j) ^ 2 := by
    rw [hr]
    simp only [input, Pi.sub_apply]
    ring
  calc
    _ = c ^ 2 * energy (h - g) - 2 * c * (∑ j, (h - g) j * row D L (h - g) j) +
        energy (row D L (h - g)) := by
          simp only [energy, expand, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    _ ≤ c ^ 2 * energy (h - g) - 2 * c * (-energy (h - g) / 2) + c * energy (h - g) := by
      rw [row_dot_zero_sum hD hd hp _ hz]
      exact add_le_add_left ((row_energy_le D L (h - g)).trans
        (mul_le_mul_of_nonneg_right hc (energy_nonneg _))) _
    _ = _ := by ring

/-- Positive normalized solutions of the response equations. The constant C
can vary with the input, so a comparison must use the common mass D. -/
def Responds (D c : ℝ) (u x : J → ℝ) : Prop :=
  (∀ j, 0 < x j) ∧ (∑ j, x j) = D ∧
    ∃ C : ℝ, ∀ j, log (exp (x j) - 1) + c * x j = C + u j

/-- A lower bound on a dot product gives a bound on the first vector.
The zero case needs no division. -/
theorem energy_le_of_dot {a : ℝ} (ha : 0 ≤ a) (w z : J → ℝ)
    (h : a * energy w ≤ ∑ j, w j * z j) :
    a ^ 2 * energy w ≤ energy z := by
  rcases (energy_nonneg w).eq_or_lt with he | he
  · rw [← he, mul_zero]
    exact energy_nonneg _
  apply (mul_le_mul_iff_of_pos_right he).mp
  calc
    _ = (a * energy w) ^ 2 := by ring
    _ ≤ (∑ j, w j * z j) ^ 2 := by
      have hn := mul_nonneg ha he.le
      exact sq_le_sq' (le_trans (neg_nonpos.mpr (hn.trans h)) hn) h
    _ ≤ energy w * energy z := sum_mul_sq_le_sq_mul_sq univ w z
    _ = _ := mul_comm _ _

section Comparison

variable (monotone_dot : ∀ (c x y : ℝ), 0 ≤ c → 0 < x → 0 < y →
      (1 + c) * (x - y) ^ 2 ≤
        (x - y) * ((log (exp x - 1) + c * x) - (log (exp y - 1) + c * y)))

/-- Uniform Lipschitz estimate for any two responses, even if they were
obtained by different selections of the normalizing constant. -/
theorem response_energy_le (hc : 0 ≤ c) {u v x y : J → ℝ}
    (hx : Responds D c u x) (hy : Responds D c v y) :
    (1 + c) ^ 2 * energy (x - y) ≤ energy (u - v) := by
  obtain ⟨hx, hxm, C, hC⟩ := hx
  obtain ⟨hy, hym, B, hB⟩ := hy
  apply energy_le_of_dot (add_nonneg zero_le_one hc)
  have hz : ∑ j, (x - y) j = 0 := by
    simp only [Pi.sub_apply, sum_sub_distrib, hxm, hym, sub_self]
  calc
    _ ≤ ∑ j, ((x - y) j * (C - B) + (x - y) j * (u - v) j) := by
      unfold energy
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hs := monotone_dot c (x j) (y j) hc (hx j) (hy j)
      rw [hC j, hB j] at hs
      exact hs.trans_eq (by
        simp only [Pi.sub_apply]
        ring)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hz, zero_mul, zero_add]

/-- At fixed input, normalization determines the response vector. -/
theorem response_unique (hc : 0 ≤ c) {u x y : J → ℝ}
    (hx : Responds D c u x) (hy : Responds D c u y) : x = y := by
  by_contra hne
  have hi := response_energy_le monotone_dot hc hx hy
  have hp := mul_pos (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one hc) 2)
    (energy_sub_pos hne)
  have hz : energy (u - u) = 0 := by simp [energy]
  exact (hp.trans_le hi).ne hz.symm

/-- Quantitative contraction on every affine hyperplane of constant mass.
No positivity assumption is imposed on the input vectors h and g. -/
theorem step_energy_le (hD : 0 < D) (hd : ∀ j, L j j = 0)
    (hp : ∀ j k, j ≠ k → L j k + L k j = D) (hc : cost D L ≤ c)
    {h g x y : J → ℝ} (hm : ∑ j, h j = ∑ j, g j)
    (hx : Responds D c (input D c L h) x) (hy : Responds D c (input D c L g) y) :
    (1 + c) ^ 2 * energy (x - y) ≤ (c ^ 2 + 2 * c) * energy (h - g) :=
  (response_energy_le monotone_dot ((cost_nonneg D L).trans hc) hx hy).trans
    (input_energy_le hD hd hp hc hm)

theorem step_strict (hD : 0 < D) (hd : ∀ j, L j j = 0)
    (hp : ∀ j k, j ≠ k → L j k + L k j = D) (hc : cost D L ≤ c)
    {h g x y : J → ℝ} (hm : ∑ j, h j = ∑ j, g j)
    (hx : Responds D c (input D c L h) x) (hy : Responds D c (input D c L g) y)
    (hne : h ≠ g) : energy (x - y) < energy (h - g) := by
  have gap : c ^ 2 + 2 * c < (1 + c) ^ 2 := by linarith only
  exact lt_of_mul_lt_mul_left
    ((step_energy_le monotone_dot hD hd hp hc hm hx hy).trans_lt
      (mul_lt_mul_of_pos_right gap (energy_sub_pos hne))) (sq_nonneg _)

end Comparison

/-- A strict decrease suffices on a compact invariant set. Only continuity
of the one-step residual is needed. The loss need not be a metric. -/
theorem existsUnique_fixed_on_compact {X : Type*} [TopologicalSpace X]
    {K : Set X} {F : X → X} {loss : X → X → ℝ}
    (hk : IsCompact K) (hne : K.Nonempty) (hmap : Set.MapsTo F K K)
    (hcont : ContinuousOn (fun x => loss (F x) x) K)
    (hstep : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → loss (F x) (F y) < loss x y) :
    ∃! x, x ∈ K ∧ F x = x := by
  obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hne hcont
  have hfix : F x = x := by
    by_contra h
    have hle : loss (F x) x ≤ loss (F (F x)) (F x) := hmin (hmap hx)
    exact (not_lt_of_ge hle) (hstep (F x) (hmap hx) x hx h)
  refine ⟨x, ⟨hx, hfix⟩, ?_⟩
  rintro y ⟨hy, hyfix⟩
  by_contra h
  have hlt := hstep y hy x hx h
  rw [hyfix, hfix] at hlt
  exact (lt_irrefl _) hlt

/-- Closed mass simplex, including all boundary faces. -/
def simplex (D : ℝ) : Set (J → ℝ) := {h | 0 ≤ h ∧ ∑ j, h j = D}

theorem compact_simplex (D : ℝ) : IsCompact (simplex (J := J) D) := by
  have hlo : IsClosed {h : J → ℝ | 0 ≤ h} := isClosed_le continuous_const continuous_id
  have hsum : Continuous (fun h : J → ℝ => ∑ j, h j) :=
    continuous_finset_sum _ fun j _ => continuous_apply j
  have heq : IsClosed {h : J → ℝ | ∑ j, h j = D} := isClosed_eq hsum continuous_const
  have hbox : IsCompact (Set.Icc (0 : J → ℝ) (fun _ => D)) := isCompact_Icc
  refine hbox.of_isClosed_subset (hlo.inter heq) ?_
  intro h hh
  exact ⟨hh.1, fun j => (single_le_sum (f := h) (fun i _ => hh.1 i) (mem_univ j)).trans_eq hh.2⟩

theorem continuous_input (D c : ℝ) (L : J → J → ℝ) : Continuous (input D c L) := by
  refine continuous_pi fun j => ?_
  unfold input row
  refine (continuous_const.mul (continuous_apply j)).sub ?_
  exact continuous_finset_sum _ fun k _ =>
    ((continuous_apply k).div_const D).mul continuous_const

theorem continuous_energy : Continuous (energy (J := J)) :=
  continuous_finset_sum _ fun j _ => (continuous_apply j).pow 2

/-- A fixed point for any continuous response map and any admissible c.
Every fixed point lies in the simplex because the entire image does. -/
theorem existsUnique_step_fixed
    (monotone_dot : ∀ (c x y : ℝ), 0 ≤ c → 0 < x → 0 < y →
      (1 + c) * (x - y) ^ 2 ≤
        (x - y) * ((log (exp x - 1) + c * x) - (log (exp y - 1) + c * y)))
    (hD : 0 < D) (hd : ∀ j, L j j = 0)
    (hp : ∀ j k, j ≠ k → L j k + L k j = D) (hc : cost D L ≤ c)
    (T : (J → ℝ) → (J → ℝ)) (ht : Continuous T) (hr : ∀ u, Responds D c u (T u)) :
    ∃! h, T (input D c L h) = h := by
  let F := fun h => T (input D c L h)
  have hmem (h : J → ℝ) : F h ∈ simplex D :=
    ⟨fun j => ((hr _).1 j).le, (hr _).2.1⟩
  have hF : Continuous F := ht.comp (continuous_input D c L)
  have hcont : Continuous (fun h => energy (F h - h)) :=
    continuous_energy.comp (hF.sub continuous_id)
  have dec : ∀ h ∈ simplex D, ∀ g ∈ simplex D,
      h ≠ g → energy (F h - F g) < energy (h - g) := by
    intro h hh g hg
    exact step_strict monotone_dot hD hd hp hc (hh.2.trans hg.2.symm) (hr _) (hr _)
  obtain ⟨h, ⟨_, he⟩, hu⟩ := existsUnique_fixed_on_compact
    (F := F) (loss := fun x y => energy (x - y)) (compact_simplex D) ⟨F 0, hmem 0⟩
    (fun g _ => hmem g) hcont.continuousOn dec
  refine ⟨h, he, ?_⟩
  intro g hg
  have hgm : g ∈ simplex D := by
    change F g = g at hg
    exact hg ▸ hmem g
  exact hu g ⟨hgm, hg⟩

/-- Exact equivalence with (10) for arbitrary c. Positivity justifies
taking logarithms. Exponentiation recovers the common value exp C. -/
theorem balance_iff_responds (D c : ℝ) (L : J → J → ℝ) (h : J → ℝ) :
    ((∀ j, 0 < h j) ∧ (∑ k, h k) = D ∧
      ∃ c' : ℝ, ∀ j, (exp (h j) - 1) * exp (∑ k, h k / D * L j k) = c') ↔
    Responds D c (input D c L h) h := by
  constructor
  · rintro ⟨hh, hm, c', hc'⟩
    refine ⟨hh, hm, log c', ?_⟩
    intro j
    have hpos := sub_pos.mpr (one_lt_exp_iff.mpr (hh j))
    have hlog := congrArg log (hc' j)
    rw [log_mul hpos.ne' (exp_pos _).ne', log_exp] at hlog
    change log (exp (h j) - 1) + row D L h j = log c' at hlog
    rw [← hlog]
    unfold input
    ring
  · rintro ⟨hh, hm, C, hC⟩
    refine ⟨hh, hm, exp C, ?_⟩
    intro j
    have hpos := sub_pos.mpr (one_lt_exp_iff.mpr (hh j))
    have he : log (exp (h j) - 1) + row D L h j = C := by
      have hj := hC j
      unfold input at hj
      linarith only [hj]
    have hval := congrArg exp he
    rw [exp_add, exp_log hpos] at hval
    exact hval

/-- Uniqueness for (10) needs the scalar inequality alone, without an
existence or continuity hypothesis for the response map. -/
theorem balance_unique
    (monotone_dot : ∀ (c x y : ℝ), 0 ≤ c → 0 < x → 0 < y →
      (1 + c) * (x - y) ^ 2 ≤
        (x - y) * ((log (exp x - 1) + c * x) - (log (exp y - 1) + c * y)))
    (hD : 0 < D) (hd : ∀ j, L j j = 0)
    (hp : ∀ j k, j ≠ k → L j k + L k j = D) {h g : J → ℝ}
    (hh : (∀ j, 0 < h j) ∧ (∑ k, h k) = D ∧
      ∃ c' : ℝ, ∀ j, (exp (h j) - 1) * exp (∑ k, h k / D * L j k) = c')
    (hg : (∀ j, 0 < g j) ∧ (∑ k, g k) = D ∧
      ∃ c' : ℝ, ∀ j, (exp (g j) - 1) * exp (∑ k, g k / D * L j k) = c') :
    h = g := by
  have hx := (balance_iff_responds D (cost D L) L h).mp hh
  have hy := (balance_iff_responds D (cost D L) L g).mp hg
  by_contra hne
  exact (lt_irrefl _) (step_strict monotone_dot hD hd hp le_rfl
    (hh.2.1.trans hg.2.1.symm) hx hy hne)

/-- Existence in Lemma 5, conditional on the two analytic interfaces. -/
theorem exists_balance {J : Type*} [Fintype J] [Nonempty J]
    (response : ∀ (D c : ℝ), 0 < D → 0 ≤ c →
      ∃ T : (J → ℝ) → (J → ℝ), Continuous T ∧
        ∀ u, (∀ j, 0 < T u j) ∧ (∑ j, T u j) = D ∧
          ∃ C : ℝ, ∀ j, log (exp (T u j) - 1) + c * T u j = C + u j)
    (monotone_dot : ∀ (c x y : ℝ), 0 ≤ c → 0 < x → 0 < y →
      (1 + c) * (x - y) ^ 2 ≤
        (x - y) * ((log (exp x - 1) + c * x) - (log (exp y - 1) + c * y)))
    (D : ℝ) (L : J → J → ℝ) (hD : 0 < D)
    (hd : ∀ j, L j j = 0) (hp : ∀ j k, j ≠ k → L j k + L k j = D) :
    ∃ h : J → ℝ, (∀ j, 0 < h j) ∧ (∑ k, h k) = D ∧
      ∃ c' : ℝ, ∀ j, (exp (h j) - 1) * exp (∑ k, h k / D * L j k) = c' := by
  obtain ⟨T, ht, hr⟩ := response D (cost D L) hD (cost_nonneg D L)
  obtain ⟨h, hfix, _⟩ := existsUnique_step_fixed monotone_dot hD hd hp le_rfl T ht hr
  refine ⟨h, (balance_iff_responds D (cost D L) L h).mpr ?_⟩
  have hs := hr (input D (cost D L) L h)
  rw [hfix] at hs
  exact hs

/-- Existence and uniqueness of the vector in (10). The existential
common value c' belongs inside the predicate that defines the vector. -/
theorem existsUnique_balance {J : Type*} [Fintype J] [Nonempty J]
    (response : ∀ (D c : ℝ), 0 < D → 0 ≤ c →
      ∃ T : (J → ℝ) → (J → ℝ), Continuous T ∧
        ∀ u, (∀ j, 0 < T u j) ∧ (∑ j, T u j) = D ∧
          ∃ C : ℝ, ∀ j, log (exp (T u j) - 1) + c * T u j = C + u j)
    (monotone_dot : ∀ (c x y : ℝ), 0 ≤ c → 0 < x → 0 < y →
      (1 + c) * (x - y) ^ 2 ≤
        (x - y) * ((log (exp x - 1) + c * x) - (log (exp y - 1) + c * y)))
    (D : ℝ) (L : J → J → ℝ) (hD : 0 < D)
    (hd : ∀ j, L j j = 0) (hp : ∀ j k, j ≠ k → L j k + L k j = D) :
    ∃! h : J → ℝ, (∀ j, 0 < h j) ∧ (∑ k, h k) = D ∧
      ∃ c' : ℝ, ∀ j, (exp (h j) - 1) * exp (∑ k, h k / D * L j k) = c' := by
  obtain ⟨h, hh⟩ := exists_balance response monotone_dot D L hD hd hp
  exact ⟨h, hh, fun _ hg => balance_unique monotone_dot hD hd hp hg hh⟩

end BalanceFix
end

#print axioms BalanceFix.row_dot_zero_sum
#print axioms BalanceFix.input_energy_le
#print axioms BalanceFix.response_energy_le
#print axioms BalanceFix.response_unique
#print axioms BalanceFix.step_energy_le
#print axioms BalanceFix.step_strict
#print axioms BalanceFix.existsUnique_fixed_on_compact
#print axioms BalanceFix.existsUnique_step_fixed
#print axioms BalanceFix.balance_iff_responds
#print axioms BalanceFix.balance_unique
#print axioms BalanceFix.exists_balance
#print axioms BalanceFix.existsUnique_balance
