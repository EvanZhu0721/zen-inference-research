import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exit demands on a finite sign cube

The exit law and the odds formula for reaching a goal before zero are inputs.
Demand is defined by inverting the exit law after dividing by success. We
compute its closed form, sum over the entire cube, and bound the allocation
at each observed vector. No stopping-time or transport lemma is used.
-/

noncomputable section
open Finset

namespace ExitDemand

/-- One site of a boundary. The unit of height is one signed reply. -/
structure Site where
  ell : ℝ
  h : ℕ
  ell_pos : 0 < ell
  h_pos : 0 < h

namespace Site

variable (x : Site) (k : ℕ) (b a u : Bool)

/-- Attenuation at a goal, including the goal zero. -/
def s : ℝ := Real.exp (-(x.ell * k))
def r : ℝ := x.s x.h

theorem s_pos : 0 < x.s k := Real.exp_pos _

@[simp] theorem s_zero : x.s 0 = 1 := by simp [s]

theorem s_strictAnti : StrictAnti x.s := by
  intro j k hjk
  exact Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left
    (Nat.cast_lt.mpr hjk) x.ell_pos))

theorem s_le_one : x.s k ≤ 1 := by
  simpa only [s_zero] using x.s_strictAnti.antitone (Nat.zero_le k)

theorem r_pos : 0 < x.r := x.s_pos _

theorem r_lt_one : x.r < 1 := by
  simpa only [s_zero] using x.s_strictAnti x.h_pos

theorem denom_pos : 0 < 1 - x.r := sub_pos.mpr x.r_lt_one
theorem normalizer_pos : 0 < 1 + x.r := add_pos zero_lt_one x.r_pos

theorem finished (hk : k ≤ x.h) : x.r ≤ x.s k :=
  x.s_strictAnti.antitone hk

theorem deep (hk : x.h < k) : x.s k < x.r :=
  x.s_strictAnti hk

/-- Input sign a, observed exit sign u. -/
def H : ℝ := (if a = u then 1 else x.r) / (1 + x.r)

/-- A column with preferred sign b pays the attenuation only at disagreement. -/
def K : ℝ := if a = b then 1 else x.s k

/-- The stipulated hit-before-zero formula in odds coordinates.
Under disagreement the odds are reciprocal. Finished sites make no test. -/
def p : ℝ :=
  if k ≤ x.h then 1
  else if a = b then (1 - x.r) / (1 - x.s k)
  else (1 - x.r⁻¹) / (1 - (x.s k)⁻¹)

theorem p_finished (hk : k ≤ x.h) : x.p k b a = 1 := if_pos hk

theorem p_aligned (hk : x.h < k) :
    x.p k b b = (1 - x.r) / (1 - x.s k) := by
  simp [p, hk.not_le]

theorem p_opposed (hk : x.h < k) (hne : a ≠ b) :
    x.p k b a = (x.s k / x.r) * ((1 - x.r) / (1 - x.s k)) := by
  have hs := (x.s_pos k).ne'
  have hr := x.r_pos.ne'
  have hd := (sub_pos.mpr ((x.deep k hk).trans x.r_lt_one)).ne'
  have hm : x.s k - 1 ≠ 0 := sub_ne_zero.mpr ((x.deep k hk).trans x.r_lt_one).ne
  simp only [p, hk.not_le, hne, if_false]
  field_simp
  ring

theorem p_bounds : 0 < x.p k b a ∧ x.p k b a ≤ 1 := by
  rcases le_or_gt k x.h with hk | hk
  · rw [x.p_finished k b a hk]
    exact ⟨zero_lt_one, le_rfl⟩
  have hd := sub_pos.mpr ((x.deep k hk).trans x.r_lt_one)
  have hp := div_pos x.denom_pos hd
  have hle := (div_le_one hd).mpr (sub_le_sub_left (x.deep k hk).le 1)
  by_cases hab : a = b
  · subst a
    rw [x.p_aligned k b hk]
    exact ⟨hp, hle⟩
  rw [x.p_opposed k b a hk hab]
  exact ⟨mul_pos (div_pos (x.s_pos k) x.r_pos) hp,
    (mul_le_of_le_one_left hp.le ((div_le_one x.r_pos).mpr (x.deep k hk).le)).trans hle⟩

/-- Shift the interval [-h,h] to [0,h+h] and orient its top toward u.
The same odds formula that defines p then gives precisely the exit channel. -/
theorem H_as_hit : x.H a u = x.p (x.h + x.h) u a := by
  have hk : x.h < x.h + x.h := lt_add_of_pos_right _ x.h_pos
  have hs : x.s (x.h + x.h) = x.r * x.r := by
    simp only [r, s, Nat.cast_add, mul_add, neg_add, Real.exp_add]
  have hd : 1 - x.r * x.r ≠ 0 := by
    rw [← hs]
    exact (sub_pos.mpr ((x.deep _ hk).trans x.r_lt_one)).ne'
  have hp := x.normalizer_pos.ne'
  by_cases ha : a = u
  · subst a
    rw [H, if_pos rfl, x.p_aligned _ u hk, hs]
    field_simp
    ring
  rw [H, if_neg ha, x.p_opposed _ u a hk ha, hs, mul_div_cancel_right₀ _ x.r_pos.ne']
  field_simp
  ring

theorem H_pos : 0 < x.H a u := by
  unfold H
  exact div_pos (by split <;> first | exact zero_lt_one | exact x.r_pos) x.normalizer_pos

theorem H_sum : ∑ v : Bool, x.H a v = 1 := by
  have hp := x.normalizer_pos.ne'
  cases a <;> simp [Fintype.sum_bool, H] <;> field_simp
  ring

/-- Signed inverse of the two-by-two exit channel. -/
def unmix (f : Bool → ℝ) : ℝ := (f u - x.r * f (!u)) / (1 - x.r)

theorem mix_unmix (f : Bool → ℝ) :
    ∑ v : Bool, x.H a v * x.unmix v f = f a := by
  have hp := x.normalizer_pos.ne'
  have hm := x.denom_pos.ne'
  cases a <;> simp [Fintype.sum_bool, H, unmix] <;> field_simp <;> ring

/-- The unknown demand must mix to K/p. Its value is obtained by inversion. -/
def g : ℝ := x.unmix u (fun t => x.K k b t / x.p k b t)

theorem site_law :
    ∑ v : Bool, x.H a v * x.g k b v * x.p k b a = x.K k b a := by
  unfold g
  rw [← sum_mul, x.mix_unmix a, div_mul_cancel₀ _ (x.p_bounds k b a).1.ne']

/-- When the goal is deep, K/p is proportional to just the b column of H. -/
theorem deep_ratio (hk : x.h < k) :
    x.K k b a / x.p k b a =
      (if a = b then 1 else x.r) * ((1 - x.s k) / (1 - x.r)) := by
  have hs := (x.s_pos k).ne'
  have hm := x.denom_pos.ne'
  by_cases hab : a = b
  · subst a
    simp [K, x.p_aligned k b hk, one_div]
  rw [x.p_opposed k b a hk hab]
  simp only [K, hab, if_false]
  field_simp
  ring

theorem g_match :
    x.g k b b = if k ≤ x.h then (1 - x.r * x.s k) / (1 - x.r)
      else (1 + x.r) * (1 - x.s k) / (1 - x.r) := by
  unfold g unmix
  rcases le_or_gt k x.h with hk | hk
  · simp [K, hk, x.p_finished k b _ hk]
  simp [hk.not_le, x.deep_ratio k b _ hk]
  have hm := x.denom_pos.ne'
  field_simp
  ring

theorem g_mismatch (hne : u ≠ b) :
    x.g k b u = max (x.s k - x.r) 0 / (1 - x.r) := by
  rw [Bool.eq_not_of_ne hne]
  unfold g unmix
  rcases le_or_gt k x.h with hk | hk
  · rw [max_eq_left (sub_nonneg.mpr (x.finished k hk))]
    simp [K, x.p_finished k b _ hk]
  rw [max_eq_right (sub_nonpos.mpr (x.deep k hk).le)]
  simp [x.deep_ratio k b _ hk]

theorem deep_mismatch (hk : x.h < k) (hne : u ≠ b) : x.g k b u = 0 := by
  rw [x.g_mismatch k b u hne, max_eq_right (sub_nonpos.mpr (x.deep k hk).le), zero_div]

theorem g_zero_goal : x.g 0 b u = 1 := by
  by_cases hu : u = b
  · subst u
    rw [x.g_match, if_pos (Nat.zero_le _), s_zero, mul_one, div_self x.denom_pos.ne']
  rw [x.g_mismatch 0 b u hu, s_zero, max_eq_left x.denom_pos.le, div_self x.denom_pos.ne']

theorem K_zero_goal : x.K 0 b a = 1 := by simp [K]

theorem g_match_pos : 0 < x.g k b b := by
  rw [x.g_match]
  split
  · exact div_pos (sub_pos.mpr
      ((mul_le_of_le_one_right x.r_pos.le (x.s_le_one k)).trans_lt x.r_lt_one)) x.denom_pos
  · rename_i hk
    exact div_pos (mul_pos x.normalizer_pos (sub_pos.mpr
      ((x.deep k (lt_of_not_ge hk)).trans x.r_lt_one))) x.denom_pos

theorem g_nonneg : 0 ≤ x.g k b u := by
  by_cases hu : u = b
  · subst u
    exact (x.g_match_pos k b).le
  rw [x.g_mismatch k b u hu]
  exact div_nonneg (le_max_right _ _) x.denom_pos.le

/-- At equality the goal is finished, but the wrong sign still has zero demand. -/
theorem g_pos_iff : 0 < x.g k b u ↔ x.h ≤ k → u = b := by
  by_cases hu : u = b
  · subst u
    exact iff_of_true (x.g_match_pos k b) (fun _ => rfl)
  rw [x.g_mismatch k b u hu]
  rcases lt_or_ge k x.h with hk | hk
  · exact iff_of_true (div_pos (lt_of_lt_of_le (sub_pos.mpr
      (show x.r < x.s k from x.s_strictAnti hk)) (le_max_left _ _)) x.denom_pos)
      (fun h => (hk.not_le h).elim)
  have hs : x.s k ≤ x.r := x.s_strictAnti.antitone hk
  rw [max_eq_right (sub_nonpos.mpr hs), zero_div]
  exact iff_of_false (lt_irrefl _) (fun f => hu (f hk))

/-- Fraction of demand used at this site in the universal schedule. -/
def q : ℝ := (1 - x.r) / (1 + x.r)

theorem q_pos : 0 < x.q := div_pos x.denom_pos x.normalizer_pos

theorem q_lt_one : x.q < 1 :=
  (div_lt_one x.normalizer_pos).mpr (by linarith [x.r_pos])

/-- Decreasing r suffices, even if the sites have different log odds. -/
theorem q_mono (y : Site) (hr : y.r ≤ x.r) : x.q ≤ y.q := by
  rw [q, q, div_le_div_iff x.normalizer_pos y.normalizer_pos]
  linarith

theorem r_mono (y : Site) (he : x.ell = y.ell) (hh : x.h ≤ y.h) : y.r ≤ x.r := by
  have hs : y.s y.h = x.s y.h := by simp only [s, he]
  exact hs.le.trans (x.s_strictAnti.antitone hh)

/-- The mismatch bound even holds for unfinished sites, where g vanishes. -/
theorem g_mismatch_le (hne : u ≠ b) : x.g k b u ≤ x.s k := by
  rw [x.g_mismatch k b u hne, div_le_iff x.denom_pos]
  apply max_le
  · linarith [mul_le_of_le_one_left x.r_pos.le (x.s_le_one k)]
  · exact mul_nonneg (x.s_pos k).le x.denom_pos.le

theorem q_mul_g_le : x.q * x.g k b u ≤ x.K k b u := by
  by_cases hu : u = b
  · subst u
    rw [K, if_pos rfl, x.g_match, q]
    have hm := x.denom_pos.ne'
    split
    · rw [div_mul_div_comm, div_le_one (mul_pos x.normalizer_pos x.denom_pos)]
      rw [mul_comm (1 + x.r)]
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ (mul_nonneg x.r_pos.le (x.s_pos k).le)).trans
          (le_add_of_nonneg_right x.r_pos.le)) x.denom_pos.le
    · have hp := x.normalizer_pos.ne'
      have he : (1 - x.r) / (1 + x.r) * ((1 + x.r) * (1 - x.s k) / (1 - x.r)) =
          1 - x.s k := by
        field_simp
        ring
      rw [he]
      exact sub_le_self _ (x.s_pos k).le
  rw [K, if_neg hu]
  exact (mul_le_of_le_one_left (x.g_nonneg k b u) x.q_lt_one.le).trans
    (x.g_mismatch_le k b u hu)

theorem g_le : x.g k b u ≤ (1 + x.r) / (1 - x.r) * x.K k b u := by
  rw [div_mul_eq_mul_div, le_div_iff x.denom_pos]
  have hq := x.q_mul_g_le k b u
  rw [q, div_mul_eq_mul_div, div_le_iff x.normalizer_pos] at hq
  simpa only [mul_comm] using hq

/-- A signed kernel for recovering a function of exit signs from all input rows. -/
def D (v t : Bool) : ℝ := (if v = t then 1 else -x.r) / (1 - x.r)

theorem inverse_entry (v : Bool) :
    ∑ t : Bool, x.D u t * x.H t v = if u = v then 1 else 0 := by
  have hp := x.normalizer_pos.ne'
  have hm := x.denom_pos.ne'
  cases u <;> cases v <;> simp [Fintype.sum_bool, D, H] <;> field_simp <;> ring

end Site

/-- One column. No distributional assumption is made on its signs or goals. -/
structure Column (ι : Type*) where
  weight : ℝ
  nonneg : 0 ≤ weight
  b : ι → Bool
  k : ι → ℕ

variable {ι : Type*} [Fintype ι]

/-- Product exit channel on all sign vectors. -/
def H (x : ι → Site) (a U : ι → Bool) : ℝ := ∏ i, (x i).H (a i) (U i)

def M (x : ι → Site) (c : Column ι) (a : ι → Bool) : ℝ :=
  c.weight * ∏ i, (x i).K (c.k i) (c.b i) (a i)

def G (x : ι → Site) (c : Column ι) (U : ι → Bool) : ℝ :=
  c.weight * ∏ i, (x i).g (c.k i) (c.b i) (U i)

/-- Success conditional on a reservation on an eligible vector. -/
def P (x : ι → Site) (c : Column ι) (a : ι → Bool) : ℝ :=
  ∏ i, (x i).p (c.k i) (c.b i) (a i)

variable (x : ι → Site) (c : Column ι) (a U : ι → Bool)

theorem P_bounds : 0 < P x c a ∧ P x c a ≤ 1 :=
  ⟨prod_pos (fun i _ => ((x i).p_bounds _ _ _).1),
    prod_le_one (fun i _ => ((x i).p_bounds _ _ _).1.le)
      (fun i _ => ((x i).p_bounds _ _ _).2)⟩

theorem P_finished (hc : ∀ i, c.k i ≤ (x i).h) : P x c a = 1 :=
  prod_eq_one (fun i _ => (x i).p_finished _ _ _ (hc i))

theorem G_nonneg : 0 ≤ G x c U :=
  mul_nonneg c.nonneg (prod_nonneg (fun i _ => (x i).g_nonneg _ _ _))

/-- A tie also forces agreement if the demand is positive. -/
theorem G_pos_iff :
    0 < G x c U ↔ 0 < c.weight ∧ ∀ i, (x i).h ≤ c.k i → U i = c.b i := by
  constructor
  · intro hg
    constructor
    · apply lt_of_le_of_ne c.nonneg
      intro hw
      simp [G, ← hw] at hg
    intro i hi
    by_contra hne
    have hzero : (x i).g (c.k i) (c.b i) (U i) = 0 := by
      apply le_antisymm _ ((x i).g_nonneg _ _ _)
      exact le_of_not_gt (fun hp => hne (((x i).g_pos_iff _ _ _).mp hp hi))
    unfold G at hg
    rw [prod_eq_zero (mem_univ i) hzero, mul_zero] at hg
    exact lt_irrefl _ hg
  · rintro ⟨hw, hu⟩
    exact mul_pos hw (prod_pos (fun i _ => ((x i).g_pos_iff _ _ _).mpr (hu i)))

theorem G_ineligible
    (hbad : ¬ ∀ i, (x i).h < c.k i → U i = c.b i) : G x c U = 0 := by
  apply le_antisymm _ (G_nonneg x c U)
  exact le_of_not_gt (fun hg => hbad (fun i h => ((G_pos_iff x c U).mp hg).2 i h.le))

section Cube

variable [DecidableEq ι]

/-- Distribute a product of two-term sums over the actual function space. -/
theorem cube_sum (f : ι → Bool → ℝ) :
    ∑ U : ι → Bool, ∏ i, f i (U i) = ∏ i, ∑ t : Bool, f i t := by
  simpa only [Fintype.piFinset_univ] using sum_prod_piFinset univ f

theorem H_sum : ∑ V : ι → Bool, H x a V = 1 := by
  unfold H
  rw [cube_sum (fun i v => (x i).H (a i) v)]
  exact prod_eq_one (fun i _ => (x i).H_sum _)

/-- Equation (4), with the success factor inside the sum. -/
theorem exit_demand :
    ∑ V : ι → Bool, H x a V * G x c V * P x c a = M x c a := by
  let f (i : ι) (v : Bool) :=
    (x i).H (a i) v * (x i).g (c.k i) (c.b i) v * (x i).p (c.k i) (c.b i) (a i)
  calc
    _ = c.weight * ∑ V : ι → Bool, ∏ i, f i (V i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro V _
      simp only [f, H, G, P, prod_mul_distrib]
      ring
    _ = M x c a := by
      rw [cube_sum f]
      exact congrArg (c.weight * ·) (prod_congr rfl (fun i _ => (x i).site_law _ _ _))

/-- The constant-in-V expression P is never needed for an ineligible reservation. -/
theorem eligible_exit_demand :
    ∑ V ∈ univ.filter (fun V : ι → Bool => ∀ i, (x i).h < c.k i → V i = c.b i),
      H x a V * G x c V * P x c a = M x c a := by
  refine Eq.trans ?_ (exit_demand x c a)
  apply sum_subset (filter_subset _ _)
  intro V hV hn
  have hbad : ¬ ∀ i, (x i).h < c.k i → V i = c.b i :=
    fun h => hn (mem_filter.mpr ⟨hV, h⟩)
  rw [G_ineligible x c V hbad, mul_zero, zero_mul]

/-- The contribution of a fixed fraction of this one column at a single boundary. -/
theorem scaled_exit_demand (z : ℝ) :
    P x c a * (∑ V : ι → Bool, H x a V * (z * G x c V)) = z * M x c a := by
  rw [← exit_demand x c a, mul_sum, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

end Cube

section Inversion

variable [DecidableEq ι]

/-- Product of signed inverse entries. -/
def D (x : ι → Site) (U a : ι → Bool) : ℝ := ∏ i, (x i).D (U i) (a i)

theorem inverse_entry (V : ι → Bool) :
    ∑ t : ι → Bool, D x U t * H x t V = if U = V then 1 else 0 := by
  simp only [D, H, ← prod_mul_distrib]
  rw [cube_sum (fun i t => (x i).D (U i) t * (x i).H t (V i))]
  simp only [Site.inverse_entry]
  by_cases huv : U = V
  · subst V
    simp
  rw [if_neg huv]
  have hne : ∃ i, U i ≠ V i := by
    by_contra h
    exact huv (funext (fun i => Classical.byContradiction (fun hn => h ⟨i, hn⟩)))
  obtain ⟨i, hi⟩ := hne
  exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Recover arbitrary real coefficients, including coefficients above capacity. -/
theorem recover (F : (ι → Bool) → ℝ) :
    ∑ t : ι → Bool, D x U t * (∑ V : ι → Bool, H x t V * F V) = F U := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, inverse_entry]
  simp

/-- No other demand on the cube could have the same success mass on every input. -/
theorem demand_unique (F : (ι → Bool) → ℝ)
    (hf : ∀ t, ∑ V : ι → Bool, H x t V * F V * P x c t = M x c t) : F = G x c := by
  funext V
  rw [← recover x V F, ← recover x V (G x c)]
  apply sum_congr rfl
  intro t _
  apply congrArg (D x V t * ·)
  apply mul_right_cancel₀ (P_bounds x c t).1.ne'
  rw [sum_mul, sum_mul, hf, exit_demand]

/-- The terminal override q = 1 uses all rows of the representation. -/
theorem terminal_capacity {C : Type*} [Fintype C] (cols : C → Column ι)
    (mass : ∀ t, ∑ j, M x (cols j) t = 1)
    (done : ∀ j i, (cols j).k i ≤ (x i).h) :
    ∑ j, G x (cols j) U = 1 := by
  let F (V : ι → Bool) := ∑ j, G x (cols j) V
  have hrow (t : ι → Bool) : ∑ V, H x t V * F V = 1 := by
    simp only [F, mul_sum]
    rw [sum_comm, ← mass t]
    apply sum_congr rfl
    intro j _
    simpa only [P_finished x (cols j) t (done j), mul_one] using exit_demand x (cols j) t
  change F U = (fun _ : ι → Bool => (1 : ℝ)) U
  rw [← recover x U F, ← recover x U (fun _ => 1)]
  simp only [hrow, mul_one, H_sum]

end Inversion

section Capacity

/-- The set of positive goals, independent of every threshold. -/
def support (c : Column ι) : Finset ι := univ.filter fun i => 0 < c.k i

def Q (x : ι → Site) : ℝ := ∏ i, (x i).q

def Qsupport (x : ι → Site) (c : Column ι) : ℝ := ∏ i ∈ support c, (x i).q

theorem Q_pos : 0 < Q x := prod_pos fun i _ => (x i).q_pos

theorem Q_le_Qsupport : Q x ≤ Qsupport x c := by
  rw [Qsupport, support, prod_filter]
  apply prod_le_prod (fun i _ => (x i).q_pos.le)
  intro i _
  split
  · exact le_rfl
  · exact (x i).q_lt_one.le

theorem Qsupport_le_one : Qsupport x c ≤ 1 :=
  prod_le_one (fun i _ => (x i).q_pos.le) (fun i _ => (x i).q_lt_one.le)

theorem Qsupport_common (y : Site) :
    Qsupport (fun _ => y) c = y.q ^ (support c).card := prod_const _

theorem Qsupport_zero (hc : ∀ i, c.k i = 0) : Qsupport x c = 1 := by
  simp [Qsupport, support, hc]

/-- A column with no positive goals has no dependence on any observed sign. -/
theorem zero_column (hc : ∀ i, c.k i = 0) :
    G x c U = c.weight ∧ P x c a = 1 ∧ M x c a = c.weight := by
  simp [G, P, M, hc, Site.g_zero_goal, Site.K_zero_goal, Site.p]

theorem q_product_mono (y : ι → Site) (S : Finset ι)
    (he : ∀ i, (x i).ell = (y i).ell) (hh : ∀ i, (x i).h ≤ (y i).h) :
    ∏ i ∈ S, (x i).q ≤ ∏ i ∈ S, (y i).q :=
  prod_le_prod (fun i _ => (x i).q_pos.le)
    (fun i _ => (x i).q_mono (y i) ((x i).r_mono (y i) (he i) (hh i)))

theorem Q_mono (y : ι → Site)
    (he : ∀ i, (x i).ell = (y i).ell) (hh : ∀ i, (x i).h ≤ (y i).h) :
    Q x ≤ Q y := q_product_mono x y univ he hh

theorem Qsupport_mono (y : ι → Site)
    (he : ∀ i, (x i).ell = (y i).ell) (hh : ∀ i, (x i).h ≤ (y i).h) :
    Qsupport x c ≤ Qsupport y c := q_product_mono x y (support c) he hh

/-- The comparison row for M is the observed vector U itself. -/
theorem support_term : Qsupport x c * G x c U ≤ M x c U := by
  unfold Qsupport G M support
  rw [prod_filter, mul_left_comm, ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ c.nonneg
  apply prod_le_prod
  · intro i _
    apply mul_nonneg _ ((x i).g_nonneg _ _ _)
    split
    · exact (x i).q_pos.le
    · exact zero_le_one
  intro i _
  by_cases hi : 0 < c.k i
  · rw [if_pos hi]
    exact (x i).q_mul_g_le _ _ _
  rw [if_neg hi, Nat.eq_zero_of_not_pos hi, Site.g_zero_goal, Site.K_zero_goal, one_mul]

theorem universal_term : Q x * G x c U ≤ M x c U :=
  (mul_le_mul_of_nonneg_right (Q_le_Qsupport x c) (G_nonneg x c U)).trans
    (support_term x c U)

variable {C : Type*} [Fintype C] (cols : C → Column ι)

/-- Even a subnormalized family fits. Only the mass bound at U is needed. -/
theorem support_capacity (mass : ∑ j, M x (cols j) U ≤ 1) :
    ∑ j, Qsupport x (cols j) * G x (cols j) U ≤ 1 :=
  (sum_le_sum (fun j _ => support_term x (cols j) U)).trans mass

theorem universal_capacity (mass : ∑ j, M x (cols j) U ≤ 1) :
    ∑ j, Q x * G x (cols j) U ≤ 1 :=
  (sum_le_sum (fun j _ => universal_term x (cols j) U)).trans mass

/-- An allocation also has the correct sign and stays below demand. -/
theorem allocation_bounds {z : ℝ} (hz : Q x ≤ z) (hz' : z ≤ Qsupport x c) :
    0 ≤ z * G x c U ∧ z * G x c U ≤ G x c U :=
  ⟨mul_nonneg ((Q_pos x).le.trans hz) (G_nonneg x c U),
   mul_le_of_le_one_left (G_nonneg x c U) (hz'.trans (Qsupport_le_one x c))⟩

end Capacity

/-- Deleting zero goals loses no factor from any of the three column functions.
The exit channel H itself is still defined on the entire cube. -/
theorem trim_zero_goals :
    G x c U = c.weight * ∏ i ∈ support c, (x i).g (c.k i) (c.b i) (U i) ∧
    P x c a = ∏ i ∈ support c, (x i).p (c.k i) (c.b i) (a i) ∧
    M x c a = c.weight * ∏ i ∈ support c, (x i).K (c.k i) (c.b i) (a i) := by
  have trim (f : ι → ℝ) (hf : ∀ i, c.k i = 0 → f i = 1) :
      ∏ i, f i = ∏ i ∈ support c, f i := by
    rw [support, prod_filter]
    apply prod_congr rfl
    intro i _
    split
    · rfl
    · rename_i hi
      exact hf i (Nat.eq_zero_of_not_pos hi)
  unfold G P M
  refine ⟨congrArg (c.weight * ·) (trim _ ?_), trim _ ?_, congrArg (c.weight * ·) (trim _ ?_)⟩
  · intro i hi
    rw [hi, Site.g_zero_goal]
  · intro i hi
    rw [hi, Site.p_finished _ _ _ _ (Nat.zero_le _)]
  · intro i hi
    rw [hi, Site.K_zero_goal]

namespace Site

/-- A normalized one-site representation with two opposite columns. -/
def pair (y : Site) (k : ℕ) (b : Bool) : Column Unit where
  weight := 1 / (1 + y.s k)
  nonneg := (div_pos zero_lt_one (add_pos zero_lt_one (y.s_pos k))).le
  b := fun _ => b
  k := fun _ => k

variable (y : Site) (k : ℕ)

theorem pair_mass (a : Unit → Bool) :
    ∑ b : Bool, ExitDemand.M (fun _ => y) (y.pair k b) a = 1 := by
  have hd := (add_pos zero_lt_one (y.s_pos k)).ne'
  simp only [M, pair, Fintype.sum_bool, Fintype.prod_unique, K]
  cases a default <;> simp <;> field_simp
  ring

/-- Full unscaled demand can exceed capacity on every exit vector despite
normalization at every input. Both column goals are strictly deeper than h. -/
theorem pair_over_capacity (hk : y.h < k) (U : Unit → Bool) :
    1 < ∑ b : Bool, ExitDemand.G (fun _ => y) (y.pair k b) U := by
  have only_match : ∑ b : Bool, ExitDemand.G (fun _ => y) (y.pair k b) U =
      1 / (1 + y.s k) * y.g k (U default) (U default) := by
    rw [sum_eq_single (U default)]
    · simp only [G, pair, Fintype.prod_unique]
    · intro b _ hne
      simp only [G, pair, Fintype.prod_unique, y.deep_mismatch k b _ hk (Ne.symm hne), mul_zero]
    · simp
  rw [only_match, y.g_match, if_neg hk.not_le, div_mul_div_comm,
    lt_div_iff (mul_pos (add_pos zero_lt_one (y.s_pos k)) y.denom_pos)]
  linarith [y.deep k hk]

/-- The terminal fit does not mean that the unscaled pointwise comparison holds. -/
theorem tie_match (b : Bool) : y.K y.h b b < y.g y.h b b := by
  rw [K, if_pos rfl, y.g_match, if_pos le_rfl, lt_div_iff y.denom_pos]
  change 1 * (1 - y.r) < 1 - y.r * y.r
  linarith [mul_pos y.r_pos y.denom_pos]

end Site
end ExitDemand

-- Kernel dependency audit for the main claims and counterexamples.
#print axioms ExitDemand.Site.p_aligned
#print axioms ExitDemand.Site.p_opposed
#print axioms ExitDemand.Site.p_bounds
#print axioms ExitDemand.Site.H_as_hit
#print axioms ExitDemand.Site.site_law
#print axioms ExitDemand.Site.g_match
#print axioms ExitDemand.Site.g_mismatch
#print axioms ExitDemand.Site.g_zero_goal
#print axioms ExitDemand.Site.g_pos_iff
#print axioms ExitDemand.Site.g_mismatch_le
#print axioms ExitDemand.Site.g_le
#print axioms ExitDemand.Site.q_mul_g_le
#print axioms ExitDemand.H_sum
#print axioms ExitDemand.G_pos_iff
#print axioms ExitDemand.exit_demand
#print axioms ExitDemand.eligible_exit_demand
#print axioms ExitDemand.scaled_exit_demand
#print axioms ExitDemand.demand_unique
#print axioms ExitDemand.terminal_capacity
#print axioms ExitDemand.Q_le_Qsupport
#print axioms ExitDemand.Qsupport_common
#print axioms ExitDemand.Qsupport_zero
#print axioms ExitDemand.Q_mono
#print axioms ExitDemand.Qsupport_mono
#print axioms ExitDemand.support_term
#print axioms ExitDemand.universal_term
#print axioms ExitDemand.support_capacity
#print axioms ExitDemand.universal_capacity
#print axioms ExitDemand.trim_zero_goals
#print axioms ExitDemand.Site.pair_mass
#print axioms ExitDemand.Site.pair_over_capacity
#print axioms ExitDemand.Site.tie_match
