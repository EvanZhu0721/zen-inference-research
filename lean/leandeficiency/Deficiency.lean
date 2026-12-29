import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite one-sided deficiency and normalized feedback prices

Notation follows the comparison report, §§3.3–3.4 and §4.1. No external
modules from the monograph are required. Main statements and the direction
of the simulation are listed in the accompanying report.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Deficiency

/-! The state, report, and action types are arbitrary finite types. Rows are
probability distributions. The direction W → V means simulating V from W. -/

variable {S X Y A B I : Type}

section Extrema
variable [Fintype I] [Nonempty I]

def low (f : I → ℝ) := Finset.univ.inf' univ_nonempty f
def high (f : I → ℝ) := Finset.univ.sup' univ_nonempty f

theorem low_le (f : I → ℝ) (i : I) : low f ≤ f i := inf'_le f (mem_univ i)
theorem le_high (f : I → ℝ) (i : I) : f i ≤ high f := le_sup' f (mem_univ i)

theorem low_eq (f : I → ℝ) : ∃ i, low f = f i := by
  obtain ⟨i, _, e⟩ := exists_mem_eq_inf' univ_nonempty f
  exact ⟨i, e⟩

theorem high_eq (f : I → ℝ) : ∃ i, high f = f i := by
  obtain ⟨i, _, e⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨i, e⟩

theorem le_low {f : I → ℝ} {r : ℝ} (h : ∀ i, r ≤ f i) : r ≤ low f := by
  obtain ⟨i, e⟩ := low_eq f
  exact e.symm ▸ h i

theorem high_le {f : I → ℝ} {r : ℝ} (h : ∀ i, f i ≤ r) : high f ≤ r := by
  obtain ⟨i, e⟩ := high_eq f
  exact e.symm ▸ h i

end Extrema

/-! A separating functional on the lower open orthant must have nonnegative
coordinates. Normalizing it gives an actual mixed strategy, even at value zero.
The convex set of payoff vectors need not be compact. -/

theorem mixed_lower_bound [Fintype I] {C : Set (I → ℝ)} (hc : Convex ℝ C)
    (hne : C.Nonempty) (r : ℝ) (bound : ∀ x ∈ C, ∃ i, r ≤ x i) :
    ∃ w ∈ stdSimplex ℝ I, ∀ x ∈ C, r ≤ ∑ i, w i * x i := by
  classical
  let U : Set (I → ℝ) := {x | ∀ i, x i < r}
  have ho : IsOpen U := by
    have e : U = ⋂ i, {x : I → ℝ | x i < r} := by ext; simp [U]
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    exact convex_Iio r (hx i) (hy i) ha hb hab
  have hd : Disjoint U C := by
    apply Set.disjoint_left.mpr
    intro x hx h
    obtain ⟨i, hi⟩ := bound x h
    exact (hx i).not_le hi
  obtain ⟨f, u, hU, hC⟩ := geometric_hahn_banach_open hv ho hc hd
  let e : I → I → ℝ := fun i j => if i = j then 1 else 0
  let a : I → ℝ := fun i => f (e i)
  have expansion (x : I → ℝ) : f x = ∑ i, a i * x i := by
    have hx : ∑ i, x i • e i = x := by
      ext j
      simp [sum_apply, e]
    calc
      _ = f (∑ i, x i • e i) := congrArg f hx.symm
      _ = _ := by simp [map_sum, a, mul_comm]
  let z : I → ℝ := fun _ => r - 1
  have hz : f z < u := hU z fun _ => sub_lt_self _ zero_lt_one
  have ha (i : I) : 0 ≤ a i := by
    by_contra! h
    let c := (f z - u) / a i
    have hpos : 0 < c := div_pos_of_neg_of_neg (sub_neg.mpr hz) h
    have hh : z - c • e i ∈ U := by
      intro j
      change r - 1 - c * e i j < r
      have he : 0 ≤ e i j := by dsimp [e]; split <;> norm_num
      linarith [mul_nonneg hpos.le he]
    have hh' := hU _ hh
    rw [map_sub, map_smul, smul_eq_mul, show f (e i) = a i from rfl,
      show c = (f z - u) / a i from rfl, div_mul_cancel₀ _ h.ne] at hh'
    linarith
  have hp : 0 < ∑ i, a i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => ha i) ?_
    intro he
    have hzero := (sum_eq_zero_iff_of_nonneg fun i _ => ha i).mp he.symm
    have hf (x : I → ℝ) : f x = 0 := by
      rw [expansion]
      exact sum_eq_zero fun i hi => by rw [hzero i hi, zero_mul]
    obtain ⟨x, hx⟩ := hne
    exact (not_lt_of_ge (hC x hx)) (by rw [hf, ← hf z]; exact hz)
  have limit : r * (∑ i, a i) ≤ u := by
    have inc : Set.Iio r ⊆ {t : ℝ | t * (∑ i, a i) ≤ u} := by
      intro t ht
      have ht' := (hU (fun _ => t) fun _ => ht).le
      rw [expansion, ← sum_mul, mul_comm] at ht'
      exact ht'
    have cl := closure_minimal inc (isClosed_le (continuous_id.mul continuous_const) continuous_const)
    rw [closure_Iio] at cl
    exact cl (Set.mem_Iic.mpr le_rfl)
  refine ⟨fun i => a i / ∑ j, a j, ⟨fun i => div_nonneg (ha i) hp.le, ?_⟩, ?_⟩
  · rw [← sum_div, div_self hp.ne']
  · intro x hx
    simp only [div_mul_eq_mul_div, ← sum_div, ← expansion]
    exact (le_div_iff hp).mpr (limit.trans (hC x hx))

/-! The primal problem and its finite test representation. -/

structure Channel (S X : Type) [Fintype X] where
  row : S → X → ℝ
  prob : ∀ s, row s ∈ stdSimplex ℝ X

instance [Fintype X] : CoeFun (Channel S X) (fun _ => S → X → ℝ) := ⟨Channel.row⟩

variable [Fintype S] [Fintype X] [Fintype Y]

theorem Channel.nn (E : Channel S X) (s : S) (x : X) : 0 ≤ E s x := (E.prob s).1 x

theorem Channel.total (E : Channel S X) (s : S) : ∑ x, E s x = 1 := (E.prob s).2

theorem Channel.le_one (E : Channel S X) (s : S) (x : X) : E s x ≤ 1 :=
  (single_le_sum (f := E s) (fun i _ => E.nn s i) (mem_univ x)).trans_eq (E.total s)

def deterministic (d : X → Y) : Channel X Y := by
  classical
  exact ⟨fun x => Pi.single (d x) 1, fun x => single_mem_stdSimplex ℝ (d x)⟩

theorem det_sum (d : X → Y) (x : X) (f : Y → ℝ) :
    ∑ y, deterministic d x y * f y = f (d x) := by
  classical
  simp [deterministic, Pi.single_apply]

def simulate (W : Channel S X) (k : X → Y → ℝ) (s : S) (y : Y) :=
  ∑ x, W s x * k x y

def compose (W : Channel S X) (K : Channel X Y) : Channel S Y where
  row := simulate W K
  prob s := by
    constructor
    · exact fun y => sum_nonneg fun x _ => mul_nonneg (W.nn s x) (K.nn x y)
    · change ∑ y, (∑ x, W s x * K x y) = 1
      rw [sum_comm]
      simp only [← mul_sum, K.total, mul_one, W.total]

def tv (p q : Y → ℝ) : ℝ := (∑ y, |p y - q y|) / 2

theorem tv_nonneg (p q : Y → ℝ) : 0 ≤ tv p q :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_eq_zero_iff (p q : Y → ℝ) : tv p q = 0 ↔ p = q := by
  unfold tv
  rw [div_eq_zero_iff, or_iff_left (by norm_num : (2 : ℝ) ≠ 0),
    sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)]
  simp only [mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero]
  exact ⟨fun h => funext h, fun h => congrFun h⟩

theorem tv_positive_part {p q : Y → ℝ} (h : ∑ y, p y = ∑ y, q y) :
    tv p q = ∑ y, max (p y - q y) 0 := by
  have eq (t : ℝ) : |t| = 2 * max t 0 - t := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, max_eq_left ht]; ring
    · rw [abs_of_nonpos ht, max_eq_right ht]; ring
  unfold tv
  simp only [eq, sum_sub_distrib, ← mul_sum, h]
  ring

theorem tv_test_le {p q l : Y → ℝ} (h : ∑ y, p y = ∑ y, q y)
    {m : ℝ} (hl : ∀ y, l y ∈ Set.Icc 0 m) :
    ∑ y, l y * (p y - q y) ≤ m * tv p q := by
  rw [tv_positive_part h, mul_sum]
  exact sum_le_sum fun y _ =>
    (mul_le_mul_of_nonneg_left (le_max_left _ 0) (hl y).1).trans
      (mul_le_mul_of_nonneg_right (hl y).2 (le_max_right _ _))

section Primal
variable [Nonempty S]

def worst (W : Channel S X) (V : Channel S Y) (k : X → Y → ℝ) :=
  high fun s => tv (simulate W k s) (V s)

def delta (W : Channel S X) (V : Channel S Y) :=
  sInf (Set.range fun K : Channel X Y => worst W V K)

theorem optimum [Nonempty Y] (W : Channel S X) (V : Channel S Y) :
    IsLeast (Set.range fun K : Channel X Y => worst W V K) (delta W V) := by
  let D : Set (X → Y → ℝ) := Set.univ.pi fun _ => stdSimplex ℝ Y
  have compact : IsCompact D := isCompact_univ_pi fun _ => isCompact_stdSimplex _
  let K₀ := deterministic (fun _ : X => Classical.arbitrary Y)
  have ne : D.Nonempty := ⟨K₀.row, fun x _ => K₀.prob x⟩
  have cont : Continuous (worst W V) := by
    unfold worst high
    apply Continuous.finset_sup'_apply
    intro s _
    unfold tv simulate
    exact (continuous_finset_sum _ fun y _ =>
      ((continuous_finset_sum _ fun x _ =>
        continuous_const.mul ((continuous_apply y).comp (continuous_apply x))).sub
          continuous_const).abs).div_const _
  obtain ⟨k, hk, hbest⟩ := compact.exists_isMinOn ne cont.continuousOn
  have h : IsLeast (Set.range fun K : Channel X Y => worst W V K) (worst W V k) := by
    refine ⟨⟨⟨k, fun x => hk x (Set.mem_univ _)⟩, rfl⟩, ?_⟩
    rintro _ ⟨K, rfl⟩
    exact isMinOn_iff.mp hbest K fun x _ => K.prob x
  rwa [delta, h.csInf_eq]

theorem best_kernel [Nonempty Y] (W : Channel S X) (V : Channel S Y) :
    ∃ K : Channel X Y, worst W V K = delta W V := (optimum W V).1

theorem delta_le [Nonempty Y] (W : Channel S X) (V : Channel S Y) (K : Channel X Y) :
    delta W V ≤ worst W V K := (optimum W V).2 ⟨K, rfl⟩

theorem delta_nonneg [Nonempty Y] (W : Channel S X) (V : Channel S Y) :
    0 ≤ delta W V := by
  obtain ⟨K, hK⟩ := best_kernel W V
  rw [← hK]
  exact (tv_nonneg _ _).trans (le_high (fun s => tv (simulate W K s) (V s))
    (Classical.arbitrary S))

theorem delta_zero_iff [Nonempty Y] (W : Channel S X) (V : Channel S Y) :
    delta W V = 0 ↔ ∃ K : Channel X Y, simulate W K = V.row := by
  constructor
  · intro h
    obtain ⟨K, e⟩ := best_kernel W V
    refine ⟨K, ?_⟩
    funext s
    apply (tv_eq_zero_iff _ _).mp
    exact le_antisymm ((le_high (fun t => tv (simulate W K t) (V t)) s).trans_eq
      (e.trans h)) (tv_nonneg _ _)
  · rintro ⟨K, e⟩
    refine le_antisymm ((delta_le W V K).trans (high_le fun s => ?_)) (delta_nonneg W V)
    exact ((tv_eq_zero_iff _ _).mpr (congrFun e s)).le
end Primal

/-! Each extreme test selects one state and a subset of target reports.
A mixture of tests is a prior and a table of prior-weighted losses. -/

def bit (b : Bool) : ℝ := if b then 1 else 0

def payoff (W : Channel S X) (V : Channel S Y) (k : X → Y → ℝ)
    (i : S × (Y → Bool)) : ℝ :=
  ∑ y, bit (i.2 y) * (simulate W k i.1 y - V i.1 y)

theorem test_attains [Nonempty S] (W : Channel S X) (V : Channel S Y)
    (K : Channel X Y) : ∃ i, payoff W V K i = worst W V K := by
  classical
  obtain ⟨s, hs⟩ := high_eq (fun s => tv (simulate W K s) (V s))
  refine ⟨(s, fun y => decide (0 ≤ simulate W K s y - V s y)), ?_⟩
  have ht : ∑ y, simulate W K s y = ∑ y, V s y :=
    ((compose W K).total s).trans (V.total s).symm
  rw [worst, hs, tv_positive_part ht]
  apply sum_congr rfl
  intro y _
  by_cases h : 0 ≤ simulate W K s y - V s y
  · simp [bit, h, max_eq_left h]
  · simp [bit, h, max_eq_right (le_of_not_ge h)]

theorem convex_payoffs (W : Channel S X) (V : Channel S Y) :
    Convex ℝ (Set.range fun K : Channel X Y => payoff W V K) := by
  rintro _ ⟨K, rfl⟩ _ ⟨L, rfl⟩ a b ha hb hab
  let M : Channel X Y := ⟨a • K.row + b • L.row, fun x =>
    convex_stdSimplex ℝ Y (K.prob x) (L.prob x) ha hb hab⟩
  refine ⟨M, ?_⟩
  funext i
  change payoff W V M i = a * payoff W V K i + b * payoff W V L i
  unfold payoff
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have e : simulate W M i.1 y =
      a * simulate W K i.1 y + b * simulate W L i.1 y := by
    unfold simulate
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    change W _ x * (a * K x y + b * L x y) = _
    ring
  rw [e]
  rw [show b = 1 - a by linarith]
  ring

structure Decision (S A : Type) [Fintype S] where
  prior : S → ℝ
  prob : prior ∈ stdSimplex ℝ S
  loss : A → S → ℝ
  unit : ∀ a s, loss a s ∈ Set.Icc 0 1

def Decision.b (D : Decision S A) (a : A) (s : S) := D.prior s * D.loss a s

theorem Decision.bounds (D : Decision S A) (a : A) (s : S) :
    D.b a s ∈ Set.Icc 0 (D.prior s) :=
  ⟨mul_nonneg (D.prob.1 s) (D.unit a s).1,
    mul_le_of_le_one_right (D.prob.1 s) (D.unit a s).2⟩

theorem unweight {x m : ℝ} (h : x ∈ Set.Icc 0 m) :
    x / m ∈ Set.Icc (0 : ℝ) 1 ∧ m * (x / m) = x := by
  rcases (h.1.trans h.2).eq_or_lt with hz | hp
  · have hx : x = 0 := le_antisymm (h.2.trans_eq hz.symm) h.1
    simp [hx]
  exact ⟨⟨div_nonneg h.1 hp.le, (div_le_iff hp).mpr (by simpa using h.2)⟩,
    mul_div_cancel₀ x hp.ne'⟩

theorem decision_of_bounds {p : S → ℝ} (hp : p ∈ stdSimplex ℝ S)
    (b : A → S → ℝ) (hb : ∀ a s, b a s ∈ Set.Icc 0 (p s)) :
    ∃ D : Decision S A, D.prior = p ∧ D.b = b := by
  exact ⟨⟨p, hp, fun a s => b a s / p s, fun a s => (unweight (hb a s)).1⟩,
    rfl, funext fun a => funext fun s => (unweight (hb a s)).2⟩

def testValue (W : Channel S X) (V : Channel S Y) (K : Channel X Y)
    (D : Decision S Y) := ∑ s, ∑ y, D.b y s * (simulate W K s y - V s y)

theorem testValue_le [Nonempty S] (W : Channel S X) (V : Channel S Y)
    (K : Channel X Y) (D : Decision S Y) : testValue W V K D ≤ worst W V K := by
  calc
    _ ≤ ∑ s, D.prior s * worst W V K := by
      apply sum_le_sum
      intro s _
      have h : ∑ y, simulate W K s y = ∑ y, V s y :=
        ((compose W K).total s).trans (V.total s).symm
      exact (tv_test_le (l := fun y => D.b y s) h (fun y => D.bounds y s)).trans
        (mul_le_mul_of_nonneg_left (le_high (fun t => tv (simulate W K t) (V t)) s)
          (D.prob.1 s))
    _ = _ := by rw [← sum_mul, D.prob.2, one_mul]

theorem least_favourable [Nonempty S] [Nonempty Y] (W : Channel S X) (V : Channel S Y) :
    ∃ D : Decision S Y, ∀ K : Channel X Y, delta W V ≤ testValue W V K D := by
  classical
  have ne : (Set.range fun K : Channel X Y => payoff W V K).Nonempty :=
    ⟨_, deterministic (fun _ => Classical.arbitrary Y), rfl⟩
  obtain ⟨w, hw, h⟩ := mixed_lower_bound (convex_payoffs W V) ne (delta W V) (by
    rintro _ ⟨K, rfl⟩
    obtain ⟨i, hi⟩ := test_attains W V K
    exact ⟨i, (delta_le W V K).trans_eq hi.symm⟩)
  let p (s : S) := ∑ q, w (s, q)
  let b (y : Y) (s : S) := ∑ q, w (s, q) * bit (q y)
  have hp : p ∈ stdSimplex ℝ S :=
    ⟨fun s => sum_nonneg fun q _ => hw.1 (s, q),
      by simpa only [Fintype.sum_prod_type] using hw.2⟩
  have hb (y : Y) (s : S) : b y s ∈ Set.Icc 0 (p s) := by
    constructor
    · exact sum_nonneg fun q _ => mul_nonneg (hw.1 _) (by unfold bit; split <;> norm_num)
    · exact sum_le_sum fun q _ =>
        mul_le_of_le_one_right (hw.1 _) (by unfold bit; split <;> norm_num)
  obtain ⟨D, _, hD⟩ := decision_of_bounds hp b hb
  refine ⟨D, fun K => (h _ ⟨K, rfl⟩).trans_eq ?_⟩
  rw [Fintype.sum_prod_type, testValue, hD]
  apply sum_congr rfl
  intro s _
  simp only [payoff, b, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- Both optimizers are simultaneous certificates for the saddle value. -/
theorem saddle [Nonempty S] [Nonempty Y] (W : Channel S X) (V : Channel S Y) :
    ∃ (K : Channel X Y) (D : Decision S Y),
      (∀ D', testValue W V K D' ≤ delta W V) ∧
      (∀ K', delta W V ≤ testValue W V K' D) ∧ testValue W V K D = delta W V := by
  obtain ⟨K, hk⟩ := best_kernel W V
  obtain ⟨D, hd⟩ := least_favourable W V
  have h := fun D' => (testValue_le W V K D').trans_eq hk
  exact ⟨K, D, h, hd, le_antisymm (h D) (hd K)⟩

/-! The two inner optimizations and the risk formulation. -/

def dot (g p : S → ℝ) := ∑ s, g s * p s

def col (E : Channel S X) (x : X) (s : S) := E s x

def cost (E : Channel S X) (g : X → S → ℝ) := ∑ x, dot (g x) (col E x)

def envelope [Fintype A] [Nonempty A] (g : A → S → ℝ) (p : S → ℝ) :=
  low fun a => dot (g a) p

def risk [Fintype A] [Nonempty A] (E : Channel S X) (g : A → S → ℝ) :=
  ∑ x, envelope g (col E x)

theorem test_sub (W : Channel S X) (V : Channel S Y) (K : Channel X Y) (D : Decision S Y) :
    testValue W V K D = cost (compose W K) D.b - cost V D.b := by
  unfold testValue
  rw [sum_comm]
  simp only [cost, dot, col, compose, mul_sub, sum_sub_distrib]

theorem test_max [Nonempty S] (W : Channel S X) (V : Channel S Y) (K : Channel X Y) :
    IsGreatest (Set.range (testValue W V K)) (worst W V K) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨s, q⟩, h⟩ := test_attains W V K
    let D : Decision S Y := ⟨Pi.single s 1, single_mem_stdSimplex ℝ s,
      fun y _ => bit (q y), fun y _ => by dsimp [bit]; split <;> simp⟩
    refine ⟨D, ?_⟩
    rw [← h, testValue, sum_eq_single s]
    · simp [D, Decision.b, payoff]
    · intro t _ hne
      simp [D, Decision.b, Pi.single_apply, hne]
    · simp
  · rintro _ ⟨D, rfl⟩
    exact testValue_le W V K D

theorem cost_compose (W : Channel S X) (K : Channel X Y) (g : Y → S → ℝ) :
    cost (compose W K) g = ∑ x, ∑ y, K x y * dot (g y) (col W x) := by
  unfold cost dot col
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [compose, simulate, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact sum_congr rfl fun s _ => by ring

section Actions
variable [Fintype A] [Nonempty A]

theorem best_rule (E : Channel S X) (g : A → S → ℝ) :
    ∃ d : X → A, risk E g = cost E (g ∘ d) := by
  choose d hd using fun x => low_eq (fun a => dot (g a) (col E x))
  exact ⟨d, sum_congr rfl fun x _ => hd x⟩

theorem risk_le_cost (E : Channel S X) (g : A → S → ℝ) (d : X → A) :
    risk E g ≤ cost E (g ∘ d) :=
  sum_le_sum fun x _ => low_le (fun a => dot (g a) (col E x)) (d x)

theorem risk_le_simulated (W : Channel S X) (K : Channel X Y) (g : A → S → ℝ)
    (d : Y → A) : risk W g ≤ cost (compose W K) (g ∘ d) := by
  rw [cost_compose]
  apply sum_le_sum
  intro x _
  calc
    envelope g (col W x) = ∑ y, K x y * envelope g (col W x) := by
      rw [← sum_mul, K.total, one_mul]
    _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (low_le (fun a => dot (g a) (col W x)) (d y)) (K.nn x y)

theorem test_min (W : Channel S X) (V : Channel S A) (D : Decision S A) :
    IsLeast (Set.range fun K => testValue W V K D) (risk W D.b - cost V D.b) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨d, h⟩ := best_rule W D.b
    refine ⟨deterministic d, ?_⟩
    dsimp only
    rw [test_sub, h, cost_compose]
    exact congrArg (· - cost V D.b)
      (sum_congr rfl fun x _ => det_sum d x (fun a => dot (D.b a) (col W x)))
  · rintro _ ⟨K, rfl⟩
    dsimp only
    rw [test_sub]
    exact sub_le_sub_right (risk_le_simulated W K D.b id) _

theorem risk_gap_le [Nonempty S] [Nonempty Y] (W : Channel S X) (V : Channel S Y)
    (D : Decision S A) : risk W D.b - risk V D.b ≤ delta W V := by
  obtain ⟨K, hk⟩ := best_kernel W V
  obtain ⟨d, hd⟩ := best_rule V D.b
  let D' : Decision S Y := ⟨D.prior, D.prob, D.loss ∘ d, fun y => D.unit (d y)⟩
  rw [hd]
  calc
    _ ≤ cost (compose W K) D'.b - cost V D'.b :=
      sub_le_sub_right (risk_le_simulated W K D.b d) _
    _ = testValue W V K D' := (test_sub _ _ _ _).symm
    _ ≤ _ := (testValue_le _ _ _ _).trans_eq hk

end Actions

variable [Nonempty S] [Nonempty X] [Nonempty Y]

theorem risk_max (W : Channel S X) (V : Channel S Y) :
    IsGreatest (Set.range fun D : Decision S Y => risk W D.b - risk V D.b) (delta W V) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨D, hd⟩ := least_favourable W V
    obtain ⟨K, hk⟩ := (test_min W V D).1
    have h : risk V D.b ≤ cost V D.b := risk_le_cost V D.b id
    exact ⟨D, le_antisymm (risk_gap_le W V D)
      (((hd K).trans_eq hk).trans (sub_le_sub_left h _))⟩
  · rintro _ ⟨D, rfl⟩
    exact risk_gap_le W V D

/-! Equivalent formulations for auditing matrix orientation and extrema. -/

theorem column_stochastic_iff (W : Channel S X) (V : Channel S Y) :
    delta W V = 0 ↔ ∃ k : Y → X → ℝ, (∀ y x, 0 ≤ k y x) ∧
      (∀ x, ∑ y, k y x = 1) ∧ ∀ y s, ∑ x, k y x * W s x = V s y := by
  rw [delta_zero_iff]
  constructor
  · rintro ⟨K, h⟩
    refine ⟨fun y x => K x y, fun y x => K.nn x y, K.total, fun y s => ?_⟩
    exact (sum_congr rfl fun x _ => mul_comm _ _).trans (congrFun (congrFun h s) y)
  · rintro ⟨k, hn, ht, h⟩
    refine ⟨⟨fun x y => k y x, fun x => ⟨fun y => hn y x, ht x⟩⟩, ?_⟩
    funext s y
    exact (sum_congr rfl fun x _ => mul_comm _ _).trans (h y s)

theorem outer_min (W : Channel S X) (V : Channel S Y) :
    IsLeast (Set.range fun K => sSup (Set.range (testValue W V K))) (delta W V) := by
  simp_rw [fun K => (test_max W V K).csSup_eq]
  exact optimum W V

theorem outer_max (W : Channel S X) (V : Channel S Y) :
    IsGreatest (Set.range fun D => sInf (Set.range fun K => testValue W V K D)) (delta W V) := by
  obtain ⟨K, D, hk, hd, e⟩ := saddle W V
  refine ⟨⟨D, ?_⟩, ?_⟩
  · apply IsLeast.csInf_eq
    refine ⟨⟨K, e⟩, ?_⟩
    rintro _ ⟨K', rfl⟩
    exact hd K'
  · rintro _ ⟨D', rfl⟩
    dsimp only
    rw [(test_min W V D').csInf_eq]
    exact ((test_min W V D').2 ⟨K, rfl⟩).trans (hk D')

theorem minimax (W : Channel S X) (V : Channel S Y) :
    sInf (Set.range fun K => sSup (Set.range (testValue W V K))) =
      sSup (Set.range fun D => sInf (Set.range fun K => testValue W V K D)) :=
  (outer_min W V).csInf_eq.trans (outer_max W V).csSup_eq.symm

theorem all_risks_max (W : Channel S X) (V : Channel S Y) :
    IsGreatest {r | ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (D : Decision S A), risk W D.b - risk V D.b = r} (delta W V) := by
  obtain ⟨D, e⟩ := (risk_max W V).1
  refine ⟨⟨Y, inferInstance, inferInstance, D, e⟩, ?_⟩
  rintro _ ⟨A, _, _, D', rfl⟩
  exact risk_gap_le W V D'

/-! Pruning the lower envelope. Duplicate indices are harmless: strictness
is required only against *different coefficient vectors*. -/

theorem dot_continuous (g : S → ℝ) : Continuous (dot g) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem finite_open [Finite I] {P : I → B → Prop} [TopologicalSpace B]
    (ho : ∀ i, IsOpen {x | P i x}) : IsOpen {x | ∀ i, P i x} := by
  rw [show {x | ∀ i, P i x} = ⋂ i, {x | P i x} by ext; simp]
  exact isOpen_iInter_of_finite ho

theorem finite_dense [Fintype I] [TopologicalSpace B] {P : I → B → Prop}
    (ho : ∀ i, IsOpen {x | P i x}) (hd : ∀ i, Dense {x | P i x}) :
    Dense {x | ∀ i, P i x} := by
  classical
  suffices ∀ t : Finset I, Dense {x | ∀ i ∈ t, P i x} by simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t _ ih =>
    rw [show {x | ∀ j ∈ insert i t, P j x} = {x | P i x} ∩ {x | ∀ j ∈ t, P j x} by
      ext; simp]
    exact (hd i).inter_of_isOpen_left ih (ho i)

theorem move_in_open {U : Set (S → ℝ)} (hU : IsOpen U) {p : S → ℝ}
    (hp : p ∈ U) (d : S → ℝ) : ∃ t : ℝ, 0 < t ∧ p + t • d ∈ U := by
  have h : Continuous (fun t : ℝ => p + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => p + t • d) ⁻¹' U := by simpa using hp
  exact Filter.Eventually.exists_gt ((hU.preimage h).mem_nhds h0)

theorem generic_points [Fintype A] [Fintype B] (g : A → S → ℝ) (h : B → S → ℝ) :
    Dense {p | ∀ i : A × B, g i.1 ≠ h i.2 → dot (g i.1) p ≠ dot (h i.2) p} := by
  classical
  apply finite_dense
  · rintro ⟨i, j⟩
    by_cases e : g i = h j
    · simp [e]
    · change IsOpen {p | g i ≠ h j → dot (g i) p ≠ dot (h j) p}
      simp only [Ne, e, not_false_eq_true, true_implies]
      exact (isClosed_eq (dot_continuous (g i)) (dot_continuous (h j))).isOpen_compl
  · rintro ⟨i, j⟩
    rw [dense_iff_inter_open]
    rintro U hU ⟨p, hp⟩
    by_cases e : g i = h j
    · exact ⟨p, hp, fun ne => (ne e).elim⟩
    by_cases v : dot (g i) p = dot (h j) p
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp e
      obtain ⟨t, ht, hu⟩ := move_in_open hU hp (Pi.single s 1)
      refine ⟨_, hu, fun _ he => hs ?_⟩
      have shift (a : S → ℝ) :
          dot a (p + t • (Pi.single s 1 : S → ℝ)) = dot a p + a s * t := by
        simp [dot, Pi.single_apply, mul_add, sum_add_distrib]
      rw [shift, shift, v] at he
      exact mul_right_cancel₀ ht.ne' (add_left_cancel he)
    · exact ⟨p, hp, fun _ => v⟩

def chamber (g : A → S → ℝ) (i : A) : Set (S → ℝ) :=
  {p | (∀ s, 0 < p s) ∧ ∀ j, g i ≠ g j → dot (g i) p < dot (g j) p}

def Active (g : A → S → ℝ) (i : A) := (chamber g i).Nonempty

section Pruning
variable [Fintype A] [Nonempty A]

theorem open_chamber (g : A → S → ℝ) (i : A) : IsOpen (chamber g i) := by
  apply IsOpen.inter
  · exact finite_open fun s => isOpen_lt continuous_const (continuous_apply s)
  · apply finite_open
    intro j
    by_cases e : g i = g j
    · simp [e]
    · simp only [Ne, e, not_false_eq_true, true_implies]
      exact isOpen_lt (dot_continuous (g i)) (dot_continuous (g j))

theorem chamber_min {g : A → S → ℝ} {i : A} {p : S → ℝ} (hp : p ∈ chamber g i) :
    envelope g p = dot (g i) p := by
  refine le_antisymm (low_le (fun j => dot (g j) p) i) (le_low fun j => ?_)
  by_cases e : g i = g j
  · exact (congrArg (fun a => dot a p) e).le
  · exact (hp.2 j e).le

theorem generic_min (g : A → S → ℝ) (p : S → ℝ) (pos : ∀ s, 0 < p s)
    (sep : ∀ i : A × A, g i.1 ≠ g i.2 → dot (g i.1) p ≠ dot (g i.2) p) :
    ∃ i, Active g i ∧ envelope g p = dot (g i) p := by
  obtain ⟨i, hi⟩ := low_eq (fun j => dot (g j) p)
  refine ⟨i, ⟨p, pos, fun j h => ?_⟩, hi⟩
  exact lt_of_le_of_ne (hi.symm.le.trans (low_le _ j)) (sep (i, j) h)

theorem positive_generic_closure (g : A → S → ℝ) (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) :
    p ∈ closure {q | (∀ s, 0 < q s) ∧
      ∀ i : A × A, g i.1 ≠ g i.2 → dot (g i.1) q ≠ dot (g i.2) q} := by
  rw [mem_closure_iff]
  intro U hU h
  have ho : IsOpen {q : S → ℝ | ∀ s, 0 < q s} :=
    finite_open fun s => isOpen_lt continuous_const (continuous_apply s)
  obtain ⟨t, ht, hu⟩ := move_in_open hU h (fun _ => 1)
  have pos (s : S) : 0 < (p + t • (fun _ : S => (1 : ℝ))) s := by
    simpa using add_pos_of_nonneg_of_pos (hp s) ht
  obtain ⟨q, ⟨hq, hq'⟩, sep⟩ := (dense_iff_inter_open.mp (generic_points g g))
    _ (hU.inter ho) ⟨_, hu, pos⟩
  exact ⟨q, hq, hq', sep⟩

instance activeFinite (g : A → S → ℝ) : Fintype {i // Active g i} := by
  classical
  exact Fintype.ofFinite _

instance activeNonempty (g : A → S → ℝ) : Nonempty {i // Active g i} := by
  obtain ⟨q, _, hq, sep⟩ := mem_closure_iff.mp
    (positive_generic_closure g 0 (fun _ => le_rfl)) Set.univ isOpen_univ (Set.mem_univ _)
  obtain ⟨i, hi, _⟩ := generic_min g q hq sep
  exact ⟨⟨i, hi⟩⟩

def pruned (g : A → S → ℝ) (i : {j // Active g j}) := g i.val

theorem envelope_continuous (g : A → S → ℝ) : Continuous (envelope g) :=
  Continuous.finset_inf'_apply univ_nonempty fun i _ => dot_continuous (g i)

theorem prune_exact (g : A → S → ℝ) (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) :
    envelope (pruned g) p = envelope g p := by
  refine closure_minimal ?_ (isClosed_eq (envelope_continuous (pruned g))
    (envelope_continuous g)) (positive_generic_closure g p hp)
  rintro q ⟨hq, sep⟩
  obtain ⟨i, hi, he⟩ := generic_min g q hq sep
  refine le_antisymm ((low_le (fun j => dot (pruned g j) q) ⟨i, hi⟩).trans_eq he.symm)
    (le_low fun j => low_le (fun k => dot (g k) q) j.val)

theorem active_transfer [Fintype B] [Nonempty B] (g : A → S → ℝ) (h : B → S → ℝ)
    (eq : ∀ p, (∀ s, 0 ≤ p s) → envelope g p = envelope h p)
    {i : A} (hi : Active g i) : ∃ j, g i = h j := by
  obtain ⟨p, hp, sep⟩ := dense_iff_inter_open.mp (generic_points g h) _ (open_chamber g i) hi
  obtain ⟨j, hj⟩ := low_eq (fun k => dot (h k) p)
  refine ⟨j, Classical.byContradiction fun ne => sep (i, j) ne ?_⟩
  exact ((chamber_min hp).symm.trans (eq p (fun s => (hp.1 s).le))).trans hj
end Pruning

/-! Translating each coordinate by its minimum and normalizing by the
sum of coordinate ranges yields a genuine decision problem. -/

theorem sum_dot (E : Channel S X) (v : S → ℝ) :
    ∑ x, dot v (col E x) = ∑ s, v s := by
  unfold dot col
  rw [sum_comm]
  simp only [← mul_sum, E.total, mul_one]

theorem dot_add_scale (a b p : S → ℝ) (r : ℝ) :
    dot (fun s => a s + r * b s) p = dot a p + r * dot b p := by
  simp only [dot, add_mul, mul_assoc, sum_add_distrib, mul_sum]

section Width
variable [Fintype A] [Nonempty A]

theorem envelope_affine (a p : S → ℝ) (b : A → S → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    envelope (fun i s => a s + r * b i s) p = dot a p + r * envelope b p := by
  obtain ⟨i, hi⟩ := low_eq (fun i => dot (b i) p)
  apply le_antisymm
  · refine (low_le (fun i => dot (fun s => a s + r * b i s) p) i).trans_eq ?_
    rw [dot_add_scale, envelope, hi]
  · apply le_low
    intro j
    rw [dot_add_scale]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (low_le (fun k => dot (b k) p) j) hr) _

theorem risk_affine (E : Channel S X) (a : S → ℝ) (b : A → S → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    risk E (fun i s => a s + r * b i s) = (∑ s, a s) + r * risk E b := by
  unfold risk
  simp_rw [envelope_affine _ _ _ hr, sum_add_distrib, sum_dot, ← mul_sum]

def floorVec (g : A → S → ℝ) (s : S) := low fun i => g i s
def width (g : A → S → ℝ) (s : S) := high (fun i => g i s) - floorVec g s
def mass (g : A → S → ℝ) := ∑ s, width g s

theorem coord_bounds (g : A → S → ℝ) (i : A) (s : S) :
    g i s - floorVec g s ∈ Set.Icc 0 (width g s) :=
  ⟨sub_nonneg.mpr (low_le (fun j => g j s) i),
    sub_le_sub_right (le_high (fun j => g j s) i) _⟩

theorem width_nn (g : A → S → ℝ) (s : S) : 0 ≤ width g s := by
  have h := coord_bounds g (Classical.arbitrary A) s
  exact h.1.trans h.2

theorem mass_nn (g : A → S → ℝ) : 0 ≤ mass g := sum_nonneg fun s _ => width_nn g s

theorem mass_le (g : A → S → ℝ) (l u : S → ℝ)
    (hb : ∀ i s, g i s ∈ Set.Icc (l s) (u s)) :
    mass g ≤ ∑ s, (u s - l s) :=
  sum_le_sum fun s _ => sub_le_sub (high_le fun i => (hb i s).2)
    (le_low fun i => (hb i s).1)

theorem zero_mass_linear (g : A → S → ℝ) (h : mass g = 0) (p : S → ℝ) :
    envelope g p = dot (floorVec g) p := by
  have hw := (sum_eq_zero_iff_of_nonneg (fun s _ => width_nn g s)).mp h
  obtain ⟨i, hi⟩ := low_eq (fun j => dot (g j) p)
  have he : g i = floorVec g := by
    funext s
    have b := coord_bounds g i s
    exact sub_eq_zero.mp (le_antisymm (b.2.trans_eq (hw s (mem_univ s))) b.1)
  exact hi.trans (congrArg (fun f => dot f p) he)

theorem normalize (g : A → S → ℝ) (hp : 0 < mass g) :
    ∃ D : Decision S A, D.prior = (fun s => width g s / mass g) ∧
      g = fun i s => floorVec g s + mass g * D.b i s := by
  let p := fun s => width g s / mass g
  let b := fun i s => (g i s - floorVec g s) / mass g
  have h : p ∈ stdSimplex ℝ S := by
    refine ⟨fun s => div_nonneg (width_nn g s) hp.le, ?_⟩
    simp only [p, ← sum_div]
    exact div_self hp.ne'
  have hb : ∀ i s, b i s ∈ Set.Icc 0 (p s) := fun i s =>
    ⟨div_nonneg (coord_bounds g i s).1 hp.le,
      div_le_div_of_nonneg_right (coord_bounds g i s).2 hp.le⟩
  obtain ⟨D, hd, e⟩ := decision_of_bounds h b hb
  refine ⟨D, hd, ?_⟩
  funext i s
  rw [e]
  dsimp [b]
  rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel]

theorem risk_gap_scaled (W : Channel S X) (V : Channel S Y) (g : A → S → ℝ)
    (hp : 0 < mass g) :
    ∃ D : Decision S A, risk W g - risk V g = mass g * (risk W D.b - risk V D.b) := by
  obtain ⟨D, _, he⟩ := normalize g hp
  have r {Z : Type} [Fintype Z] (E : Channel S Z) :
      risk E g = (∑ s, floorVec g s) + mass g * risk E D.b :=
    (congrArg (risk E) he).trans (risk_affine E _ _ hp.le)
  refine ⟨D, ?_⟩
  rw [r W, r V]
  ring

theorem risk_gap_bound (W : Channel S X) (V : Channel S Y) (g : A → S → ℝ) :
    risk W g - risk V g ≤ mass g * delta W V := by
  rcases (mass_nn g).eq_or_lt with h | h
  · simp only [risk, zero_mass_linear g h.symm, sum_dot, sub_self, ← h, zero_mul, le_refl]
  · obtain ⟨D, e⟩ := risk_gap_scaled W V g h
    exact e.le.trans (mul_le_mul_of_nonneg_left (risk_gap_le W V D) h.le)

end Width

/-! The closed feedback cost (5) with independent choices for every answer.
No property of an underlying sampling algorithm is built into the proof. -/

structure Task (S I B : Type) [Fintype S] [Fintype B] where
  m : Channel I S
  q : Channel I B
  c : S → ℝ
  nn : ∀ s, 0 ≤ c s
  cap : ∀ i s, c s ≤ m i s

namespace Task
open scoped Classical

variable [Fintype I] [Nonempty I] [Fintype B] (T : Task S I B)

def C := ∑ s, T.c s

def answer (p : S → ℝ) (y : B) := low fun i => T.q i y * dot (T.m i) p

def F (p : S → ℝ) := min (dot T.c p) (∑ y, T.answer p y)

def price (E : Channel S X) := T.C - ∑ x, T.F (col E x)

def gain (W : Channel S X) (V : Channel S Y) := T.price V - T.price W

def coeff : Option (B → I) → S → ℝ
  | none => T.c
  | some d => fun s => ∑ y, T.q (d y) y * T.m (d y) s

def M := mass (pruned T.coeff)

theorem expand (d : B → I) (p : S → ℝ) :
    dot (T.coeff (some d)) p = ∑ y, T.q (d y) y * dot (T.m (d y)) p := by
  simp only [coeff, dot, sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]

theorem F_eq (p : S → ℝ) : T.F p = envelope T.coeff p := by
  apply le_antisymm
  · apply le_low
    rintro (_ | d)
    · exact min_le_left _ _
    · rw [T.expand]
      exact (min_le_right _ _).trans (sum_le_sum fun y _ =>
        low_le (fun i => T.q i y * dot (T.m i) p) (d y))
  · apply le_min
    · exact low_le (fun j => dot (T.coeff j) p) none
    · choose d hd using fun y => low_eq (fun i => T.q i y * dot (T.m i) p)
      refine (low_le (fun j => dot (T.coeff j) p) (some d)).trans_eq ?_
      rw [T.expand]
      exact sum_congr rfl fun y _ => (hd y).symm

theorem F_pruned (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) :
    T.F p = envelope (pruned T.coeff) p :=
  (T.F_eq p).trans (prune_exact _ _ hp).symm

theorem gain_risk (W : Channel S X) (V : Channel S Y) :
    T.gain W V = risk W (pruned T.coeff) - risk V (pruned T.coeff) := by
  have e {Z : Type} [Fintype Z] (E : Channel S Z) :
      ∑ x, T.F (col E x) = risk E (pruned T.coeff) :=
    sum_congr rfl fun x _ => T.F_pruned _ (fun s => E.nn s x)
  rw [gain, price, price, e V, e W]
  ring

theorem M_nonneg : 0 ≤ T.M := mass_nn _

theorem zero_linear (h : T.M = 0) (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) :
    T.F p = dot (floorVec (pruned T.coeff)) p :=
  (T.F_pruned p hp).trans (zero_mass_linear _ h _)

theorem zero_gain (h : T.M = 0) (W : Channel S X) (V : Channel S Y) :
    T.gain W V = 0 := by
  rw [T.gain_risk]
  simp only [risk, zero_mass_linear (pruned T.coeff) h, sum_dot, sub_self]

theorem gain_scaled (W : Channel S X) (V : Channel S Y) (hp : 0 < T.M) :
    ∃ D : Decision S {i // Active T.coeff i},
      T.gain W V = T.M * (risk W D.b - risk V D.b) := by
  rw [T.gain_risk]
  exact risk_gap_scaled W V _ hp

theorem gain_le (W : Channel S X) (V : Channel S Y) :
    T.gain W V ≤ T.M * delta W V :=
  (T.gain_risk W V).le.trans (risk_gap_bound W V _)

theorem gain_swap (W : Channel S X) (V : Channel S Y) :
    T.gain V W = -T.gain W V := (neg_sub _ _).symm

end Task

/-! A self-contained witness for (6). Use ε = 0, so the default input
has a deterministic answer. Its cap supplies exactly its missing action. -/

theorem dot_mono {a b p : S → ℝ} (h : ∀ s, a s ≤ b s) (hp : ∀ s, 0 ≤ p s) :
    dot a p ≤ dot b p := sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h s) (hp s)

theorem dot_nn {a p : S → ℝ} (h : ∀ s, 0 ≤ a s) (hp : ∀ s, 0 ≤ p s) :
    0 ≤ dot a p := sum_nonneg fun s _ => mul_nonneg (h s) (hp s)

theorem Task.mass_of_representation [Fintype I] [Nonempty I] [Fintype B]
    [Fintype A] [Nonempty A] (T : Task S I B) (g : A → S → ℝ)
    (eq : ∀ p, (∀ s, 0 ≤ p s) → T.F p = envelope g p)
    (l u : S → ℝ) (h : ∀ i s, g i s ∈ Set.Icc (l s) (u s)) :
    T.M ≤ ∑ s, (u s - l s) := by
  classical
  apply mass_le
  intro i s
  obtain ⟨j, hj⟩ := active_transfer T.coeff g (fun p hp =>
      (T.F_eq p).symm.trans (eq p hp)) i.property
  unfold pruned
  rw [hj]
  exact h j s

namespace Decision
variable (D : Decision S A)

def base (s : S) := D.prior s / 4
def w (i : A) (s : S) := D.base s + (1 / 4 : ℝ) * D.b i s
def z (i : A) := ∑ s, D.w i s

theorem w_bounds (i : A) (s : S) :
    D.w i s ∈ Set.Icc (D.prior s / 4) (D.prior s / 2) := by
  have h := D.bounds i s
  unfold w base
  constructor <;> linarith [h.1, h.2]

theorem z_bounds (i : A) : D.z i ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
  have h₁ := sum_le_sum (s := Finset.univ) fun s _ => (D.w_bounds i s).1
  have h₂ := sum_le_sum (s := Finset.univ) fun s _ => (D.w_bounds i s).2
  rw [← sum_div, D.prob.2] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem z_pos (i : A) : 0 < D.z i := lt_of_lt_of_le (by norm_num) (D.z_bounds i).1

theorem w_nn (i : A) (s : S) : 0 ≤ D.w i s :=
  (div_nonneg (D.prob.1 s) (by norm_num : (0 : ℝ) ≤ 4)).trans (D.w_bounds i s).1

open scoped Classical
variable (a : A)

def mRow : Channel A S where
  row i := if i = a then D.prior else fun s => D.w i s / D.z i
  prob i := by
    dsimp only
    split
    · exact D.prob
    · refine ⟨fun s => div_nonneg (D.w_nn i s) (D.z_pos i).le, ?_⟩
      rw [← sum_div]
      exact div_self (D.z_pos i).ne'

def yes (i : A) := if i = a then 1 else D.z i

def binaryRow : Channel A Bool where
  row i y := if y then D.yes a i else 1 - D.yes a i
  prob i := by
    have h : D.yes a i ∈ Set.Icc (0 : ℝ) 1 := by
      unfold yes
      split
      · simp
      · exact ⟨(D.z_pos i).le, (D.z_bounds i).2.trans (by norm_num)⟩
    constructor
    · intro y
      cases y
      · exact sub_nonneg.mpr h.2
      · exact h.1
    · simp [Fintype.sum_bool]

theorem mRow_lower (i : A) (s : S) : D.prior s / 2 ≤ D.mRow a i s := by
  by_cases e : i = a
  · simp only [mRow, if_pos e]
    linarith [D.prob.1 s]
  simp only [mRow, if_neg e]
  apply (le_div_iff (D.z_pos i)).mpr
  exact (mul_le_mul_of_nonneg_left (D.z_bounds i).2
    (by linarith [D.prob.1 s] : 0 ≤ D.prior s / 2)).trans
      (by linarith [(D.w_bounds i s).1])

theorem cap_le (i : A) (s : S) : D.w a s ≤ D.mRow a i s :=
  (D.w_bounds a s).2.trans (D.mRow_lower a i s)

def probe : Task S A Bool :=
  ⟨D.mRow a, D.binaryRow a, D.w a, D.w_nn a, D.cap_le a⟩

end Decision

/-! The larger family in (6) may move the default answer probability
by ε. Quantify over actual valid tables, with the cap constraint supplied
by Task.cap. Membership specifies entries only, never a price identity. -/

section Epsilon
open scoped Classical
variable [Fintype A] [Nonempty A]

structure Matches (T : Task S A Bool) (D : Decision S A) (a : A) (ε : ℝ) : Prop where
  interval : ε ∈ Set.Icc (0 : ℝ) (1 / 4)
  rows : ∀ i, T.m i = D.mRow a i
  yes : ∀ i, T.q i true = if i = a then 1 - ε else D.z i
  cap : ∀ s, T.c s = ε * D.prior s + D.w a s

theorem matches_zero (D : Decision S A) (a : A) : Matches (D.probe a) D a 0 := by
  refine ⟨by constructor <;> norm_num, fun _ => rfl, fun i => ?_, fun s => ?_⟩
  · simp [Decision.probe, Decision.binaryRow, Decision.yes]
  · simp [Decision.probe]

variable {T : Task S A Bool} {D : Decision S A} {a : A} {ε : ℝ}

theorem Matches.no (h : Matches T D a ε) (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) :
    T.answer p false = ε * dot D.prior p := by
  have q (i : A) : T.q i false = 1 - T.q i true := by
    have r := T.q.total i
    rw [Fintype.sum_bool] at r
    linarith
  apply le_antisymm
  · refine (low_le (fun i => T.q i false * dot (T.m i) p) a).trans_eq ?_
    simp [q, h.yes, h.rows, Decision.mRow]
  · apply le_low
    intro i
    by_cases e : i = a
    · simp [e, q, h.yes, h.rows, Decision.mRow]
    have hq : 1 / 2 ≤ T.q i false := by
      rw [q, h.yes, if_neg e]
      linarith [(D.z_bounds i).2]
    have hm : dot D.prior p ≤ 2 * dot (T.m i) p := by
      unfold dot
      rw [mul_sum]
      apply sum_le_sum
      intro s _
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hp s)
      have hle := D.mRow_lower a i s
      rw [h.rows]
      linarith
    calc
      _ ≤ (1 / 4) * (2 * dot (T.m i) p) := mul_le_mul h.interval.2 hm
        (dot_nn D.prob.1 hp) (by norm_num)
      _ = 1 / 2 * dot (T.m i) p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hq (dot_nn (T.m.nn i) hp)

theorem Matches.formula (h : Matches T D a ε) (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) :
    T.F p = ε * dot D.prior p + envelope D.w p := by
  have hc : dot T.c p = ε * dot D.prior p + dot (D.w a) p := by
    simp only [dot, h.cap, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  have hy (i : A) : T.q i true * dot (T.m i) p =
      if i = a then (1 - ε) * dot D.prior p else dot (D.w i) p := by
    rw [h.yes, h.rows]
    by_cases e : i = a
    · simp [e, Decision.mRow]
    simp only [Decision.mRow, if_neg e, dot, mul_sum]
    exact sum_congr rfl fun s _ => by rw [← mul_assoc, mul_div_cancel₀ _ (D.z_pos i).ne']
  rw [Task.F, hc, Fintype.sum_bool, h.no p hp, add_comm (T.answer p true), min_add_add_left]
  apply congrArg (ε * dot D.prior p + ·)
  apply le_antisymm
  · apply le_low
    intro i
    by_cases e : i = a
    · rw [e]; exact min_le_left _ _
    refine (min_le_right _ _).trans
      ((low_le (fun j => T.q j true * dot (T.m j) p) i).trans_eq ?_)
    rw [hy, if_neg e]
  · refine le_min (low_le (fun i => dot (D.w i) p) a) (le_low fun i => ?_)
    rw [hy]
    split
    · refine (low_le (fun j => dot (D.w j) p) a).trans ?_
      unfold dot
      rw [mul_sum]
      apply sum_le_sum
      intro s _
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hp s)
      exact (D.w_bounds a s).2.trans (by
        nlinarith [h.interval.2, D.prob.1 s])
    · exact low_le (fun j => dot (D.w j) p) i

end Epsilon

namespace Decision
variable [Fintype A] [Nonempty A] (D : Decision S A) (a : A)

theorem probe_envelope (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) :
    (D.probe a).F p = envelope D.w p := by
  simpa only [zero_mul, zero_add] using (matches_zero D a).formula p hp

theorem probe_price (E : Channel S X) :
    (D.probe a).price E = ((∑ s, D.b a s) - risk E D.b) / 4 := by
  have h : ∑ x, (D.probe a).F (col E x) = risk E D.w :=
    sum_congr rfl fun x _ => D.probe_envelope a _ (fun s => E.nn s x)
  have r : risk E D.w = (∑ s, D.base s) + 1 / 4 * risk E D.b :=
    risk_affine E D.base D.b (by norm_num)
  rw [Task.price, h, r]
  change (∑ s, D.w a s) - _ = _
  unfold w
  rw [sum_add_distrib, ← mul_sum]
  ring

theorem probe_gain (W : Channel S X) (V : Channel S Y) :
    (D.probe a).gain W V = (risk W D.b - risk V D.b) / 4 := by
  rw [Task.gain, D.probe_price, D.probe_price]
  ring

theorem probe_mass : (D.probe a).M ≤ 1 / 4 := by
  refine ((D.probe a).mass_of_representation D.w (D.probe_envelope a)
    (fun s => D.prior s / 4) (fun s => D.prior s / 2) D.w_bounds).trans_eq ?_
  rw [sum_sub_distrib, ← sum_div, ← sum_div, D.prob.2]
  norm_num
end Decision

/-! Directed and symmetric conclusions. Positive part is taken before
division. The sets quantify over all finite nonempty input and output types. -/

def distance (W : Channel S X) (V : Channel S Y) := max (delta W V) (delta V W)

theorem distance_nonneg (W : Channel S X) (V : Channel S Y) :
    0 ≤ distance W V := (delta_nonneg W V).trans (le_max_left _ _)

theorem best_probe (W : Channel S X) (V : Channel S Y) :
    ∃ D : Decision S Y, ∀ a : Y, (D.probe a).gain W V = delta W V / 4 := by
  obtain ⟨D, h⟩ := (risk_max W V).1
  exact ⟨D, fun a => (D.probe_gain a W V).trans (congrArg (· / 4) h)⟩

def probeValues (W : Channel S X) (V : Channel S Y) : Set ℝ :=
  {r | ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (D : Decision S A) (a : A),
    4 * (D.probe a).gain W V = r}

theorem probe_max (W : Channel S X) (V : Channel S Y) :
    IsGreatest (probeValues W V) (delta W V) := by
  obtain ⟨D, h⟩ := best_probe W V
  let a := Classical.arbitrary Y
  refine ⟨⟨Y, inferInstance, inferInstance, D, a, ?_⟩, ?_⟩
  · rw [h]; ring
  · rintro _ ⟨A, _, _, D', a', rfl⟩
    rw [D'.probe_gain]
    linarith [risk_gap_le W V D']

theorem abs_probe_max (W : Channel S X) (V : Channel S Y) :
    IsGreatest (abs '' probeValues W V) (distance W V) := by
  have rev (r : ℝ) : r ∈ probeValues V W ↔ -r ∈ probeValues W V := by
    constructor
    · rintro ⟨A, h, n, D, a, e⟩
      exact ⟨A, h, n, D, a, by rw [← e, (D.probe a).gain_swap W V]; ring⟩
    · rintro ⟨A, h, n, D, a, e⟩
      exact ⟨A, h, n, D, a, by rw [(D.probe a).gain_swap W V]; linarith⟩
  refine ⟨?_, ?_⟩
  · rcases le_total (delta V W) (delta W V) with h | h
    · exact ⟨_, (probe_max W V).1,
        (abs_of_nonneg (delta_nonneg W V)).trans (max_eq_left h).symm⟩
    · exact ⟨_, (rev _).mp (probe_max V W).1, by
        rw [abs_neg, abs_of_nonneg (delta_nonneg V W), distance, max_eq_right h]⟩
  · rintro _ ⟨r, hr, rfl⟩
    have h := (probe_max V W).2 ((rev (-r)).mpr (by simpa using hr))
    exact abs_le.mpr ⟨neg_le.mp (h.trans (le_max_right _ _)),
      ((probe_max W V).2 hr).trans (le_max_left _ _)⟩

theorem garbling_iff (W : Channel S X) (V : Channel S Y) :
    (∃ K : Channel X Y, simulate W K = V.row) ↔
      ∀ (I B : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype B) (_ : Nonempty B)
        (T : Task S I B), T.price V ≤ T.price W := by
  rw [← delta_zero_iff]
  constructor
  · intro h I B _ _ _ _ T
    have e := T.gain_le W V
    rw [h, mul_zero] at e
    exact sub_nonpos.mp e
  · intro h
    obtain ⟨D, e⟩ := best_probe W V
    let a := Classical.arbitrary Y
    have hh : (D.probe a).gain W V ≤ 0 :=
      sub_nonpos.mpr (h Y Bool inferInstance inferInstance inferInstance inferInstance (D.probe a))
    rw [e] at hh
    exact le_antisymm (by linarith) (delta_nonneg W V)

theorem saturated_probe (W : Channel S X) (V : Channel S Y) (hp : 0 < delta W V) :
    ∃ T : Task S Y Bool, T.M = 1 / 4 ∧ T.gain W V = delta W V / 4 := by
  obtain ⟨D, h⟩ := best_probe W V
  let a := Classical.arbitrary Y
  refine ⟨D.probe a, le_antisymm (D.probe_mass a) ?_, h a⟩
  apply le_of_mul_le_mul_right _ hp
  rw [show (1 / 4 : ℝ) * delta W V = delta W V / 4 by ring, ← h a]
  exact (D.probe a).gain_le W V

def ratios (W : Channel S X) (V : Channel S Y) (f : ℝ → ℝ) : Set ℝ :=
  {r | ∃ (I B : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype B) (_ : Nonempty B)
    (T : Task S I B), 0 < T.M ∧ f (T.gain W V) / T.M = r}

theorem ratio_bounds (W : Channel S X) (V : Channel S Y) :
    ∀ r ∈ ratios W V (fun t => max t 0), 0 ≤ r ∧ r ≤ delta W V := by
  rintro _ ⟨I, B, _, _, _, _, T, h, rfl⟩
  refine ⟨div_nonneg (le_max_right _ _) h.le, (div_le_iff h).mpr ?_⟩
  rw [mul_comm]
  exact max_le (T.gain_le W V) (mul_nonneg h.le (delta_nonneg W V))

theorem ratio_attained (W : Channel S X) (V : Channel S Y) (hp : 0 < delta W V) :
    delta W V ∈ ratios W V (fun t => max t 0) := by
  obtain ⟨T, m, e⟩ := saturated_probe W V hp
  refine ⟨Y, Bool, inferInstance, inferInstance, inferInstance, inferInstance, T,
    by rw [m]; norm_num, ?_⟩
  dsimp only
  rw [m, e, max_eq_left (by linarith : 0 ≤ delta W V / 4)]
  ring

theorem abs_ratio_bounds (W : Channel S X) (V : Channel S Y) :
    ∀ r ∈ ratios W V abs, 0 ≤ r ∧ r ≤ distance W V := by
  rintro _ ⟨I, B, _, _, _, _, T, h, rfl⟩
  refine ⟨div_nonneg (abs_nonneg _) h.le, (div_le_iff h).mpr ?_⟩
  rw [mul_comm]
  have hr := T.gain_le V W
  rw [T.gain_swap W V] at hr
  exact abs_le.mpr ⟨neg_le.mp (hr.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) h.le)),
    (T.gain_le W V).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h.le)⟩

theorem abs_ratio_attained (W : Channel S X) (V : Channel S Y) (hp : 0 < distance W V) :
    distance W V ∈ ratios W V abs := by
  unfold distance at hp ⊢
  rcases le_total (delta V W) (delta W V) with h | h
  · rw [max_eq_left h] at hp ⊢
    obtain ⟨T, m, e⟩ := saturated_probe W V hp
    refine ⟨Y, Bool, inferInstance, inferInstance, inferInstance, inferInstance, T,
      by rw [m]; norm_num, ?_⟩
    rw [m, e, abs_of_pos (by linarith : 0 < delta W V / 4)]
    ring
  · rw [max_eq_right h] at hp ⊢
    obtain ⟨T, m, e⟩ := saturated_probe V W hp
    refine ⟨X, Bool, inferInstance, inferInstance, inferInstance, inferInstance, T,
      by rw [m]; norm_num, ?_⟩
    rw [m, T.gain_swap V W, e, abs_neg, abs_of_pos (by linarith : 0 < delta V W / 4)]
    ring

theorem sup_or_zero {R : Set ℝ} {v : ℝ} (nn : 0 ≤ v)
    (bounds : ∀ r ∈ R, 0 ≤ r ∧ r ≤ v) (attained : 0 < v → v ∈ R) :
    sSup R = v := by
  rcases nn.eq_or_lt with e | h
  · rcases R.eq_empty_or_nonempty with empty | ne
    · rw [empty, Real.sSup_empty, e]
    · exact le_antisymm (csSup_le ne fun r hr => (bounds r hr).2)
        (e.ge.trans (Real.sSup_nonneg R fun r hr => (bounds r hr).1))
  · exact IsGreatest.csSup_eq ⟨attained h, fun _ hr => (bounds _ hr).2⟩

theorem normalized_sup (W : Channel S X) (V : Channel S Y) :
    sSup (ratios W V (fun t => max t 0)) = delta W V :=
  sup_or_zero (delta_nonneg W V) (ratio_bounds W V) (ratio_attained W V)

theorem normalized_abs_sup (W : Channel S X) (V : Channel S Y) :
    sSup (ratios W V abs) = distance W V :=
  sup_or_zero (distance_nonneg W V) (abs_ratio_bounds W V) (abs_ratio_attained W V)

section Epsilon
variable [Fintype A] [Nonempty A]
variable {T : Task S A Bool} {D : Decision S A} {a : A} {ε : ℝ}

theorem Matches.gain (h : Matches T D a ε) (W : Channel S X) (V : Channel S Y) :
    T.gain W V = (D.probe a).gain W V := by
  have e {Z : Type} [Fintype Z] (E : Channel S Z) :
      ∑ x, T.F (col E x) = ε * (∑ s, D.prior s) + ∑ x, (D.probe a).F (col E x) := by
    have f (x : Z) : T.F (col E x) = ε * dot D.prior (col E x) + (D.probe a).F (col E x) := by
      rw [h.formula (col E x) (fun s => E.nn s x), D.probe_envelope _ (col E x) (fun s => E.nn s x)]
    simp_rw [f, sum_add_distrib, ← mul_sum, sum_dot]
  unfold Task.gain Task.price
  rw [e W, e V]
  ring

def perturbedValues (W : Channel S X) (V : Channel S Y) : Set ℝ :=
  {r | ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
    (T : Task S A Bool) (D : Decision S A) (a : A) (ε : ℝ),
      Matches T D a ε ∧ 4 * T.gain W V = r}

theorem same_probe_values (W : Channel S X) (V : Channel S Y) :
    perturbedValues W V = probeValues W V := by
  ext r
  constructor
  · rintro ⟨A, f, n, T, D, a, ε, h, e⟩
    exact ⟨A, f, n, D, a, by rw [← h.gain W V, e]⟩
  · rintro ⟨A, f, n, D, a, e⟩
    exact ⟨A, f, n, D.probe a, D, a, 0, matches_zero D a, e⟩
end Epsilon

/-! Bounds before normalization. In particular, the cap bounds the
*sum* of the selected answer probabilities at any active coefficient. -/

namespace Task
open scoped Classical

variable [Fintype I] [Nonempty I] [Fintype B] (T : Task S I B)

theorem active_sum {d : B → I} (hd : Active T.coeff (some d)) :
    ∑ y, T.q (d y) y ≤ 1 := by
  obtain ⟨p, hp⟩ := hd
  obtain ⟨j, hj⟩ := low_eq fun i => dot (T.m i) p
  have hmin (i : I) : dot (T.m j) p ≤ dot (T.m i) p :=
    hj.symm.le.trans (low_le (fun i => dot (T.m i) p) i)
  have hpos : 0 < dot (T.m j) p := by
    obtain ⟨s, hs⟩ := low_eq p
    calc
      0 < p s := hp.1 s
      _ = ∑ t, T.m j t * p s := by rw [← sum_mul, T.m.total, one_mul]
      _ ≤ _ := sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hs.symm.le.trans (low_le p t)) (T.m.nn j t)
  apply le_of_mul_le_mul_right _ hpos
  rw [sum_mul, one_mul]
  calc
    _ ≤ ∑ y, T.q (d y) y * dot (T.m (d y)) p :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hmin (d y)) (T.q.nn _ _)
    _ = T.F p := by rw [T.F_eq, chamber_min hp, T.expand]
    _ ≤ dot T.c p := min_le_left _ _
    _ ≤ _ := dot_mono (T.cap j) fun s => (hp.1 s).le

theorem M_le_card : T.M ≤ (Fintype.card S : ℝ) := by
  have h (i : {j // Active T.coeff j}) (s : S) :
      pruned T.coeff i s ∈ Set.Icc (0 : ℝ) 1 := by
    rcases i with ⟨_ | d, hd⟩
    · let j := Classical.arbitrary I
      exact ⟨T.nn s, (T.cap j s).trans (T.m.le_one j s)⟩
    · change ∑ y, T.q (d y) y * T.m (d y) s ∈ Set.Icc (0 : ℝ) 1
      exact ⟨sum_nonneg fun y _ => mul_nonneg (T.q.nn _ _) (T.m.nn _ _),
        (sum_le_sum fun y _ =>
          mul_le_of_le_one_right (T.q.nn (d y) y) (T.m.le_one (d y) s)).trans
            (T.active_sum hd)⟩
  refine (mass_le (pruned T.coeff) (fun _ => 0) (fun _ => 1) h).trans_eq ?_
  simp

def Q := ∑ y, low (fun i => T.q i y)

theorem Q_unit : T.Q ∈ Set.Icc (0 : ℝ) 1 := by
  let j := Classical.arbitrary I
  exact ⟨sum_nonneg fun y _ => le_low fun i => T.q.nn i y,
    (sum_le_sum fun y _ => low_le (fun i => T.q i y) j).trans_eq (T.q.total j)⟩

theorem survival (E : Channel S X) :
    ∑ x, T.F (col E x) ∈ Set.Icc (T.C * T.Q) (min T.C T.Q) := by
  have hp (x : X) (s : S) : 0 ≤ col E x s := E.nn s x
  constructor
  · calc
      T.C * T.Q = ∑ x, dot T.c (col E x) * T.Q := by rw [← sum_mul, sum_dot]; rfl
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        have hc := dot_nn T.nn (hp x)
        apply le_min (mul_le_of_le_one_right hc T.Q_unit.2)
        rw [Q, mul_sum]
        apply sum_le_sum
        intro y _
        rw [mul_comm]
        apply le_low
        intro i
        exact mul_le_mul (low_le (fun j => T.q j y) i)
          (dot_mono (T.cap i) (hp x)) hc (T.q.nn i y)
  · apply le_min
    · exact (sum_le_sum (s := Finset.univ) fun x _ =>
        min_le_left (dot T.c (col E x)) (∑ y, T.answer (col E x) y)).trans_eq (sum_dot E T.c)
    · calc
        _ ≤ ∑ x, ∑ y, T.answer (col E x) y := sum_le_sum fun _ _ => min_le_right _ _
        _ = ∑ y, ∑ x, T.answer (col E x) y := sum_comm
        _ ≤ T.Q := by
          apply sum_le_sum
          intro y _
          apply le_low
          intro i
          calc
            _ ≤ ∑ x, T.q i y * dot (T.m i) (col E x) := sum_le_sum fun x _ =>
              low_le (fun j => T.q j y * dot (T.m j) (col E x)) i
            _ = T.q i y := by rw [← mul_sum, sum_dot, T.m.total, mul_one]

theorem gain_range (W : Channel S X) (V : Channel S Y) :
    T.gain W V ≤ min T.C T.Q - T.C * T.Q := by
  rw [gain, price, price]
  linarith [(T.survival W).2, (T.survival V).1]

theorem abs_gain_quarter (W : Channel S X) (V : Channel S Y) :
    |T.gain W V| ≤ min T.C T.Q - T.C * T.Q ∧ min T.C T.Q - T.C * T.Q ≤ 1 / 4 := by
  have h := T.gain_range V W
  rw [T.gain_swap W V] at h
  refine ⟨abs_le.mpr ⟨neg_le.mp h, T.gain_range W V⟩, ?_⟩
  let u := min T.C T.Q
  have hn : 0 ≤ u := le_min (sum_nonneg fun s _ => T.nn s) T.Q_unit.1
  have hm : u * u ≤ T.C * T.Q :=
    mul_le_mul (min_le_left _ _) (min_le_right _ _) hn
      (sum_nonneg fun s _ => T.nn s)
  change u - _ ≤ _
  nlinarith [sq_nonneg (u - 1 / 2)]

theorem raw_upper (W : Channel S X) (V : Channel S Y) :
    T.gain W V ≤ min (1 / 4) ((Fintype.card S : ℝ) * delta W V) :=
  le_min (((le_abs_self _).trans (T.abs_gain_quarter W V).1).trans (T.abs_gain_quarter W V).2)
    ((T.gain_le W V).trans (mul_le_mul_of_nonneg_right T.M_le_card (delta_nonneg W V)))
end Task

def rawGains (W : Channel S X) (V : Channel S Y) : Set ℝ :=
  {r | ∃ (I B : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype B) (_ : Nonempty B)
    (T : Task S I B), T.gain W V = r}

theorem raw_bounds (W : Channel S X) (V : Channel S Y) :
    delta W V / 4 ≤ sSup (rawGains W V) ∧
      sSup (rawGains W V) ≤ min (1 / 4) ((Fintype.card S : ℝ) * delta W V) := by
  obtain ⟨D, h⟩ := best_probe W V
  let a := Classical.arbitrary Y
  have hm : delta W V / 4 ∈ rawGains W V :=
    ⟨Y, Bool, inferInstance, inferInstance, inferInstance, inferInstance, D.probe a, h a⟩
  have hu : ∀ r ∈ rawGains W V, r ≤ min (1 / 4) ((Fintype.card S : ℝ) * delta W V) := by
    rintro _ ⟨I, B, _, _, _, _, T, rfl⟩
    exact T.raw_upper W V
  exact ⟨le_csSup ⟨_, fun _ => hu _⟩ hm, csSup_le ⟨_, hm⟩ hu⟩

/-! A check against a tempting change to (8). Keeping every coefficient
includes the full probability row for every constant input selection. -/

namespace Task
open scoped Classical
variable [Fintype I] [Nonempty I] [Fintype B] (T : Task S I B)

def fullMass := mass T.coeff

theorem fullMass_lower : 1 - T.C ≤ T.fullMass := by
  let i := Classical.arbitrary I
  have e (s : S) : T.coeff (some fun _ => i) s = T.m i s := by
    simp only [coeff, ← sum_mul, T.q.total, one_mul]
  calc
    _ = ∑ s, (T.m i s - T.c s) := by rw [sum_sub_distrib, T.m.total]; rfl
    _ ≤ _ := by
      apply sum_le_sum
      intro s _
      exact sub_le_sub ((e s).symm.le.trans
        (le_high (fun j => T.coeff j s) (some fun _ => i)))
          (low_le (fun j => T.coeff j s) none)
end Task

theorem Decision.unpruned_half [Fintype A] [Nonempty A] (D : Decision S A) (a : A)
    (W : Channel S X) (V : Channel S Y) :
    1 / 2 ≤ (D.probe a).fullMass ∧
      max ((D.probe a).gain W V) 0 / (D.probe a).fullMass ≤ delta W V / 2 := by
  have hc : (D.probe a).C ≤ 1 / 2 := (D.z_bounds a).2
  have hm : 1 / 2 ≤ (D.probe a).fullMass :=
    le_trans (by linarith) (D.probe a).fullMass_lower
  refine ⟨hm, (div_le_iff (by linarith : 0 < (D.probe a).fullMass)).mpr ?_⟩
  rw [D.probe_gain a W V]
  have hd := delta_nonneg W V
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ delta W V / 2))
  exact max_le (by linarith [risk_gap_le W V D]) (by linarith)

/-! Kernel dependency audit. -/

#print axioms mixed_lower_bound
#print axioms tv_positive_part
#print axioms optimum
#print axioms delta_zero_iff
#print axioms column_stochastic_iff
#print axioms test_max
#print axioms test_min
#print axioms saddle
#print axioms outer_min
#print axioms outer_max
#print axioms minimax
#print axioms risk_gap_le
#print axioms risk_max
#print axioms all_risks_max
#print axioms prune_exact
#print axioms active_transfer
#print axioms normalize
#print axioms Task.F_eq
#print axioms Task.zero_linear
#print axioms Task.zero_gain
#print axioms Task.gain_scaled
#print axioms Task.gain_le
#print axioms Matches.formula
#print axioms same_probe_values
#print axioms Decision.probe_price
#print axioms Decision.probe_mass
#print axioms probe_max
#print axioms abs_probe_max
#print axioms garbling_iff
#print axioms saturated_probe
#print axioms normalized_sup
#print axioms normalized_abs_sup
#print axioms Task.M_le_card
#print axioms Task.abs_gain_quarter
#print axioms raw_bounds
#print axioms Decision.unpruned_half

end Deficiency
