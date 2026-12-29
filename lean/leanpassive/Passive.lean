import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
noncomputable section
namespace Passive

/-! Passive comparison for finite stochastic tables. All optimization statements
include attainment. The ambient norm on functions is the sup norm. -/

variable {S Z U I Y : Type} [Fintype S] [Fintype Z] [Fintype U] [Fintype I] [Fintype Y]

def pair (x h : S → ℝ) : ℝ := ∑ s, x s * h s

lemma pair_comm (x h : S → ℝ) : pair x h = pair h x := by
  simp only [pair, mul_comm]

@[simp] lemma pair_sub (x y h : S → ℝ) : pair (x - y) h = pair x h - pair y h := by
  simp only [pair, Pi.sub_apply, sub_mul, sum_sub_distrib]

@[simp] lemma pair_add (x y h : S → ℝ) : pair (x + y) h = pair x h + pair y h := by
  simp only [pair, Pi.add_apply, add_mul, sum_add_distrib]

@[simp] lemma pair_scale (a : ℝ) (x h : S → ℝ) : pair (a • x) h = a * pair x h := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

@[simp] lemma pair_zero (h : S → ℝ) : pair 0 h = 0 := by simp [pair]

structure Channel (S Z : Type) [Fintype Z] where
  e : S → Z → ℝ
  pos : ∀ s z, 0 ≤ e s z
  row : ∀ s, ∑ z, e s z = 1

namespace Channel
variable (E : Channel S Z)

def col (z : Z) (s : S) := E.e s z

def nulls : Submodule ℝ (S → ℝ) where
  carrier := {x | ∀ z, pair x (E.col z) = 0}
  zero_mem' := by intro z; simp
  add_mem' := by intro x y hx hy z; simp [hx z, hy z]
  smul_mem' := by intro a x hx z; simp [hx z]

def mix : (Z → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f s := ∑ z, E.e s z * f z
  map_add' := by intro f g; ext; simp [mul_add, sum_add_distrib]
  map_smul' := by
    intro a f; ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def cols := LinearMap.range E.mix

lemma col_mem (z : Z) : E.col z ∈ E.cols := by
  classical
  refine ⟨fun k => if k = z then 1 else 0, ?_⟩
  ext s
  change ∑ k, E.e s k * (if k = z then (1 : ℝ) else 0) = E.e s z
  simp [mul_ite]

lemma const_mem (a : ℝ) : (fun _ => a) ∈ E.cols := by
  refine ⟨fun _ => a, ?_⟩
  ext s
  change ∑ z, E.e s z * a = a
  rw [← sum_mul, E.row, one_mul]

lemma orth {x h : S → ℝ} (hx : x ∈ E.nulls) (hh : h ∈ E.cols) : pair x h = 0 := by
  obtain ⟨f, rfl⟩ := hh
  change ∑ s, x s * (∑ z, E.e s z * f z) = 0
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro z _
  rw [← sum_mul, show ∑ s, x s * E.e s z = 0 from hx z, zero_mul]

lemma centered {x : S → ℝ} (hx : x ∈ E.nulls) : ∑ s, x s = 0 := by
  simpa [pair] using E.orth hx (E.const_mem 1)

end Channel

structure Task (S I Y : Type) [Fintype S] [Fintype Y] where
  m : I → S → ℝ
  c : S → ℝ
  q : I → Y → ℝ
  initial : ∀ i, ∑ s, m i s = 1
  available : ∀ s, 0 ≤ c s
  cap : ∀ i s, c s ≤ m i s
  target : ∀ i y, 0 ≤ q i y
  total : ∀ i, ∑ y, q i y = 1

abbrev Table (S I Y : Type) := I → S → Y → ℝ

/-- At an unread state, stop with subprobabilities p(s,y), otherwise read.
Both known-input branches have independent choices of output kernels. -/
structure Policy (S I Y : Type) [Fintype Y] where
  p : S → Y → ℝ
  newK : Table S I Y
  oldK : Table S I Y
  stop_nn : ∀ s y, 0 ≤ p s y
  stop_le : ∀ s, ∑ y, p s y ≤ 1
  new_nn : ∀ i s y, 0 ≤ newK i s y
  old_nn : ∀ i s y, 0 ≤ oldK i s y
  new_row : ∀ i s, ∑ y, newK i s y = 1
  old_row : ∀ i s, ∑ y, oldK i s y = 1

variable (T : Task S I Y) (E : Channel S Z) (P : Policy S I Y)
def fresh (s : S) := T.c s * (1 - ∑ y, P.p s y)

def joint : Table S I Y := fun i s y =>
  T.c s * P.p s y + fresh T P s * P.newK i s y + (T.m i s - T.c s) * P.oldK i s y

def cost := ∑ s, fresh T P s

/-- Joint report/answer law. No conditioning on a positive-probability report. -/
def exactLaw : Prop := ∀ i y z,
  (∑ s, joint T P i s y * E.e s z) = (∑ s, T.m i s * E.e s z) * T.q i y

def feasible (B : Table S I Y) : Prop :=
  (∀ i s y, 0 ≤ B i s y) ∧ (∀ i s, ∑ y, B i s y = T.m i s) ∧
  ∀ i y, (fun s => B i s y - T.q i y * T.m i s) ∈ E.nulls

lemma joint_nonneg (i : I) (s : S) (y : Y) : 0 ≤ joint T P i s y :=
  add_nonneg (add_nonneg (mul_nonneg (T.available s) (P.stop_nn s y))
    (mul_nonneg (mul_nonneg (T.available s) (sub_nonneg.mpr (P.stop_le s)))
      (P.new_nn i s y))) (mul_nonneg (sub_nonneg.mpr (T.cap i s)) (P.old_nn i s y))

lemma joint_row (i : I) (s : S) : ∑ y, joint T P i s y = T.m i s := by
  simp only [joint, sum_add_distrib, ← mul_sum, P.new_row, P.old_row, fresh]
  ring

lemma law_iff : exactLaw T E P ↔ feasible T E (joint T P) := by
  unfold exactLaw feasible
  rw [and_iff_right (joint_nonneg T P), and_iff_right (joint_row T P)]
  change _ ↔ ∀ i y z, ∑ s, (joint T P i s y - T.q i y * T.m i s) * E.e s z = 0
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, sub_eq_zero]
  simp only [mul_comm (T.q _ _)]

variable [Nonempty I]

def common (B : Table S I Y) (s : S) (y : Y) :=
  univ.inf' univ_nonempty (fun i => B i s y)

def retained (B : Table S I Y) := ∑ s, min (T.c s) (∑ y, common B s y)

def initialUnread := ∑ s, T.c s

lemma policy_bound : initialUnread T - retained T (joint T P) ≤ cost T P := by
  unfold initialUnread retained cost
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  have h : T.c s * (∑ y, P.p s y) ≤ min (T.c s) (∑ y, common (joint T P) s y) := by
    refine le_min (mul_le_of_le_one_right (T.available s) (P.stop_le s)) ?_
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    apply le_inf'
    intro i _
    exact le_trans (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (T.available s) (sub_nonneg.mpr (P.stop_le s))) (P.new_nn i s y)))
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (T.cap i s)) (P.old_nn i s y)))
  unfold fresh
  linarith


/-- Realize the capped common mass as conditional stopping probabilities.
The zero cases need no normalization. -/
lemma thin (c : ℝ) (b : Y → ℝ) (hc : 0 ≤ c) (hb : ∀ y, 0 ≤ b y) :
    ∃ p : Y → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y, p y) ≤ 1 ∧
      (∀ y, c * p y ≤ b y) ∧ c * (∑ y, p y) = min c (∑ y, b y) := by
  let t := max c (∑ y, b y)
  have hc' : c ≤ t := le_max_left _ _
  have hb' : (∑ y, b y) ≤ t := le_max_right _ _
  rcases (hc.trans hc').eq_or_lt with h | h
  · have : c = 0 := by linarith
    subst c
    refine ⟨fun _ => 0, fun _ => le_rfl, by simp, by simpa, ?_⟩
    rw [zero_mul, min_eq_left (sum_nonneg fun y _ => hb y)]
  refine ⟨fun y => b y / t, fun y => div_nonneg (hb y) h.le, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, div_le_iff h, one_mul]
    exact hb'
  · intro y
    rw [← mul_div_assoc, div_le_iff h, mul_comm]
    exact mul_le_mul_of_nonneg_left hc' (hb y)
  · rw [← Finset.sum_div, ← mul_div_assoc, div_eq_iff h.ne']
    dsimp only [t]
    rcases le_total c (∑ y, b y) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, mul_comm]

lemma normalize (b q : Y → ℝ) (hb : ∀ y, 0 ≤ b y)
    (hq : ∀ y, 0 ≤ q y) (ht : ∑ y, q y = 1) :
    ∃ k : Y → ℝ, (∀ y, 0 ≤ k y) ∧ (∑ y, k y) = 1 ∧
      ∀ y, (∑ j, b j) * k y = b y := by
  rcases (sum_nonneg (s := univ) fun y _ => hb y).eq_or_lt with h | h
  · refine ⟨q, hq, ht, fun y => ?_⟩
    rw [← h, zero_mul]
    exact le_antisymm (hb y) ((single_le_sum (fun i _ => hb i) (mem_univ y)).trans h.ge)
  refine ⟨fun y => b y / ∑ j, b j, fun y => div_nonneg (hb y) h.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self h.ne']
  · intro y
    rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ h.ne']

theorem realize {B : Table S I Y} (hb : feasible T E B) :
    ∃ P : Policy S I Y, joint T P = B ∧ cost T P = initialUnread T - retained T B := by
  have hs (s : S) := thin (T.c s) (common B s) (T.available s)
    (fun _ => le_inf' _ _ fun i _ => hb.1 i s _)
  choose p hp using hs
  let b : Table S I Y := fun i s y => B i s y - T.c s * p s y
  have hn (i : I) (s : S) (y : Y) : 0 ≤ b i s y :=
    sub_nonneg.mpr (((hp s).2.2.1 y).trans (inf'_le _ (mem_univ i)))
  have hk (i : I) (s : S) := normalize (b i s) (T.q i) (hn i s) (T.target i) (T.total i)
  choose k hk' using hk
  let R : Policy S I Y := ⟨p, k, k, fun s => (hp s).1, fun s => (hp s).2.1,
    fun i s => (hk' i s).1, fun i s => (hk' i s).1,
    fun i s => (hk' i s).2.1, fun i s => (hk' i s).2.1⟩
  refine ⟨R, ?_, ?_⟩
  · funext i s y
    have h := (hk' i s).2.2 y
    simp only [b, sum_sub_distrib, hb.2.1, ← mul_sum] at h
    change T.c s * p s y + T.c s * (1 - ∑ j, p s j) * k i s y +
      (T.m i s - T.c s) * k i s y = B i s y
    linarith
  · unfold cost initialUnread retained
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    change T.c s * (1 - ∑ j, p s j) = _
    rw [mul_sub, mul_one, (hp s).2.2.2]

lemma closed_all {A D : Type} [TopologicalSpace A] {p : A → D → Prop}
    (h : ∀ d, IsClosed {x | p x d}) : IsClosed {x | ∀ d, p x d} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

lemma feasible_compact : IsCompact {B | feasible T E B} := by
  have ev (i : I) (s : S) (y : Y) : Continuous fun B : Table S I Y => B i s y :=
    (continuous_apply y).comp ((continuous_apply s).comp (continuous_apply i))
  refine (isCompact_Icc (a := (0 : Table S I Y)) (b := fun i s _ => T.m i s)).of_isClosed_subset
    ?_ ?_
  · apply IsClosed.inter
    · exact closed_all fun i => closed_all fun s => closed_all fun y =>
        isClosed_le continuous_const (ev i s y)
    apply IsClosed.inter
    · exact closed_all fun i => closed_all fun s => isClosed_eq
        (continuous_finset_sum _ fun y _ => ev i s y) continuous_const
    apply closed_all
    intro i
    apply closed_all
    intro y
    exact E.nulls.closed_of_finiteDimensional.preimage
      (continuous_pi fun s => (ev i s y).sub continuous_const)
  · intro B h
    refine ⟨h.1, fun i s y => ?_⟩
    change B i s y ≤ T.m i s
    rw [← h.2.1 i s]
    exact single_le_sum (fun j _ => h.1 i s j) (mem_univ y)

lemma feasible_nonempty : {B | feasible T E B}.Nonempty := by
  refine ⟨fun i s y => T.q i y * T.m i s, fun i s y => mul_nonneg
    (T.target i y) ((T.available s).trans (T.cap i s)), ?_, ?_⟩
  · intro i s; rw [← sum_mul, T.total, one_mul]
  · intro i y; simp only [sub_self]; exact E.nulls.zero_mem

lemma retained_continuous : Continuous (retained T) := by
  apply continuous_finset_sum
  intro s _
  apply Continuous.min continuous_const
  apply continuous_finset_sum
  intro y _
  let f := fun (i : I) (B : Table S I Y) => B i s y
  have h : Continuous (univ.inf' univ_nonempty f) :=
    inf'_mem {g : Table S I Y → ℝ | Continuous g}
      (fun _ ha _ hb => Continuous.min ha hb) _ _ _ (fun i _ =>
        (continuous_apply y).comp ((continuous_apply s).comp (continuous_apply i)))
  have he : (fun B => common B s y) = univ.inf' univ_nonempty f := by
    funext B
    rw [Finset.inf'_apply]
    rfl
  rw [he]
  exact h

def costs := {r : ℝ | ∃ P, exactLaw T E P ∧ cost T P = r}
def price := sInf (costs T E)

/-- Formula (1), with an optimizer on both sides. -/
theorem elimination :
    IsLeast (costs T E) (price T E) ∧
    IsGreatest (retained T '' {B | feasible T E B}) (initialUnread T - price T E) := by
  obtain ⟨B, hb, hmax⟩ := (feasible_compact T E).exists_isMaxOn
    (feasible_nonempty T E) (retained_continuous T).continuousOn
  obtain ⟨R, hr, hc⟩ := realize T E hb
  have best : IsLeast (costs T E) (initialUnread T - retained T B) := by
    refine ⟨⟨R, (law_iff T E R).mpr (hr.symm ▸ hb), hc⟩, ?_⟩
    rintro _ ⟨P, hp, rfl⟩
    have h : retained T (joint T P) ≤ retained T B := hmax ((law_iff T E P).mp hp)
    exact (sub_le_sub_left h _).trans (policy_bound T P)
  unfold price
  rw [best.csInf_eq, sub_sub_cancel]
  refine ⟨best, ⟨B, hb, rfl⟩, ?_⟩
  rintro _ ⟨A, ha, rfl⟩
  exact hmax ha


theorem monotone_price (V : Channel S U) (h : E.nulls ≤ V.nulls) :
    price T V ≤ price T E := by
  obtain ⟨P, hp, he⟩ := (elimination T E).1.1
  obtain ⟨h₁,h₂,h₃⟩ := (law_iff T E P).mp hp
  exact (elimination T V).1.2
    ⟨P, (law_iff T V P).mpr ⟨h₁,h₂,fun i y => h (h₃ i y)⟩, he⟩

theorem price_nonneg : 0 ≤ price T E := by
  obtain ⟨P, _, he⟩ := (elimination T E).1.1
  rw [← he]
  exact sum_nonneg fun s _ => mul_nonneg (T.available s) (sub_nonneg.mpr (P.stop_le s))

/-! Binary reduction. The read mass a is arbitrary within [0,m]. -/

structure Probe (S : Type) [Fintype S] where
  m : S → ℝ
  a : S → ℝ
  d : ℝ
  mass : ∑ s, m s = 1
  bounds : ∀ s, 0 ≤ a s ∧ a s ≤ m s
  bias : |d| ≤ 1

namespace Probe
variable (p : Probe S)

def task : Task S Bool Bool where
  m _ := p.m
  c s := p.m s - p.a s
  q i y := if i = y then (1+p.d)/2 else (1-p.d)/2
  initial _ := p.mass
  available s := sub_nonneg.mpr (p.bounds s).2
  cap _ s := sub_le_self _ (p.bounds s).1
  target i y := by
    obtain ⟨h, h'⟩ := abs_le.mp p.bias
    dsimp only
    split <;> linarith
  total i := by cases i <;> simp [Fintype.sum_bool] <;> ring

def allowed (δ : S → ℝ) : Prop :=
  (fun s => δ s - p.d * p.m s) ∈ E.nulls ∧ ∀ s, |δ s| ≤ p.m s

def loss (δ : S → ℝ) := ∑ s, max (|δ s| - p.a s) 0

def diff (B : Table S Bool Bool) (s : S) := B true s true - B false s true

lemma forward {B : Table S Bool Bool} (h : feasible p.task E B) :
    allowed E p (diff B) := by
  constructor
  · have he : (fun s => diff B s - p.d * p.m s) =
        (fun s => B true s true - p.task.q true true * p.task.m true s) -
        (fun s => B false s true - p.task.q false true * p.task.m false s) := by
      funext s; simp [diff, task]; ring
    rw [he]
    exact E.nulls.sub_mem (h.2.2 true true) (h.2.2 false true)
  intro s
  have ht (i : Bool) : B i s true + B i s false = p.m s := by
    simpa only [Fintype.sum_bool, task] using h.2.1 i s
  unfold diff
  rw [abs_sub_le_iff]
  constructor <;> linarith [ht true, ht false, h.1 true s true, h.1 false s true,
    h.1 true s false, h.1 false s false]

lemma reverse {δ : S → ℝ} (h : allowed E p δ) :
    ∃ B, feasible p.task E B ∧ diff B = δ := by
  let B : Table S Bool Bool := fun i s y =>
    if i = y then (p.m s + δ s)/2 else (p.m s - δ s)/2
  refine ⟨B, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i s y
    obtain ⟨ha, hb⟩ := abs_le.mp (h.2 s)
    dsimp only [B]
    split <;> linarith
  · intro i s
    cases i <;> simp [Fintype.sum_bool, B, task] <;> ring
  · intro i y
    have he : (fun s => B i s y - p.task.q i y * p.task.m i s) =
        (if i = y then (1/2 : ℝ) else -1/2) • (fun s => δ s - p.d * p.m s) := by
      funext s
      by_cases hi : i = y <;> simp [B, task, hi] <;> ring
    rw [he]
    exact E.nulls.smul_mem _ h.1
  · funext s; simp [diff, B]; ring

lemma common_bool (B : Table S Bool Bool) (s : S) (y : Bool) :
    common B s y = min (B true s y) (B false s y) := by
  apply le_antisymm
  · exact le_min (inf'_le _ (mem_univ true)) (inf'_le _ (mem_univ false))
  apply le_inf'
  intro i _
  cases i
  · exact min_le_right _ _
  · exact min_le_left _ _

lemma cost_loss {B : Table S Bool Bool} (h : feasible p.task E B) :
    initialUnread p.task - retained p.task B = p.loss (diff B) := by
  unfold initialUnread retained loss
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  have ht (i : Bool) : B i s true + B i s false = p.m s := by
    simpa only [Fintype.sum_bool, task] using h.2.1 i s
  have he : ∑ y, common B s y = p.m s - |diff B s| := by
    rw [Fintype.sum_bool, common_bool, common_bool, diff]
    rcases le_total (B true s true) (B false s true) with he | he
    · rw [min_eq_left he, min_eq_right (show B false s false ≤ B true s false by
        linarith [ht true, ht false]), abs_of_nonpos (sub_nonpos.mpr he)]
      linarith [ht false]
    · rw [min_eq_right he, min_eq_left (show B true s false ≤ B false s false by
        linarith [ht true, ht false]), abs_of_nonneg (sub_nonneg.mpr he)]
      linarith [ht true]
  rw [he]
  change p.m s - p.a s - min (p.m s - p.a s) _ = _
  rcases le_total |diff B s| (p.a s) with ha | ha
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- Formula (2). Neither a zero sum condition nor a sign constraint on δ is needed. -/
theorem binary_price : IsLeast (p.loss '' {δ | allowed E p δ}) (price p.task E) := by
  have he := (elimination p.task E).2
  constructor
  · obtain ⟨B,hb,hval⟩ := he.1
    refine ⟨diff B, forward E p hb, ?_⟩
    rw [← cost_loss E p hb, hval, sub_sub_cancel]
  rintro _ ⟨δ,hd,rfl⟩
  obtain ⟨B,hb,rfl⟩ := reverse E p hd
  have hle : retained p.task B ≤ initialUnread p.task - price p.task E := he.2 ⟨B,hb,rfl⟩
  rw [← cost_loss E p hb]
  linarith

end Probe


/-! The row norm and the attained distance to the null space. -/

def L (x : S → ℝ) := ∑ s, |x s|

lemma L_nonneg (x : S → ℝ) : 0 ≤ L x := sum_nonneg fun _ _ => abs_nonneg _

@[simp] lemma L_zero : L (0 : S → ℝ) = 0 := by simp [L]

lemma coord (x : S → ℝ) (s : S) : |x s| ≤ L x :=
  single_le_sum (fun i _ => abs_nonneg (x i)) (mem_univ s)

lemma L_eq_zero {x : S → ℝ} : L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext s
    exact abs_eq_zero.mp (le_antisymm ((coord x s).trans h.le) (abs_nonneg _))
  rintro rfl
  exact L_zero

lemma L_cont : Continuous (L (S := S)) :=
  continuous_finset_sum _ fun s _ => (continuous_apply s).abs

lemma L_add (x y : S → ℝ) : L (x+y) ≤ L x + L y := by
  simp only [L, Pi.add_apply, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

lemma L_scale {a : ℝ} (ha : 0 ≤ a) (x : S → ℝ) : L (a • x) = a * L x := by
  simp only [L, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha, mul_sum]

lemma L_sym (x y : S → ℝ) : L (x-y) = L (y-x) := by
  simp only [L, Pi.sub_apply, abs_sub_comm (x _) (y _)]

lemma positive_half {x : S → ℝ} (h : ∑ s, x s = 0) :
    (∑ s, max (x s) 0) = L x / 2 := by
  have he (s : S) : 2 * max (x s) 0 = |x s| + x s := by
    rcases le_total (x s) 0 with h' | h'
    · rw [max_eq_right h', abs_of_nonpos h']; ring
    · rw [max_eq_left h', abs_of_nonneg h']; ring
  have hh : 2 * (∑ s, max (x s) 0) = L x + 0 := by
    simp only [mul_sum, he, sum_add_distrib, h, L]
  linarith

lemma balanced_coord {x : S → ℝ} (h : ∑ s, x s = 0) (s : S) : |x s| ≤ L x / 2 := by
  have hp (v : S → ℝ) (hv : ∑ i, v i = 0) : v s ≤ L v / 2 := by
    rw [← positive_half hv]
    exact (le_max_left _ (0 : ℝ)).trans
      (single_le_sum (fun i _ => le_max_right (v i) 0) (mem_univ s))
  have hn := hp (-x) (by simp [sum_neg_distrib, h])
  simp only [Pi.neg_apply, L, abs_neg] at hn
  exact abs_le.mpr ⟨neg_le.mp hn, hp x h⟩

def distance (x : S → ℝ) := sInf ((fun u => L (x-u)) '' (E.nulls : Set (S → ℝ)))

theorem nearest (x : S → ℝ) :
    IsLeast ((fun u => L (x-u)) '' (E.nulls : Set (S → ℝ))) (distance E x) := by
  let K := {u : S → ℝ | u ∈ E.nulls ∧ L (x-u) ≤ L x}
  have hc : IsCompact K := by
    refine (isCompact_Icc (a := fun s => x s - L x) (b := fun s => x s + L x)).of_isClosed_subset
      (E.nulls.closed_of_finiteDimensional.inter
        (isClosed_le (L_cont.comp (continuous_const.sub continuous_id)) continuous_const)) ?_
    intro u hu
    have hb (s : S) := abs_le.mp ((coord (x-u) s).trans hu.2)
    simp only [Pi.sub_apply] at hb
    exact ⟨fun s => by dsimp only; linarith [hb s], fun s => by dsimp only; linarith [hb s]⟩
  have h0 : (0 : S → ℝ) ∈ K := ⟨E.nulls.zero_mem, by simp⟩
  obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn ⟨0,h0⟩
    (show Continuous (fun v => L (x-v)) from
      L_cont.comp (continuous_const.sub continuous_id)).continuousOn
  have best : IsLeast ((fun v => L (x-v)) '' (E.nulls : Set (S → ℝ))) (L (x-u)) := by
    refine ⟨⟨u,hu.1,rfl⟩, ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    rcases le_total (L (x-v)) (L x) with h | h
    · exact hmin (show v ∈ K from ⟨hv,h⟩)
    exact hu.2.trans h
  unfold distance
  rw [best.csInf_eq]
  exact best

lemma distance_le (x : S → ℝ) {u : S → ℝ} (hu : u ∈ E.nulls) : distance E x ≤ L (x-u) :=
  (nearest E x).2 ⟨u,hu,rfl⟩

lemma distance_self (x : S → ℝ) : distance E x ≤ L x := by
  simpa using distance_le E x E.nulls.zero_mem

lemma distance_nn (x : S → ℝ) : 0 ≤ distance E x := by
  obtain ⟨u,_,h⟩ := (nearest E x).1
  exact h ▸ L_nonneg (x-u)

lemma distance_zero (x : S → ℝ) : distance E x = 0 ↔ x ∈ E.nulls := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := (nearest E x).1
    have hx := sub_eq_zero.mp (L_eq_zero.mp (he.trans h))
    exact hx.symm ▸ hu
  intro hx
  exact le_antisymm (by simpa using distance_le E x hx) (distance_nn E x)

namespace Probe
variable (p : Probe S)

/-- The lower bound needs centering but has no radius restriction. -/
theorem half_lower {x : S → ℝ} (ha : ∀ s, p.a s = p.d * p.m s + x s)
    (hx : ∑ s, x s = 0) : distance E x / 2 ≤ price p.task E := by
  obtain ⟨δ, hδ, hval⟩ := (binary_price E p).1
  let u := fun s => δ s - p.d * p.m s
  have hu : u ∈ E.nulls := hδ.1
  have hz : ∑ s, (u-x) s = 0 := by simp [sum_sub_distrib, E.centered hu, hx]
  rw [← hval]
  calc
    distance E x / 2 ≤ L (x-u) / 2 := div_le_div_of_nonneg_right (distance_le E x hu) (by norm_num)
    _ = ∑ s, max ((u-x) s) 0 := by rw [L_sym, positive_half hz]
    _ ≤ p.loss δ := by
      apply sum_le_sum
      intro s _
      apply max_le_max _ le_rfl
      simp only [u, Pi.sub_apply, ha]
      linarith [le_abs_self (δ s)]

/-- Formula (3), writing the minimum over states as pointwise bounds. -/
theorem small_radius {x : S → ℝ} (ha : ∀ s, p.a s = p.d * p.m s + x s)
    (hx : ∑ s, x s = 0) (hr : ∀ s, L x ≤ min p.d (1-p.d) * p.m s) :
    price p.task E = distance E x / 2 := by
  refine le_antisymm ?_ (half_lower E p ha hx)
  obtain ⟨u,hu,hval⟩ := (nearest E x).1
  change L (x-u) = distance E x at hval
  have hz := E.centered hu
  have hbound : L u ≤ 2 * L x := by
    have ht := L_add (u-x) x
    rw [sub_add_cancel, L_sym, hval] at ht
    linarith [distance_self E x]
  let δ := fun s => p.d * p.m s + u s
  have box (s : S) : 0 ≤ δ s ∧ δ s ≤ p.m s := by
    have hm := (p.bounds s).1.trans (p.bounds s).2
    have h₁ := (hr s).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm)
    have h₂ := (hr s).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm)
    have h := abs_le.mp (balanced_coord hz s)
    dsimp only [δ]
    constructor <;> linarith
  have hd : allowed E p δ := by
    constructor
    · simpa only [δ, add_sub_cancel_left] using (show u ∈ E.nulls from hu)
    · intro s; rw [abs_of_nonneg (box s).1]; exact (box s).2
  refine le_trans ((binary_price E p).2 ⟨δ,hd,rfl⟩) ?_
  have hz' : ∑ s, (u-x) s = 0 := by simp [sum_sub_distrib, hz, hx]
  change p.loss δ ≤ _
  rw [← hval, L_sym, ← positive_half hz']
  apply sum_le_sum
  intro s _
  rw [abs_of_nonneg (box s).1, ha]
  simp only [δ, Pi.sub_apply, add_sub_add_left_eq_sub, le_refl]

end Probe


/-! Linear separation in real coordinates. -/

lemma coordinates (f : (S → ℝ) →L[ℝ] ℝ) :
    ∃ h : S → ℝ, ∀ x, f x = pair x h := by
  classical
  let e := fun (i j : S) => if i = j then (1 : ℝ) else 0
  refine ⟨fun i => f (e i), fun x => ?_⟩
  have he : ∑ i, x i • e i = x := by
    funext j
    simp [Finset.sum_apply, e, mul_ite]
  calc
    f x = f (∑ i, x i • e i) := congrArg f he.symm
    _ = pair x (fun i => f (e i)) := by simp [map_sum, pair]

lemma all_scales {x h : S → ℝ} {a : ℝ}
    (hb : ∀ c : ℝ, a ≤ pair (c • x) h) : pair x h = 0 := by
  by_contra hn
  have he := hb ((a-1) / pair x h)
  rw [pair_scale, div_mul_cancel₀ _ hn] at he
  linarith

lemma col_of_orth {h : S → ℝ} (hh : ∀ x ∈ E.nulls, pair x h = 0) : h ∈ E.cols := by
  by_contra hn
  obtain ⟨f,a,hlt,hb⟩ := geometric_hahn_banach_point_closed E.cols.convex
    E.cols.closed_of_finiteDimensional hn
  obtain ⟨x,hx⟩ := coordinates f
  have hker : x ∈ E.nulls := by
    intro z
    rw [pair_comm]
    apply all_scales (a := a)
    intro c
    rw [← hx]
    exact (hb _ (E.cols.smul_mem c (E.col_mem z))).le
  have h0 := hb _ E.cols.zero_mem
  rw [map_zero] at h0
  rw [hx, pair_comm, hh x hker] at hlt
  exact lt_asymm hlt h0

variable (W : Channel S Z) (V : Channel S U)

theorem null_iff_col : W.nulls ≤ V.nulls ↔ V.cols ≤ W.cols := by
  constructor
  · intro h f hf
    exact col_of_orth W (fun x hx => V.orth (h hx) hf)
  intro h x hx z
  exact W.orth hx (h (V.col_mem z))

lemma distance_scale_le {t : ℝ} (ht : 0 ≤ t) (x : S → ℝ) :
    distance E (t • x) ≤ t * distance E x := by
  obtain ⟨u,hu,he⟩ := (nearest E x).1
  have h := distance_le E (t • x) (E.nulls.smul_mem t hu)
  rw [← smul_sub, L_scale ht] at h
  exact he ▸ h

lemma distance_scale {t : ℝ} (ht : 0 < t) (x : S → ℝ) :
    distance E (t • x) = t * distance E x := by
  apply le_antisymm (distance_scale_le E ht.le x)
  have h := distance_scale_le E (inv_nonneg.mpr ht.le) (t • x)
  rw [inv_smul_smul₀ ht.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h ht.le
  rwa [← mul_assoc, mul_inv_cancel ht.ne', one_mul] at h'

/-! Fixed probes with positive calibration. -/

def directions (S : Type) [Fintype S] : Set (S → ℝ) :=
  {u | (∑ s, u s) = 0 ∧ L u = 1}

lemma unit_direction {u : S → ℝ} (hz : ∑ s, u s = 0) (hn : u ≠ 0) :
    (L u)⁻¹ • u ∈ directions S := by
  have hp := (L_nonneg u).lt_of_ne (Ne.symm (mt L_eq_zero.mp hn))
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hz, mul_zero]
  rw [L_scale (inv_nonneg.mpr hp.le), inv_mul_cancel hp.ne']

section Calibration
variable [Nonempty S]

def uniform (S : Type) [Fintype S] : ℝ := 1 / (Fintype.card S : ℝ)
def radius (S : Type) [Fintype S] : ℝ := (1/2) * uniform S

lemma uniform_pos : 0 < uniform S :=
  one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

lemma radius_pos : 0 < radius S :=
  mul_pos (by norm_num : (0:ℝ) < 1/2) uniform_pos

lemma radius_L {u : S → ℝ} (hu : u ∈ directions S) : L (radius S • u) = radius S := by
  rw [L_scale radius_pos.le, hu.2, mul_one]

def fixed {u : S → ℝ} (hu : u ∈ directions S) : Probe S where
  m _ := uniform S
  a s := radius S + (radius S • u) s
  d := 1/2
  mass := by
    have hn : (Fintype.card S : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp [uniform, hn, nsmul_eq_mul]
  bounds s := by
    have h := abs_le.mp ((coord (radius S • u) s).trans (radius_L hu).le)
    dsimp only [radius] at *
    constructor <;> linarith
  bias := by rw [abs_le]; constructor <;> norm_num

theorem fixed_price {u : S → ℝ} (hu : u ∈ directions S) :
    price (fixed hu).task E = radius S * distance E u / 2 := by
  have hz : ∑ s, (radius S • u) s = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hu.1, mul_zero]
  rw [Probe.small_radius E (fixed hu) (fun _ => rfl) hz, distance_scale E radius_pos]
  intro s
  rw [radius_L hu]
  change radius S ≤ min (1/2) (1-1/2) * uniform S
  norm_num [radius]

theorem fixed_free {u : S → ℝ} (hu : u ∈ directions S) :
    price (fixed hu).task E = 0 ↔ u ∈ E.nulls := by
  rw [fixed_price, ← distance_zero E]
  simp [radius_pos.ne']

open Classical in
def disclosure (S : Type) [Fintype S] : Channel S S where
  e s z := if s = z then 1 else 0
  pos _ _ := by dsimp only; split <;> norm_num
  row s := by simp

lemma disclosure_distance (x : S → ℝ) : distance (disclosure S) x = L x := by
  classical
  obtain ⟨u,hu,he⟩ := (nearest (disclosure S) x).1
  have hz : u = 0 := by
    funext s
    simpa [pair, Channel.col, disclosure, mul_ite] using hu s
  simpa [hz] using he.symm

theorem calibration {u : S → ℝ} (hu : u ∈ directions S) :
    price (fixed hu).task (disclosure S) = 1 / (4 * Fintype.card S : ℝ) := by
  rw [fixed_price, disclosure_distance, hu.2]
  unfold radius uniform
  ring

theorem ratio {u : S → ℝ} (hu : u ∈ directions S) :
    price (fixed hu).task E / price (fixed hu).task (disclosure S) = distance E u := by
  rw [fixed_price, fixed_price, disclosure_distance, hu.2, mul_one,
    div_eq_iff (half_pos (radius_pos (S := S))).ne']
  ring

theorem witness (hf : ¬ V.cols ≤ W.cols) :
    ∃ u, ∃ hu : u ∈ directions S,
      price (fixed hu).task W = 0 ∧ 0 < price (fixed hu).task V := by
  have h : ¬ W.nulls ≤ V.nulls := mt (null_iff_col W V).mp hf
  change ¬ ∀ ⦃x⦄, x ∈ W.nulls → x ∈ V.nulls at h
  push_neg at h
  obtain ⟨x,hx,hn⟩ := h
  have hn0 : x ≠ 0 := fun he => hn (he.symm ▸ V.nulls.zero_mem)
  have hu := unit_direction (W.centered hx) hn0
  refine ⟨_,hu,(fixed_free W hu).mpr (W.nulls.smul_mem _ hx), ?_⟩
  apply (price_nonneg _ _).lt_of_ne
  intro he
  have hy := V.nulls.smul_mem (L x) ((fixed_free V hu).mp he.symm)
  rw [smul_inv_smul₀ (mt L_eq_zero.mp hn0)] at hy
  exact hn hy

/-- All finite input and answer alphabets. The converse only uses Bool. -/
theorem all_tasks_iff :
    (∀ (I Y : Type) [Fintype I] [Fintype Y] [Nonempty I] (T : Task S I Y),
      price T V ≤ price T W) ↔ V.cols ≤ W.cols := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨u,hu,hw,hv⟩ := witness W V hn
    exact (not_le.mpr hv) ((h Bool Bool (fixed hu).task).trans hw.le)
  intro h I Y _ _ _ T
  exact monotone_price T W V ((null_iff_col W V).mpr h)

end Calibration


section Gap
variable [Nonempty S]

def freeReadings : Set ℝ :=
  {r | ∃ u, ∃ hu : u ∈ directions S, price (fixed hu).task W = 0 ∧
    price (fixed hu).task V / price (fixed hu).task (disclosure S) = r}

def gapValues : Set ℝ :=
  distance V '' {u | u ∈ W.nulls ∧ L u = 1}

/-- The first measurement identifies the entire set of values, including an
empty spectrum when the null space is trivial. -/
theorem free_values : freeReadings W V = gapValues W V := by
  ext r
  constructor
  · rintro ⟨u,hu,h0,rfl⟩
    exact ⟨u,⟨(fixed_free W hu).mp h0,hu.2⟩,(ratio V hu).symm⟩
  rintro ⟨u,⟨hk,h1⟩,rfl⟩
  have hu : u ∈ directions S := ⟨W.centered hk,h1⟩
  exact ⟨u,hu,(fixed_free W hu).mpr hk,ratio V hu⟩

theorem directed_gap :
    IsLUB (insert 0 (freeReadings W V)) (sSup (insert 0 (gapValues W V))) := by
  rw [free_values]
  apply isLUB_csSup
  · exact ⟨0,Set.mem_insert _ _⟩
  refine ⟨1, ?_⟩
  rintro r (rfl|⟨u,hu,rfl⟩)
  · exact zero_le_one
  exact (distance_self V u).trans hu.2.le

def readings : Set ℝ := insert 0
  {r | ∃ u, ∃ hu : u ∈ directions S,
    max (price (fixed hu).task V - price (fixed hu).task W) 0 /
      price (fixed hu).task (disclosure S) = r}

lemma readings_eq : readings W V = insert 0
    ((fun u => max (distance V u - distance W u) 0) '' directions S) := by
  have val {u : S → ℝ} (hu : u ∈ directions S) :
      max (price (fixed hu).task V - price (fixed hu).task W) 0 /
        price (fixed hu).task (disclosure S) = max (distance V u - distance W u) 0 := by
    have hp : 0 < price (fixed hu).task (disclosure S) := by
      rw [fixed_price, disclosure_distance, hu.2, mul_one]
      exact half_pos radius_pos
    rw [← max_div_div_right hp.le, sub_div, zero_div, ratio V hu, ratio W hu]
  unfold readings
  congr 1
  ext r
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,(val hu).symm⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨u,hu,val hu⟩

end Gap

/-! A common separation argument for both norms. For an open ball excluded
from a convex set, a separating functional controls even boundary offsets. -/

lemma norm_separation (D : (S → ℝ) → ℝ) (hc : Continuous D)
    (hz : D 0 = 0) (add : ∀ u v, D (u+v) ≤ D u + D v)
    (scale : ∀ (t : ℝ), 0 ≤ t → ∀ u, D (t • u) = t * D u)
    {K : Set (S → ℝ)} (hK : Convex ℝ K) (h0 : (0 : S → ℝ) ∈ K)
    {x : S → ℝ} {r : ℝ} (hr : 0 < r) (hmin : ∀ y ∈ K, r ≤ D (x-y)) :
    ∃ h : S → ℝ, ∃ a : ℝ, 0 ≤ a ∧ a < pair x h ∧
      (∀ y ∈ K, pair y h ≤ a) ∧ ∀ b, D b ≤ r → pair b h ≤ pair x h - a := by
  let B := {y | D (x-y) < r}
  have ho : IsOpen B := isOpen_lt (hc.comp (continuous_const.sub continuous_id)) continuous_const
  have hv : Convex ℝ B := by
    intro y hy z hzz a b ha hb hab
    change D (x-y) < r at hy
    change D (x-z) < r at hzz
    change D (x - (a • y + b • z)) < r
    have he : x - (a • y + b • z) = a • (x-y) + b • (x-z) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [he]
    refine lt_of_le_of_lt (add _ _) ?_
    rw [scale a ha, scale b hb]
    have hm := mul_le_mul_of_nonneg_left hy.le ha
    have hn := mul_le_mul_of_nonneg_left hzz.le hb
    have ht : a*r + b*r = r := by rw [← add_mul, hab, one_mul]
    rcases ha.eq_or_lt with he | he
    · have hbp : 0 < b := by linarith
      linarith [mul_lt_mul_of_pos_left hzz hbp]
    linarith [mul_lt_mul_of_pos_left hy he]
  have hd : Disjoint B K := Set.disjoint_left.mpr fun y hy hk => (not_lt.mpr (hmin y hk)) hy
  obtain ⟨f,c,hf,hg⟩ := geometric_hahn_banach_open hv ho hK hd
  obtain ⟨h,hh⟩ := coordinates (-f)
  have ub (y) (hy : y ∈ K) : pair y h ≤ -c := by
    rw [← hh]; exact neg_le_neg (hg y hy)
  have lb (y) (hy : y ∈ B) : -c < pair y h := by
    rw [← hh]; exact neg_lt_neg (hf y hy)
  have hpos := lb x (show x ∈ B by change D (x-x) < r; simpa [hz] using hr)
  refine ⟨h,-c,by simpa using ub 0 h0,hpos,ub,?_⟩
  intro b hb
  by_contra! ht
  let t := (pair x h - -c) / pair b h
  have hp : 0 < pair x h - -c := sub_pos.mpr hpos
  have hbp := hp.trans ht
  have ht0 : 0 < t := div_pos hp hbp
  have ht1 : t < 1 := (div_lt_one hbp).mpr ht
  have hin : x - t • b ∈ B := by
    change D (x - (x - t • b)) < r
    rw [sub_sub_cancel, scale t ht0.le]
    exact (mul_le_mul_of_nonneg_left hb ht0.le).trans_lt (mul_lt_of_lt_one_left hr ht1)
  have hbad := lb _ hin
  rw [pair_sub, pair_scale, show t * pair b h = pair x h - -c from
    div_mul_cancel₀ _ hbp.ne'] at hbad
  linarith

lemma scales_zero {x h : S → ℝ} {a : ℝ} (hb : ∀ c : ℝ, pair (c • x) h ≤ a) :
    pair x h = 0 := by
  apply all_scales (a := -a)
  intro c
  have hc := hb (-c)
  simp only [pair_scale, neg_mul] at hc
  rw [pair_scale]
  exact neg_le.mp hc

lemma pair_bound (x h : S → ℝ) {r : ℝ} (hb : ∀ s, |h s| ≤ r) :
    pair x h ≤ L x * r := by
  unfold pair L
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

lemma pair_shift (x h : S → ℝ) (hx : ∑ s, x s = 0) (c : ℝ) :
    pair x (fun s => h s - c) = pair x h := by
  simp only [pair, mul_sub, sum_sub_distrib, ← sum_mul, hx, zero_mul, sub_zero]

lemma dual_witness (x : S → ℝ) :
    ∃ h ∈ E.cols, (∀ s, |h s| ≤ 1) ∧ distance E x ≤ pair x h := by
  rcases (distance_nn E x).eq_or_lt with he | hp
  · refine ⟨0,E.cols.zero_mem,by simp,?_⟩
    rw [pair_comm, pair_zero, he]
  obtain ⟨h,a,ha,hlt,hb,hc⟩ := norm_separation L L_cont L_zero L_add
    (fun _ ht => L_scale ht) E.nulls.convex E.nulls.zero_mem hp
    (fun _ hu => distance_le E x hu)
  have hm : h ∈ E.cols := col_of_orth E (fun u hu =>
    scales_zero (fun t => hb _ (E.nulls.smul_mem t hu)))
  let r := distance E x
  let t := r / (pair x h - a)
  have hp' := sub_pos.mpr hlt
  have ht : 0 ≤ t := (div_pos hp hp').le
  refine ⟨t • h, E.cols.smul_mem t hm, ?_, ?_⟩
  · classical
    intro i
    let e := fun j => if j = i then (1 : ℝ) else 0
    have he : L e = 1 := by simp [L, e, apply_ite abs]
    have he' : pair e h = h i := by simp [pair, e, ite_mul]
    have hb₁ := hc (r • e) (by rw [L_scale hp.le, he, mul_one])
    have hb₂ := hc (-(r • e)) (by
      have hn : L (-(r • e)) = L (r • e) := by simp [L]
      rw [hn, L_scale hp.le, he, mul_one])
    rw [pair_scale, he'] at hb₁
    rw [← neg_one_smul ℝ (r • e), pair_scale, pair_scale, he'] at hb₂
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht]
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_le_iff hp', one_mul, ← abs_of_nonneg (show 0 ≤ r from hp.le), ← abs_mul]
    exact abs_le.mpr ⟨by linarith, hb₁⟩
  · rw [pair_comm, pair_scale, pair_comm h]
    have he : t * (pair x h - a) = distance E x := div_mul_cancel₀ _ hp'.ne'
    linarith [mul_nonneg ht ha]


/-! The quotient by constants is represented by all representatives.
Amplitude and the distance below are invariant under shifts. -/

section Quotient
variable [Nonempty S]

def high (h : S → ℝ) := univ.sup' univ_nonempty h
def low (h : S → ℝ) := univ.inf' univ_nonempty h
def amp (h : S → ℝ) := (high h - low h) / 2
def mid (h : S → ℝ) := (high h + low h) / 2

lemma amp_le {h : S → ℝ} {r : ℝ} :
    amp h ≤ r ↔ ∀ i j, h i - h j ≤ 2 * r := by
  constructor
  · intro hh i j
    have hi : h i ≤ high h := le_sup' h (mem_univ i)
    have hj : low h ≤ h j := inf'_le h (mem_univ j)
    unfold amp at hh
    linarith
  intro hb
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := S)) h
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' (univ_nonempty (α := S)) h
  unfold amp high low
  rw [hi,hj]
  linarith [hb i j]

lemma shifted_amp (h : S → ℝ) (c : ℝ) : amp (fun s => h s - c) = amp h := by
  apply le_antisymm
  · apply amp_le.mpr
    intro i j
    dsimp only
    linarith [amp_le.mp (le_refl (amp h)) i j]
  apply amp_le.mpr
  intro i j
  have he := amp_le.mp (le_refl (amp (fun s => h s - c))) i j
  linarith

lemma shift_bound (h : S → ℝ) (s : S) : |h s - mid h| ≤ amp h := by
  have hi : h s ≤ high h := le_sup' h (mem_univ s)
  have hj : low h ≤ h s := inf'_le h (mem_univ s)
  unfold amp mid
  rw [abs_le]
  constructor <;> linarith

lemma amp_bound (h : S → ℝ) {r : ℝ} (hr : ∀ i, |h i| ≤ r) : amp h ≤ r := by
  apply amp_le.mpr
  intro i j
  linarith [abs_le.mp (hr i), abs_le.mp (hr j)]

lemma amp_norm (h : S → ℝ) : amp h ≤ ‖h‖ :=
  amp_bound h (fun i => by simpa using norm_le_pi_norm h i)

lemma amp_nn (h : S → ℝ) : 0 ≤ amp h :=
  (abs_nonneg _).trans (shift_bound h (Classical.arbitrary S))

lemma center_norm (h : S → ℝ) : ‖(fun s => h s - mid h)‖ ≤ amp h :=
  (pi_norm_le_iff_of_nonneg (amp_nn h)).mpr (fun s => by
    rw [Real.norm_eq_abs]; exact shift_bound h s)

theorem quotient_norm (h : S → ℝ) :
    IsLeast (Set.range (fun c : ℝ => ‖(fun s => h s - c)‖)) (amp h) := by
  have lb (c : ℝ) : amp h ≤ ‖(fun s => h s - c)‖ := by
    simpa only [shifted_amp] using amp_norm (fun s => h s - c)
  refine ⟨⟨mid h,le_antisymm (center_norm h) (lb _)⟩, ?_⟩
  rintro _ ⟨c,rfl⟩
  exact lb c

def slice : Set (S → ℝ) := {h | h ∈ E.cols ∧ amp h ≤ 1}

lemma slice_const (c : ℝ) : (fun _ => c) ∈ slice E :=
  ⟨E.const_mem c, amp_le.mpr fun _ _ => by linarith⟩

lemma slice_zero : (0 : S → ℝ) ∈ slice E := slice_const E 0

lemma slice_shift {h : S → ℝ} (hh : h ∈ slice E) (c : ℝ) :
    (fun s => h s - c) ∈ slice E :=
  ⟨E.cols.sub_mem hh.1 (E.const_mem c), (shifted_amp h c).le.trans hh.2⟩

lemma slice_closed : IsClosed (slice E) := by
  have he : slice E = {h | h ∈ E.cols ∧ ∀ i j, h i - h j ≤ 2 * 1} := by
    ext h; exact and_congr Iff.rfl amp_le
  rw [he]
  exact E.cols.closed_of_finiteDimensional.inter (closed_all fun i => closed_all fun j =>
    isClosed_le ((continuous_apply i).sub (continuous_apply j)) continuous_const)

lemma slice_convex : Convex ℝ (slice E) := by
  intro v hv w hw a b ha hb hab
  refine ⟨E.cols.add_mem (E.cols.smul_mem _ hv.1) (E.cols.smul_mem _ hw.1), amp_le.mpr ?_⟩
  intro i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (amp_le.mp hv.2 i j) ha,
    mul_le_mul_of_nonneg_left (amp_le.mp hw.2 i j) hb]

/-- Support of the column ball on the zero-sum hyperplane. -/
theorem support {x : S → ℝ} (hx : ∑ s, x s = 0) :
    IsGreatest (pair x '' slice E) (distance E x) := by
  have upper (h : S → ℝ) (hh : h ∈ slice E) : pair x h ≤ distance E x := by
    obtain ⟨u,hu,he⟩ := (nearest E x).1
    change L (x-u) = distance E x at he
    have hz : ∑ s, (x-u) s = 0 := by simp [sum_sub_distrib, hx, E.centered hu]
    have hb := pair_bound (x-u) (fun s => h s - mid h)
      (fun s => (shift_bound h s).trans hh.2)
    rw [pair_shift _ _ hz, pair_sub, E.orth hu hh.1, sub_zero, mul_one, he] at hb
    exact hb
  constructor
  · obtain ⟨h,hm,hb,hv⟩ := dual_witness E x
    have hh : h ∈ slice E := ⟨hm,amp_bound _ hb⟩
    exact ⟨h,hh,le_antisymm (upper h hh) hv⟩
  rintro _ ⟨h,hh,rfl⟩
  exact upper h hh

def away (v : S → ℝ) := Metric.infDist v (slice E)

lemma away_witness (v : S → ℝ) :
    ∃ w ∈ slice E, away E v = ‖v-w‖ := by
  obtain ⟨w,hw,he⟩ := (slice_closed E).exists_infDist_eq_dist ⟨0,slice_zero E⟩ v
  exact ⟨w,hw,he.trans (dist_eq_norm _ _)⟩

lemma away_le (v : S → ℝ) {w : S → ℝ} (hw : w ∈ slice E) :
    away E v ≤ ‖v-w‖ :=
  (Metric.infDist_le_dist_of_mem hw).trans (dist_eq_norm _ _).le

/-- Distance using all translates in the sup norm equals the minimum
half-oscillation, with the same minimizer. -/
theorem away_min (v : S → ℝ) :
    IsLeast ((fun w => amp (v-w)) '' slice E) (away E v) := by
  have hb (w : S → ℝ) (hw : w ∈ slice E) : away E v ≤ amp (v-w) := by
    let c := mid (v-w)
    have he : v - (fun s => w s - -c) = (fun s => (v-w) s - mid (v-w)) := by
      funext s; simp [c]; ring
    have ha := away_le E v (slice_shift E hw (-c))
    rw [he] at ha
    exact ha.trans (center_norm _)
  constructor
  · obtain ⟨w,hw,he⟩ := away_witness E v
    exact ⟨w,hw,le_antisymm ((amp_norm _).trans he.ge) (hb w hw)⟩
  rintro _ ⟨w,hw,rfl⟩
  exact hb w hw

theorem farthest :
    ∃ r, IsGreatest (away W '' slice V) r := by
  let K := (V.cols : Set (S → ℝ)) ∩ Metric.closedBall 0 1
  have hc : IsCompact K := (isCompact_closedBall (0 : S → ℝ) 1).inter_left
    V.cols.closed_of_finiteDimensional
  have h0 : (0 : S → ℝ) ∈ K := ⟨V.cols.zero_mem,by simp⟩
  obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn ⟨0,h0⟩
    (Metric.lipschitz_infDist_pt (slice W)).continuous.continuousOn
  have hv' : v ∈ slice V :=
    ⟨hv.1,(amp_norm v).trans (by simpa [Metric.mem_closedBall] using hv.2)⟩
  refine ⟨away W v,⟨v,hv',rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  let z := fun s => u s - mid u
  have hz : z ∈ K := by
    refine ⟨(slice_shift V hu _).1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (center_norm u).trans hu.2
  have hle : away W z ≤ away W v := hmax hz
  refine le_trans ?_ hle
  obtain ⟨w,hw,he⟩ := (away_min W z).1
  change amp (z-w) = away W z at he
  have hs : z-w = fun s => (u-w) s - mid u := by
    funext s; simp only [z, Pi.sub_apply]; ring
  rw [hs, shifted_amp] at he
  exact (away_min W u).2 ⟨w,hw,he⟩


lemma pair_amp {u : S → ℝ} (hu : u ∈ directions S) (v : S → ℝ) :
    pair u v ≤ amp v := by
  have h := pair_bound u (fun s => v s - mid v) (shift_bound v)
  rw [pair_shift _ _ hu.1, hu.2, one_mul] at h
  exact h

lemma sign_vector (h : S → ℝ) : ∃ b : S → ℝ, ‖b‖ ≤ 1 ∧ pair b h = L h := by
  let b := fun i => if h i < 0 then (-1 : ℝ) else 1
  refine ⟨b, (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_, ?_⟩
  · intro i
    dsimp only [b]
    split <;> simp
  apply sum_congr rfl
  intro i _
  dsimp only [b]
  split
  · next hi => rw [abs_of_neg hi, neg_one_mul]
  · next hi => rw [abs_of_nonneg (le_of_not_gt hi), one_mul]

/-- Separation against the saturated column ball automatically yields
a zero-sum row because every constant belongs to that ball. -/
theorem exposing (v : S → ℝ) (hp : 0 < away W v) :
    ∃ u ∈ directions S, ∀ w ∈ slice W, away W v ≤ pair u (v-w) := by
  obtain ⟨h,a,ha,hlt,hb,hc⟩ := norm_separation (fun x : S → ℝ => ‖x‖)
    continuous_norm (norm_zero) norm_add_le
    (fun t ht u => by dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht])
    (slice_convex W) (slice_zero W) hp (fun _ hw => away_le W v hw)
  have hz : ∑ i, h i = 0 := by
    have h1 : pair (fun _ : S => 1) h = 0 := by
      apply scales_zero (a := a)
      intro c
      simpa only [Pi.smul_def, smul_eq_mul, mul_one] using hb _ (slice_const W c)
    simpa [pair] using h1
  have hn : h ≠ 0 := by
    intro he
    rw [he, pair_comm, pair_zero] at hlt
    exact not_lt.mpr ha hlt
  have hl : 0 < L h := (L_nonneg _).lt_of_ne (Ne.symm (mt L_eq_zero.mp hn))
  obtain ⟨b,hb',he⟩ := sign_vector h
  have ht := hc (away W v • b) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le hb')
  rw [pair_scale, he] at ht
  refine ⟨_,unit_direction hz hn,?_⟩
  intro w hw
  rw [pair_scale, pair_comm h, pair_sub, inv_mul_eq_div, le_div_iff hl]
  linarith [hb w hw]

lemma reading_upper {u : S → ℝ} (hu : u ∈ directions S) :
    ∃ v ∈ slice V, distance V u - distance W u ≤ away W v := by
  obtain ⟨v,hv,he⟩ := (support V hu.1).1
  obtain ⟨w,hw,he'⟩ := (away_min W v).1
  have hle : pair u w ≤ distance W u := (support W hu.1).2 ⟨w,hw,rfl⟩
  have h := pair_amp hu (v-w)
  change amp (v-w) = away W v at he'
  rw [he', pair_comm, pair_sub, pair_comm v, pair_comm w, he] at h
  exact ⟨v,hv,by linarith⟩

lemma reading_lower (v : S → ℝ) (hv : v ∈ slice V) (hp : 0 < away W v) :
    ∃ u ∈ directions S, away W v ≤ distance V u - distance W u := by
  obtain ⟨u,hu,he⟩ := exposing W v hp
  obtain ⟨w,hw,he'⟩ := (support W hu.1).1
  have hle : pair u v ≤ distance V u := (support V hu.1).2 ⟨v,hv,rfl⟩
  have h := he w hw
  rw [pair_comm, pair_sub, pair_comm v, pair_comm w, he'] at h
  exact ⟨u,hu,by linarith⟩

/-- Formula (4). The zero baseline makes the maximum well defined even
for a singleton state space. Both extrema are attained. -/
theorem directed_columns :
    IsGreatest (readings W V) (sSup (away W '' slice V)) ∧
    IsGreatest (away W '' slice V) (sSup (away W '' slice V)) := by
  obtain ⟨r,hr⟩ := farthest W V
  rw [hr.csSup_eq, readings_eq]
  obtain ⟨v,hv,he⟩ := hr.1
  have hn : 0 ≤ r := he ▸ (show 0 ≤ away W v from Metric.infDist_nonneg)
  have upper : ∀ u ∈ directions S, max (distance V u - distance W u) 0 ≤ r := by
    intro u hu
    obtain ⟨z,hz,hz'⟩ := reading_upper W V hu
    exact max_le (hz'.trans (hr.2 ⟨z,hz,rfl⟩)) hn
  refine ⟨⟨?_,?_⟩,hr⟩
  · rcases hn.eq_or_lt with h | h
    · exact Or.inl h.symm
    obtain ⟨u,hu,hl⟩ := reading_lower W V v hv (he.symm ▸ h)
    exact Or.inr ⟨u,hu,le_antisymm (upper u hu)
      (he.ge.trans (hl.trans (le_max_left _ _)))⟩
  rintro _ (rfl|⟨u,hu,rfl⟩)
  · exact hn
  exact upper u hu

end Quotient


/-! Boundary tests. The first table is centered and has a strictly positive
state distribution. Its closest null displacement breaks the box constraint. -/

namespace Boundary

def triple (a b c : ℝ) : Option Bool → ℝ
  | none => a
  | some true => b
  | some false => c

def channel : Channel (Option Bool) Bool where
  e i z := if z then triple 1 0 (1/2) i else triple 0 1 (1/2) i
  pos i z := by
    cases i with
    | none => cases z <;> norm_num [triple]
    | some i => cases i <;> cases z <;> norm_num [triple]
  row i := by
    cases i with
    | none => norm_num [Fintype.sum_bool,triple]
    | some i => cases i <;> norm_num [Fintype.sum_bool,triple]

def probe : Probe (Option Bool) where
  m := triple (1/10) (2/5) (1/2)
  a := triple (1/20) (2/5) (1/20)
  d := 1/2
  mass := by norm_num [Fintype.sum_option,Fintype.sum_bool,triple]
  bounds i := by
    cases i with
    | none => norm_num [triple]
    | some i => cases i <;> norm_num [triple]
  bias := by rw [abs_le]; norm_num

def x := triple 0 (1/5) (-1/5)

theorem displacement :
    (∀ s, probe.a s = probe.d * probe.m s + x s) ∧ (∑ s, x s) = 0 ∧
    L x > min probe.d (1-probe.d) * probe.m none := by
  constructor
  · intro i
    cases i with
    | none => norm_num [probe,x,triple]
    | some i => cases i <;> norm_num [probe,x,triple]
  norm_num [L,probe,x,triple,Fintype.sum_option,Fintype.sum_bool,abs_eq_max_neg]

lemma kernel (u : Option Bool → ℝ) :
    u ∈ channel.nulls ↔
      u none + u (some false) * (1/2) = 0 ∧
      u (some true) + u (some false) * (1/2) = 0 := by
  change (∀ z, pair u (channel.col z) = 0) ↔ _
  simp [Bool.forall_bool, pair, Channel.col, channel, triple, Fintype.sum_option,
    Fintype.sum_bool, and_comm]

theorem actual_distance : distance channel x = 1/5 := by
  let w := triple (1/10) (1/10) (-1/5)
  have hw : w ∈ channel.nulls := (kernel w).mpr (by norm_num [w,triple])
  refine le_antisymm ((distance_le channel x hw).trans ?_) ?_
  · norm_num [L, x, w, triple, Fintype.sum_option, Fintype.sum_bool, abs_eq_max_neg]
  obtain ⟨u,hu,he⟩ := (nearest channel x).1
  obtain ⟨h₁,h₂⟩ := (kernel u).mp hu
  change L (x-u) = distance channel x at he
  rw [← he]
  simp only [L, x, triple, Fintype.sum_option, Fintype.sum_bool, Pi.sub_apply]
  linarith [neg_le_abs (0-u none), le_abs_self (1/5-u (some true)),
    abs_nonneg (-1/5-u (some false))]

theorem actual_price : price probe.task channel = 3/20 := by
  let δ := triple (1/10) (1/4) (3/20)
  have hd : Probe.allowed channel probe δ := by
    constructor
    · rw [kernel]; norm_num [δ, probe, triple]
    intro i
    cases i with
    | none => norm_num [δ,probe,triple,abs_eq_max_neg]
    | some i => cases i <;> norm_num [δ,probe,triple,abs_eq_max_neg]
  have best := Probe.binary_price channel probe
  refine le_antisymm (best.2 ⟨δ,hd,?_⟩) ?_
  · norm_num [Probe.loss,δ,probe,triple,Fintype.sum_option,Fintype.sum_bool,abs_eq_max_neg]
  obtain ⟨u,hu,he⟩ := best.1
  have h₀ := (abs_le.mp (hu.2 none)).2
  have h₁ := ((kernel _).mp hu.1).1
  simp only [probe,triple] at h₀ h₁
  rw [← he]
  simp only [Probe.loss,probe,triple,Fintype.sum_option,Fintype.sum_bool]
  linarith [le_max_left (|u none| - 1/20) (0:ℝ),
    le_max_right (|u (some true)| - 2/5) (0:ℝ),
    le_max_left (|u (some false)| - 1/20) (0:ℝ),
    le_abs_self (u none),le_abs_self (u (some false))]

theorem outside_radius : distance channel x / 2 < price probe.task channel := by
  rw [actual_price, actual_distance]; norm_num

/-- Even inside the radius a noncentered perturbation can give price zero
under full disclosure. -/
def shifted : Probe Unit where
  m _ := 1
  a _ := 3/4
  d := 1/2
  mass := by simp
  bounds _ := by norm_num
  bias := by rw [abs_le]; norm_num

theorem not_centered :
    let v := fun _ : Unit => (1/4 : ℝ)
    (∀ s, shifted.a s = shifted.d * shifted.m s + v s) ∧
    (∀ s, L v ≤ min shifted.d (1-shifted.d) * shifted.m s) ∧
    (∑ s, v s) ≠ 0 ∧
    price shifted.task (disclosure Unit) < distance (disclosure Unit) v / 2 := by
  dsimp only
  refine ⟨by norm_num [shifted], by norm_num [shifted,L,abs_eq_max_neg],
    by norm_num, ?_⟩
  have hd : Probe.allowed (disclosure Unit) shifted (fun _ => 1/2) := by
    constructor
    · simp [shifted]; exact (disclosure Unit).nulls.zero_mem
    · norm_num [shifted,abs_eq_max_neg]
  have h := (Probe.binary_price (disclosure Unit) shifted).2
    (show shifted.loss (fun _ => 1/2) ∈ _ from ⟨_,hd,rfl⟩)
  rw [disclosure_distance]
  refine lt_of_le_of_lt h ?_
  norm_num [Probe.loss,shifted,L,abs_eq_max_neg]

end Boundary


/-! Permissions and upstream mass. -/

/-- The initial experiment can first assign the unread joint masses c,
then spend the complementary mass on an input-dependent state draw. -/
theorem upstream :
    0 ≤ initialUnread T ∧ initialUnread T ≤ 1 ∧
    ∃ k : I → S → ℝ, (∀ i s, 0 ≤ k i s) ∧ (∀ i, ∑ s, k i s = 1) ∧
      ∀ i s, T.c s + (1-initialUnread T) * k i s = T.m i s := by
  have hm (i : I) (s : S) := (T.available s).trans (T.cap i s)
  have hn (i : I) := normalize (fun s => T.m i s - T.c s) (T.m i)
    (fun s => sub_nonneg.mpr (T.cap i s)) (hm i) (T.initial i)
  choose k hk using hn
  let i₀ := Classical.arbitrary I
  refine ⟨sum_nonneg (fun s _ => T.available s), ?_, k, fun i => (hk i).1,
    fun i => (hk i).2.1, ?_⟩
  · exact (sum_le_sum (fun s _ => T.cap i₀ s)).trans (T.initial i₀).le
  intro i s
  have h := (hk i).2.2 s
  simp only [sum_sub_distrib, T.initial] at h
  unfold initialUnread
  rw [h, add_comm, sub_add_cancel]

def survival := ∑ s, T.c s * ∑ y, P.p s y

lemma accounting : cost T P = initialUnread T - survival T P ∧
    1 - survival T P = 1 - initialUnread T + cost T P := by
  have he : cost T P = initialUnread T - survival T P := by
    simp only [cost, initialUnread, survival, fresh, mul_sub, mul_one, sum_sub_distrib]
  exact ⟨he,by linarith⟩

/-- A variant where the old kernel must be independent of the state.
We compare infima directly, without applying (1) to this variant. -/
def blindCosts := {r : ℝ | ∃ P, exactLaw T E P ∧ (∀ i s t, P.oldK i s = P.oldK i t) ∧
  cost T P = r}

def blindPrice := sInf (blindCosts T E)

lemma blind_nonempty : (blindCosts T E).Nonempty := by
  let K : Table S I Y := fun i _ => T.q i
  let R : Policy S I Y := ⟨fun _ _ => 0,K,K,fun _ _ => le_rfl,fun _ => by simp,
    fun i _ => T.target i,fun i _ => T.target i,fun i _ => T.total i,fun i _ => T.total i⟩
  refine ⟨cost T R, R, ?_, fun _ _ _ => rfl,rfl⟩
  intro i y z
  rw [sum_mul]
  apply sum_congr rfl
  intro s _
  simp [joint, fresh, R, K]
  ring

lemma blind_bdd : price T E ∈ lowerBounds (blindCosts T E) := by
  rintro _ ⟨P,hp,_,rfl⟩
  exact (elimination T E).1.2 ⟨P,hp,rfl⟩

lemma blind_lower : price T E ≤ blindPrice T E :=
  le_csInf (blind_nonempty T E) (fun _ hr => blind_bdd T E hr)

theorem blind_mono (h : W.nulls ≤ V.nulls) : blindPrice T V ≤ blindPrice T W := by
  apply le_csInf (blind_nonempty T W)
  rintro _ ⟨P,hp,hold,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := (law_iff T W P).mp hp
  exact csInf_le ⟨_,blind_bdd T V⟩
    ⟨P,(law_iff T V P).mpr ⟨h₁,h₂,fun i y => h (h₃ i y)⟩,hold,rfl⟩

/-- A fair coin at every unread state and a deterministic answer on the old
branch give an actual zero-cost policy. -/
theorem blind_free (p : Probe S) {x : S → ℝ} (hx : x ∈ E.nulls)
    (ha : ∀ s, p.a s = p.d * p.m s + x s) : blindPrice p.task E = 0 := by
  let K : Table S Bool Bool := fun i _ y => if i = y then 1 else 0
  have hn (i : Bool) (s : S) (y : Bool) : 0 ≤ K i s y := by
    dsimp only [K]; split <;> norm_num
  have ht (i : Bool) (s : S) : ∑ y, K i s y = 1 := by cases i <;> simp [K,Fintype.sum_bool]
  let R : Policy S Bool Bool := ⟨fun _ _ => 1/2,K,K,fun _ _ => by norm_num,
    fun _ => by norm_num [Fintype.sum_bool],hn,hn,ht,ht⟩
  have hz (s : S) : fresh p.task R s = 0 := by norm_num [fresh,R,Fintype.sum_bool]
  apply le_antisymm _ ((price_nonneg _ _).trans (blind_lower _ _))
  refine csInf_le ⟨_,blind_bdd p.task E⟩ ⟨R,?_,fun _ _ _ => rfl,by simp [cost,hz]⟩
  apply (law_iff _ _ _).mpr
  refine ⟨joint_nonneg _ _,joint_row _ _,?_⟩
  intro i y
  have he : (fun s => joint p.task R i s y - p.task.q i y * p.task.m i s) =
      (if i = y then (1/2:ℝ) else -1/2) • x := by
    funext s
    simp only [joint,hz,zero_mul,add_zero]
    by_cases h : i = y <;> simp [Probe.task,R,K,h,ha] <;> ring
  rw [he]
  exact E.nulls.smul_mem _ hx

theorem blind_all_tasks_iff [Nonempty S] :
    (∀ (I Y : Type) [Fintype I] [Fintype Y] [Nonempty I] (T : Task S I Y),
      blindPrice T V ≤ blindPrice T W) ↔ V.cols ≤ W.cols := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨u,hu,hw,hv⟩ := witness W V hn
    have hx := W.nulls.smul_mem (radius S) ((fixed_free W hu).mp hw)
    have he := blind_free W (fixed hu) hx (fun _ => rfl)
    exact (not_le.mpr hv) ((blind_lower _ _).trans ((h Bool Bool (fixed hu).task).trans he.le))
  intro h I Y _ _ _ T
  exact blind_mono T W V ((null_iff_col W V).mpr h)


/-! Dependency audit. -/
#print axioms upstream
#print axioms accounting
#print axioms law_iff
#print axioms realize
#print axioms elimination
#print axioms Probe.binary_price
#print axioms Probe.half_lower
#print axioms Probe.small_radius
#print axioms null_iff_col
#print axioms witness
#print axioms all_tasks_iff
#print axioms blind_free
#print axioms blind_all_tasks_iff
#print axioms calibration
#print axioms ratio
#print axioms free_values
#print axioms directed_gap
#print axioms quotient_norm
#print axioms support
#print axioms away_min
#print axioms exposing
#print axioms directed_columns
#print axioms Boundary.displacement
#print axioms Boundary.actual_distance
#print axioms Boundary.actual_price
#print axioms Boundary.outside_radius
#print axioms Boundary.not_centered

end Passive
