import Mathlib.Topology.Instances.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Fintype.Pi

/-!
# Conditional sampling with a first-word record

Real-valued probability masses for finite input, word, continuation and report
types. A slice fixes one first word. The same never-read mass must serve every
input. All extrema below include witnesses. See report.md for the assumptions,
the theorem index and the boundary between strategies and these tables.
-/

noncomputable section
open Finset
namespace Record

/-! ## 1. First commitments and flows -/

section MassPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-! One first-word slice. All entries are joint masses for a fixed input.
The only state shared by different inputs is the history before the first read. -/

def low (f : I → ℝ) : ℝ := univ.inf' univ_nonempty f

theorem low_le (f : I → ℝ) (i : I) : low f ≤ f i := inf'_le f (mem_univ i)

theorem le_low {f : I → ℝ} {x : ℝ} (h : ∀ i, x ≤ f i) : x ≤ low f :=
  le_inf' _ _ fun i _ => h i

theorem low_mul (f : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    low (fun i => a * f i) = a * low f := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty f
  apply le_antisymm
  · change _ ≤ a * univ.inf' univ_nonempty f
    rw [hi]
    exact low_le _ i
  · exact le_low fun i => mul_le_mul_of_nonneg_left (low_le f i) ha

structure Slice (I V : Type) [Fintype V] where
  p : I → ℝ
  q : I → V → ℝ
  p0 : ∀ i, 0 ≤ p i
  p1 : ∀ i, p i ≤ 1
  q0 : ∀ i v, 0 ≤ q i v
  norm : ∀ i, ∑ v, q i v = 1

structure Channel (Z : Type) [Fintype Z] where
  a : Z → ℝ
  b : Z → ℝ
  a0 : ∀ z, 0 ≤ a z
  b0 : ∀ z, 0 ≤ b z
  asum : ∑ z, a z = 1
  bsum : ∑ z, b z = 1

def Complete (T : Y → Slice I V) : Prop := ∀ i, ∑ y, (T y).p i = 1

def Slice.m (T : Slice I V) := low T.p
def Fits (T : Slice I V) (u : ℝ) := u ∈ Set.Icc 0 T.m

theorem Slice.m_le (T : Slice I V) (i : I) : T.m ≤ T.p i := low_le _ i
theorem Slice.m0 (T : Slice I V) : 0 ≤ T.m := le_low T.p0
theorem Slice.full (T : Slice I V) : Fits T T.m := ⟨T.m0, le_rfl⟩

theorem Fits.le {T : Slice I V} {u : ℝ} (hu : Fits T u) (i : I) :
    u ≤ T.p i := hu.2.trans (T.m_le i)

theorem first_stage {T : Y → Slice I V} (ht : Complete T) {u : Y → ℝ}
    (hu : ∀ y, Fits (T y) (u y)) (i : I) :
    (∑ y, u y) ≤ 1 ∧ (∀ y, 0 ≤ (T y).p i - u y) ∧
    (∑ y, ((T y).p i - u y)) = 1 - ∑ y, u y := by
  refine ⟨(sum_le_sum fun y _ => (hu y).le i).trans_eq (ht i),
    fun y => sub_nonneg.mpr ((hu y).le i), ?_⟩
  rw [sum_sub_distrib, ht i]

/-- U and R are parent masses. n is the never-read part, s includes the late
reads, and r records outcomes of runs read before commitment. -/
structure Flow (I V : Type) [Fintype V] (U : ℝ) (R : I → ℝ) where
  n : V → ℝ
  s : I → V → ℝ
  r : I → V → ℝ
  n0 : ∀ v, 0 ≤ n v
  ns : ∀ i v, n v ≤ s i v
  r0 : ∀ i v, 0 ≤ r i v
  su : ∀ i, ∑ v, s i v = U
  sr : ∀ i, ∑ v, r i v = R i

variable {U : ℝ} {R : I → ℝ}
def Flow.saved (F : Flow I V U R) := ∑ v, F.n v
def Flow.joint (F : Flow I V U R) (i : I) (v : V) := F.s i v + F.r i v

theorem Flow.marginal (F : Flow I V U R) (i : I) :
    ∑ v, F.joint i v = U + R i := by
  simp only [Flow.joint, sum_add_distrib, F.su, F.sr]

theorem Flow.late (F : Flow I V U R) (i : I) :
    (∀ v, 0 ≤ F.s i v - F.n v) ∧ (∑ v, (F.s i v - F.n v)) = U - F.saved := by
  exact ⟨fun v => sub_nonneg.mpr (F.ns i v), by rw [sum_sub_distrib, F.su]; rfl⟩

theorem Flow.supply (F : Flow I V U R) : F.saved ≤ U := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (sum_le_sum fun v _ => F.ns i v).trans_eq (F.su i)

theorem Flow.cell (F : Flow I V U R) (i : I) (v : V) : F.n v ≤ F.joint i v :=
  (F.ns i v).trans (le_add_of_nonneg_right (F.r0 i v))

/-- Conditional probabilities on every live branch, with zero entries off it. -/
theorem disintegrate (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (hs : ∑ v, f v = U) :
    ∃ k : V → ℝ, (∀ v, 0 ≤ k v) ∧ (0 < U → ∑ v, k v = 1) ∧
      ∀ v, U * k v = f v := by
  have hu : 0 ≤ U := hs ▸ sum_nonneg fun v _ => hf v
  refine ⟨fun v => f v / U, fun v => div_nonneg (hf v) hu, ?_, ?_⟩
  · intro h
    rw [← sum_div, hs, div_self h.ne']
  · intro v
    rcases hu.eq_or_lt with h|h
    · have hv : f v ≤ U := (single_le_sum (fun x _ => hf x) (mem_univ v)).trans_eq hs
      rw [← h, zero_mul]
      exact le_antisymm (hf v) (hv.trans_eq h.symm)
    · exact mul_div_cancel₀ _ h.ne'

/-- Split off any submass in the specified range, including a zero total. -/
theorem portion (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) {x : ℝ}
    (hx : 0 ≤ x) (h : x ≤ ∑ v, f v) :
    ∃ g : V → ℝ, (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ f v) ∧ (∑ v, g v) = x := by
  obtain ⟨k, hk, kn, fk⟩ := disintegrate f hf rfl
  refine ⟨fun v => x * k v, fun v => mul_nonneg hx (hk v),
    fun v => (mul_le_mul_of_nonneg_right h (hk v)).trans_eq (fk v), ?_⟩
  rw [← mul_sum]
  rcases hx.eq_or_lt with hz|hp
  · rw [← hz, zero_mul]
  · rw [kn (hp.trans_le h), mul_one]

/-- Fill the two read branches after reserving n. The residual late mass
has the same total for every i, so the decision to read uses no answer. -/
theorem fill (D : I → V → ℝ) (n : V → ℝ) (hn : ∀ v, 0 ≤ n v)
    (hs : ∑ v, n v ≤ U) (hd : ∀ i v, n v ≤ D i v)
    (hr : ∀ i, 0 ≤ R i) (ht : ∀ i, ∑ v, D i v = U + R i) :
    ∃ F : Flow I V U R, F.n = n ∧ F.joint = D := by
  have split (i : I) := portion (fun v => D i v - n v)
    (fun v => sub_nonneg.mpr (hd i v)) (sub_nonneg.mpr hs)
    (by rw [sum_sub_distrib, ht i]; exact sub_le_sub_right (le_add_of_nonneg_right (hr i)) _)
  choose g hg hgd hgs using split
  refine ⟨⟨n, fun i v => n v + g i v, fun i v => D i v - n v - g i v, hn,
    fun i v => le_add_of_nonneg_right (hg i v), fun i v => sub_nonneg.mpr (hgd i v),
    ?_, ?_⟩, rfl, ?_⟩
  · intro i
    rw [sum_add_distrib, hgs i]
    ring
  · intro i
    rw [sum_sub_distrib, sum_sub_distrib, ht i, hgs i]
    ring
  · funext i v
    change n v + g i v + (D i v - n v - g i v) = D i v
    ring

def common (D : I → V → ℝ) := ∑ v, low (fun i => D i v)

theorem common_le (D : I → V → ℝ) (i : I) : common D ≤ ∑ v, D i v :=
  sum_le_sum fun v _ => low_le (fun j => D j v) i

theorem common_bound {D : I → V → ℝ} {n : V → ℝ} (h : ∀ i v, n v ≤ D i v) :
    ∑ v, n v ≤ common D := sum_le_sum fun v _ => le_low fun i => h i v

theorem allocate (D : I → V → ℝ) (hd : ∀ i v, 0 ≤ D i v) (hu : 0 ≤ U)
    (hr : ∀ i, 0 ≤ R i) (ht : ∀ i, ∑ v, D i v = U + R i) :
    IsGreatest {x | ∃ F : Flow I V U R, F.joint = D ∧ F.saved = x}
      (min U (common D)) := by
  constructor
  · have pos (v : V) : 0 ≤ low (fun i => D i v) := le_low fun i => hd i v
    have h : 0 ≤ common D := sum_nonneg fun v _ => pos v
    obtain ⟨n, hn, hb, hs⟩ := portion _ pos (le_min hu h) (min_le_right U (common D))
    obtain ⟨F, e, j⟩ := fill D n hn (hs.le.trans (min_le_left _ _))
      (fun i v => (hb v).trans (low_le _ i)) hr ht
    exact ⟨F, j, by rw [Flow.saved, e, hs]⟩
  · rintro x ⟨F, rfl, rfl⟩
    exact le_min F.supply (common_bound F.cell)

end MassPart

/-! ## 2. Feedback allocation and attainment -/

section FeedbackPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-- An attainable upper bound. The witness and bound concern the same plans. -/
def Best {A : Type} (ok : A → Prop) (value : A → ℝ) (x : ℝ) : Prop :=
  IsGreatest {r | ∃ a, ok a ∧ value a = r} x

theorem Best.bound {A : Type} {ok : A → Prop} {value : A → ℝ} {x : ℝ}
    (h : Best ok value x) (a : A) (ha : ok a) : value a ≤ x := h.2 ⟨a, ha, rfl⟩

theorem sum_best {A : Y → Type} {ok : ∀ y, A y → Prop} {value : ∀ y, A y → ℝ}
    {x : Y → ℝ} (h : ∀ y, Best (ok y) (value y) (x y)) :
    Best (fun f : ∀ y, A y => ∀ y, ok y (f y))
      (fun f => ∑ y, value y (f y)) (∑ y, x y) := by
  have he (y : Y) : ∃ a, ok y a ∧ value y a = x y := (h y).1
  choose f hf hv using he
  exact ⟨⟨f, hf, sum_congr rfl fun y _ => hv y⟩,
    by rintro r ⟨g, hg, rfl⟩; exact sum_le_sum fun y _ => (h y).bound _ (hg y)⟩

variable (W : Channel Z) (T : Slice I V)

def early (u : ℝ) (z : Z) (i : I) := W.b z * (T.p i - u)
def mass (u : ℝ) (z : Z) (i : I) := W.a z * u + early W T u z i
def target (u : ℝ) (z : Z) (i : I) (v : V) := mass W T u z i * T.q i v
def cap (u : ℝ) (z : Z) := min (W.a z * u) (common (target W T u z))
def score (u : ℝ) := ∑ z, cap W T u z

theorem mass0 {u : ℝ} (hu : Fits T u) (z : Z) (i : I) : 0 ≤ mass W T u z i :=
  add_nonneg (mul_nonneg (W.a0 z) hu.1) (mul_nonneg (W.b0 z) (sub_nonneg.mpr (hu.le i)))

theorem target_sum (u : ℝ) (z : Z) (i : I) :
    ∑ v, target W T u z i v = mass W T u z i := by
  simp only [target, ← mul_sum, T.norm, mul_one]

theorem target_text (u : ℝ) (i : I) (v : V) :
    ∑ z, target W T u z i v = T.p i * T.q i v := by
  simp only [target, mass, early, ← sum_mul, sum_add_distrib, W.asum, W.bsum]
  ring

structure Feedback where
  u : ℝ
  fits : Fits T u
  f : ∀ z, Flow I V (W.a z * u) (early W T u z)

variable {W T}

def Feedback.saved (P : Feedback W T) := ∑ z, (P.f z).saved
def Feedback.exactLaw (P : Feedback W T) := ∀ z, (P.f z).joint = target W T P.u z

theorem Feedback.supply (P : Feedback W T) : P.saved ≤ P.u := by
  calc
    _ ≤ ∑ z, W.a z * P.u := sum_le_sum fun z _ => (P.f z).supply
    _ = _ := by rw [← sum_mul, W.asum, one_mul]

theorem Feedback.text (P : Feedback W T) (h : P.exactLaw) (i : I) (v : V) :
    ∑ z, (P.f z).joint i v = T.p i * T.q i v := by
  unfold Feedback.exactLaw at h
  simp only [h, target_text]

theorem Feedback.bound (P : Feedback W T) (h : P.exactLaw) :
    P.saved ≤ score W T P.u := by
  apply sum_le_sum
  intro z _
  apply le_min (P.f z).supply
  rw [← h z]
  exact common_bound (P.f z).cell

variable (W T)

/-- Theorem 2 at a fixed commitment, with separate early and late allocations. -/
theorem fixed_commitment {u : ℝ} (hu : Fits T u) :
    Best (fun P : Feedback W T => P.u = u ∧ P.exactLaw) Feedback.saved (score W T u) := by
  have h (z : Z) : ∃ F : Flow I V (W.a z * u) (early W T u z),
      F.joint = target W T u z ∧ F.saved = cap W T u z :=
    (allocate (target W T u z) (fun i v => mul_nonneg (mass0 W T hu z i) (T.q0 i v))
      (mul_nonneg (W.a0 z) hu.1)
      (fun i => mul_nonneg (W.b0 z) (sub_nonneg.mpr (hu.le i))) (target_sum W T u z)).1
  choose F hF hval using h
  constructor
  · exact ⟨⟨u, hu, F⟩, ⟨rfl, hF⟩, sum_congr rfl fun z _ => hval z⟩
  · rintro r ⟨P, ⟨rfl, hp⟩, rfl⟩
    exact P.bound hp

theorem score_continuous : Continuous (score W T) := by
  unfold score cap common low target mass early
  apply continuous_finset_sum
  intro z _
  refine (continuous_const.mul continuous_id).min (continuous_finset_sum _ ?_)
  intro v _
  apply Continuous.finset_inf'_apply
  intro i _
  exact ((continuous_const.mul continuous_id).add
    (continuous_const.mul (continuous_const.sub continuous_id))).mul continuous_const

/-- A convex combination of reservations is feasible at the mixed commitment. -/
theorem score_concave (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * score W T x + b * score W T y ≤ score W T (a*x + b*y) := by
  unfold score
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  unfold cap
  apply le_min
  · calc
      _ ≤ a * (W.a z * x) + b * (W.a z * y) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
      _ = _ := by ring
  · refine (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans ?_
    unfold common
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    apply le_low
    intro i
    refine (add_le_add (mul_le_mul_of_nonneg_left (low_le _ i) ha)
      (mul_le_mul_of_nonneg_left (low_le _ i) hb)).trans_eq ?_
    unfold target mass early
    rw [show b = 1 - a by linarith]
    ring

theorem at_max {u : ℝ} (hu : Fits T u) (hm : ∀ v, Fits T v → score W T v ≤ score W T u) :
    Best (fun P : Feedback W T => P.exactLaw) Feedback.saved (score W T u) := by
  obtain ⟨P, ⟨_, hp⟩, he⟩ := (fixed_commitment W T hu).1
  exact ⟨⟨P, hp, he⟩, by
    rintro r ⟨Q, hq, rfl⟩
    exact (Q.bound hq).trans (hm Q.u Q.fits)⟩

theorem theorem2 :
    ∃ u, Fits T u ∧ (∀ v, Fits T v → score W T v ≤ score W T u) ∧
      Best (fun P : Feedback W T => P.exactLaw) Feedback.saved (score W T u) := by
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr T.m0)
    (score_continuous W T).continuousOn
  exact ⟨u, hu, fun _ hv => hm hv, at_max W T hu (fun _ hv => hm hv)⟩

theorem theorem2_all {G : Y → Slice I V} (hg : Complete G) (i : I) :
    ∃ u : Y → ℝ, (∀ y, Fits (G y) (u y)) ∧
      (∑ y, u y) ≤ 1 ∧ (∑ y, ((G y).p i - u y)) = 1 - ∑ y, u y ∧
      Best (fun P : ∀ y, Feedback W (G y) => ∀ y, (P y).exactLaw)
        (fun P => ∑ y, (P y).saved) (∑ y, score W (G y) (u y)) := by
  choose u hu _ hv using fun y => theorem2 W (G y)
  have h := first_stage hg hu i
  exact ⟨u, hu, h.1, h.2.2, sum_best (A := fun y => Feedback W (G y))
    (ok := fun _ => Feedback.exactLaw) (value := fun _ => Feedback.saved) hv⟩

end FeedbackPart

/-! ## 3. Finite affine representation -/

section AffinePart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-! A selector either takes supply or selects one input for each column.
Every choice gives a global affine upper bound, tight choices exist at every u. -/
variable (W : Channel Z) (T : Slice I V)
def cut (z : Z) (s : Option (V → I)) (u : ℝ) :=
  match s with
  | none => W.a z * u
  | some k => ∑ v, target W T u z (k v) v

theorem cut_bound (z : Z) (s : Option (V → I)) (u : ℝ) : cap W T u z ≤ cut W T z s u := by
  cases s with
  | none => exact min_le_left _ _
  | some k => exact (min_le_right _ _).trans (sum_le_sum fun v _ => low_le _ (k v))

theorem tight_cut (u : ℝ) (z : Z) : ∃ s, cap W T u z = cut W T z s u := by
  rcases le_total (W.a z*u) (common (target W T u z)) with h|h
  · exact ⟨none, min_eq_left h⟩
  have e (v : V) : ∃ i, low (fun j => target W T u z j v) = target W T u z i v := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j => target W T u z j v)
    exact ⟨i, hi⟩
  choose k hk using e
  exact ⟨some k, (min_eq_right h).trans (sum_congr rfl fun v _ => hk v)⟩

theorem cut_affine (z : Z) (s : Option (V → I)) (u : ℝ) :
    cut W T z s u = cut W T z s 0 + u*(cut W T z s 1 - cut W T z s 0) := by
  cases s with
  | none => simp [cut, mul_comm]
  | some k =>
    simp only [cut, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    unfold target mass early
    ring

open scoped Classical in
theorem finite_envelope :
    ∃ A B : (Z → Option (V → I)) → ℝ, ∀ u : ℝ,
      score W T u = low (fun k => A k + u * B k) := by
  classical
  let A (k : Z → Option (V → I)) := ∑ z, cut W T z (k z) 0
  let B (k : Z → Option (V → I)) := ∑ z, (cut W T z (k z) 1 - cut W T z (k z) 0)
  refine ⟨A, B, fun u => ?_⟩
  have e (k : Z → Option (V → I)) : A k + u * B k = ∑ z, cut W T z (k z) u := by
    dsimp only [A, B]
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun z _ => (cut_affine W T z (k z) u).symm
  apply le_antisymm
  · apply le_low
    intro k
    rw [e]
    exact sum_le_sum fun z _ => cut_bound W T z (k z) u
  · choose k hk using tight_cut W T u
    exact (low_le (fun j => A j + u * B j) k).trans_eq ((e k).trans (sum_congr rfl fun z _ => (hk z).symm))

end AffinePart

/-! ## 4. Passive reports -/

section PassivePart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

variable (T : Slice I V) (W : Channel Z)

def textTable (i : I) (v : V) := T.p i * T.q i v
def textValue := common (textTable T)
def flagValue := T.m * common T.q

structure Passive where
  u : ℝ
  fits : Fits T u
  f : Flow I V u (fun i => T.p i - u)

variable {T}

def Passive.text (P : Passive T) := P.f.joint = textTable T
def Passive.flag (P : Passive T) := ∀ i v,
  P.f.s i v = P.u * T.q i v ∧ P.f.r i v = (T.p i - P.u) * T.q i v
def Passive.saved (P : Passive T) := P.f.saved
def Passive.actual (P : Passive T) (z : Z) (i : I) (v : V) :=
  W.a z * P.f.s i v + W.b z * P.f.r i v
def Passive.exactLaw (P : Passive T) := P.actual W = target W T P.u

theorem Passive.sum_actual (P : Passive T) (i : I) (v : V) :
    ∑ z, P.actual W z i v = P.f.joint i v := by
  simp only [Passive.actual, sum_add_distrib, ← sum_mul, W.asum, W.bsum,
    one_mul, Flow.joint]

theorem Passive.to_text (P : Passive T) (h : P.exactLaw W) : P.text := by
  funext i v
  rw [← P.sum_actual W, show P.actual W = _ from h, target_text]
  rfl

/-- Conditional on exact text, the entire error tensor has a scalar report factor. -/
theorem Passive.factor (P : Passive T) (h : P.text) (z : Z) (i : I) (v : V) :
    P.actual W z i v - target W T P.u z i v =
    (W.a z - W.b z) * (P.f.s i v - P.u * T.q i v) := by
  have ht : P.f.s i v + P.f.r i v = T.p i * T.q i v := congrFun (congrFun h i) v
  unfold Passive.actual target mass early
  rw [show P.f.r i v = T.p i * T.q i v - P.f.s i v by linarith]
  ring

theorem passive_rank (P : Passive T) :
    P.exactLaw W ↔ if W.a = W.b then P.text else P.flag := by
  split
  next he =>
    refine ⟨P.to_text W, fun ht => ?_⟩
    funext z i v
    apply sub_eq_zero.mp
    rw [P.factor W ht, he, sub_self, zero_mul]
  next hn =>
    constructor
    · intro h i v
      have ht := P.to_text W h
      obtain ⟨z, hz⟩ := Function.ne_iff.mp hn
      have eq := P.factor W ht z i v
      unfold Passive.exactLaw at h
      rw [h, sub_self] at eq
      have hs := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left (sub_ne_zero.mpr hz))
      have he : P.f.s i v + P.f.r i v = T.p i * T.q i v := congrFun (congrFun ht i) v
      exact ⟨hs, by linarith⟩
    · intro hf
      funext z i v
      unfold Passive.actual target mass early
      rw [(hf i v).1, (hf i v).2]
      ring

variable (T)

theorem text_best : Best (fun P : Passive T => P.text) Passive.saved (textValue T) := by
  have ht (i : I) : ∑ v, textTable T i v = T.p i := by
    simp only [textTable, ← mul_sum, T.norm, mul_one]
  have h : textValue T ≤ T.m := le_low fun i => (common_le _ i).trans_eq (ht i)
  have hr (i : I) := sub_nonneg.mpr (T.m_le i)
  obtain ⟨F, hj, hv⟩ := (allocate (textTable T)
    (fun i v => mul_nonneg (T.p0 i) (T.q0 i v)) T.m0 hr
    (fun i => by rw [ht]; ring)).1
  constructor
  · exact ⟨⟨T.m, T.full, F⟩, hj, hv.trans (min_eq_right h)⟩
  · rintro x ⟨P, hp, rfl⟩
    unfold textValue
    rw [← show P.f.joint = textTable T from hp]
    exact common_bound P.f.cell

theorem flag_best : Best (fun P : Passive T => P.flag) Passive.saved (flagValue T) := by
  have h0 (v : V) := le_low (f := fun i => T.q i v) (fun i => T.q0 i v)
  constructor
  · let F : Flow I V T.m (fun i => T.p i - T.m) :=
      { n := fun v => T.m * low (fun i => T.q i v)
        s := fun i v => T.m * T.q i v
        r := fun i v => (T.p i - T.m) * T.q i v
        n0 := fun v => mul_nonneg T.m0 (h0 v)
        ns := fun i v => mul_le_mul_of_nonneg_left (low_le _ i) T.m0
        r0 := fun i v => mul_nonneg (sub_nonneg.mpr (T.m_le i)) (T.q0 i v)
        su := fun i => by rw [← mul_sum, T.norm, mul_one]
        sr := fun i => by rw [← mul_sum, T.norm, mul_one] }
    exact ⟨⟨T.m, T.full, F⟩, fun _ _ => ⟨rfl, rfl⟩, (mul_sum _ _ _).symm⟩
  · rintro x ⟨P, hp, rfl⟩
    unfold flagValue common
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    have h : P.f.n v ≤ low (fun i => T.m * T.q i v) := by
      refine le_low fun i => (P.f.ns i v).trans ?_
      rw [(hp i v).1]
      exact mul_le_mul_of_nonneg_right P.fits.2 (T.q0 i v)
    rw [low_mul (fun i => T.q i v) T.m0] at h
    exact h

theorem proposition1 : Best (fun P : Passive T => P.exactLaw W) Passive.saved
    (if W.a = W.b then textValue T else flagValue T) := by
  simp only [passive_rank]
  split
  · exact text_best T
  · exact flag_best T

end PassivePart

/-! ## 5. Binary optimality -/

section BinaryPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-! Binary model. The less likely input and the increasing column can
both depend on the first word. No positivity or uniqueness of a minimum. -/

theorem bool_sum (f : Bool → ℝ) (i : Bool) : ∑ j, f j = f i + f (!i) := by
  cases i <;> simp [Fintype.sum_bool, add_comm]

theorem bool_low (f : Bool → ℝ) (i : Bool) : low f = min (f i) (f (!i)) := by
  refine le_antisymm (le_min (low_le f i) (low_le f (!i))) (le_low ?_)
  intro j
  cases i <;> cases j <;> simp

theorem bool_order (f : Bool → ℝ) : ∃ i, f i ≤ f (!i) := by
  rcases le_total (f true) (f false) with h|h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

def hinge (x : ℝ) := max x 0

theorem hinge0 (x : ℝ) : 0 ≤ hinge x := le_max_right _ _
theorem hinge_left (x : ℝ) : x ≤ hinge x := le_max_left _ _

theorem hinge_mul {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : hinge (a * x) = a * hinge x := by
  simp only [hinge, mul_max_of_nonneg _ _ ha, mul_zero]

theorem hinge_move {x t : ℝ} (ht : 0 ≤ t) : hinge (x+t) ≤ hinge x + t :=
  max_le (add_le_add (hinge_left x) le_rfl) (add_nonneg (hinge0 x) ht)

theorem clip (s x y w : ℝ) (h : s ≤ x + y) :
    min s (x + min y w) = s - hinge (s - x - w) := by
  unfold hinge
  rcases le_total y w with hy|hy
  · rw [min_eq_left hy, min_eq_left h, max_eq_right (by linarith : s - x - w ≤ 0)]
    ring
  · rw [min_eq_right hy]
    rcases le_total s (x+w) with hs|hs
    · rw [min_eq_left hs, max_eq_right (by linarith : s - x - w ≤ 0)]
      ring
    · rw [min_eq_right hs, max_eq_left (by linarith : 0 ≤ s - x - w)]
      ring

abbrev Two := Slice Bool Bool

variable (W : Channel Z) (T : Two)

def Ordered (i v : Bool) := T.p i ≤ T.p (!i) ∧ T.q i v ≤ T.q (!i) v

theorem complement (i v : Bool) : T.q i (!v) = 1 - T.q i v := by
  have h := T.norm i
  rw [bool_sum _ v] at h
  linarith

theorem ordered_exists : ∃ i v, Ordered T i v := by
  obtain ⟨i, hi⟩ := bool_order T.p
  rcases le_total (T.q i true) (T.q (!i) true) with h|h
  · exact ⟨i, true, hi, h⟩
  · refine ⟨i, !true, hi, ?_⟩
    rw [complement, complement]
    linarith

def gap (i v : Bool) := T.q (!i) v - T.q i v
def penalty (i v : Bool) := (T.p (!i) - T.p i) * (1 - T.q (!i) v)
def slope (k : ℝ) (z : Z) := k * W.a z + (1-k) * W.b z
def excess (i v : Bool) (u : ℝ) (z : Z) :=
  gap T i v * mass W T u z i - penalty T i v * W.b z - W.b z * (T.p i - u)

theorem Ordered.m_eq {T : Two} {i v : Bool} (ho : Ordered T i v) : T.m = T.p i :=
  (bool_low T.p i).trans (min_eq_left ho.1)

theorem Ordered.bounds {T : Two} {i v : Bool} (ho : Ordered T i v) :
    0 ≤ gap T i v ∧ gap T i v ≤ 1 ∧ 0 ≤ penalty T i v := by
  have h := T.q0 (!i) (!v)
  rw [complement] at h
  exact ⟨sub_nonneg.mpr ho.2, by unfold gap; linarith [T.q0 i v],
    mul_nonneg (sub_nonneg.mpr ho.1) h⟩

theorem binary_cap {i v : Bool} (ho : Ordered T i v) {u : ℝ} (hu : Fits T u) (z : Z) :
    cap W T u z = W.a z * u - hinge (excess W T i v u z) := by
  have hm : mass W T u z i ≤ mass W T u z (!i) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right ho.1 u) (W.b0 z))
  have inc : target W T u z i v ≤ target W T u z (!i) v :=
    mul_le_mul hm ho.2 (T.q0 i v) (mass0 W T hu z (!i))
  have supply : W.a z * u ≤ target W T u z i v + target W T u z i (!v) := by
    rw [← bool_sum, target_sum]
    exact le_add_of_nonneg_right (mul_nonneg (W.b0 z) (sub_nonneg.mpr (hu.le i)))
  unfold cap common
  rw [bool_sum _ v, bool_low _ i, bool_low _ i, min_eq_left inc, clip _ _ _ _ supply]
  unfold target excess gap penalty mass early
  rw [complement T (!i) v]
  congr 2
  ring

theorem slope_sum (k : ℝ) : ∑ z, slope W k z = 1 := by
  simp only [slope, sum_add_distrib, ← mul_sum, W.asum, W.bsum]
  ring

theorem binary_monotone {x y : ℝ} (hx : Fits T x) (hy : Fits T y) (hxy : x ≤ y) :
    score W T x ≤ score W T y := by
  obtain ⟨i, v, ho⟩ := ordered_exists T
  have step (z : Z) : hinge (excess W T i v y z) ≤
      hinge (excess W T i v x z) + slope W (gap T i v) z * (y-x) := by
    have hs : 0 ≤ slope W (gap T i v) z :=
      add_nonneg (mul_nonneg ho.bounds.1 (W.a0 z))
        (mul_nonneg (sub_nonneg.mpr ho.bounds.2.1) (W.b0 z))
    have he : excess W T i v y z =
        excess W T i v x z + slope W (gap T i v) z * (y-x) := by
      unfold excess slope mass early
      ring
    rw [he]
    exact hinge_move (mul_nonneg hs (sub_nonneg.mpr hxy))
  have h := sum_le_sum (s := univ) fun z _ => step z
  rw [sum_add_distrib, ← sum_mul, slope_sum, one_mul] at h
  simp only [score, binary_cap W T ho hx, binary_cap W T ho hy, sum_sub_distrib,
    ← sum_mul, W.asum, one_mul]
  linarith

def loss (A B : ℝ) := ∑ z, hinge (A * W.a z - B * W.b z)
def latest := score W T T.m

theorem latest_eq {i v : Bool} (ho : Ordered T i v) :
    latest W T = T.p i - loss W (T.p i * gap T i v) (penalty T i v) := by
  unfold latest score loss
  simp only [binary_cap W T ho T.full, sum_sub_distrib, ← sum_mul, W.asum, one_mul]
  rw [ho.m_eq]
  congr 1
  apply sum_congr rfl
  intro z _
  unfold excess mass early
  congr 1
  ring

theorem binary_best : Best (fun P : Feedback W T => P.exactLaw) Feedback.saved (latest W T) :=
  at_max W T T.full (fun _ hv => binary_monotone W T hv T.full hv.2)

theorem theorem3 {i v : Bool} (ho : Ordered T i v) :
    let x := T.p i - loss W (T.p i * gap T i v) (penalty T i v)
    Best (fun P : Feedback W T => P.exactLaw) Feedback.saved x ∧
    Best (fun P : Feedback W T => P.u = T.m ∧ P.exactLaw) Feedback.saved x := by
  dsimp only
  rw [← latest_eq W T ho]
  exact ⟨binary_best W T, fixed_commitment W T T.full⟩

end BinaryPart

/-! ## 6. Testing all binary tasks -/

section TestsPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

variable {Z' : Type} [Fintype Z'] (W : Channel Z) (C : Channel Z')

def test (t : ℝ) := ∑ z, hinge (W.a z - t * W.b z)

theorem test_best (t : ℝ) :
    Best (fun f : Z → ℝ => ∀ z, 0 ≤ f z ∧ f z ≤ 1)
      (fun f => ∑ z, (W.a z - t * W.b z) * f z) (test W t) := by
  constructor
  · refine ⟨fun z => if W.a z - t * W.b z ≥ 0 then 1 else 0, ?_, ?_⟩
    · intro z
      dsimp only
      split <;> norm_num
    · apply sum_congr rfl
      intro z _
      dsimp only
      split
      next h => rw [mul_one, hinge, max_eq_left h]
      next h => rw [mul_zero, hinge, max_eq_right (le_of_not_ge h)]
  · rintro r ⟨f, hf, rfl⟩
    apply sum_le_sum
    intro z _
    exact (mul_le_mul_of_nonneg_right (hinge_left _) (hf z).1).trans
      (mul_le_of_le_one_right (hinge0 _) (hf z).2)

theorem loss_zero {B : ℝ} (hb : 0 ≤ B) : loss W 0 B = 0 := by
  apply sum_eq_zero
  intro z _
  rw [zero_mul, hinge, max_eq_right (sub_nonpos.mpr (mul_nonneg hb (W.b0 z)))]

theorem loss_as_test {A : ℝ} (ha : 0 ≤ A) (t : ℝ) :
    loss W A (A*t) = A * test W t := by
  unfold loss test
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [← hinge_mul ha]
  congr 1
  ring

def Dominates := ∀ t : ℝ, 0 ≤ t → test C t ≤ test W t

theorem latest_order (h : Dominates W C) (T : Two) : latest W T ≤ latest C T := by
  obtain ⟨i, v, ho⟩ := ordered_exists T
  rw [latest_eq W T ho, latest_eq C T ho]
  apply sub_le_sub_left
  let A := T.p i * gap T i v
  let B := penalty T i v
  have ha : 0 ≤ A := mul_nonneg (T.p0 i) ho.bounds.1
  have hb : 0 ≤ B := ho.bounds.2.2
  change loss C A B ≤ loss W A B
  rcases ha.eq_or_lt with hz|hp
  · rw [← hz, loss_zero C hb, loss_zero W hb]
  · have he : A * (B / A) = B := mul_div_cancel₀ _ hp.ne'
    have hg := mul_le_mul_of_nonneg_left (h _ (div_nonneg hb ha)) ha
    rw [← loss_as_test C ha, ← loss_as_test W ha, he] at hg
    exact hg

def cost (G : Y → Two) := 1 - ∑ y, latest W (G y)

theorem cost_is_min (G : Y → Two) :
    IsLeast {x | ∃ P : ∀ y, Feedback W (G y), (∀ y, (P y).exactLaw) ∧
      1 - (∑ y, (P y).saved) = x} (cost W G) := by
  have h := sum_best (A := fun y => Feedback W (G y)) (ok := fun _ => Feedback.exactLaw)
    (value := fun _ => Feedback.saved) (x := fun y => latest W (G y))
    (fun y => binary_best W (G y))
  obtain ⟨P, hp, hv⟩ := h.1
  constructor
  · exact ⟨P, hp, by dsimp only at hv; rw [hv]; rfl⟩
  · rintro x ⟨Q, hq, rfl⟩
    exact sub_le_sub_left (h.bound Q hq) _

def unitInterval (x : ℝ) := 0 ≤ x ∧ x ≤ 1
def bit (x : ℝ) (v : Bool) := if v then x else 1-x

theorem bit_unit {x : ℝ} (h : unitInterval x) (v : Bool) : unitInterval (bit x v) := by
  unfold unitInterval at *
  cases v <;> simp only [bit, Bool.false_eq_true, if_false, if_true] <;> constructor <;> linarith

def two (p q : Bool → ℝ) (hp : ∀ i, unitInterval (p i)) (hq : ∀ i, unitInterval (q i)) :
    Two where
  p := p
  q := fun i => bit (q i)
  p0 := fun i => (hp i).1
  p1 := fun i => (hp i).2
  q0 := fun i v => (bit_unit (hq i) v).1
  norm := fun i => by simp [Fintype.sum_bool, bit]

def scale (t : ℝ) := 1 / (2 + 4*t)

theorem scale_bounds {t : ℝ} (ht : 0 ≤ t) : 0 < scale t ∧ scale t ≤ 1/2 := by
  have hd : 0 < 2 + 4*t := by linarith
  exact ⟨div_pos one_pos hd, (div_le_iff hd).mpr (by linarith)⟩

/-- First word true is the designated word, input false has the smaller mass. -/
def probe {t : ℝ} (ht : 0 ≤ t) (y : Bool) : Two :=
  two (fun i => bit (if i then 1/2 else scale t) y)
    (fun i => if y then (if i then 3/4 else 1/4) else 1/2)
    (fun i => bit_unit (by
      have h := scale_bounds ht
      cases i <;> norm_num [unitInterval]
      constructor <;> linarith) y)
    (fun i => by cases y <;> cases i <;> norm_num [unitInterval])

theorem probe_complete {t : ℝ} (ht : 0 ≤ t) : Complete (probe ht) := by
  intro i
  simp [Fintype.sum_bool, probe, two, bit]

theorem probe_positive {t : ℝ} (ht : 0 ≤ t) (y i v : Bool) :
    0 < (probe ht y).p i ∧ 0 < (probe ht y).q i v := by
  have h := scale_bounds ht
  cases y <;> cases i <;> cases v <;> norm_num [probe, two, bit] <;> linarith

theorem probe_cost {t : ℝ} (ht : 0 ≤ t) :
    cost W (probe ht) = 1/2 - scale t + (scale t / 2) * test W t := by
  have h := scale_bounds ht
  have h₁ : Ordered (probe ht true) false true := by
    norm_num [Ordered, probe, two, bit]
    exact h.2
  have h₂ : Ordered (probe ht false) true true := by
    norm_num [Ordered, probe, two, bit]
    linarith
  rw [cost, Fintype.sum_bool, latest_eq W _ h₁, latest_eq W _ h₂]
  norm_num [gap, penalty, probe, two, bit]
  have he : (1/2 - scale t) * (1/4) = scale t * (1/2) * t := by
    unfold scale
    field_simp
    ring
  rw [he, loss_as_test W (by have := h.1; positivity), loss_zero W (by linarith)]
  ring

/-- Comparing all strictly positive binary games already recovers every test. -/
theorem corollary4 :
    (∀ G : Bool → Two, Complete G → cost C G ≤ cost W G) ↔ Dominates W C := by
  constructor
  · intro h t ht
    have hp := h _ (probe_complete ht)
    rw [probe_cost W ht, probe_cost C ht] at hp
    exact le_of_mul_le_mul_left (le_of_add_le_add_left hp) (half_pos (scale_bounds ht).1)
  · intro h G _
    exact sub_le_sub_left (sum_le_sum fun y _ => latest_order W C h (G y)) _

end TestsPart

/-! ## 7. Interpolation of finite experiments -/

section EnvelopePart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-! A direct finite comparison theorem. Interpolate a concave homogeneous
payoff only on the likelihood ratios actually present in the two devices.
The last slope accounts for reports with zero probability under R. -/

def Homogeneous (F : ℝ → ℝ → ℝ) :=
  ∀ r : ℝ, 0 ≤ r → ∀ x y, F (r*x) (r*y) = r*F x y

def Superadditive (F : ℝ → ℝ → ℝ) :=
  ∀ x y u v, F x y + F u v ≤ F (x+u) (y+v)

variable {Z' : Type} [Fintype Z'] {W : Channel Z} {C : Channel Z'}
variable {F : ℝ → ℝ → ℝ}

def Compared (W : Channel Z) (C : Channel Z') (G : ℝ → ℝ → ℝ) :=
  (∑ z, G (W.a z) (W.b z)) ≤ ∑ z, G (C.a z) (C.b z)

theorem subtract_hinge (h : Dominates W C) {G : ℝ → ℝ → ℝ} (hg : Compared W C G)
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    Compared W C (fun x y => G x y - r * hinge (x-s*y)) := by
  unfold Compared
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  exact sub_le_sub hg (mul_le_mul_of_nonneg_left (h s hs) hr)

theorem chords (hf : Homogeneous F) (hs : Superadditive F)
    {x s t : ℝ} (hx : x ≤ s) (ht : s < t) :
    (F t 1 - F s 1) / (t-s) * (s-x) ≤ F s 1 - F x 1 := by
  have h := hs ((t-s)*x) ((t-s)*1) ((s-x)*t) ((s-x)*1)
  rw [hf _ (sub_nonneg.mpr ht.le), hf _ (sub_nonneg.mpr hx),
    show (t-s)*x + (s-x)*t = (t-x)*s by ring,
    show (t-s)*1 + (s-x)*1 = (t-x)*1 by ring,
    hf _ (sub_nonneg.mpr (hx.trans ht.le))] at h
  rw [div_mul_eq_mul_div, div_le_iff (sub_pos.mpr ht)]
  linarith

/-- At each recursion the new final slope is the secant to the next knot.
All changes to earlier segments are identically zero. -/
theorem interpolate (h : Dominates W C) (hf : Homogeneous F) (hs : Superadditive F)
    (S : Finset ℝ) (t k : ℝ) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < t)
    (hk : ∀ x ∈ S, k*(t-x) ≤ F t 1 - F x 1) :
    ∃ G, Compared W C G ∧
      (∀ x ∈ S, ∀ y : ℝ, 0 ≤ y → G (y*x) y = y * F x 1) ∧
      (∀ x y : ℝ, 0 ≤ y → t*y ≤ x → G x y = y*F t 1 + k*(x-t*y)) := by
  induction S using Finset.induction_on_max generalizing t k with
  | h0 =>
    refine ⟨fun x y => y*F t 1 + k*(x-t*y), ?_, by simp, fun _ _ _ _ => rfl⟩
    simp only [Compared, sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib,
      W.asum, W.bsum, C.asum, C.bsum, le_refl]
  | step s S hx ih =>
    have hst := hS s (mem_insert_self _ _)
    let j := (F t 1 - F s 1) / (t-s)
    have hj : k ≤ j := (le_div_iff (sub_pos.mpr hst.2)).mpr (hk s (mem_insert_self _ _))
    have he : j * (t-s) = F t 1 - F s 1 := div_mul_cancel₀ _ (sub_pos.mpr hst.2).ne'
    obtain ⟨G, hg, hprev, htail⟩ := ih s j
      (fun x hx' => ⟨(hS x (mem_insert_of_mem hx')).1, hx x hx'⟩)
      (fun x hx' => chords hf hs (hx x hx').le hst.2)
    refine ⟨_, subtract_hinge h hg (hst.1.trans hst.2.le) (sub_nonneg.mpr hj), ?_, ?_⟩
    · intro x hxs y hy
      have hz : y*x - t*y ≤ 0 :=
        sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (hS x hxs).2.le hy).trans_eq (mul_comm _ _))
      rw [hinge, max_eq_right hz, mul_zero, sub_zero]
      rcases mem_insert.mp hxs with rfl|hm
      · rw [htail _ _ hy (le_of_eq (mul_comm _ _)), mul_comm y x, sub_self, mul_zero, add_zero]
      · exact hprev x hm y hy
    · intro x y hy hxy
      have hsy := (mul_le_mul_of_nonneg_right hst.2.le hy).trans hxy
      rw [htail _ _ hy hsy, hinge, max_eq_left (sub_nonneg.mpr hxy)]
      linarith only [congrArg (fun r => y*r) he]

def ratios (W : Channel Z) : Finset ℝ := univ.image fun z => W.a z / W.b z

theorem match_channel (W : Channel Z) (hf : Homogeneous F)
    {S : Finset ℝ} (hS : ratios W ⊆ S) {G : ℝ → ℝ → ℝ} {t : ℝ}
    (hm : ∀ x ∈ S, ∀ y : ℝ, 0 ≤ y → G (y*x) y = y * F x 1)
    (ht : ∀ x y : ℝ, 0 ≤ y → t*y ≤ x → G x y = y*F t 1 + F 1 0*(x-t*y))
    (z : Z) : G (W.a z) (W.b z) = F (W.a z) (W.b z) := by
  rcases (W.b0 z).eq_or_lt with hz|hz
  · rw [← hz, ht _ _ le_rfl (by simpa using W.a0 z)]
    simpa [mul_comm] using (hf _ (W.a0 z) 1 0).symm
  · have he := (hm _ (hS (mem_image_of_mem _ (mem_univ z))) _ hz.le).trans
      (hf _ hz.le _ 1).symm
    simpa only [mul_div_cancel₀ _ hz.ne', mul_one] using he

theorem compare_payoff (h : Dominates W C) (hf : Homogeneous F) (hs : Superadditive F) :
    Compared W C F := by
  let S := ratios W ∪ ratios C
  let t := (insert 0 S).max' (insert_nonempty _ _) + 1
  have nonneg {A : Type} [Fintype A] (D : Channel A) (x : ℝ) (hx : x ∈ ratios D) :
      0 ≤ x := by
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact div_nonneg (D.a0 z) (D.b0 z)
  have ht (x : ℝ) (hx : x ∈ S) : 0 ≤ x ∧ x < t := by
    constructor
    · exact (mem_union.mp hx).elim (nonneg W x) (nonneg C x)
    · exact (le_max' _ _ (show x ∈ insert 0 S from mem_insert_of_mem hx)).trans_lt (lt_add_one _)
  have hk (x : ℝ) (hx : x ∈ S) : F 1 0 * (t-x) ≤ F t 1 - F x 1 := by
    have he := hs ((t-x)*1) ((t-x)*0) x 1
    rw [hf _ (sub_nonneg.mpr (ht x hx).2.le), mul_one, mul_zero, zero_add, sub_add_cancel] at he
    linarith
  obtain ⟨G, hg, hm, hg'⟩ := interpolate h hf hs S t (F 1 0) ht hk
  have hW := match_channel W hf (show ratios W ⊆ S from subset_union_left) hm hg'
  have hC := match_channel C hf (show ratios C ⊆ S from subset_union_right) hm hg'
  unfold Compared at *
  simpa only [hW, hC] using hg

end EnvelopePart

/-! ## 8. Comparison for arbitrary finite tasks -/

section ComparisonPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

variable (T : Slice I V) (u : ℝ)
def demand (a b : ℝ) (i : I) (v : V) := (a*u + b*(T.p i-u)) * T.q i v
def payoff (a b : ℝ) := min (a*u) (common (demand T u a b))

theorem payoff_homogeneous : Homogeneous (payoff T u) := by
  intro r hr x y
  have he (i : I) (v : V) :
      demand T u (r*x) (r*y) i v = r * demand T u x y i v := by
    unfold demand
    ring
  rw [payoff, payoff, mul_min_of_nonneg _ _ hr, mul_assoc]
  congr 1
  unfold common
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [he]
  exact low_mul _ hr

theorem payoff_superadditive : Superadditive (payoff T u) := by
  intro x y a b
  unfold payoff
  apply le_min
  · rw [add_mul]
    exact add_le_add (min_le_left _ _) (min_le_left _ _)
  · refine (add_le_add (min_le_right _ _) (min_le_right _ _)).trans ?_
    unfold common
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    apply le_low
    intro i
    refine (add_le_add (low_le _ i) (low_le _ i)).trans_eq ?_
    unfold demand
    ring

variable {Z' : Type} [Fintype Z'] {W : Channel Z} {C : Channel Z'}

theorem score_order (h : Dominates W C) : score W T u ≤ score C T u :=
  compare_payoff h (payoff_homogeneous T u) (payoff_superadditive T u)

/-- Comparison at the same commitment is stronger than comparison of the optima. -/
theorem transfer (h : Dominates W C) (P : Feedback W T) (hp : P.exactLaw) :
    ∃ Q : Feedback C T, Q.u = P.u ∧ Q.exactLaw ∧ P.saved ≤ Q.saved := by
  obtain ⟨Q, ⟨hu, hq⟩, hv⟩ := (fixed_commitment C T P.fits).1
  exact ⟨Q, hu, hq, (P.bound hp).trans ((score_order T P.u h).trans_eq hv.symm)⟩

def AllTasks (W : Channel Z) (C : Channel Z') : Prop :=
  ∀ (A B D : Type) [Fintype A] [Nonempty A] [Fintype B] [Fintype D]
    (G : D → Slice A B), Complete G →
    ∀ P : ∀ y, Feedback W (G y), (∀ y, (P y).exactLaw) →
    ∃ Q : ∀ y, Feedback C (G y), (∀ y, (Q y).exactLaw) ∧
      1 - (∑ y, (Q y).saved) ≤ 1 - ∑ y, (P y).saved

theorem finite_comparison : AllTasks W C ↔ Dominates W C := by
  constructor
  · intro h
    apply (corollary4 W C).mp
    intro G hg
    obtain ⟨P, hp, hv⟩ := (cost_is_min W G).1
    obtain ⟨Q, hq, hle⟩ := h _ _ _ G hg P hp
    exact ((cost_is_min C G).2 ⟨Q, hq, rfl⟩).trans (hle.trans_eq hv)
  · intro h A B D _ _ _ _ G _ P hp
    choose Q _ hq hle using fun y => transfer (G y) h (P y) (hp y)
    exact ⟨Q, hq, sub_le_sub_left (sum_le_sum fun y _ => hle y) _⟩

end ComparisonPart

/-! ## 9. The symmetric card and weighted error -/

section CardPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-- TV on a signed finite vector, using the half-L1 convention. -/
def halfL1 {A : Type} [Fintype A] (f : A → ℝ) : ℝ := (∑ i, |f i|) / 2

theorem halfL1_pos {A : Type} [Fintype A] {f : A → ℝ} (h : ∑ i, f i = 0) :
    halfL1 f = ∑ i, hinge (f i) := by
  have e (i : A) : |f i| = 2 * hinge (f i) - f i := by
    rcases le_total (f i) 0 with hi|hi
    · rw [abs_of_nonpos hi, hinge, max_eq_right hi]
      ring
    · rw [abs_of_nonneg hi, hinge, max_eq_left hi]
      ring
  simp only [halfL1, e, sum_sub_distrib, ← mul_sum, h]
  ring

theorem halfL1_bit {f : Bool → ℝ} (h : ∑ i, f i = 0) (v : Bool) :
    halfL1 f = |f v| := by
  rw [bool_sum _ v] at h
  rw [halfL1, bool_sum _ v, show f (!v) = -f v by linarith, abs_neg]
  ring

variable (W : Channel Z)

def delta := halfL1 fun z => W.a z - W.b z

theorem delta0 : 0 ≤ delta W := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem delta_eq : delta W = test W 1 := by
  unfold delta
  rw [halfL1_pos (by rw [sum_sub_distrib, W.asum, W.bsum, sub_self])]
  simp only [test, one_mul]

/-- Input i favors word i on both tosses. -/
def small (d : ℝ) := (1-d)/2
def toss (d : ℝ) (i v : Bool) := if v = i then small d + d else small d

variable {d : ℝ}

theorem small0 (hd : unitInterval d) : 0 ≤ small d := div_nonneg (sub_nonneg.mpr hd.2) (by norm_num)

theorem toss_unit (hd : unitInterval d) (i v : Bool) : unitInterval (toss d i v) := by
  unfold unitInterval at *
  unfold toss small
  split <;> constructor <;> linarith

theorem toss_norm (d : ℝ) (i : Bool) : ∑ v, toss d i v = 1 := by
  cases i <;> simp [Fintype.sum_bool, toss, small] <;> ring

def card (hd : unitInterval d) (y : Bool) : Two where
  p := fun i => toss d i y
  q := toss d
  p0 := fun i => (toss_unit hd i y).1
  p1 := fun i => (toss_unit hd i y).2
  q0 := fun i v => (toss_unit hd i v).1
  norm := toss_norm d

theorem card_complete (hd : unitInterval d) : Complete (card hd) := toss_norm d
theorem card_order (hd : unitInterval d) (y : Bool) : Ordered (card hd y) (!y) y := by
  have h := hd.1
  cases y <;> simp [Ordered, card, toss, h]

theorem card_m (hd : unitInterval d) (y : Bool) : (card hd y).m = small d := by
  rw [(card_order hd y).m_eq]
  cases y <;> simp [card, toss]

theorem card_score (hd : unitInterval d) (y : Bool) :
    score W (card hd y) (small d) = small d - small d * d * delta W := by
  have h : 0 ≤ small d * d := mul_nonneg (small0 hd) hd.1
  have hp : penalty (card hd y) (!y) y = small d * d := by
    cases y <;> simp [penalty, card, toss, small] <;> ring
  have hg : gap (card hd y) (!y) y = d := by
    cases y <;> simp [gap, card, toss]
  have hy : (card hd y).p (!y) = small d := by cases y <;> simp [card, toss]
  have he := latest_eq W _ (card_order hd y)
  rw [hp, hg, hy, latest, card_m] at he
  rw [he, delta_eq, ← loss_as_test W h, mul_one]

theorem equation4 (hd : unitInterval d) :
    cost W (card hd) = d + d*(1-d)*delta W := by
  simp only [cost, latest, card_m, card_score, Fintype.sum_bool]
  unfold small
  ring

/-- The same weighted joint error is used for both access models. -/
def err (D : Z → Bool → ℝ) := ∑ z, halfL1 (D z)

def Passive.dev {T : Two} (P : Passive T) (i : Bool) (z : Z) (v : Bool) :=
  P.actual W z i v - target W T P.u z i v

def Passive.offset {T : Two} (P : Passive T) (i v : Bool) :=
  P.f.s i v - P.u * T.q i v

theorem Passive.offset_sum {T : Two} (P : Passive T) (i : Bool) :
    ∑ v, P.offset i v = 0 := by
  simp only [offset, sum_sub_distrib, ← mul_sum, P.f.su, T.norm, mul_one, sub_self]

theorem passive_error {T : Two} (P : Passive T) (ht : P.text) (i v : Bool) :
    err (P.dev W i) = 2 * delta W * |P.offset i v| := by
  have he (z : Z) : halfL1 (P.dev W i z) = |W.a z - W.b z| * |P.offset i v| := by
    have hz : ∑ w, P.dev W i z w = 0 := by
      simp only [Passive.dev, P.factor W ht, ← mul_sum, sum_sub_distrib, P.f.su,
        T.norm, mul_one, sub_self, mul_zero]
    rw [halfL1_bit hz v, Passive.dev, P.factor W ht, abs_mul]
    rfl
  simp only [err, he, ← sum_mul]
  unfold delta halfL1
  ring

end CardPart

/-! ## 10. The passive budget -/

section TolerancePart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

variable (W : Channel Z) {d ε x : ℝ} (hd : unitInterval d)

abbrev PassivePair (hd : unitInterval d) := ∀ y, Passive (card hd y)
def paidP (P : PassivePair hd) := 1 - ∑ y, (P y).saved
def allowedP (ε : ℝ) (P : PassivePair hd) :=
  (∀ y, (P y).text) ∧ ∀ i, ∑ y, err ((P y).dev W i) ≤ ε

/-- A direct interpolation in masses. Each input contributes the last
m*d - x to its own favored column after a late read. -/
def reserve (d x : ℝ) (y v : Bool) := small d * small d + if v = y then 0 else x
def afterU (d x : ℝ) (y i v : Bool) :=
  reserve d x y v + if v = i then small d * d - x else 0

theorem residual_nonneg (hx : 0 ≤ x) (hb : x ≤ small d * d) (y i v : Bool) :
    0 ≤ textTable (card hd y) i v - afterU d x y i v := by
  have h := hd.1
  cases y <;> cases i <;> cases v <;>
    simp [textTable, card, toss, afterU, reserve] <;> nlinarith

def interpolant (hx : 0 ≤ x) (hb : x ≤ small d * d) : PassivePair hd := fun y =>
  { u := small d
    fits := ⟨small0 hd, (card_m hd y).ge⟩
    f :=
      { n := reserve d x y
        s := afterU d x y
        r := fun i v => textTable (card hd y) i v - afterU d x y i v
        n0 := fun v => add_nonneg (mul_self_nonneg _) (by split; exact le_rfl; exact hx)
        ns := fun i v => le_add_of_nonneg_right (by split; exact sub_nonneg.mpr hb; exact le_rfl)
        r0 := residual_nonneg hd hx hb y
        su := fun i => by
          cases i <;> cases y <;> simp [Fintype.sum_bool, afterU, reserve, small] <;> ring
        sr := fun i => by
          rw [sum_sub_distrib]
          simp only [textTable, ← mul_sum, Slice.norm, mul_one]
          cases i <;> cases y <;> simp [Fintype.sum_bool, afterU, reserve, small] <;> ring } }

theorem interpolant_text (hx : 0 ≤ x) (hb : x ≤ small d * d) (y : Bool) :
    (interpolant hd hx hb y).text := by
  funext i v
  simp [interpolant, Flow.joint]

theorem interpolant_cost (hx : 0 ≤ x) (hb : x ≤ small d * d) :
    paidP hd (interpolant hd hx hb) = d + d*(1-d) - 2*x := by
  simp [paidP, Passive.saved, Flow.saved, interpolant, reserve, Fintype.sum_bool, small]
  ring

theorem interpolant_error (hx : 0 ≤ x) (hb : x ≤ small d * d) (i : Bool) :
    ∑ y, err ((interpolant hd hx hb y).dev W i) = 2 * delta W * x := by
  have h (y : Bool) :
      (interpolant hd hx hb y).offset i (!i) = if y = i then x else 0 := by
    cases i <;> cases y <;> simp [Passive.offset, interpolant, afterU, reserve, card, toss]
  simp only [passive_error W _ (interpolant_text hd hx hb _) i (!i), h]
  cases i <;> simp [Fintype.sum_bool, abs_of_nonneg hx]

theorem passive_budget_bound (P : PassivePair hd) (hp : allowedP W hd ε P) :
    d ≤ paidP hd P ∧ delta W * (d + d*(1-d) - paidP hd P) ≤ ε := by
  have hm (y : Bool) : (P y).u ≤ small d := (P y).fits.2.trans_eq (card_m hd y)
  have h (y : Bool) : (P y).saved ≤ small d := (P y).f.supply.trans (hm y)
  have col (y i : Bool) :
      (P y).f.n (!i) ≤ small d * small d + |(P y).offset i (!i)| := by
    have ha := le_abs_self ((P y).offset i (!i))
    have he : (card hd y).q i (!i) = small d := by cases i <;> simp [card, toss]
    unfold Passive.offset at ha ⊢
    rw [he] at ha ⊢
    linarith [(P y).f.ns i (!i), mul_le_mul_of_nonneg_right (hm y) (small0 hd)]
  have row (y : Bool) :
      2 * delta W * ((P y).saved - 2 * (small d * small d)) ≤
        err ((P y).dev W true) + err ((P y).dev W false) := by
    rw [passive_error W _ (hp.1 y) true (!true), passive_error W _ (hp.1 y) false (!false),
      ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (delta0 W))
    rw [Passive.saved, Flow.saved, Fintype.sum_bool]
    have h₀ := col y false
    have h₁ := col y true
    simp only [Bool.not_false, Bool.not_true] at *
    linarith
  have hh := add_le_add (row true) (row false)
  have h₀ := hp.2 false
  have h₁ := hp.2 true
  simp only [paidP, Fintype.sum_bool] at h₀ h₁ ⊢
  have ht := h true
  have hf := h false
  unfold small at hh ht hf
  constructor <;> linarith

def passivePrice (ε : ℝ) :=
  if delta W = 0 then d else max d (d + d*(1-d) - ε / delta W)

theorem proposition5 (he : 0 ≤ ε) :
    IsLeast {r | ∃ P : PassivePair hd, allowedP W hd ε P ∧ paidP hd P = r}
      (passivePrice (d := d) W ε) := by
  have hm := mul_nonneg (small0 hd) hd.1
  constructor
  · have build (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ small d * d)
        (herr : 2 * delta W * x ≤ ε) (hc : d + d*(1-d) - 2*x = passivePrice (d := d) W ε) :
        ∃ P : PassivePair hd, allowedP W hd ε P ∧ paidP hd P = passivePrice (d := d) W ε :=
      ⟨interpolant hd hx hb, ⟨interpolant_text hd hx hb, fun i =>
        (interpolant_error W hd hx hb i).le.trans herr⟩, (interpolant_cost hd hx hb).trans hc⟩
    by_cases hz : delta W = 0
    · apply build _ hm le_rfl
      · simpa [hz] using he
      · rw [passivePrice, if_pos hz, small]
        ring
    · have hp := lt_of_le_of_ne (delta0 W) (Ne.symm hz)
      have hh := div_nonneg he (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp.le)
      apply build _ (le_min hm hh) (min_le_left _ _)
      · rw [mul_comm]
        exact (le_div_iff (by positivity : 0 < 2 * delta W)).mp (min_le_right _ _)
      · have eq : ε / delta W = 2 * (ε / (2*delta W)) := by field_simp; ring
        rw [passivePrice, if_neg hz, eq]
        unfold small
        rcases le_total ((1-d)/2*d) (ε / (2*delta W)) with h|h
        · rw [min_eq_left h, max_eq_left (by linarith : d + d*(1-d) - 2*(ε/(2*delta W)) ≤ d)]
          ring
        · rw [min_eq_right h, max_eq_right (by linarith : d ≤ d + d*(1-d) - 2*(ε/(2*delta W)))]
  · rintro r ⟨P, hp, rfl⟩
    obtain ⟨hl, hb⟩ := passive_budget_bound W hd P hp
    unfold passivePrice
    split
    · exact hl
    next hz =>
      apply max_le hl
      have h := (le_div_iff (lt_of_le_of_ne (delta0 W) (Ne.symm hz))).mpr
        (show (d + d*(1-d) - paidP hd P) * delta W ≤ ε by rw [mul_comm]; exact hb)
      linarith

end TolerancePart

/-! ## 11. The feedback error bound -/

section RobustPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-! Relaxed feedback. For every binary slice with exact text, errors can
increase survival by at most half the sum of the two input errors. -/
variable {W : Channel Z} {T : Two}

def Feedback.dev (P : Feedback W T) (i : Bool) (z : Z) (v : Bool) :=
  (P.f z).joint i v - target W T P.u z i v

def Feedback.textLaw (P : Feedback W T) :=
  ∀ i v, ∑ z, (P.f z).joint i v = T.p i * T.q i v

theorem Feedback.dev_row (P : Feedback W T) (i : Bool) (z : Z) :
    ∑ v, P.dev i z v = 0 := by
  simp only [dev, sum_sub_distrib, Flow.marginal, target_sum, mass, sub_self]

theorem Feedback.gain (P : Feedback W T) (ht : P.textLaw) (i v : Bool) :
    (∑ z, hinge (P.dev i z v)) = err (P.dev i) / 2 := by
  have hz : ∑ z, P.dev i z v = 0 := by
    simp only [dev, sum_sub_distrib, ht i v, target_text, sub_self]
  rw [← halfL1_pos hz]
  simp only [err, halfL1_bit (P.dev_row i _) v]
  rfl

theorem Feedback.approx_bound (P : Feedback W T) (ht : P.textLaw) :
    P.saved ≤ score W T P.u + (err (P.dev true) + err (P.dev false)) / 2 := by
  obtain ⟨i, v, ho⟩ := ordered_exists T
  have row (z : Z) : (P.f z).saved ≤ cap W T P.u z +
      (hinge (P.dev i z v) + hinge (P.dev (!i) z (!v))) := by
    have h (j w : Bool) :
        (P.f z).n w ≤ target W T P.u z j w + hinge (P.dev j z w) := by
      have he := hinge_left (P.dev j z w)
      unfold Feedback.dev at he ⊢
      linarith [(P.f z).cell j w]
    have supply : W.a z * P.u ≤ target W T P.u z i v + target W T P.u z i (!v) := by
      rw [← bool_sum, target_sum]
      exact le_add_of_nonneg_right (mul_nonneg (W.b0 z) (sub_nonneg.mpr (P.fits.le i)))
    have htgt : target W T P.u z i v ≤ target W T P.u z (!i) v :=
      mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ho.1 P.u) (W.b0 z))) ho.2 (T.q0 i v) (mass0 W T P.fits z (!i))
    have hs := (P.f z).supply
    rw [Flow.saved, bool_sum _ v] at hs ⊢
    rw [cap, common, bool_sum _ v, bool_low _ i, bool_low _ i, min_eq_left htgt]
    apply sub_le_iff_le_add.mp
    refine le_min (sub_le_iff_le_add.mpr (hs.trans (le_add_of_nonneg_right
      (add_nonneg (hinge0 _) (hinge0 _))))) ?_
    rw [← sub_le_iff_le_add']
    exact le_min (by linarith [hinge0 (P.dev i z v), hinge0 (P.dev (!i) z (!v))])
      (by linarith [h i v, h (!i) (!v)])
  have hb := sum_le_sum (s := univ) fun z _ => row z
  rw [sum_add_distrib, sum_add_distrib, P.gain ht, P.gain ht] at hb
  unfold Feedback.saved score
  cases i <;> simp only [Bool.not_true, Bool.not_false] at hb <;> linarith

variable (W) {d ε : ℝ} (hd : unitInterval d)

abbrev FeedbackPair (W : Channel Z) (hd : unitInterval d) := ∀ y, Feedback W (card hd y)
def paidF (P : FeedbackPair W hd) := 1 - ∑ y, (P y).saved
def allowedF (ε : ℝ) (P : FeedbackPair W hd) :=
  (∀ y, (P y).textLaw) ∧ ∀ i, ∑ y, err ((P y).dev i) ≤ ε

theorem feedback_budget_bound (P : FeedbackPair W hd) (hp : allowedF W hd ε P) :
    max d (d + d*(1-d)*delta W - ε) ≤ paidF W hd P := by
  have h (y : Bool) : (P y).saved ≤ small d :=
    (P y).supply.trans ((P y).fits.2.trans_eq (card_m hd y))
  have hb (y : Bool) : (P y).saved ≤ latest W (card hd y) +
      (err ((P y).dev true) + err ((P y).dev false)) / 2 :=
    ((P y).approx_bound (hp.1 y)).trans
      (add_le_add (binary_monotone W _ (P y).fits (Slice.full _) (P y).fits.2) le_rfl)
  have ht := hp.2 true
  have hf := hp.2 false
  have he := equation4 W hd
  have hs := add_le_add (h true) (h false)
  unfold small at hs
  simp only [paidF, cost, Fintype.sum_bool] at he ht hf ⊢
  exact max_le (by linarith) (by linarith [hb true, hb false])

end RobustPart

/-! ## 12. Attaining the feedback bound -/

section MixturePart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

variable (W : Channel Z) {T : Two} {d t ε : ℝ}

/-- Ignoring feedback is a feasible feedback policy. -/
def ignoreReport (P : Passive T) : Feedback W T where
  u := P.u
  fits := P.fits
  f := fun z =>
    { n := fun v => W.a z * P.f.n v
      s := fun i v => W.a z * P.f.s i v
      r := fun i v => W.b z * P.f.r i v
      n0 := fun v => mul_nonneg (W.a0 z) (P.f.n0 v)
      ns := fun i v => mul_le_mul_of_nonneg_left (P.f.ns i v) (W.a0 z)
      r0 := fun i v => mul_nonneg (W.b0 z) (P.f.r0 i v)
      su := fun i => by rw [← mul_sum, P.f.su]
      sr := fun i => by rw [← mul_sum, P.f.sr]; rfl }

theorem ignore_saved (P : Passive T) : (ignoreReport W P).saved = P.saved := by
  simp only [Feedback.saved, Flow.saved, ignoreReport, ← mul_sum, ← sum_mul, W.asum, one_mul]
  rfl

theorem ignore_text (P : Passive T) (ht : P.text) : (ignoreReport W P).textLaw := by
  intro i v
  exact (P.sum_actual W i v).trans (congrFun (congrFun ht i) v)

variable {W}

theorem mix_exact (P Q : Feedback W T) (hp : P.textLaw) (hq : Q.exactLaw)
    (hu : P.u = Q.u) (ht : unitInterval t) :
    ∃ F : Feedback W T, F.textLaw ∧
      F.saved = t * P.saved + (1-t) * Q.saved ∧
      ∀ i, err (F.dev i) = t * err (P.dev i) := by
  let n (z : Z) (v : Bool) := t * (P.f z).n v + (1-t) * (Q.f z).n v
  let D (z : Z) (i v : Bool) := t * (P.f z).joint i v + (1-t) * (Q.f z).joint i v
  have ha := ht.1
  have hb := sub_nonneg.mpr ht.2
  have sn (z : Z) : ∑ v, n z v = t * (P.f z).saved + (1-t) * (Q.f z).saved := by
    simp only [n, sum_add_distrib, ← mul_sum, Flow.saved]
  have alloc (z : Z) : ∃ f : Flow Bool Bool (W.a z * P.u) (early W T P.u z),
      f.n = n z ∧ f.joint = D z := by
    apply fill
    · exact fun v => add_nonneg (mul_nonneg ha ((P.f z).n0 v)) (mul_nonneg hb ((Q.f z).n0 v))
    · rw [sn]
      refine (add_le_add (mul_le_mul_of_nonneg_left (P.f z).supply ha)
        (mul_le_mul_of_nonneg_left (Q.f z).supply hb)).trans_eq ?_
      rw [hu]
      ring
    · exact fun i v => add_le_add (mul_le_mul_of_nonneg_left ((P.f z).cell i v) ha)
        (mul_le_mul_of_nonneg_left ((Q.f z).cell i v) hb)
    · exact fun i => mul_nonneg (W.b0 z) (sub_nonneg.mpr (P.fits.le i))
    · intro i
      simp only [D, sum_add_distrib, ← mul_sum, Flow.marginal, hu]
      ring
  choose f fn fj using alloc
  let F : Feedback W T := ⟨P.u, P.fits, f⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i v
    simp only [F, fj, D, sum_add_distrib, ← mul_sum, hp i v, Q.text hq i v]
    ring
  · unfold Feedback.saved
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    change (f z).saved = _
    rw [Flow.saved, fn, sn]
  · intro i
    have hh (z : Z) (v : Bool) : F.dev i z v = t * P.dev i z v := by
      simp only [Feedback.dev, F, fj, D, hq z, hu]
      ring
    unfold err
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [halfL1, hh, abs_mul, abs_of_nonneg ha, ← mul_sum]
    ring

variable (W) (hd : unitInterval d)

theorem feedback_interpolation (ht : unitInterval t) :
    ∃ P : FeedbackPair W hd, (∀ y, (P y).textLaw) ∧
      paidF W hd P = d + d*(1-d)*delta W - t*(d*(1-d)*delta W) ∧
      ∀ i, ∑ y, err ((P y).dev i) = t*(d*(1-d)*delta W) := by
  have hm := mul_nonneg (small0 hd) hd.1
  let P := interpolant hd hm le_rfl
  let A := fun y => ignoreReport W (P y)
  have he (y : Bool) : ∃ Q : Feedback W (card hd y),
      (Q.u = (card hd y).m ∧ Q.exactLaw) ∧ Q.saved = latest W (card hd y) :=
    (fixed_commitment W _ (card hd y).full).1
  choose Q hq eq using he
  have hu (y : Bool) : (A y).u = (Q y).u := by
    rw [(hq y).1, card_m]
    rfl
  have h (y : Bool) := mix_exact (A y) (Q y)
    (ignore_text W _ (interpolant_text hd hm le_rfl y)) (hq y).2 (hu y) ht
  choose F hf sf ef using h
  refine ⟨F, hf, ?_, ?_⟩
  · have hp : 1 - (∑ y, (P y).saved) = d := by
      change paidP hd P = d
      dsimp only [P]
      rw [interpolant_cost, small]
      ring
    have hq' := equation4 W hd
    unfold cost at hq'
    simp only [paidF, sf, A, ignore_saved, eq, sum_add_distrib, ← mul_sum]
    rw [show (∑ y, (P y).saved) = 1 - d by linarith,
      show (∑ y, latest W (card hd y)) = 1 - (d + d*(1-d)*delta W) by linarith]
    ring
  · intro i
    simp only [ef, ← mul_sum]
    change t * (∑ y, err ((P y).dev W i)) = _
    dsimp only [P]
    rw [interpolant_error, small]
    ring

theorem feedback_price (he : 0 ≤ ε) :
    IsLeast {r | ∃ P : FeedbackPair W hd, allowedF W hd ε P ∧ paidF W hd P = r}
      (max d (d + d*(1-d)*delta W - ε)) := by
  constructor
  · let B := d*(1-d)*delta W
    have hm : 0 ≤ B := mul_nonneg (mul_nonneg hd.1 (sub_nonneg.mpr hd.2)) (delta0 W)
    change ∃ P : FeedbackPair W hd, allowedF W hd ε P ∧ paidF W hd P = max d (d+B-ε)
    rcases le_or_lt B ε with h|h
    · obtain ⟨P, hp, hc, herr⟩ := feedback_interpolation W hd
        (show unitInterval 1 from ⟨zero_le_one, le_rfl⟩)
      refine ⟨P, ⟨hp, fun i => (herr i).le.trans (by rw [one_mul]; exact h)⟩, hc.trans ?_⟩
      rw [max_eq_left (by linarith : d+B-ε ≤ d)]
      ring
    · have hb := he.trans_lt h
      have ht : unitInterval (ε / B) := ⟨div_nonneg he hm, (div_le_one hb).mpr h.le⟩
      obtain ⟨P, hp, hc, herr⟩ := feedback_interpolation W hd ht
      have e : ε / B * B = ε := div_mul_cancel₀ _ hb.ne'
      refine ⟨P, ⟨hp, fun i => (herr i).le.trans e.le⟩, hc.trans ?_⟩
      change d+B-ε/B*B = _
      rw [e, max_eq_right (by linarith : d ≤ d+B-ε)]
  · rintro r ⟨P, hp, rfl⟩
    exact feedback_budget_bound W hd P hp

end MixturePart

/-! ## 13. A channel criterion for latest reading -/

section TimingPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-! Universal latest reading. The channel criterion is constructive at
the level of real tables. One adverse report sets the witness size. -/

variable (W : Channel Z)
def Safe := ∀ z, W.a z = 0 ∨ W.b z ≤ W.a z

theorem cap0 (T : Slice I V) {u : ℝ} (hu : Fits T u) (z : Z) :
    0 ≤ cap W T u z :=
  le_min (mul_nonneg (W.a0 z) hu.1) (sum_nonneg fun v _ =>
    le_low fun i => mul_nonneg (mass0 W T hu z i) (T.q0 i v))

theorem safe_monotone (hs : Safe W) (T : Slice I V) {x y : ℝ}
    (hy : Fits T y) (h : x ≤ y) : score W T x ≤ score W T y := by
  apply sum_le_sum
  intro z _
  rcases hs z with hz|hz
  · refine le_trans (min_le_left _ _) ?_
    rw [hz, zero_mul]
    exact cap0 W T hy z
  · apply min_le_min (mul_le_mul_of_nonneg_left h (W.a0 z))
    apply sum_le_sum
    intro v _
    apply le_low
    intro i
    refine (low_le _ i).trans (mul_le_mul_of_nonneg_right ?_ (T.q0 i v))
    unfold mass early
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)]

/-- M and N are total report masses for first-word probabilities c and 1/2. -/
def line (a b p u : ℝ) := a*u + b*(p-u)
def term (a b c u : ℝ) :=
  min (a*u) (min (line a b c u / 2) (c * line a b (1/2) u))

theorem term_zero {b c u : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hu : u ≤ c) :
    term 0 b c u = 0 := by
  unfold term line
  rw [zero_mul, zero_add, zero_add]
  exact min_eq_left (le_min
    (div_nonneg (mul_nonneg hb (sub_nonneg.mpr hu)) (by norm_num))
    (mul_nonneg hc (mul_nonneg hb (sub_nonneg.mpr (hu.trans hc')))))

theorem term_live {a b c u : ℝ} (hc : c ≤ 1/2) (hu : 0 ≤ u)
    (hs : b*(c-u) ≤ a*u) :
    term a b c u = if a ≤ b then line a b c u / 2 else c * line a b (1/2) u := by
  have h : line a b c u / 2 ≤ a*u := by unfold line; linarith
  unfold term
  rw [min_eq_right ((min_le_left _ _).trans h)]
  have he : line a b c u / 2 - c * line a b (1/2) u = (1/2-c)*u*(a-b) := by
    unfold line
    ring
  have hx := mul_nonneg (sub_nonneg.mpr hc) hu
  split
  next hab =>
    exact min_eq_left (by linarith [mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hab)])
  next hab =>
    exact min_eq_right (by linarith [mul_nonneg hx (sub_nonneg.mpr (le_of_not_ge hab))])

/-- A single positive step works at all live reports simultaneously. -/
theorem live_step [Nonempty Z] {c : ℝ} (hc : 0 < c) :
    ∃ u, 0 ≤ u ∧ u < c ∧ ∀ z, 0 < W.a z → W.b z * (c-u) ≤ W.a z * u := by
  let r (z : Z) := if 0 < W.a z then W.a z * c / (W.a z + W.b z) else c
  have hr : 0 < low r := by
    apply (lt_inf'_iff _).mpr
    intro z _
    dsimp only [r]
    split
    next ha => exact div_pos (mul_pos ha hc) (add_pos_of_pos_of_nonneg ha (W.b0 z))
    next => exact hc
  let w := min c (low r)
  have hw : 0 < w := lt_min hc hr
  refine ⟨c-w, sub_nonneg.mpr (min_le_left _ _), sub_lt_self _ hw, ?_⟩
  intro z ha
  have h : w ≤ r z := (min_le_right c (low r)).trans (low_le r z)
  dsimp only [r] at h
  rw [if_pos ha, le_div_iff (add_pos_of_pos_of_nonneg ha (W.b0 z))] at h
  linarith

theorem adverse_gain (z₀ : Z) (ha : 0 < W.a z₀) (hab : W.a z₀ < W.b z₀) :
    ∃ c u, 0 < c ∧ c ≤ 1/2 ∧ 0 ≤ u ∧ u < c ∧
      (∑ z, term (W.a z) (W.b z) c c) < ∑ z, term (W.a z) (W.b z) c u := by
  letI : Nonempty Z := ⟨z₀⟩
  let c := (W.b z₀ - W.a z₀) / 4
  have hb : W.b z₀ ≤ 1 := (single_le_sum (fun z _ => W.b0 z) (mem_univ z₀)).trans_eq W.bsum
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : c ≤ 1/2 := by dsimp [c]; linarith
  obtain ⟨u, hu, hu', hs⟩ := live_step W hc
  refine ⟨c, u, hc, hc', hu, hu', ?_⟩
  let g (z : Z) := term (W.a z) (W.b z) c u + W.a z * (c * (c-u)) -
    term (W.a z) (W.b z) c c
  have hstep := sub_pos.mpr hu'
  have hpos := mul_pos hc hstep
  have live (z : Z) (hz : 0 < W.a z) :
      g z = (if W.a z ≤ W.b z then (W.b z - W.a z)*(c-u)/2
        else c*(W.b z - W.a z)*(c-u)) + W.a z * (c * (c-u)) := by
    have hh : W.b z * (c-c) ≤ W.a z * c := by
      rw [sub_self, mul_zero]
      exact (mul_pos hz hc).le
    dsimp only [g]
    rw [term_live hc' hu (hs z hz), term_live hc' hc.le hh]
    unfold line
    split <;> ring
  have nonneg (z : Z) : 0 ≤ g z := by
    rcases (W.a0 z).eq_or_lt with hz|hz
    · dsimp only [g]
      rw [← hz, term_zero (W.b0 z) hc.le hc' hu'.le, term_zero (W.b0 z) hc.le hc' le_rfl]
      simp
    · rw [live z hz]
      split
      next h =>
        exact add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr h) hstep.le) (by norm_num)) (mul_pos hz hpos).le
      next => nlinarith only [mul_nonneg (W.b0 z) hpos.le]
  have strict : c * (c-u) < g z₀ := by
    rw [live z₀ ha, if_pos hab.le, show W.b z₀ - W.a z₀ = 4*c by dsimp [c]; ring]
    nlinarith only [hpos, mul_pos ha hpos]
  have h := strict.trans_le (single_le_sum (fun z _ => nonneg z) (mem_univ z₀))
  dsimp only [g] at h
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, W.asum, one_mul] at h
  linarith

end TimingPart

/-! ## 14. Witnesses in both dimensions -/

section DimensionsPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

abbrev Three := Option Bool

def triple (x y z : ℝ) : Three → ℝ
  | none => x
  | some true => y
  | some false => z

theorem three_low (f : Three → ℝ) :
    low f = min (f none) (min (f (some true)) (f (some false))) := by
  refine le_antisymm (le_min (low_le _ _) (le_min (low_le _ _) (low_le _ _))) (le_low ?_)
  rintro (_|(_|_)) <;> simp

variable {c : ℝ}

/-- Three inputs with binary continuations. -/
def threeTwo (hc : 0 < c) (hc' : c ≤ 1/2) : Slice Three Bool where
  p := triple c c (1/2)
  q := fun i => bit (triple 0 (1/2) (1-c) i)
  p0 := by rintro (_|(_|_)) <;> norm_num [triple] <;> linarith
  p1 := by rintro (_|(_|_)) <;> norm_num [triple] <;> linarith
  q0 := by rintro (_|(_|_)) (_|_) <;> norm_num [triple, bit] <;> linarith
  norm := fun i => by simp [Fintype.sum_bool, bit]

/-- Two inputs with three continuations. -/
def twoThree (hc : 0 < c) (hc' : c ≤ 1/2) : Slice Bool Three where
  p := fun i => if i then c else 1/2
  q := fun i => if i then triple 0 (1/2) (1/2) else triple (1-c) 0 c
  p0 := by rintro (_|_) <;> norm_num; linarith
  p1 := by rintro (_|_) <;> norm_num; linarith
  q0 := by rintro (_|_) (_|(_|_)) <;> norm_num [triple] <;> linarith
  norm := by rintro (_|_) <;> norm_num [Fintype.sum_option, Fintype.sum_bool, triple]

variable (hc : 0 < c) (hc' : c ≤ 1/2) (W : Channel Z)

theorem threeTwo_m : (threeTwo hc hc').m = c := by
  rw [Slice.m, three_low]
  change min c (min c (1/2)) = c
  rw [min_eq_left hc', min_self]

theorem twoThree_m : (twoThree hc hc').m = c := by
  rw [Slice.m, bool_low _ true]
  exact min_eq_left hc'

theorem threeTwo_score {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ c) :
    score W (threeTwo hc hc') u = ∑ z, term (W.a z) (W.b z) c u := by
  apply sum_congr rfl
  intro z _
  have hf : Fits (threeTwo hc hc') u := ⟨hu, hb.trans_eq (threeTwo_m hc hc').symm⟩
  have hm := mass0 W _ hf z none
  have hn := mass0 W _ hf z (some false)
  change 0 ≤ line (W.a z) (W.b z) c u at hm
  change 0 ≤ line (W.a z) (W.b z) (1/2) u at hn
  let M := line (W.a z) (W.b z) c u
  let N := line (W.a z) (W.b z) (1/2) u
  rw [cap, common, Fintype.sum_bool, three_low, three_low]
  change min _ (min (M * 0) (min (M * (1/2)) (N * (1-c))) +
    min (M * (1-0)) (min (M * (1-1/2)) (N * (1-(1-c))))) = _
  have h : 0 ≤ min (M * (1/2)) (N * (1-c)) :=
    le_min (mul_nonneg hm (by norm_num)) (mul_nonneg hn (by linarith))
  have hl : M * (1-1/2) ≤ M * (1-0) := mul_le_mul_of_nonneg_left (by norm_num) hm
  rw [mul_zero, min_eq_left h, zero_add, min_eq_right ((min_le_left _ _).trans hl)]
  unfold term
  dsimp only [M, N]
  congr 2 <;> ring

theorem twoThree_score {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ c) :
    score W (twoThree hc hc') u = ∑ z, term (W.a z) (W.b z) c u := by
  apply sum_congr rfl
  intro z _
  have hf : Fits (twoThree hc hc') u := ⟨hu, hb.trans_eq (twoThree_m hc hc').symm⟩
  have hm := mass0 W _ hf z true
  have hn := mass0 W _ hf z false
  let M := line (W.a z) (W.b z) c u
  let N := line (W.a z) (W.b z) (1/2) u
  rw [cap, common, Fintype.sum_option, Fintype.sum_bool, bool_low _ true,
      bool_low _ true, bool_low _ true]
  change min _ (min (M * 0) (N * (1-c)) +
    (min (M * (1/2)) (N * 0) + min (M * (1/2)) (N*c))) = _
  have h : 0 ≤ N * (1-c) := mul_nonneg hn (by linarith)
  have hl : 0 ≤ M * (1/2) := mul_nonneg hm (by norm_num)
  rw [mul_zero, mul_zero, min_eq_left h, min_eq_right hl, zero_add, zero_add]
  unfold term
  dsimp only [M, N]
  congr 2 <;> ring

def LatestOptimal (T : Slice I V) :=
  Best (fun P : Feedback W T => P.exactLaw) Feedback.saved (score W T T.m)

theorem latest_safe (hs : Safe W) (T : Slice I V) : LatestOptimal W T :=
  at_max W T T.full fun _ hu => safe_monotone W hs T T.full hu.2

theorem earlier_better (T : Slice I V) {u : ℝ} (hu : Fits T u)
    (h : score W T T.m < score W T u) : ¬LatestOptimal W T := by
  intro ho
  obtain ⟨P, ⟨_, hp⟩, hv⟩ := (fixed_commitment W T hu).1
  exact (not_le.mpr h) (hv.symm.le.trans (ho.bound P hp))

end DimensionsPart

/-! ## 15. Strict failures with full support -/

section PositivePart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-! Strict timing failures survive a small uniform admixture, even when
several columns originally have zero probability. -/

variable (W : Channel Z) (T : Slice I V)

def smoothQ (r : ℝ) (i : I) (v : V) :=
  (1-r) * T.q i v + r * (1 / (Fintype.card V : ℝ))

def smoothScore (u r : ℝ) := ∑ z, min (W.a z * u)
  (common (fun i v => mass W T u z i * smoothQ T r i v))

theorem smooth_continuous (u : ℝ) : Continuous (smoothScore W T u) := by
  unfold smoothScore common low smoothQ
  apply continuous_finset_sum
  intro z _
  refine continuous_const.min (continuous_finset_sum _ ?_)
  intro v _
  apply Continuous.finset_inf'_apply
  intro i _
  exact continuous_const.mul (((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const))

theorem smooth_zero (u : ℝ) : smoothScore W T u 0 = score W T u := by
  simp only [smoothScore, smoothQ, sub_zero, one_mul, zero_mul, add_zero, score, cap]
  rfl

def FullSupport (T : Slice I V) :=
  (∀ i, 0 < T.p i ∧ T.p i < 1) ∧ ∀ i v, 0 < T.q i v

theorem smooth_failure [Nonempty V] (hp : ∀ i, 0 < T.p i ∧ T.p i < 1)
    {u : ℝ} (hu : Fits T u) (h : score W T T.m < score W T u) :
    ∃ T' : Slice I V, T'.p = T.p ∧ FullSupport T' ∧ Fits T' u ∧
      score W T' T'.m < score W T' u := by
  let f (r : ℝ) := smoothScore W T u r - smoothScore W T T.m r
  have hf : Continuous f := (smooth_continuous W T u).sub (smooth_continuous W T T.m)
  have h0 : 0 < f 0 := by simp only [f, smooth_zero, sub_pos, h]
  obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp hf 0 (f 0) h0
  obtain ⟨r, hr, hs⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨hrδ, hr1⟩ := lt_min_iff.mp hs
  have he := hb r (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrδ)
  rw [Real.dist_eq, abs_lt] at he
  have hpos : 0 < f r := by linarith only [he.1]
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq (i : I) (v : V) : 0 < smoothQ T r i v :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr1.le) (T.q0 i v))
      (mul_pos hr (one_div_pos.mpr hn))
  have norm (i : I) : ∑ v, smoothQ T r i v = 1 := by
    simp only [smoothQ, sum_add_distrib, ← mul_sum, T.norm, sum_const, card_univ,
      nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
    ring
  let S : Slice I V := ⟨T.p, smoothQ T r, T.p0, T.p1, fun i v => (hq i v).le, norm⟩
  exact ⟨S, rfl, ⟨hp, hq⟩, hu, sub_pos.mp hpos⟩

theorem positive_witnesses (hn : ¬Safe W) :
    (∃ T : Slice Bool Three, FullSupport T ∧ ¬LatestOptimal W T) ∧
    (∃ T : Slice Three Bool, FullSupport T ∧ ¬LatestOptimal W T) := by
  obtain ⟨z, h⟩ := not_forall.mp hn
  have ha := lt_of_le_of_ne (W.a0 z) (Ne.symm (not_or.mp h).1)
  obtain ⟨c, u, hc, hb, hu, huc, hg⟩ := adverse_gain W z ha (lt_of_not_ge (not_or.mp h).2)
  constructor
  · have hp (i : Bool) : 0 < (twoThree hc hb).p i ∧ (twoThree hc hb).p i < 1 := by
      cases i <;> norm_num [twoThree]
      constructor <;> linarith
    have hf : Fits (twoThree hc hb) u := ⟨hu, huc.le.trans_eq (twoThree_m hc hb).symm⟩
    have hh : score W (twoThree hc hb) (twoThree hc hb).m < score W (twoThree hc hb) u := by
      rw [twoThree_m, twoThree_score hc hb W hc.le le_rfl, twoThree_score hc hb W hu huc.le]
      exact hg
    obtain ⟨T, _, hf', hu', he⟩ := smooth_failure W _ hp hf hh
    exact ⟨T, hf', earlier_better W T hu' he⟩
  · have hp (i : Three) : 0 < (threeTwo hc hb).p i ∧ (threeTwo hc hb).p i < 1 := by
      rcases i with _|(_|_) <;> norm_num [threeTwo, triple] <;> constructor <;> linarith
    have hf : Fits (threeTwo hc hb) u := ⟨hu, huc.le.trans_eq (threeTwo_m hc hb).symm⟩
    have hh : score W (threeTwo hc hb) (threeTwo hc hb).m < score W (threeTwo hc hb) u := by
      rw [threeTwo_m, threeTwo_score hc hb W hc.le le_rfl, threeTwo_score hc hb W hu huc.le]
      exact hg
    obtain ⟨T, _, hf', hu', he⟩ := smooth_failure W _ hp hf hh
    exact ⟨T, hf', earlier_better W T hu' he⟩

theorem timing_criterion :
    (∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] (T : Slice A B),
      LatestOptimal W T) ↔ Safe W := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨T, ht⟩ := (positive_witnesses W hn).1
    exact ht.2 (h _ _ T)
  · intro h A B _ _ _ T
    exact latest_safe W h T

end PositivePart

/-! ## 16. Real-interval certificates -/

section ExamplesPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-! Rational counterexamples, certified over the whole real interval. -/
namespace Examples

def device (t : ℝ) (ht : unitInterval t) : Channel Bool where
  a := bit t
  b := bit (1-t)
  a0 := fun z => (bit_unit ht z).1
  b0 := fun z => (bit_unit (show unitInterval (1-t) from
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩) z).1
  asum := by simp [Fintype.sum_bool, bit]
  bsum := by simp [Fintype.sum_bool, bit]

def bookW := device (7/10) (by norm_num [unitInterval])
def reviewW := device (3/4) (by norm_num [unitInterval])

def book : Slice Bool Three where
  p := fun i => if i then 1/2 else 4/5
  q := fun i => if i then triple (1/10) (4/10) (5/10) else triple (6/10) (1/10) (3/10)
  p0 := by rintro (_|_) <;> norm_num
  p1 := by rintro (_|_) <;> norm_num
  q0 := by rintro (_|_) (_|(_|_)) <;> norm_num [triple]
  norm := by rintro (_|_) <;> norm_num [Fintype.sum_option, Fintype.sum_bool, triple]

def review : Slice Three Bool where
  p := triple (1/3) (1/3) (2/3)
  q := fun i => bit (triple (1/8) (1/2) (3/4) i)
  p0 := by rintro (_|(_|_)) <;> norm_num [triple]
  p1 := by rintro (_|(_|_)) <;> norm_num [triple]
  q0 := by rintro (_|(_|_)) (_|_) <;> norm_num [triple, bit]
  norm := fun i => by simp [Fintype.sum_bool, bit]

theorem review_positive (i : Three) (v : Bool) :
    0 < review.p i ∧ review.p i < 1 ∧ 0 < review.q i v := by
  cases i with
  | none => cases v <;> norm_num [review, triple, bit]
  | some i => cases i <;> cases v <;> norm_num [review, triple, bit]

def Peak (W : Channel Bool) (T : Slice I V) (u s late : ℝ) : Prop :=
  Fits T u ∧ score W T u = s ∧ score W T T.m = late ∧ late < s ∧
  (∀ x : ℝ, x ≠ u → score W T x < s) ∧
  Best (fun P : Feedback W T => P.exactLaw) Feedback.saved s

theorem certificate (W : Channel Bool) (T : Slice I V) (u s late : ℝ)
    (h : Fits T u) (hv : score W T u = s) (hl : score W T T.m = late) (hg : late < s)
    (p q : V → I)
    (left : ∀ x, x < u → cut W T true (some p) x + cut W T false none x < s)
    (right : ∀ x, u < x → cut W T true (some p) x + cut W T false (some q) x < s) :
    Peak W T u s late := by
  have hc (x : ℝ) (hx : x ≠ u) : score W T x < s := by
    rw [score, Fintype.sum_bool]
    rcases lt_or_gt_of_ne hx with h'|h'
    · exact lt_of_le_of_lt (add_le_add (cut_bound W T _ _ x) (cut_bound W T _ _ x)) (left x h')
    · exact lt_of_le_of_lt (add_le_add (cut_bound W T _ _ x) (cut_bound W T _ _ x)) (right x h')
  refine ⟨h, hv, hl, hg, hc, ?_⟩
  rw [← hv]
  apply at_max _ _ h
  intro x _
  rcases eq_or_ne x u with rfl|hne
  · exact le_rfl
  · exact (hc x hne).le.trans_eq hv.symm

theorem book_peak : Peak bookW book (133/290) (9869/29000) (337/1000) := by
  have hm : book.m = 1/2 := by rw [Slice.m, bool_low _ true]; norm_num [book, min_def]
  refine certificate _ _ _ _ _ ?_ ?_ ?_ ?_ (fun v => v.isNone)
    (fun v => match v with | some true => false | _ => true) ?_ ?_
  · rw [Fits, hm]
    norm_num
  · norm_num [score, cap, common, Fintype.sum_option, Fintype.sum_bool, bool_low _ true,
      target, mass, early, bookW, device, bit, book, triple, min_def]
  · rw [hm]
    norm_num [score, cap, common, Fintype.sum_option, Fintype.sum_bool, bool_low _ true,
      target, mass, early, bookW, device, bit, book, triple, min_def]
  · norm_num
  · intro x hx
    norm_num [cut, Fintype.sum_option, Fintype.sum_bool, target, mass, early, bookW,
      device, bit, book, triple]
    linarith
  · intro x hx
    norm_num [cut, Fintype.sum_option, Fintype.sum_bool, target, mass, early, bookW,
      device, bit, book, triple]
    linarith

theorem review_peak : Peak reviewW review (5/18) (25/144) (1/6) := by
  have hm : review.m = 1/3 := by rw [Slice.m, three_low]; norm_num [review, triple, min_def]
  refine certificate _ _ _ _ _ ?_ ?_ ?_ ?_ (fun v => if v then none else some false)
    (fun v => if v then none else some true) ?_ ?_
  · rw [Fits, hm]
    norm_num
  · norm_num [score, cap, common, Fintype.sum_bool, three_low, target, mass, early,
      reviewW, device, bit, review, triple, min_def]
  · rw [hm]
    norm_num [score, cap, common, Fintype.sum_bool, three_low, target, mass, early,
      reviewW, device, bit, review, triple, min_def]
  · norm_num
  · intro x hx
    norm_num [cut, Fintype.sum_bool, target, mass, early, reviewW, device, bit, review, triple]
    linarith
  · intro x hx
    norm_num [cut, Fintype.sum_bool, target, mass, early, reviewW, device, bit, review, triple]
    linarith

end Examples

end ExamplesPart

/-! ## 17. From slices to complete games -/

section AccountingPart
variable {I V Z Y : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z] [Fintype Y]

/-! Reassemble the first words. Early and late read masses add up to the
complement of survival for each input. -/
variable (W : Channel Z) {G : Y → Slice I V}

theorem feedback_accounting (hg : Complete G) (P : ∀ y, Feedback W (G y)) (i : I) :
    (∑ y, ((G y).p i - (P y).u)) +
      (∑ y, ∑ z, (W.a z * (P y).u - ((P y).f z).saved)) =
      1 - ∑ y, (P y).saved := by
  simp only [sum_sub_distrib, ← sum_mul, W.asum, one_mul, hg i, Feedback.saved]
  ring

theorem passive_accounting (hg : Complete G) (P : ∀ y, Passive (G y)) (i : I) :
    (∑ y, ((G y).p i - (P y).u)) + (∑ y, ((P y).u - (P y).saved)) =
      1 - ∑ y, (P y).saved := by
  simp only [sum_sub_distrib, hg i]
  ring

theorem proposition1_all (T : Y → Slice I V) :
    Best (fun P : ∀ y, Passive (T y) => ∀ y, (P y).exactLaw W)
      (fun P => ∑ y, (P y).saved)
      (if W.a = W.b then ∑ y, textValue (T y) else ∑ y, flagValue (T y)) := by
  rw [← sum_ite_irrel]
  exact sum_best (A := fun y => Passive (T y)) (ok := fun _ P => P.exactLaw W)
    (value := fun _ => Passive.saved) (fun y => proposition1 (T y) W)

variable (T : Slice I V) (j : I)

/-- Complete any slice with a second first word whose continuation is
constant across inputs. This witnesses that the timing criterion tests
actual complete tasks, even if the first slice has zero entries. -/
def other : Slice I V where
  p := fun i => 1-T.p i
  q := fun _ => T.q j
  p0 := fun i => sub_nonneg.mpr (T.p1 i)
  p1 := fun i => sub_le_self _ (T.p0 i)
  q0 := fun _ => T.q0 j
  norm := fun _ => T.norm j

def pair (y : Bool) := if y then T else other T j

theorem pair_complete : Complete (pair T j) := by
  intro i
  simp [Fintype.sum_bool, pair, other]

theorem other_score {u : ℝ} (hu : Fits (other T j) u) :
    score W (other T j) u = u := by
  have he (z : Z) : cap W (other T j) u z = W.a z*u := by
    apply min_eq_left
    have h (i : I) (v : V) :
        W.a z*u * T.q j v ≤ target W (other T j) u z i v := by
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (W.b0 z) (sub_nonneg.mpr (hu.le i)))) (T.q0 j v)
    have hs := common_bound h
    rw [← mul_sum, T.norm j, mul_one] at hs
    exact hs
  simp only [score, he, ← sum_mul, W.asum, one_mul]

theorem pair_best {s : ℝ}
    (h : Best (fun P : Feedback W T => P.exactLaw) Feedback.saved s) :
    IsLeast {r | ∃ P : ∀ y, Feedback W (pair T j y), (∀ y, (P y).exactLaw) ∧
      1 - (∑ y, (P y).saved) = r} (1 - (s + (other T j).m)) := by
  have ho := at_max W _ (other T j).full (fun _ hv => by
    rw [other_score W T j hv, other_score W T j (other T j).full]
    exact hv.2)
  rw [other_score W T j (other T j).full] at ho
  let x : Bool → ℝ := fun y => if y then s else (other T j).m
  have hx (y : Bool) : Best (fun P : Feedback W (pair T j y) => P.exactLaw)
      Feedback.saved (x y) := by
    cases y
    · exact ho
    · exact h
  have hb := sum_best (A := fun y => Feedback W (pair T j y))
    (ok := fun _ => Feedback.exactLaw) (value := fun _ => Feedback.saved) (x := x) hx
  rw [Fintype.sum_bool] at hb
  obtain ⟨P, hp, hv⟩ := hb.1
  constructor
  · exact ⟨P, hp, congrArg (fun r : ℝ => 1-r) hv⟩
  · rintro r ⟨Q, hq, rfl⟩
    exact sub_le_sub_left (hb.bound Q hq) _

theorem pair_latest :
    IsLeast {r | ∃ P : ∀ y, Feedback W (pair T j y),
      (∀ y, (P y).u = (pair T j y).m ∧ (P y).exactLaw) ∧
      1 - (∑ y, (P y).saved) = r} (1 - (score W T T.m + (other T j).m)) := by
  have hb := sum_best (A := fun y => Feedback W (pair T j y))
    (ok := fun y P => P.u = (pair T j y).m ∧ P.exactLaw) (value := fun _ => Feedback.saved)
    (x := fun y => score W (pair T j y) (pair T j y).m)
    (fun y => fixed_commitment W _ (pair T j y).full)
  rw [Fintype.sum_bool] at hb
  simp only [pair, Bool.false_eq_true, if_true, if_false,
    other_score W T j (other T j).full] at hb
  obtain ⟨P, hp, hv⟩ := hb.1
  constructor
  · exact ⟨P, hp, congrArg (fun r : ℝ => 1-r) hv⟩
  · rintro r ⟨Q, hq, rfl⟩
    exact sub_le_sub_left (hb.bound Q hq) _

namespace Examples

def Prices (W : Channel Z) (T : Slice I V) (j : I) (opt late : ℝ) : Prop :=
  Complete (pair T j) ∧
  IsLeast {r | ∃ P : ∀ y, Feedback W (pair T j y), (∀ y, (P y).exactLaw) ∧
    1 - (∑ y, (P y).saved) = r} opt ∧
  IsLeast {r | ∃ P : ∀ y, Feedback W (pair T j y),
    (∀ y, (P y).u = (pair T j y).m ∧ (P y).exactLaw) ∧
    1 - (∑ y, (P y).saved) = r} late

theorem book_prices : Prices bookW book true (13331/29000) (463/1000) := by
  have h := pair_best bookW book true book_peak.2.2.2.2.2
  have hl := pair_latest bookW book true
  have hm : (other book true).m = 1/5 := by
    rw [Slice.m, bool_low _ true]
    norm_num [other, book, min_def]
  rw [book_peak.2.2.1, hm] at hl
  rw [hm] at h
  norm_num only at h hl
  exact ⟨pair_complete _ _, h, hl⟩

theorem review_prices : Prices reviewW review none (71/144) (1/2) := by
  have h := pair_best reviewW review none review_peak.2.2.2.2.2
  have hl := pair_latest reviewW review none
  have hm : (other review none).m = 1/3 := by
    rw [Slice.m, three_low]
    norm_num [other, review, triple, min_def]
  rw [review_peak.2.2.1, hm] at hl
  rw [hm] at h
  norm_num only at h hl
  exact ⟨pair_complete _ _, h, hl⟩

end Examples

end AccountingPart

/-! ## Dependency audit -/

#print axioms first_stage
#print axioms Flow.late
#print axioms disintegrate
#print axioms fill
#print axioms allocate
#print axioms Feedback.text
#print axioms fixed_commitment
#print axioms score_continuous
#print axioms score_concave
#print axioms finite_envelope
#print axioms theorem2
#print axioms theorem2_all
#print axioms passive_rank
#print axioms text_best
#print axioms flag_best
#print axioms proposition1
#print axioms proposition1_all
#print axioms binary_monotone
#print axioms binary_best
#print axioms theorem3
#print axioms test_best
#print axioms cost_is_min
#print axioms probe_complete
#print axioms probe_positive
#print axioms probe_cost
#print axioms corollary4
#print axioms compare_payoff
#print axioms score_order
#print axioms transfer
#print axioms finite_comparison
#print axioms delta_eq
#print axioms equation4
#print axioms passive_error
#print axioms passive_budget_bound
#print axioms proposition5
#print axioms Feedback.approx_bound
#print axioms feedback_budget_bound
#print axioms feedback_interpolation
#print axioms feedback_price
#print axioms safe_monotone
#print axioms adverse_gain
#print axioms smooth_failure
#print axioms positive_witnesses
#print axioms timing_criterion
#print axioms Examples.book_peak
#print axioms Examples.review_positive
#print axioms Examples.review_peak
#print axioms feedback_accounting
#print axioms passive_accounting
#print axioms pair_complete
#print axioms pair_best
#print axioms pair_latest
#print axioms Examples.book_prices
#print axioms Examples.review_prices

end Record
end
