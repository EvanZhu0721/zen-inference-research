import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

/-!
# A passive monitor whose price disappears under every binary garbling

Chapter 5, equations (1)–(3). State and answer masses are in units of
1/32. Monitor entries, target probabilities and the final price are unscaled.
-/

noncomputable section
namespace FourPassive

inductive State | A | B | R | O deriving DecidableEq, Fintype
inductive Input | one | two
inductive Answer | yes | no
inductive Signal | a | b | r deriving DecidableEq, Fintype

open State

abbrev Vec := State → ℝ
abbrev Monitor (Z : Type) := State → Z → ℝ
abbrev Allocation := Input → Answer → Vec

def row (a b r o : ℝ) : Vec
  | A => a
  | B => b
  | R => r
  | O => o

def total (x : Vec) : ℝ := x A + x B + x R + x O

def dot (x f : Vec) : ℝ := x A * f A + x B * f B + x R * f R + x O * f O

def m : Input → Vec
  | .one => row 2 10 8 12
  | .two => row 10 2 8 12

def c : Vec := row 1 1 2 11

def q : Input → Answer → ℝ
  | .one, .yes => 1/4
  | .one, .no => 3/4
  | .two, .yes => 5/8
  | .two, .no => 3/8

theorem task_data :
    (∀ i, total (m i) = 32) ∧ total c = 15 ∧
    (∀ i s, 0 < c s ∧ c s < m i s) ∧
    (∀ i, 0 < q i .yes ∧ 0 < q i .no ∧ q i .yes + q i .no = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [total, m, row]
  · norm_num [total, c, row]
  · intro i s
    cases i <;> cases s <;> norm_num [m, c, row]
  · intro i
    cases i <;> norm_num [q]

variable {X Z T : Type}

def Stochastic [Fintype Z] (M : X → Z → ℝ) : Prop :=
  (∀ s z, 0 ≤ M s z) ∧ ∀ s, ∑ z, M s z = 1

def post [Fintype Z] (M : X → Z → ℝ) (K : Z → T → ℝ) (s : X) (t : T) : ℝ :=
  ∑ z, M s z * K z t

theorem post_stochastic [Fintype Z] [Fintype T] {M : X → Z → ℝ} {K : Z → T → ℝ}
    (hm : Stochastic M) (hk : Stochastic K) : Stochastic (post M K) := by
  constructor
  · intro s t
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hm.1 s z) (hk.1 z t)
  · intro s
    unfold post
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hk.2, mul_one, hm.2]

def Midpoint (M : Monitor Z) : Prop := ∀ z, 2 * M O z = M A z + M B z

theorem post_midpoint [Fintype Z] {M : Monitor Z} (hm : Midpoint M)
    (K : Z → T → ℝ) : Midpoint (post M K) := by
  intro t
  unfold post
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [← mul_assoc, hm z, add_mul]

/-- The unconditioned joint law (1), multiplied by 32. -/
def Joint (M : Monitor Z) (b : Allocation) : Prop :=
  ∀ i y z, dot (b i y) (fun s => M s z) = dot (m i) (fun s => M s z) * q i y

def dev (b : Allocation) (i : Input) (y : Answer) : Vec :=
  fun s => b i y s - q i y * m i s

def Silent (M : Monitor Z) (x : Vec) : Prop := ∀ z, dot x (fun s => M s z) = 0

theorem joint_iff (M : Monitor Z) (b : Allocation) :
    Joint M b ↔ ∀ i y, Silent M (dev b i y) := by
  have h (i : Input) (y : Answer) (f : Vec) :
      dot (dev b i y) f = dot (b i y) f - dot (m i) f * q i y := by
    unfold dot dev
    ring1
  unfold Joint Silent
  simp only [h, sub_eq_zero]

/-- Equation (2) ranges over all real state-answer tables. -/
structure Feasible (M : Monitor Z) (b : Allocation) : Prop where
  nonneg : ∀ i y s, 0 ≤ b i y s
  mass : ∀ i s, b i .yes s + b i .no s = m i s
  reports : ∀ i y, Silent M (dev b i y)

/-- Back in probability units, the joint law is required for every report,
including reports with zero probability. -/
theorem feasible_iff (M : Monitor Z) (b : Allocation) :
    Feasible M b ↔
      (∀ i y s, 0 ≤ b i y s / 32) ∧
      (∀ i s, b i .yes s / 32 + b i .no s / 32 = m i s / 32) ∧
      ∀ i y z, dot (b i y) (fun s => M s z) / 32 =
        (dot (m i) (fun s => M s z) / 32) * q i y := by
  constructor
  · intro hb
    refine ⟨fun i y s => div_nonneg (hb.nonneg i y s) (by norm_num), ?_, ?_⟩
    · intro i s
      rw [← add_div, hb.mass]
    · intro i y z
      rw [(joint_iff M b).mpr hb.reports i y z]
      ring1
  · rintro ⟨hn, hm, hj⟩
    refine ⟨?_, ?_, (joint_iff M b).mp ?_⟩
    · intro i y s
      linarith only [hn i y s]
    · intro i s
      linarith only [hm i s]
    · intro i y z
      linarith only [hj i y z]

/-- The statewise summand of the saving in (3). -/
def capacity (b : Allocation) (s : State) : ℝ :=
  min (c s) (min (b .one .yes s) (b .two .yes s) +
             min (b .one .no s) (b .two .no s))

def cost (b : Allocation) : ℝ := (total c - total (capacity b)) / 32

/-- A price includes attainment and a bound on every feasible table. -/
def ExactPrice (M : Monitor Z) (p : ℝ) : Prop :=
  IsLeast {t : ℝ | ∃ b, Feasible M b ∧ cost b = t} p

theorem price_iff (M : Monitor Z) (n : ℝ) :
    ExactPrice M ((total c - n) / 32) ↔
      IsGreatest {t : ℝ | ∃ b, Feasible M b ∧ total (capacity b) = t} n := by
  constructor
  · rintro ⟨⟨b, hb, he⟩, hl⟩
    refine ⟨⟨b, hb, ?_⟩, ?_⟩
    · unfold cost at he
      linarith
    · rintro _ ⟨a, ha, rfl⟩
      have h := hl (show cost a ∈ _ from ⟨a, ha, rfl⟩)
      unfold cost at h
      linarith
  · rintro ⟨⟨b, hb, he⟩, hu⟩
    refine ⟨⟨b, hb, ?_⟩, ?_⟩
    · rw [cost, he]
    · rintro _ ⟨a, ha, rfl⟩
      have h := hu (show total (capacity a) ∈ _ from ⟨a, ha, rfl⟩)
      unfold cost
      linarith

/-- A pair of common answer masses allowed by the LP at every state. -/
def Fits (b : Allocation) (g : Answer → Vec) : Prop :=
  (∀ y s, 0 ≤ g y s) ∧ (∀ i y s, g y s ≤ b i y s) ∧
    ∀ s, g .yes s + g .no s ≤ c s

theorem Fits.lower {b : Allocation} {g : Answer → Vec} (hg : Fits b g) (s : State) :
    g .yes s + g .no s ≤ capacity b s :=
  le_min (hg.2.2 s)
    (add_le_add (le_min (hg.2.1 .one .yes s) (hg.2.1 .two .yes s))
                (le_min (hg.2.1 .one .no s) (hg.2.1 .two .no s)))

theorem cap_le (b : Allocation) (s : State) : capacity b s ≤ c s := min_le_left _ _

/-- Realize (3) simultaneously at all four states. Allocate yes first,
then give the remaining common capacity to no. -/
theorem capacity_attained {M : Monitor Z} {b : Allocation} (hb : Feasible M b) :
    ∃ g, Fits b g ∧ ∀ s, g .yes s + g .no s = capacity b s := by
  let d (y : Answer) (s : State) := min (b .one y s) (b .two y s)
  have hd (y : Answer) (s : State) : 0 ≤ d y s :=
    le_min (hb.nonneg .one y s) (hb.nonneg .two y s)
  have hu (i : Input) (y : Answer) (s : State) : d y s ≤ b i y s := by
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  let x (s : State) := min (capacity b s) (d .yes s)
  let g : Answer → Vec
    | .yes => x
    | .no => fun s => capacity b s - x s
  have hg (s : State) : g .yes s + g .no s = capacity b s := by
    change x s + (capacity b s - x s) = _
    ring1
  refine ⟨g, ⟨?_, ?_, fun s => (hg s).le.trans (cap_le b s)⟩, hg⟩
  · intro y s
    cases y
    · have hc := (task_data.2.2.1 .one s).1.le
      exact le_min (le_min hc (add_nonneg (hd .yes s) (hd .no s))) (hd .yes s)
    · exact sub_nonneg.mpr (min_le_left _ _)
  · intro i y s
    apply le_trans _ (hu i y s)
    cases y
    · exact min_le_right _ _
    · change capacity b s - x s ≤ d .no s
      rw [sub_le_comm]
      exact le_min (sub_le_self _ (hd .no s)) (sub_le_iff_le_add.mpr (min_le_right _ _))

/-- One state suffices for the lower bounds in this example. -/
theorem charge_at_O (b : Allocation) : (c O - capacity b O) / 32 ≤ cost b := by
  unfold cost total
  linarith [cap_le b A, cap_le b B, cap_le b R]

theorem cost_nonneg (b : Allocation) : 0 ≤ cost b := by
  linarith [charge_at_O b, cap_le b O]

/-- Construct a table from its first-answer masses. Feasibility itself
does not require this representation. -/
def complete (x : Input → Vec) : Allocation
  | i, .yes => x i
  | i, .no => fun s => m i s - x i s

theorem feasible_of_first {M : Monitor Z} {x : Input → Vec} {g : Answer → Vec}
    (hg : Fits (complete x) g) (hf : ∀ i, Silent M (dev (complete x) i .yes)) :
    Feasible M (complete x) := by
  refine ⟨fun i y s => (hg.1 y s).trans (hg.2.1 i y s), ?_, ?_⟩
  · intro i s
    simp [complete]
  · intro i y
    cases y with
    | yes => exact hf i
    | no =>
      have opp (s : State) :
          dev (complete x) i .no s = -dev (complete x) i .yes s := by
        cases i <;> simp only [dev, complete, q] <;> ring1
      intro z
      have h := hf i z
      unfold dot at *
      simp only [opp, neg_mul]
      linarith

theorem cost_of_fit {b : Allocation} {g : Answer → Vec} (hg : Fits b g) :
    cost b ≤ (total c - (total (g .yes) + total (g .no))) / 32 := by
  unfold cost total
  linarith [hg.lower A, hg.lower B, hg.lower R, hg.lower O]

theorem exact_of_bounds {M : Monitor Z} {b : Allocation} {p : ℝ} (hb : Feasible M b)
    (upper : cost b ≤ p) (lower : ∀ a, Feasible M a → p ≤ cost a) : ExactPrice M p := by
  refine ⟨⟨b, hb, le_antisymm upper (lower b hb)⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact lower a ha

/-! ## The monitor and its kernel -/

def E (s : State) : Signal → ℝ
  | .a => row (2/4) (1/4) (1/4) (3/8) s
  | .b => row (1/4) (2/4) (1/4) (3/8) s
  | .r => row (1/4) (1/4) (2/4) (1/4) s

theorem sum_signal (f : Signal → ℝ) : ∑ z, f z = f .a + f .b + f .r := by
  have h : (Finset.univ : Finset Signal) = {.a, .b, .r} := by
    apply Finset.ext
    intro z
    cases z <;> simp
  rw [h]
  simp [add_assoc]

theorem E_positive (s : State) (z : Signal) : 0 < E s z := by
  cases s <;> cases z <;> norm_num [E, row]

theorem E_stochastic : Stochastic E := by
  refine ⟨fun s z => (E_positive s z).le, ?_⟩
  intro s
  rw [sum_signal]
  cases s <;> norm_num [E, row]

theorem E_midpoint : Midpoint E := by
  intro z
  cases z <;> norm_num [E, row]

/-- No restrictions on signs or on the input that produced x. -/
theorem E_silent_iff (x : Vec) :
    Silent E x ↔ x O = -2 * x A ∧ x O = -2 * x B ∧ x R = 0 := by
  constructor
  · intro hx
    have ha := hx .a
    have hb := hx .b
    have hr := hx .r
    simp only [dot, E, row] at ha hb hr
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hr⟩ z
    cases z <;> simp only [dot, E, row] <;> linarith

/-- The first input limits the common yes mass, the second limits no. -/
theorem E_bounds {b : Allocation} (hb : Feasible E b) :
    b .one .yes O ≤ 4 ∧ b .two .no O ≤ 6 := by
  have h₁ := ((E_silent_iff _).mp (hb.reports .one .yes)).1
  have h₂ := ((E_silent_iff _).mp (hb.reports .two .no)).2.1
  simp only [dev, q, m, row] at h₁ h₂
  exact ⟨by linarith [hb.nonneg .one .yes A], by linarith [hb.nonneg .two .no B]⟩

theorem mixed_cap (b : Allocation) : capacity b O ≤ b .one .yes O + b .two .no O :=
  (min_le_right _ _).trans (add_le_add (min_le_left _ _) (min_le_right _ _))

theorem E_lower (b : Allocation) (hb : Feasible E b) : 1/32 ≤ cost b := by
  have h := charge_at_O b
  simp only [c, row] at h
  linarith [(E_bounds hb).1, (E_bounds hb).2, mixed_cap b]

/-! ## A family of feasible transfers

The pair (a,r) moves yes mass from O to A,R on input two.
The pair (b,t) moves yes mass from B,R to O on input one.
Zero transfers reproduce the table in the review.
-/

def first (a r b t : ℝ) : Input → Vec
  | .one => row 0 (2 - b) (2 - t) (4 + b + t)
  | .two => row (7 + a) 2 (5 + r) (6 - a - r)

def common (a r b t : ℝ) : Answer → Vec
  | .yes => row 0 1 1 (4 + b + t)
  | .no => row 1 0 1 (6 + a + r)

theorem transfer_fits {a r b t : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : a + r + b + t ≤ 1) : Fits (complete (first a r b t)) (common a r b t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y s
    cases y <;> cases s <;> norm_num [common, row] <;> linarith
  · intro i y s
    cases i <;> cases y <;> cases s <;>
      norm_num [complete, first, common, row, m] <;> linarith
  · intro s
    cases s <;> norm_num [common, row, c]
    linarith

theorem transfer {M : Monitor Z} (hm : Midpoint M) {a r b t : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t) (h : a + r + b + t ≤ 1)
    (hA : ∀ z, a * M A z + r * M R z = (a + r) * M O z)
    (hB : ∀ z, b * M B z + t * M R z = (b + t) * M O z) :
    Feasible M (complete (first a r b t)) ∧
    cost (complete (first a r b t)) ≤ (1 - (a + r + b + t)) / 32 := by
  have hg := transfer_fits ha hr hb ht h
  constructor
  · apply feasible_of_first hg
    intro i z
    cases i
    · simp only [dot, dev, complete, first, q, m, row]
      linarith only [hm z, hB z]
    · simp only [dot, dev, complete, first, q, m, row]
      linarith only [hm z, hA z]
  · have hu := cost_of_fit hg
    simp only [total, common, c, row] at hu
    linarith

theorem full_price : ExactPrice E (1/32) := by
  have h := transfer E_midpoint (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0)
    (by norm_num) (by simp) (by simp)
  exact exact_of_bounds h.1 (by linarith [h.2]) E_lower

/-! ## An arbitrary binary postprocessing -/

theorem segment_weight {r o d : ℝ} (h : r < o) (k : o ≤ d) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ o = w * d + (1 - w) * r := by
  have hp : 0 < d - r := sub_pos.mpr (h.trans_le k)
  refine ⟨(o - r) / (d - r), div_nonneg (sub_nonneg.mpr h.le) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right k r), ?_⟩
  linarith only [div_mul_cancel₀ (o - r) hp.ne']

/-- If r = o no division is needed. Ties at the other endpoint can give w = 1. -/
theorem midpoint_weight {a b r o : ℝ} (hm : 2 * o = a + b) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧
      (o = w * a + (1 - w) * r ∨ o = w * b + (1 - w) * r) := by
  rcases lt_trichotomy r o with h | h | h
  · have k : o ≤ max a b := by linarith [le_max_left a b, le_max_right a b]
    obtain ⟨w, hw, hw', he⟩ := segment_weight h k
    refine ⟨w, hw, hw', ?_⟩
    rcases le_total a b with hab | hba
    · exact Or.inr (by rwa [max_eq_right hab] at he)
    · exact Or.inl (by rwa [max_eq_left hba] at he)
  · exact ⟨0, le_refl _, zero_le_one, Or.inl (by simp [h])⟩
  · have k : -o ≤ -(min a b) := by linarith [min_le_left a b, min_le_right a b]
    obtain ⟨w, hw, hw', he⟩ := segment_weight (neg_lt_neg h) k
    refine ⟨w, hw, hw', ?_⟩
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at he
      exact Or.inl (by linarith)
    · rw [min_eq_right hba] at he
      exact Or.inr (by linarith)

/-- Every column is an affine function of the same scalar observation. -/
def AffineIn (M : Monitor Z) (f : Vec) : Prop :=
  ∀ z, ∃ u v : ℝ, ∀ s, M s z = u * f s + v

theorem affine_zero {M : Monitor Z} {f : Vec} (hm : Midpoint M)
    (hf : 2 * f O = f A + f B) (hc : AffineIn M f) : ExactPrice M 0 := by
  obtain ⟨w, hw, hw', hd⟩ := midpoint_weight (r := f R) hf
  have lift (D : State) (he : f O = w * f D + (1 - w) * f R) (z : Z) :
      w * M D z + (1 - w) * M R z = (w + (1 - w)) * M O z := by
    obtain ⟨u, v, hz⟩ := hc z
    rw [hz D, hz R, hz O, he]
    ring1
  have hr := sub_nonneg.mpr hw'
  rcases hd with ha | hb
  · have h := transfer hm hw hr (le_refl 0) (le_refl 0) (by linarith)
      (lift A ha) (by simp)
    exact exact_of_bounds h.1 (by linarith [h.2]) (fun b _ => cost_nonneg b)
  · have h := transfer hm (le_refl 0) (le_refl 0) hw hr (by linarith)
      (by simp) (lift B hb)
    exact exact_of_bounds h.1 (by linarith [h.2]) (fun b _ => cost_nonneg b)

theorem binary_affine {M : Monitor Bool} (hs : Stochastic M) :
    AffineIn M (fun s => M s true) := by
  intro z
  cases z
  · refine ⟨-1, 1, ?_⟩
    intro s
    have h := hs.2 s
    rw [Fintype.sum_bool] at h
    linarith
  · exact ⟨1, 0, fun s => by simp⟩

theorem binary_zero {M : Monitor Bool} (hs : Stochastic M) (hm : Midpoint M) :
    ExactPrice M 0 :=
  affine_zero hm (hm true) (binary_affine hs)

/-- The midpoint constraint follows from composition, even before checking
that the output kernel is stochastic. -/
theorem first_column (K : Signal → Bool → ℝ) :
    post E K O true = (post E K A true + post E K B true) / 2 := by
  linarith only [post_midpoint E_midpoint K true]

theorem binary_price (K : Signal → Bool → ℝ) (hk : Stochastic K) :
    ExactPrice (post E K) 0 :=
  binary_zero (post_stochastic E_stochastic hk) (post_midpoint E_midpoint K)

theorem four_state_counterexample :
    Stochastic E ∧ (∀ s z, 0 < E s z) ∧ ExactPrice E (1/32) ∧
    ∀ K : Signal → Bool → ℝ, Stochastic K →
      Stochastic (post E K) ∧ ExactPrice (post E K) 0 :=
  ⟨E_stochastic, E_positive, full_price,
    fun K hk => ⟨post_stochastic E_stochastic hk, binary_price K hk⟩⟩

/-! ## Extension to a monitor of rank at most two with columns in the span of E -/

def column (M : Monitor Z) (z : Z) : Vec := fun s => M s z

def columns (M : Monitor Z) : Submodule ℝ Vec :=
  Submodule.span ℝ (Set.range (column M))

theorem column_mem (M : Monitor Z) (z : Z) : column M z ∈ columns M :=
  Submodule.subset_span ⟨z, rfl⟩

theorem one_mem [Fintype Z] {M : Monitor Z} (hs : Stochastic M) :
    (1 : Vec) ∈ columns M := by
  have h : ∑ z, column M z = (1 : Vec) := by
    funext s
    rw [Finset.sum_apply]
    exact hs.2 s
  rw [← h]
  exact Submodule.sum_mem _ fun z _ => column_mem M z

theorem midpoint_of_le {M : Monitor Z} {N : Monitor T} (hn : Midpoint N)
    (hle : columns M ≤ columns N) : Midpoint M := by
  intro z
  apply Submodule.span_induction (p := fun f : Vec => 2 * f O = f A + f B)
    (hle (column_mem M z))
  · rintro _ ⟨w, rfl⟩
    exact hn w
  · simp
  · intro f g hf hg
    simp only [Pi.add_apply]
    linarith
  · intro u f hf
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith only [congrArg (fun t => u * t) hf]

/-- A nonconstant column and the ones vector span all columns when the
rank is at most two. The other case needs no nonconstant column. -/
theorem affine_of_rank [Fintype Z] {M : Monitor Z} (hs : Stochastic M)
    (hm : Midpoint M) (hr : FiniteDimensional.finrank ℝ (columns M) ≤ 2) :
    ∃ f : Vec, 2 * f O = f A + f B ∧ AffineIn M f := by
  classical
  by_cases h : ∃ j, ∀ u : ℝ, u • (1 : Vec) ≠ column M j
  · obtain ⟨j, hj⟩ := h
    let f := column M j
    have hne : (1 : Vec) ≠ f := by
      intro he
      apply hj 1
      rw [one_smul]
      exact he
    have h1 : (1 : Vec) ≠ 0 := by
      intro he
      have ha := congrFun he A
      norm_num at ha
    have hi := linearIndependent_pair h1 hj
    have hdim : 2 ≤ FiniteDimensional.finrank ℝ (Submodule.span ℝ ({1, f} : Set Vec)) := by
      have hc := finrank_span_eq_card hi
      rw [Subtype.range_coe] at hc
      dsimp only [f]
      rw [hc]
      apply Fintype.one_lt_card_iff.mpr
      exact ⟨⟨1, by simp⟩, ⟨f, by simp [f]⟩, fun he => hne (congrArg Subtype.val he)⟩
    have hle : Submodule.span ℝ ({1, f} : Set Vec) ≤ columns M := by
      apply Submodule.span_le.mpr
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact one_mem hs
      · rw [Set.mem_singleton_iff] at hx
        exact hx.symm ▸ column_mem M j
    have heq := FiniteDimensional.eq_of_le_of_finrank_le hle (hr.trans hdim)
    refine ⟨f, hm j, ?_⟩
    intro z
    have hz := column_mem M z
    rw [← heq] at hz
    obtain ⟨v, u, hu⟩ := Submodule.mem_span_pair.mp hz
    refine ⟨u, v, ?_⟩
    intro s
    simpa [column, add_comm] using (congrFun hu s).symm
  · refine ⟨0, by simp, ?_⟩
    intro z
    have hc : ∃ u : ℝ, u • (1 : Vec) = column M z := by
      by_contra hn
      exact h ⟨z, fun u he => hn ⟨u, he⟩⟩
    obtain ⟨u, he⟩ := hc
    refine ⟨0, u, ?_⟩
    intro s
    simpa [column] using (congrFun he s).symm

theorem rank_two_price [Fintype Z] {M : Monitor Z} (hs : Stochastic M)
    (hle : columns M ≤ columns E) (hr : FiniteDimensional.finrank ℝ (columns M) ≤ 2) :
    ExactPrice M 0 := by
  have hm := midpoint_of_le E_midpoint hle
  obtain ⟨_, hf, hc⟩ := affine_of_rank hs hm hr
  exact affine_zero hm hf hc

/-! ## Why the choice of monitor matters

A column with a different value only at O forces the independent allocation
there, because every silent vector has total zero.
-/

theorem silent_total [Fintype Z] {M : Monitor Z} (hs : Stochastic M)
    {x : Vec} (hx : Silent M x) : total x = 0 := by
  have h : ∑ z, dot x (fun s => M s z) = 0 := Finset.sum_eq_zero fun z _ => hx z
  unfold dot at h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs.2, mul_one] at h
  exact h

theorem silent_at_O [Fintype Z] {M : Monitor Z} (hs : Stochastic M)
    {z : Z} {u v : ℝ} (hz : (fun s => M s z) = row u u u v) (hne : u ≠ v)
    {x : Vec} (hx : Silent M x) : x O = 0 := by
  have h := hx z
  rw [hz] at h
  simp only [dot, row] at h
  have ht := silent_total hs hx
  unfold total at ht
  have hmul : (u - v) * x O = 0 := by
    linarith only [h, congrArg (fun t => t * u) ht]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

def independent (i : Input) : Vec := fun s => q i .yes * m i s

def independentCommon : Answer → Vec
  | .yes => row 0 1 1 3
  | .no => row 1 0 1 (9/2)

theorem independent_fits : Fits (complete independent) independentCommon := by
  refine ⟨?_, ?_, ?_⟩
  · intro y s
    cases y <;> cases s <;> norm_num [independentCommon, row]
  · intro i y s
    cases i <;> cases y <;> cases s <;>
      norm_num [complete, independent, independentCommon, q, m, row]
  · intro s
    cases s <;> norm_num [independentCommon, c, row]

theorem independent_feasible (M : Monitor Z) : Feasible M (complete independent) := by
  apply feasible_of_first independent_fits
  intro i z
  simp [dot, dev, complete, independent]

theorem isolated_price [Fintype Z] {M : Monitor Z} (hs : Stochastic M)
    {z : Z} {u v : ℝ} (hz : (fun s => M s z) = row u u u v) (hne : u ≠ v) :
    ExactPrice M (7/64) := by
  apply exact_of_bounds (independent_feasible M)
  · have hu := cost_of_fit independent_fits
    norm_num [total, c, row, independentCommon] at hu
    linarith
  · intro b hb
    have h₁ := silent_at_O hs hz hne (hb.reports .one .yes)
    have h₂ := silent_at_O hs hz hne (hb.reports .two .no)
    have h := charge_at_O b
    simp only [dev, m, q, c, row] at h₁ h₂ h
    linarith [mixed_cap b]

def W : Monitor State := fun s z => if s = z then 5/8 else 1/8

def cut (s : State) (t : Bool) : ℝ :=
  if t then row (1/4) (1/4) (1/4) (3/4) s else row (3/4) (3/4) (3/4) (1/4) s

theorem sum_state (f : Vec) : ∑ s, f s = total f := by
  have h : (Finset.univ : Finset State) = {A, B, R, O} := by
    apply Finset.ext
    intro s
    cases s <;> simp
  rw [h]
  simp [total, add_assoc]

theorem W_positive (s z : State) : 0 < W s z := by
  unfold W
  split <;> norm_num

theorem W_stochastic : Stochastic W := by
  refine ⟨fun s z => (W_positive s z).le, ?_⟩
  intro s
  rw [sum_state]
  cases s <;> norm_num [W, total]

theorem cut_positive (s : State) (t : Bool) : 0 < cut s t := by
  cases s <;> cases t <;> norm_num [cut, row]

theorem cut_stochastic : Stochastic cut := by
  refine ⟨fun s t => (cut_positive s t).le, ?_⟩
  intro s
  rw [Fintype.sum_bool]
  cases s <;> norm_num [cut, row]

theorem cut_column :
    (fun s => post W cut s true) = row (5/16) (5/16) (5/16) (9/16) := by
  funext s
  unfold post
  rw [sum_state]
  cases s <;> norm_num [total, W, cut, row]

theorem cut_not_midpoint : ¬ Midpoint (post W cut) := by
  intro h
  have e (s : State) := congrFun cut_column s
  have he := h true
  norm_num [e, row] at he

theorem W_price : ExactPrice W (7/64) := by
  have hz : (fun s => W s O) = row (1/8) (1/8) (1/8) (5/8) := by
    funext s
    cases s <;> simp [W, row]
  exact isolated_price W_stochastic hz (by norm_num)

theorem cut_price : ExactPrice (post W cut) (7/64) :=
  isolated_price (post_stochastic W_stochastic cut_stochastic) cut_column (by norm_num)

theorem other_monitor :
    Stochastic W ∧ (∀ s z, 0 < W s z) ∧ Stochastic cut ∧ (∀ s t, 0 < cut s t) ∧
    ¬ Midpoint (post W cut) ∧ ExactPrice W (7/64) ∧ ExactPrice (post W cut) (7/64) :=
  ⟨W_stochastic, W_positive, cut_stochastic, cut_positive, cut_not_midpoint, W_price, cut_price⟩

#print axioms task_data
#print axioms joint_iff
#print axioms feasible_iff
#print axioms capacity_attained
#print axioms price_iff
#print axioms E_silent_iff
#print axioms transfer
#print axioms full_price
#print axioms first_column
#print axioms binary_price
#print axioms four_state_counterexample
#print axioms rank_two_price
#print axioms cut_column
#print axioms other_monitor

end FourPassive
