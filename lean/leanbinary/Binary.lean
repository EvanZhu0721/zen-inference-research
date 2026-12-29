import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two complementary opportunities to read

Section 5 of "When can a sampler ignore an opportunity to read?".
All masses and all private randomization probabilities are real. The outer
optimization ranges over causal read probabilities and feasible output flows.
The normalized optimization is derived below.
-/

namespace LeanBinary

noncomputable section

open Finset

/-! ## Common allocations at an output choice -/

section Output

variable {ι : Type} [Fintype ι]

def StrictLaw (q : ι → ℝ) : Prop :=
  (∀ i, 0 < q i) ∧ ∑ i, q i = 1

/-- Allocate the vector w across outcomes before learning the input.
The rest of the unread supply can be spent on a read at this choice. -/
def Split (s : ℝ) (a b w : ι → ℝ) : Prop :=
  (∑ i, w i) ≤ s ∧ ∀ i, 0 ≤ w i ∧ w i ≤ a i ∧ w i ≤ b i

/-- For either demand row, the paid residuals use exactly the old paid
mass plus the mass newly read. This includes a zero residual budget. -/
theorem residual {s p : ℝ} {a w : ι → ℝ} (ha : ∑ i, a i = p)
    (hw : ∀ i, w i ≤ a i) :
    (∀ i, 0 ≤ a i - w i) ∧
    (∑ i, (a i - w i)) = (p - s) + (s - ∑ i, w i) := by
  refine ⟨fun i => sub_nonneg.mpr (hw i), ?_⟩
  rw [sum_sub_distrib, ha]
  ring

/-- Every nonnegative flow is a mass times a probability row.
When the mass vanishes, the choice of row is immaterial. -/
theorem flow_to_law (i₀ : ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      ∀ i, w i = (∑ j, w j) * q i := by
  classical
  have hn := sum_nonneg (s := univ) (fun i _ => hw i)
  rcases hn.eq_or_lt with h | h
  · refine ⟨fun i => if i = i₀ then 1 else 0, ?_, by simp, ?_⟩
    · intro i
      by_cases h₀ : i = i₀ <;> simp [h₀]
    · intro i
      have hi := single_le_sum (fun j _ => hw j) (mem_univ i)
      rw [← h, zero_mul]
      exact le_antisymm (hi.trans h.ge) (hw i)
  · refine ⟨fun i => w i / ∑ j, w j, fun i => div_nonneg (hw i) h.le, ?_, ?_⟩
    · rw [← sum_div, div_self h.ne']
    · exact fun i => (mul_div_cancel₀ _ h.ne').symm

def Survives (q r : ι → ℝ) (p t s k : ℝ) : Prop :=
  ∃ w, Split s (fun i => p * q i) (fun i => t * r i) w ∧ (∑ i, w i) = k

def V (q r : ι → ℝ) (p t s : ℝ) : ℝ :=
  min s (∑ i, min (p * q i) (t * r i))

/-- Equation (2), for any finite alphabet and two inputs. The common
allocation is a scaled copy of the pointwise minimum. -/
theorem terminal_optimum {q r : ι → ℝ} {p t s : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hr : ∀ i, 0 ≤ r i)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    IsGreatest {k | Survives q r p t s k} (V q r p t s) := by
  let m := fun i => min (p * q i) (t * r i)
  have hm : ∀ i, 0 ≤ m i := fun i =>
    le_min (mul_nonneg hp (hq i)) (mul_nonneg ht (hr i))
  have hM : 0 ≤ ∑ i, m i := sum_nonneg (fun i _ => hm i)
  constructor
  · by_cases h : ∑ i, m i ≤ s
    · refine ⟨m, ⟨h, fun i => ⟨hm i, min_le_left _ _, min_le_right _ _⟩⟩, ?_⟩
      exact (min_eq_right h).symm
    · have hl := lt_of_not_ge h
      have hpos := lt_of_le_of_lt hs hl
      let c := s / ∑ i, m i
      have hc : 0 ≤ c := div_nonneg hs hM
      have h1 : c ≤ 1 := (div_le_one hpos).mpr hl.le
      have he : (∑ i, c * m i) = s := by
        rw [← mul_sum]
        exact div_mul_cancel₀ _ hpos.ne'
      refine ⟨fun i => c * m i, ⟨he.le, ?_⟩, he.trans (min_eq_left hl.le).symm⟩
      intro i
      have hi := mul_le_of_le_one_left (hm i) h1
      exact ⟨mul_nonneg hc (hm i), hi.trans (min_le_left _ _),
        hi.trans (min_le_right _ _)⟩
  · rintro k ⟨w, ⟨hsw, hw⟩, rfl⟩
    exact le_min hsw (sum_le_sum (fun i _ => le_min (hw i).2.1 (hw i).2.2))

theorem scale_V (q r : ι → ℝ) (p t s : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    V q r (c * p) (c * t) (c * s) = c * V q r p t s := by
  unfold V
  rw [mul_min_of_nonneg _ _ hc, mul_sum]
  simp only [mul_min_of_nonneg _ _ hc, mul_assoc]

/-- Realize a prescribed withdrawal d from supply s. Division in ℝ gives
zero on a zero denominator, which implements the empty-prefix convention. -/
theorem rate_of_amount {s d : ℝ} (hd : 0 ≤ d) (hb : d ≤ s) :
    (0 ≤ d/s ∧ d/s ≤ 1) ∧ s * (d/s) = d := by
  rcases (hd.trans hb).eq_or_lt with hs | hs
  · have hz : d = 0 := le_antisymm (hb.trans hs.ge) hd
    simp [hz]
  · exact ⟨⟨div_nonneg hd hs.le, (div_le_one hs).mpr hb⟩, mul_div_cancel₀ d hs.ne'⟩

def Law (q : ι → ℝ) : Prop := (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

/-- Conditional on arriving unread, stay unread with probability k and
use the common row c. All paid runs, old and new, can use a row specific
to the input. The argument w records the resulting unread output masses. -/
def Kernel (s p t : ℝ) (a b w : ι → ℝ) : Prop :=
  ∃ (k : ℝ) (c f g : ι → ℝ), (0 ≤ k ∧ k ≤ 1) ∧ Law c ∧ Law f ∧ Law g ∧
    ∀ i, w i = s * k * c i ∧
      a i = w i + ((p - s) + (s - s*k)) * f i ∧
      b i = w i + ((t - s) + (s - s*k)) * g i

theorem split_iff_kernel (i₀ : ι) {s p t : ℝ} {a b w : ι → ℝ}
    (ha : ∑ i, a i = p) (hb : ∑ i, b i = t)
    (hs : 0 ≤ s) (hp : s ≤ p) (ht : s ≤ t) :
    Split s a b w ↔ Kernel s p t a b w := by
  constructor
  · intro h
    have hw := fun i => (h.2 i).1
    obtain ⟨hk, he⟩ := rate_of_amount (sum_nonneg (s := univ) (fun i _ => hw i)) h.1
    obtain ⟨h₁, e₁⟩ := residual (s := s) ha (fun i => (h.2 i).2.1)
    obtain ⟨h₂, e₂⟩ := residual (s := s) hb (fun i => (h.2 i).2.2)
    obtain ⟨c, hc, sc, ec⟩ := flow_to_law i₀ _ hw
    obtain ⟨f, hf, sf, ef⟩ := flow_to_law i₀ _ h₁
    obtain ⟨g, hg, sg, eg⟩ := flow_to_law i₀ _ h₂
    refine ⟨_, c, f, g, hk, ⟨hc, sc⟩, ⟨hf, sf⟩, ⟨hg, sg⟩, ?_⟩
    intro i
    rw [he, ← e₁, ← e₂, ← ef i, ← eg i]
    exact ⟨ec i, by ring, by ring⟩
  · rintro ⟨k, c, f, g, hk, hc, hf, hg, he⟩
    have hsk := mul_le_of_le_one_right hs hk.2
    constructor
    · calc
        _ = ∑ i, s * k * c i := sum_congr rfl (fun i _ => (he i).1)
        _ = s * k := by rw [← mul_sum, hc.2, mul_one]
        _ ≤ s := hsk
    · intro i
      refine ⟨(he i).1.symm ▸ mul_nonneg (mul_nonneg hs hk.1) (hc.1 i), ?_, ?_⟩
      · rw [(he i).2.1]
        exact le_add_of_nonneg_right (mul_nonneg
          (add_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hsk)) (hf.1 i))
      · rw [(he i).2.2]
        exact le_add_of_nonneg_right (mul_nonneg
          (add_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hsk)) (hg.1 i))

def CanOutput (q r : ι → ℝ) (p t s k : ℝ) : Prop :=
  ∃ w, Kernel s p t (fun i => p * q i) (fun i => t * r i) w ∧ (∑ i, w i) = k

/-- Equation (2) for actual randomized output rows, including empty pools. -/
theorem kernel_optimum (i₀ : ι) {q r : ι → ℝ} {p t s : ℝ}
    (hq : StrictLaw q) (hr : StrictLaw r) (hs : 0 ≤ s) (hp : s ≤ p) (ht : s ≤ t) :
    IsGreatest {k | CanOutput q r p t s k} (V q r p t s) := by
  have ha : (∑ i, p * q i) = p := by rw [← mul_sum, hq.2, mul_one]
  have hb : (∑ i, t * r i) = t := by rw [← mul_sum, hr.2, mul_one]
  have he : {k | Survives q r p t s k} = {k | CanOutput q r p t s k} := by
    simp only [Survives, CanOutput, split_iff_kernel i₀ ha hb hs hp ht]
  rw [← he]
  exact terminal_optimum (fun i => (hq.1 i).le) (fun i => (hr.1 i).le)
    (hs.trans hp) (hs.trans ht) hs

end Output

/-! ## The rows of the example

The first branch is index 0. Each report uses false for the first (low
ratio) symbol and true for the second. The read flag is irreversible.
-/

def firstA : Fin 2 → ℝ := ![1/22, 21/22]
def firstB : Fin 2 → ℝ := ![21/22, 1/22]
def q₁ : Fin 3 → ℝ := ![68/100, 31/100, 1/100]
def q₂ : Fin 3 → ℝ := ![8/100, 1/100, 91/100]
def uniform : Fin 3 → ℝ := fun _ => 1/3

theorem target_laws : StrictLaw firstA ∧ StrictLaw firstB ∧
    StrictLaw q₁ ∧ StrictLaw q₂ ∧ StrictLaw uniform := by
  norm_num [StrictLaw, firstA, firstB, q₁, q₂, uniform, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.forall_fin_succ]

/-- Root feasibility includes joint attainability of the two reservations.
Here and below u and v are expressed in units of 1/22. -/
theorem root_iff (u v : ℝ) :
    Kernel 1 1 1 firstA firstB ![u/22, v/22] ↔
      (0 ≤ u ∧ u ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1) := by
  rw [← split_iff_kernel 0 target_laws.1.2 target_laws.2.1.2 zero_le_one le_rfl le_rfl]
  norm_num [Split, firstA, firstB, Fin.sum_univ_two, Fin.forall_fin_two]
  constructor
  · rintro ⟨_, ⟨hu, h₁, _⟩, hv, _, h₂⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hu, h₁⟩, hv, h₂⟩
    repeat' first | constructor | linarith

/-- A binary reporting channel and its two rows. -/
structure Device where
  fresh : Bool → ℝ
  paid : Bool → ℝ

def BinaryLaw (f : Bool → ℝ) : Prop :=
  (∀ x, 0 < f x) ∧ f false + f true = 1

def Device.Valid (d : Device) : Prop := BinaryLaw d.fresh ∧ BinaryLaw d.paid

def Device.lr (d : Device) (x : Bool) : ℝ := d.paid x / d.fresh x

def A : Device := ⟨(fun x => if x then 1/9 else 8/9),
                     (fun x => if x then 5/9 else 4/9)⟩
def B : Device := ⟨(fun y => if y then 1/5 else 4/5),
                     (fun y => if y then 3/5 else 2/5)⟩
def C : Device := ⟨(fun z => if z then 1/3 else 2/3), fun _ => 1/2⟩

theorem report_laws : A.Valid ∧ B.Valid ∧ C.Valid := by
  norm_num [Device.Valid, BinaryLaw, A, B, C, Bool.forall_bool]

theorem ratios : A.lr false = 1/2 ∧ A.lr true = 5 ∧
    B.lr false = 1/2 ∧ B.lr true = 3 ∧ C.lr false = 3/4 ∧ C.lr true = 3/2 := by
  norm_num [Device.lr, A, B, C]

abbrev HistoryFn := Bool → Bool → Bool → ℝ

def sum₂ (f : Bool → ℝ) : ℝ := f false + f true

def sumPaths (f : HistoryFn) : ℝ := sum₂ (fun x => sum₂ (fun y => sum₂ (f x y)))

theorem sumPaths_mono {f g : HistoryFn} (h : ∀ x y z, f x y z ≤ g x y z) :
    sumPaths f ≤ sumPaths g := by
  have step : ∀ f g : Bool → ℝ, (∀ x, f x ≤ g x) → sum₂ f ≤ sum₂ g :=
    fun _ _ e => add_le_add (e false) (e true)
  exact step _ _ (fun x => step _ _ (fun y => step _ _ (h x y)))

def productRow (a b c : Bool → ℝ) : HistoryFn := fun x y z => a x * b y * c z

theorem product_law {a b c : Bool → ℝ} (ha : BinaryLaw a)
    (hb : BinaryLaw b) (hc : BinaryLaw c) :
    (∀ x y z, 0 < productRow a b c x y z) ∧ sumPaths (productRow a b c) = 1 := by
  refine ⟨fun x y z => mul_pos (mul_pos (ha.1 x) (hb.1 y)) (hc.1 z), ?_⟩
  simp only [sumPaths, sum₂, productRow, ← mul_add, hc.2, hb.2, ha.2, mul_one]

def weight := productRow A.fresh B.fresh C.fresh
def paidWeight := productRow A.paid B.paid C.paid

theorem history_laws :
    ((∀ x y z, 0 < weight x y z) ∧ sumPaths weight = 1) ∧
    ((∀ x y z, 0 < paidWeight x y z) ∧ sumPaths paidWeight = 1) :=
  ⟨product_law report_laws.1.1 report_laws.2.1.1 report_laws.2.2.1,
   product_law report_laws.1.2 report_laws.2.1.2 report_laws.2.2.2⟩

theorem history_ratio (x y z : Bool) :
    paidWeight x y z / weight x y z = A.lr x * B.lr y * C.lr z := by
  unfold paidWeight weight productRow Device.lr
  rw [div_mul_div_comm, div_mul_div_comm]

/-! ## From causal probabilities to normalized amounts, in both directions -/

structure Policy where
  u : ℝ
  v : ℝ
  r₁ : Bool → ℝ
  r₂ : Bool → Bool → ℝ

/-- g and h indicate availability. The rates condition on still being
unread. Their types prevent using a future report or the hidden input. -/
structure Legal (g h : Bool) (π : Policy) : Prop where
  root : Kernel 1 1 1 firstA firstB ![π.u/22, π.v/22]
  rate₁ : ∀ x, 0 ≤ π.r₁ x ∧ π.r₁ x ≤ 1
  rate₂ : ∀ x y, 0 ≤ π.r₂ x y ∧ π.r₂ x y ≤ 1
  closed₁ : g = false → ∀ x, π.r₁ x = 0
  closed₂ : h = false → ∀ x y, π.r₂ x y = 0

structure Plan where
  u : ℝ
  v : ℝ
  d₁ : Bool → ℝ
  d₂ : Bool → Bool → ℝ

structure Feasible (g h : Bool) (d : Plan) : Prop where
  main : 0 ≤ d.u ∧ d.u ≤ 1
  other : 0 ≤ d.v ∧ d.v ≤ 1
  first : ∀ x, 0 ≤ d.d₁ x
  second : ∀ x y, 0 ≤ d.d₂ x y
  budget : ∀ x y, d.d₁ x + d.d₂ x y ≤ d.u
  closed₁ : g = false → ∀ x, d.d₁ x = 0
  closed₂ : h = false → ∀ x y, d.d₂ x y = 0

def normalize (π : Policy) : Plan where
  u := π.u
  v := π.v
  d₁ x := π.u * π.r₁ x
  d₂ x y := (π.u - π.u * π.r₁ x) * π.r₂ x y

theorem legal_normalize {g h : Bool} {π : Policy} (e : Legal g h π) :
    Feasible g h (normalize π) := by
  obtain ⟨hu, hv⟩ := (root_iff _ _).mp e.root
  have rem (x) := sub_nonneg.mpr (mul_le_of_le_one_right hu.1 (e.rate₁ x).2)
  refine ⟨hu, hv, fun x => mul_nonneg hu.1 (e.rate₁ x).1,
    fun x y => mul_nonneg (rem x) (e.rate₂ x y).1, ?_, ?_, ?_⟩
  · intro x y
    simp only [normalize]
    linarith only [mul_le_of_le_one_right (rem x) (e.rate₂ x y).2]
  · intro hg x
    simp [normalize, e.closed₁ hg]
  · intro hh x y
    simp [normalize, e.closed₂ hh]

def implement (d : Plan) : Policy where
  u := d.u
  v := d.v
  r₁ x := d.d₁ x / d.u
  r₂ x y := d.d₂ x y / (d.u - d.d₁ x)

theorem feasible_implement {g h : Bool} {d : Plan} (e : Feasible g h d) :
    Legal g h (implement d) ∧ normalize (implement d) = d := by
  have h₁ (x) := rate_of_amount (e.first x)
    (show d.d₁ x ≤ d.u by linarith only [e.budget x false, e.second x false])
  have h₂ (x y) := rate_of_amount (e.second x y)
    (show d.d₂ x y ≤ d.u - d.d₁ x by linarith only [e.budget x y])
  constructor
  · refine ⟨(root_iff _ _).mpr ⟨e.main, e.other⟩, fun x => (h₁ x).1,
      fun x y => (h₂ x y).1, ?_, ?_⟩
    · intro hg x
      simp [implement, e.closed₁ hg]
    · intro hh x y
      simp [implement, e.closed₂ hh]
  · have a : ∀ x, d.u * (d.d₁ x / d.u) = d.d₁ x := fun x => (h₁ x).2
    have b : ∀ x y, (d.u - d.d₁ x) * (d.d₂ x y / (d.u - d.d₁ x)) = d.d₂ x y :=
      fun x y => (h₂ x y).2
    simp only [normalize, implement, a, b]

/-! ## Probability flow in actual units

Track one input at a time. Reports act on the two flags separately.
A read only moves probability from the fresh to the paid component.
-/

structure Mass where
  fresh : ℝ
  paid : ℝ

namespace Mass

def total (m : Mass) := m.fresh + m.paid
def see (m : Mass) (D : Device) (x : Bool) : Mass :=
  ⟨m.fresh * D.fresh x, m.paid * D.paid x⟩
def buy (m : Mass) (r : ℝ) : Mass :=
  ⟨m.fresh - m.fresh * r, m.paid + m.fresh * r⟩

def Good (m : Mass) : Prop := 0 ≤ m.fresh ∧ 0 ≤ m.paid ∧ 0 < m.total

theorem see_sum (m : Mass) {D : Device} (h : D.Valid) :
    (m.see D false).total + (m.see D true).total = m.total := by
  unfold total see
  dsimp
  calc
    _ = m.fresh * (D.fresh false + D.fresh true) +
        m.paid * (D.paid false + D.paid true) := by ring
    _ = _ := by rw [h.1.2, h.2.2, mul_one, mul_one]

theorem buy_total (m : Mass) (r : ℝ) : (m.buy r).total = m.total := by
  simp only [total, buy]
  ring

theorem Good.see {m : Mass} (hm : m.Good) {D : Device} (h : D.Valid) (x : Bool) :
    (m.see D x).Good := by
  have a := mul_nonneg hm.1 (h.1.1 x).le
  have b := mul_nonneg hm.2.1 (h.2.1 x).le
  refine ⟨a, b, ?_⟩
  change 0 < m.fresh * D.fresh x + m.paid * D.paid x
  rcases hm.1.eq_or_lt with he | hp
  · have hp' : 0 < m.paid := by
      have ht := hm.2.2
      unfold total at ht
      linarith only [ht, he]
    exact add_pos_of_nonneg_of_pos a (mul_pos hp' (h.2.1 x))
  · exact add_pos_of_pos_of_nonneg (mul_pos hp (h.1.1 x)) b

theorem Good.buy {m : Mass} (hm : m.Good) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) :
    (m.buy r).Good :=
  ⟨sub_nonneg.mpr (mul_le_of_le_one_right hm.1 hr.2),
   add_nonneg hm.2.1 (mul_nonneg hm.1 hr.1), by rw [buy_total]; exact hm.2.2⟩

end Mass

/-- p is the main-branch mass in units of 1/22, either 1 or 21. -/
def enter (π : Policy) (p : ℝ) : Mass := ⟨π.u/22, p/22 - π.u/22⟩

section Reports

variable (I J K : Device)

def before₁ (π : Policy) (p : ℝ) (x : Bool) := (enter π p).see I x

def before₂ (π : Policy) (p : ℝ) (x y : Bool) :=
  ((before₁ I π p x).buy (π.r₁ x)).see J y

def finish (π : Policy) (p : ℝ) (x y z : Bool) :=
  ((before₂ I J π p x y).buy (π.r₂ x y)).see K z

variable {I J K}

theorem total_probability (hi : I.Valid) (hj : J.Valid) (hk : K.Valid)
    (π : Policy) (p : ℝ) :
    sumPaths (fun x y z => (finish I J K π p x y z).total) = p/22 := by
  simp only [sumPaths, sum₂, finish, Mass.see_sum _ hk, Mass.buy_total, before₂,
    Mass.see_sum _ hj, before₁, Mass.see_sum _ hi]
  simp only [Mass.total, enter]
  ring

theorem positive_histories (hi : I.Valid) (hj : J.Valid) (hk : K.Valid)
    {π : Policy} {g h : Bool} (e : Legal g h π) {p : ℝ} (hp : 1 ≤ p)
    (x y z : Bool) : (finish I J K π p x y z).Good := by
  obtain ⟨hu, _⟩ := (root_iff _ _).mp e.root
  have he : (enter π p).Good := by
    simp only [Mass.Good, enter, Mass.total]
    exact ⟨by linarith [hu.1], by linarith [hu.2], by linarith⟩
  exact (((((he.see hi x).buy (e.rate₁ x)).see hj y).buy (e.rate₂ x y)).see hk z)

/-- Each first-read mass is measured on the prefix where it is decided.
The factors are strictly positive for valid devices. -/
theorem prefix_reads (I J : Device) (π : Policy) (p : ℝ) (x y : Bool) :
    (before₁ I π p x).fresh * π.r₁ x = I.fresh x / 22 * (normalize π).d₁ x ∧
    (before₂ I J π p x y).fresh * π.r₂ x y =
      I.fresh x * J.fresh y / 22 * (normalize π).d₂ x y := by
  simp only [before₂, before₁, Mass.see, Mass.buy, enter, normalize]
  constructor <;> ring

def supply (d : Plan) (x y : Bool) := d.u - d.d₁ x - d.d₂ x y

def total7 (d : Plan) (p : ℝ) (x y : Bool) (X Y Z : ℝ) :=
  X * Y * Z * (p - d.u) + (supply d x y + Y * Z * d.d₁ x + Z * d.d₂ x y)

theorem paid_eq {D : Device} (h : D.Valid) (x : Bool) :
    D.paid x = D.fresh x * D.lr x :=
  (mul_div_cancel₀ _ (h.1.1 x).ne').symm

/-- Equation (7) as two mass identities. This is uniform in the three
strictly positive binary channels, input mass, policy and full record. -/
theorem equation7 (hi : I.Valid) (hj : J.Valid) (hk : K.Valid)
    (π : Policy) (p : ℝ) (x y z : Bool) :
    let c := productRow I.fresh J.fresh K.fresh x y z / 22
    let m := finish I J K π p x y z
    m.fresh = c * supply (normalize π) x y ∧
    m.total = c * total7 (normalize π) p x y (I.lr x) (J.lr y) (K.lr z) := by
  obtain ⟨h₁, h₂⟩ := prefix_reads I J π p x y
  have hf : (before₁ I π p x).fresh = I.fresh x / 22 * (normalize π).u := by
    simp only [before₁, Mass.see, enter, normalize]
    ring
  have hf₂ : (before₂ I J π p x y).fresh =
      I.fresh x * J.fresh y / 22 * ((normalize π).u - (normalize π).d₁ x) := by
    change ((before₁ I π p x).fresh - (before₁ I π p x).fresh * π.r₁ x) * J.fresh y = _
    rw [h₁, hf]
    ring
  have fresh : (finish I J K π p x y z).fresh =
      productRow I.fresh J.fresh K.fresh x y z / 22 * supply (normalize π) x y := by
    change ((before₂ I J π p x y).fresh -
      (before₂ I J π p x y).fresh * π.r₂ x y) * K.fresh z = _
    rw [h₂, hf₂]
    unfold productRow supply
    ring
  refine ⟨fresh, ?_⟩
  change (finish I J K π p x y z).fresh +
    ((((enter π p).paid * I.paid x + (before₁ I π p x).fresh * π.r₁ x) * J.paid y +
      (before₂ I J π p x y).fresh * π.r₂ x y) * K.paid z) = _
  rw [fresh, h₂, h₁, paid_eq hi x, paid_eq hj y, paid_eq hk z]
  change _ + ((((p/22 - (normalize π).u/22) * _ + _) * _ + _) * _) = _
  unfold total7 productRow
  ring

end Reports

/-! ## The optimization problem in actual probabilities -/

def AtRecord (π : Policy) (x y z : Bool) (k : ℝ) : Prop :=
  let m₁ := finish A B C π 1 x y z
  let m₂ := finish A B C π 21 x y z
  CanOutput q₁ q₂ m₁.total m₂.total m₁.fresh k

def OnOther (π : Policy) (k : ℝ) : Prop :=
  CanOutput uniform uniform (21/22) (1/22) (π.v/22) k

/-- No maximum is built into this objective. The terminal flows may be
suboptimal, and both incoming reservations vary with the policy. -/
def attainable (g h : Bool) : Set ℝ :=
  {t | ∃ (π : Policy) (w : HistoryFn) (v : ℝ), Legal g h π ∧
    (∀ x y z, AtRecord π x y z (w x y z)) ∧ OnOther π v ∧ sumPaths w + v = t}

/-- Normalized total for input one, with a and b local to this history. -/
def lowerMass (u a b X Y Z : ℝ) :=
  u + X * Y * Z * (1-u) + (Y * Z - 1) * a + (Z - 1) * b

def cell (u a b X Y Z : ℝ) :=
  let m := lowerMass u a b X Y Z
  V q₁ q₂ m (m + 20 * (X * Y * Z)) (u - a - b)

def valueAt (d : Plan) (x y z : Bool) :=
  cell d.u (d.d₁ x) (d.d₂ x y) (A.lr x) (B.lr y) (C.lr z)

def conditional (d : Plan) (x : Bool) :=
  sum₂ (fun y => sum₂ (fun z => B.fresh y * C.fresh z * valueAt d x y z))

def mean (d : Plan) :=
  A.fresh false * conditional d false + A.fresh true * conditional d true

def score (d : Plan) := (mean d + d.v) / 22

/-- Same supply on the two inputs and the two actual totals used by (2). -/
theorem record_masses (π : Policy) (x y z : Bool) :
    let d := normalize π
    let c := weight x y z / 22
    let m := lowerMass d.u (d.d₁ x) (d.d₂ x y) (A.lr x) (B.lr y) (C.lr z)
    let f := fun p => finish A B C π p x y z
    (f 1).fresh = (f 21).fresh ∧ (f 1).fresh = c * supply d x y ∧
    (f 1).total = c * m ∧
    (f 21).total = c * (m + 20 * (A.lr x * B.lr y * C.lr z)) := by
  have he (p) := equation7 report_laws.1 report_laws.2.1 report_laws.2.2 π p x y z
  refine ⟨(he 1).1.trans (he 21).1.symm, (he 1).1, (he 1).2.trans ?_, (he 21).2.trans ?_⟩
  all_goals
    apply congrArg (fun t => weight x y z / 22 * t)
    unfold total7 supply lowerMass
    ring

theorem record_optimum {g h : Bool} {π : Policy} (e : Legal g h π)
    (x y z : Bool) :
    IsGreatest {k | AtRecord π x y z k} (weight x y z / 22 * valueAt (normalize π) x y z) := by
  have hm (p) (hp : 1 ≤ p) :=
    positive_histories report_laws.1 report_laws.2.1 report_laws.2.2 e hp x y z
  have hs₁ : (finish A B C π 1 x y z).fresh ≤ (finish A B C π 1 x y z).total :=
    le_add_of_nonneg_right (hm 1 le_rfl).2.1
  have hs₂ : (finish A B C π 1 x y z).fresh ≤ (finish A B C π 21 x y z).total := by
    rw [(record_masses π x y z).1]
    exact le_add_of_nonneg_right (hm 21 (by norm_num)).2.1
  have t := kernel_optimum 0 target_laws.2.2.1 target_laws.2.2.2.1 (hm 1 le_rfl).1 hs₁ hs₂
  have hc : 0 ≤ weight x y z / 22 := div_nonneg (history_laws.1.1 x y z).le (by norm_num)
  obtain ⟨_, hs, h₁, h₂⟩ := record_masses π x y z
  have hv : V q₁ q₂ (finish A B C π 1 x y z).total (finish A B C π 21 x y z).total
      (finish A B C π 1 x y z).fresh = weight x y z / 22 * valueAt (normalize π) x y z := by
    rw [hs, h₁, h₂, scale_V _ _ _ _ _ hc]
    rfl
  rw [hv] at t
  exact t

theorem other_optimum {g h : Bool} {π : Policy} (e : Legal g h π) :
    IsGreatest {k | OnOther π k} (π.v/22) := by
  have hv := ((root_iff _ _).mp e.root).2
  have t := kernel_optimum 0 target_laws.2.2.2.2 target_laws.2.2.2.2
    (show 0 ≤ π.v/22 by linarith [hv.1])
    (show π.v/22 ≤ 21/22 by linarith [hv.2])
    (show π.v/22 ≤ 1/22 by linarith [hv.2])
  have eq : V uniform uniform (21/22) (1/22) (π.v/22) = π.v/22 := by
    apply min_eq_left
    norm_num [uniform, Fin.sum_univ_three, min_def]
    linarith [hv.2]
  rw [eq] at t
  exact t

theorem score_eq (d : Plan) :
    sumPaths (fun x y z => weight x y z / 22 * valueAt d x y z) + d.v/22 = score d := by
  unfold score mean conditional sumPaths sum₂ weight productRow
  ring

theorem score_attained {g h : Bool} {d : Plan} (e : Feasible g h d) :
    score d ∈ attainable g h := by
  obtain ⟨hl, he⟩ := feasible_implement e
  refine ⟨implement d, fun x y z => weight x y z / 22 * valueAt d x y z, d.v/22,
    hl, ?_, (other_optimum hl).1, score_eq d⟩
  intro x y z
  have ht := (record_optimum hl x y z).1
  rw [he] at ht
  exact ht

theorem score_dominates {g h : Bool} {t : ℝ} (ht : t ∈ attainable g h) :
    ∃ d, Feasible g h d ∧ t ≤ score d := by
  obtain ⟨π, w, v, e, hw, hv, rfl⟩ := ht
  refine ⟨normalize π, legal_normalize e, ?_⟩
  rw [← score_eq]
  exact add_le_add (sumPaths_mono (fun x y z => (record_optimum e x y z).2 (hw x y z)))
    ((other_optimum e).2 hv)

/-! ## The table and its supporting inequalities -/

/-- The two column choices (2,2,1) and (1,2,1) are valid upper
bounds everywhere. No claim that either selection is always tight. -/
theorem column_cuts (m t s : ℝ) :
    V q₁ q₂ m (m+t) s ≤ (10*m + 9*t)/100 ∧
    V q₁ q₂ m (m+t) s ≤ (70*m + t)/100 := by
  have h := min_le_right s (∑ i, min (m * q₁ i) ((m+t) * q₂ i))
  simp only [V, Fin.sum_univ_three] at h ⊢
  have tail := min_le_left (m * q₁ 2) ((m+t) * q₂ 2)
  have mid := min_le_right (m * q₁ 1) ((m+t) * q₂ 1)
  constructor
  · apply (h.trans (add_le_add (add_le_add (min_le_right _ _) mid) tail)).trans
    norm_num [q₁, q₂]
    linarith only
  · apply (h.trans (add_le_add (add_le_add (min_le_left _ _) mid) tail)).trans
    norm_num [q₁, q₂]
    linarith only

theorem cutL (u a b X Y Z : ℝ) :
    cell u a b X Y Z ≤ (10 * lowerMass u a b X Y Z + 9 * (20 * (X*Y*Z))) / 100 :=
  (column_cuts _ _ _).1

theorem cutR (u a b X Y Z : ℝ) :
    cell u a b X Y Z ≤ (70 * lowerMass u a b X Y Z + 20 * (X*Y*Z)) / 100 :=
  (column_cuts _ _ _).2

theorem cutS (u a b X Y Z : ℝ) : cell u a b X Y Z ≤ u - a - b :=
  min_le_left _ _

def average (p q r s : ℝ) := 8/15*p + 4/15*q + 2/15*r + 1/15*s

/-- At fixed X, b and c are the two possible second withdrawals.
Both z descendants of each y must share the same withdrawal. -/
def grid (X u a b c : ℝ) :=
  average (cell u a b X (1/2) (3/4)) (cell u a b X (1/2) (3/2))
          (cell u a c X 3 (3/4)) (cell u a c X 3 (3/2))

theorem conditional_eq (d : Plan) (x : Bool) :
    conditional d x = grid (A.lr x) d.u (d.d₁ x) (d.d₂ x false) (d.d₂ x true) := by
  obtain ⟨_, _, hy, hy', hz, hz'⟩ := ratios
  simp only [conditional, sum₂, valueAt, hy, hy', hz, hz', grid, average]
  norm_num [B, C]
  ring

theorem high_supply (d : Plan) :
    conditional d true ≤ d.u - d.d₁ true - 4/5*d.d₂ true false - 1/5*d.d₂ true true := by
  rw [conditional_eq]
  have hs (y : Bool) (Y Z : ℝ) := cutS d.u (d.d₁ true) (d.d₂ true y) (A.lr true) Y Z
  unfold grid average
  linarith only [hs false (1/2) (3/4), hs false (1/2) (3/2),
    hs true 3 (3/4), hs true 3 (3/2)]

theorem high_bound {g h : Bool} {d : Plan} (e : Feasible g h d) :
    conditional d true ≤ 1 := by
  linarith only [high_supply d, e.main.2, e.first true, e.second true false, e.second true true]

/-- Keep both omitted terms. The three choices down the table are
L,L,R,S then L,R,R,S then L,L,S,S. These inequalities require no
feasibility constraints on the four real variables. -/
theorem three_cuts (u a b c : ℝ) :
    let D := 100 * (grid (1/2) u a b c - 63/100)
    D ≤ a - 23/2*(1-u) - 9*c ∧
    D ≤ -3*a + 8*b - 43/2*(1-u) - 9*c ∧
    D ≤ 1 - 24*a - 26*(1-u) - 20*c := by
  have h₁ := cutL u a b (1/2) (1/2) (3/4)
  have h₂ := cutL u a b (1/2) (1/2) (3/2)
  have h₂' := cutR u a b (1/2) (1/2) (3/2)
  have h₃ := cutR u a c (1/2) 3 (3/4)
  have h₃' := cutS u a c (1/2) 3 (3/4)
  have h₄ := cutS u a c (1/2) 3 (3/2)
  simp only [lowerMass] at h₁ h₂ h₂' h₃
  dsimp only [grid, average]
  exact ⟨by linarith only [h₁, h₂, h₃, h₄],
         by linarith only [h₁, h₂', h₃, h₄],
         by linarith only [h₁, h₂, h₃', h₄]⟩

theorem equation12 {g h : Bool} {d : Plan} (e : Feasible g h d) :
    let a := d.d₁ false
    let b := d.d₂ false false
    100 * (conditional d false - 63/100) ≤ min a (min (-3*a + 8*b) (1 - 24*a)) := by
  rw [conditional_eq, ratios.1]
  obtain ⟨h₁, h₂, h₃⟩ := three_cuts d.u (d.d₁ false) (d.d₂ false false) (d.d₂ false true)
  have hu := e.main.2
  have hc := e.second false true
  exact le_min (by linarith only [h₁, hu, hc]) (le_min
    (by linarith only [h₂, hu, hc]) (by linarith only [h₃, hu, hc]))

theorem single_bound {g h : Bool} {d : Plan} (e : Feasible g h d)
    (closed : g = false ∨ h = false) : conditional d false ≤ 63/100 := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (equation12 e)
  rcases closed with hg | hh
  · linarith only [h₁, e.closed₁ hg false]
  · linarith only [(le_min_iff.mp h₂).1, e.closed₂ hh false false, e.first false]

theorem joint_bound {g h : Bool} {d : Plan} (e : Feasible g h d) :
    conditional d false ≤ 63/100 + 1/2500 := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (equation12 e)
  linarith only [h₁, (le_min_iff.mp h₂).2]

/-! ## Exact witnesses, including all values at the two policies -/

def baseline : Plan := ⟨1, 1, fun _ => 0, fun _ _ => 0⟩

def family (b : ℝ) : Plan where
  u := 1
  v := 1
  d₁ x := if x then 0 else 1/25
  d₂ x y := if x then 0 else if y then 0 else b

def together := family (1/50)

theorem baseline_feasible (g h : Bool) : Feasible g h baseline := by
  constructor <;> norm_num [baseline]

theorem together_feasible : Feasible true true together := by
  constructor <;> norm_num [together, family, Bool.forall_bool]

/-- In particular, the probability conditional on still being unread
at the second gap is 1/48, not the normalized mass 1/50. -/
theorem together_policy :
    Legal true true (implement together) ∧
    (implement together).r₁ false = 1/25 ∧
    (implement together).r₂ false false = 1/48 ∧
    (implement together).r₂ false true = 0 ∧
    (implement together).r₁ true = 0 ∧
    ∀ y, (implement together).r₂ true y = 0 := by
  refine ⟨(feasible_implement together_feasible).1, ?_⟩
  norm_num [implement, together, family]

theorem baseline_table :
    cell 1 0 0 (1/2) (1/2) (3/4) = 7/16 ∧
    cell 1 0 0 (1/2) (1/2) (3/2) = 31/40 ∧
    cell 1 0 0 (1/2) 3 (3/4) = 37/40 ∧
    cell 1 0 0 (1/2) 3 (3/2) = 1 := by
  norm_num [cell, lowerMass, V, Fin.sum_univ_three, q₁, q₂, min_def]

theorem together_table :
    cell 1 (1/25) (1/50) (1/2) (1/2) (3/4) = 869/2000 ∧
    cell 1 (1/25) (1/50) (1/2) (1/2) (3/2) = 31/40 ∧
    cell 1 (1/25) 0 (1/2) 3 (3/4) = 24/25 ∧
    cell 1 (1/25) 0 (1/2) 3 (3/2) = 24/25 := by
  norm_num [cell, lowerMass, V, Fin.sum_univ_three, q₁, q₂, min_def]

theorem high_table :
    cell 1 0 0 5 (1/2) (3/4) = 1 ∧
    cell 1 0 0 5 (1/2) (3/2) = 1 ∧
    cell 1 0 0 5 3 (3/4) = 1 ∧
    cell 1 0 0 5 3 (3/2) = 1 := by
  norm_num [cell, lowerMass, V, Fin.sum_univ_three, q₁, q₂, min_def]

/-- At row two the two first-column demands coincide at baseline and
after the displayed withdrawals. At row three the R cut meets supply. -/
theorem tie_and_switch :
    let t₂ : ℝ := 20 * (1/2 * (1/2) * (3/2))
    let m₂ := lowerMass 1 (1/25) (1/50) (1/2) (1/2) (3/2)
    let t₃ : ℝ := 20 * (1/2 * 3 * (3/4))
    let m₃ := lowerMass 1 (1/25) 0 (1/2) 3 (3/4)
    m₂ = 1 ∧ m₂ * q₁ 0 = (m₂ + t₂) * q₂ 0 ∧
    (10*m₂ + 9*t₂)/100 = 31/40 ∧ (70*m₂ + t₂)/100 = 31/40 ∧
    (70*m₃ + t₃)/100 = 1 - 1/25 := by
  norm_num [lowerMass, q₁, q₂]

theorem baseline_means :
    conditional baseline false = 63/100 ∧ conditional baseline true = 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := baseline_table
  obtain ⟨he, hf, hg, hh⟩ := high_table
  simp only [conditional_eq, baseline, ratios.1, ratios.2.1, grid, ha, hb, hc, hd, he, hf, hg, hh]
  norm_num [average]

theorem together_means :
    conditional together false = 63/100 + 1/2500 ∧ conditional together true = 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := together_table
  obtain ⟨he, hf, hg, hh⟩ := high_table
  simp only [conditional_eq, together, family, ratios.1, ratios.2.1, grid,
    Bool.false_eq_true, if_false, if_true, ha, hb, hc, hd, he, hf, hg, hh]
  norm_num [average]

theorem baseline_value : mean baseline = 151/225 ∧ score baseline = 188/2475 := by
  simp only [score, mean, baseline_means.1, baseline_means.2]
  norm_num [A, baseline]

theorem together_value : score together = 188/2475 + 1/61875 := by
  simp only [score, mean, together_means.1, together_means.2]
  norm_num [A, together, family]

/-! ## Global optimality, including the other branch -/

theorem closed_optimum {g h : Bool} (closed : g = false ∨ h = false) :
    IsGreatest (attainable g h) (188/2475) := by
  constructor
  · rw [← baseline_value.2]
    exact score_attained (baseline_feasible g h)
  · intro t ht
    obtain ⟨d, e, hle⟩ := score_dominates ht
    apply hle.trans
    simp only [score, mean, A, Bool.false_eq_true, if_false, if_true]
    linarith only [single_bound e closed, high_bound e, e.other.2]

theorem joint_optimum :
    IsGreatest (attainable true true) (188/2475 + 1/61875) := by
  constructor
  · rw [← together_value]
    exact score_attained together_feasible
  · intro t ht
    obtain ⟨d, e, hle⟩ := score_dominates ht
    apply hle.trans
    simp only [score, mean, A, Bool.false_eq_true, if_false, if_true]
    linarith only [joint_bound e, high_bound e, e.other.2]

/-- Equation (11). Every maximum includes an attainment proof.
In particular, the three restricted problems optimize u independently. -/
theorem equation11 :
    IsGreatest (attainable false false) (188/2475) ∧
    IsGreatest (attainable true false) (188/2475) ∧
    IsGreatest (attainable false true) (188/2475) ∧
    IsGreatest (attainable true true) (188/2475 + 1/61875) :=
  ⟨closed_optimum (.inl rfl), closed_optimum (.inr rfl),
    closed_optimum (.inl rfl), joint_optimum⟩

theorem exact_gain {u₀ u₁ u₂ u₁₂ : ℝ}
    (h₀ : IsGreatest (attainable false false) u₀)
    (h₁ : IsGreatest (attainable true false) u₁)
    (h₂ : IsGreatest (attainable false true) u₂)
    (h₁₂ : IsGreatest (attainable true true) u₁₂) :
    u₀ = 188/2475 ∧ u₁ = u₀ ∧ u₂ = u₀ ∧ u₁₂ - u₀ = 1/61875 ∧ u₀ < u₁₂ := by
  obtain ⟨e₀, e₁, e₂, e₁₂⟩ := equation11
  rw [h₀.unique e₀, h₁.unique e₁, h₂.unique e₂, h₁₂.unique e₁₂]
  norm_num

/-! ## Audit of the tie

The exhibited second withdrawal is the smallest one attaining the maximum.
There is an interval of maximizers. The right endpoint comes from testing
supply at row two, where the example uses a demand bound.
-/

theorem tight_L {m t s : ℝ}
    (h₁ : (m+t)*(8/100) ≤ m*(68/100))
    (h₂ : (m+t)*(1/100) ≤ m*(31/100))
    (h₃ : m*(1/100) ≤ (m+t)*(91/100))
    (hs : (10*m + 9*t)/100 ≤ s) :
    V q₁ q₂ m (m+t) s = (10*m + 9*t)/100 := by
  unfold V
  rw [Fin.sum_univ_three]
  change min s (min (m*(68/100)) ((m+t)*(8/100)) +
    min (m*(31/100)) ((m+t)*(1/100)) + min (m*(1/100)) ((m+t)*(91/100))) = _
  rw [min_eq_right h₁, min_eq_right h₂, min_eq_left h₃, ← min_eq_right hs]
  congr 1
  ring

theorem varying_rows {b : ℝ} (lo : 1/50 ≤ b) (hi : b ≤ 31/175) :
    cell 1 (1/25) b (1/2) (1/2) (3/4) = 87/200 - b/40 ∧
    cell 1 (1/25) b (1/2) (1/2) (3/2) = 387/500 + b/20 := by
  constructor <;> dsimp only [cell, lowerMass] <;>
    refine (tight_L ?_ ?_ ?_ ?_).trans ?_ <;> linarith only [lo, hi]

theorem family_attains {b : ℝ} (lo : 1/50 ≤ b) (hi : b ≤ 31/175) :
    Feasible true true (family b) ∧ score (family b) = 188/2475 + 1/61875 := by
  constructor
  · constructor <;> norm_num [family, Bool.forall_bool] <;> linarith
  · obtain ⟨ha, hb⟩ := varying_rows lo hi
    obtain ⟨_, _, hc, hd⟩ := together_table
    obtain ⟨he, hf, hg, hh⟩ := high_table
    simp only [score, mean, conditional_eq, family, ratios.1, ratios.2.1, grid,
      Bool.false_eq_true, if_false, if_true, ha, hb, hc, hd, he, hf, hg, hh]
    norm_num [A, average]
    ring

theorem low_necessary {u a b c : ℝ} (hu : u ≤ 1) (hc : 0 ≤ c)
    (hm : 63/100 + 1/2500 ≤ grid (1/2) u a b c) :
    u = 1 ∧ a = 1/25 ∧ c = 0 ∧ 1/50 ≤ b ∧ b ≤ 31/175 := by
  obtain ⟨h₁, h₂, h₃⟩ := three_cuts u a b c
  have eu : u = 1 := by linarith only [hm, h₁, h₃, hu, hc]
  have ea : a = 1/25 := by linarith only [hm, h₁, h₃, hu, hc]
  have ec : c = 0 := by linarith only [hm, h₁, h₃, hu, hc]
  refine ⟨eu, ea, ec, by linarith only [hm, h₂, eu, ea, ec], ?_⟩
  rw [eu, ea, ec] at hm
  have L := cutL 1 (1/25) b (1/2) (1/2) (3/4)
  have S := cutS 1 (1/25) b (1/2) (1/2) (3/2)
  unfold lowerMass at L
  unfold grid average at hm
  linarith only [hm, L, S, together_table.2.2.1, together_table.2.2.2]

/-- Full set of maximizing normalized plans, with the output rows optimized
by (2). This does not assert uniqueness of the actual output kernels. -/
theorem optimal_plans (d : Plan) :
    (Feasible true true d ∧ IsGreatest (attainable true true) (score d)) ↔
    ∃ b : ℝ, 1/50 ≤ b ∧ b ≤ 31/175 ∧ d = family b := by
  constructor
  · rintro ⟨e, he⟩
    have eq := he.unique joint_optimum
    simp only [score, mean, A, Bool.false_eq_true, if_false, if_true] at eq
    have hv : d.v = 1 := by linarith only [eq, joint_bound e, high_bound e, e.other.2]
    have hl : 63/100 + 1/2500 ≤ conditional d false := by
      linarith only [eq, high_bound e, hv]
    have hh : 1 ≤ conditional d true := by linarith only [eq, joint_bound e, hv]
    rw [conditional_eq, ratios.1] at hl
    obtain ⟨hu, ha, hc, lo, hi⟩ := low_necessary e.main.2 (e.second false true) hl
    have hz : d.d₁ true = 0 ∧ d.d₂ true false = 0 ∧ d.d₂ true true = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        linarith only [hh, high_supply d, hu, e.first true, e.second true false, e.second true true]
    let b := d.d₂ false false
    have h₁ : d.d₁ = (family b).d₁ := by
      funext x
      cases x
      · exact ha
      · exact hz.1
    have h₂ : d.d₂ = (family b).d₂ := by
      funext x y
      cases x <;> cases y
      · rfl
      · exact hc
      · exact hz.2.1
      · exact hz.2.2
    refine ⟨b, lo, hi, ?_⟩
    calc
      d = ⟨d.u, d.v, d.d₁, d.d₂⟩ := rfl
      _ = family b := by rw [hu, hv, h₁, h₂]; rfl
  · rintro ⟨b, lo, hi, rfl⟩
    obtain ⟨e, he⟩ := family_attains lo hi
    exact ⟨e, he.symm ▸ joint_optimum⟩

#print axioms terminal_optimum
#print axioms flow_to_law
#print axioms split_iff_kernel
#print axioms kernel_optimum
#print axioms root_iff
#print axioms target_laws
#print axioms report_laws
#print axioms history_laws
#print axioms history_ratio
#print axioms legal_normalize
#print axioms feasible_implement
#print axioms prefix_reads
#print axioms total_probability
#print axioms positive_histories
#print axioms equation7
#print axioms record_masses
#print axioms score_attained
#print axioms score_dominates
#print axioms three_cuts
#print axioms equation12
#print axioms together_policy
#print axioms tie_and_switch
#print axioms equation11
#print axioms exact_gain
#print axioms optimal_plans
end
end LeanBinary
