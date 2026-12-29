import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
noncomputable section
open Classical

/-!
A finite-table proof for the forced interval in bundle.md, starting at (7).
An index of type J is an available cut. All expectations use the unread support.
The class sums are deliberately left unnormalised, including at a null class.
-/

namespace AllCuts

/-! A failure mode. With L = 1, r uniform on {1/2, 3/2}, and p = u = 1
on both inputs, a clairvoyant d can beat every bundled reservation. The two
continuation rows (1, 0) and (1/2, 1/2) give overlap P/2 for equal masses. -/
def equalValue (P S : ℝ) := min S (P / 2)

theorem futureLeak (v : ℝ) :
    let old := fun r d : ℝ => equalValue (1 - d + r * d) (1 - d)
    let new := fun r : ℝ => equalValue (r * (1 - v) + v) v
    (old (1/2) 0 + old (3/2) (1/4)) / 2 = 17/32 ∧
    (new (1/2) + new (3/2)) / 2 ≤ 1/2 ∧ (1:ℝ)/2 < 17/32 := by
  dsimp only [equalValue]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [min_def]
  · linarith only [min_le_right v ( ((1:ℝ)/2 * (1-v) + v) / 2),
      min_le_right v ( ((3:ℝ)/2 * (1-v) + v) / 2)]
  · norm_num

variable {Ω J I : Type} [Fintype Ω] [Fintype J]

def E (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x
def mass (w : Ω → ℝ) : ℝ := ∑ x, w x

theorem E_mono {w f g : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (h : ∀ x, f x ≤ g x) :
    E w f ≤ E w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)

theorem E_nonneg {w f : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ E w f :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (hf x)

theorem E_const (w : Ω → ℝ) (a : ℝ) : E w (fun _ => a) = mass w * a := by
  simp only [E, mass, sum_mul]

theorem E_sub (w f g : Ω → ℝ) :
    E w (fun x => f x - g x) = E w f - E w g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_sum (w : Ω → ℝ) (f : J → Ω → ℝ) :
    E w (fun x => ∑ j, f j x) = ∑ j, E w (f j) := by
  simp only [E, mul_sum]
  exact sum_comm

structure Table (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ x, 0 < w x
  total : mass w = 1
  T : Ω → ℝ
  nn : ∀ x, 0 ≤ T x

namespace Table

variable (a : Table Ω)

def fiber (t : ℝ) (x : Ω) : ℝ := if a.T x = t then a.w x else 0

theorem wn (x : Ω) : 0 ≤ a.w x := (a.pos x).le

theorem fnn (t : ℝ) (x : Ω) : 0 ≤ a.fiber t x := by
  unfold fiber
  split
  · exact a.wn x
  · exact le_rfl

theorem fiber_pos (x : Ω) : 0 < mass (a.fiber (a.T x)) := by
  apply sum_pos' (fun y _ => a.fnn _ y)
  exact ⟨x, mem_univ _, by simp [fiber, a.pos]⟩

theorem on_fiber (t : ℝ) {f g : Ω → ℝ} (h : ∀ x, a.T x = t → f x = g x) :
    E (a.fiber t) f = E (a.fiber t) g := by
  apply sum_congr rfl
  intro x _
  by_cases hx : a.T x = t
  · rw [h x hx]
  · simp [fiber, hx]

theorem fiber_const (t b : ℝ) {f : Ω → ℝ} (h : ∀ x, a.T x = t → f x = b) :
    E (a.fiber t) f = mass (a.fiber t) * b :=
  (a.on_fiber t (g := fun _ => b) h).trans (E_const _ _)

theorem partition (f : Ω → ℝ) :
    ∑ t ∈ univ.image a.T, E (a.fiber t) f = E a.w f := by
  unfold E
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul]
  simp [fiber, mem_image_of_mem a.T (mem_univ x)]

end Table

/-! Independent means that the pair (prefix likelihood, new read) factors
against the suffix likelihood. No independence between cuts is required. -/
def Independent (w L d r : Ω → ℝ) : Prop :=
  ∀ (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ),
    E w (fun x => f (L x) (d x) * g (r x)) =
      E w (fun x => f (L x) (d x)) * E w (fun x => g (r x))

theorem rectangle {X Y : Type} [Fintype X] [Fintype Y]
    (e : X × Y ≃ Ω) (a : X → ℝ) (b : Y → ℝ) (ha : mass a = 1) (hb : mass b = 1)
    (w L d r : Ω → ℝ) (l δ : X → ℝ) (s : Y → ℝ)
    (hw : ∀ x y, w (e (x,y)) = a x * b y)
    (hl : ∀ x y, L (e (x,y)) = l x) (hd : ∀ x y, d (e (x,y)) = δ x)
    (hr : ∀ x y, r (e (x,y)) = s y) : Independent w L d r := by
  have prod (F : X → ℝ) (G : Y → ℝ) (H : Ω → ℝ)
      (h : ∀ x y, H (e (x,y)) = F x * G y) : E w H = E a F * E b G := by
    unfold E
    rw [← e.sum_comp (fun i => w i * H i), Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [hw, h]
    ring
  intro f g
  rw [prod (fun x => f (l x) (δ x)) (fun y => g (s y)) _ (by
        intro x y; rw [hl, hd, hr]),
      prod (fun x => f (l x) (δ x)) (fun _ => 1) _ (by
        intro x y; rw [hl, hd, mul_one]),
      prod (fun _ => 1) (fun y => g (s y)) _ (by
        intro x y; rw [hr, one_mul])]
  simp only [E_const, ha, hb, one_mul, mul_one]


/-- Each cut has its own factorisation of the same full record space. -/
structure Split (w L r : Ω → ℝ) where
  X : Type
  Y : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  e : X × Y ≃ Ω
  left : X → ℝ
  right : Y → ℝ
  l : X → ℝ
  s : Y → ℝ
  left_sum : mass left = 1
  right_sum : mass right = 1
  weights : ∀ x y, w (e (x,y)) = left x * right y
  prefix_eq : ∀ x y, L (e (x,y)) = l x
  suffix_eq : ∀ x y, r (e (x,y)) = s y

attribute [instance] Split.fx Split.fy

def Split.Adapted {w L r : Ω → ℝ} (q : Split w L r) (d : Ω → ℝ) : Prop :=
  ∃ δ : q.X → ℝ, ∀ x y, d (q.e (x,y)) = δ x

theorem Split.independent {w L r d : Ω → ℝ} (q : Split w L r) (hd : q.Adapted d) :
    Independent w L d r := by
  obtain ⟨δ, h⟩ := hd
  exact rectangle q.e q.left q.right q.left_sum q.right_sum w L d r q.l δ q.s
    q.weights q.prefix_eq h q.suffix_eq

structure Cut (a : Table Ω) where
  L : Ω → ℝ
  r : Ω → ℝ
  view : Split a.w L r
  Ln : ∀ x, 0 ≤ L x
  rn : ∀ x, 0 ≤ r x
  factor : ∀ x, a.T x = L x * r x
  prefix_mean : E a.w L ≤ 1
  suffix_mean : E a.w r ≤ 1
  R : ℝ
  bound : ∀ x, r x ≤ R

def live (l : ℝ) : ℝ := if 0 < l then 1 else 0

namespace Cut

variable {a : Table Ω} (q : Cut a)

def ρ := E a.w (fun x => live (q.L x))
def η := E a.w q.L
def ν := E a.w q.r
def b (d : Ω → ℝ) := E a.w (fun x => live (q.L x) * d x) / q.ρ
def h := q.ρ * (q.R - 1) / (q.η * q.R - q.ρ)
def z (d : Ω → ℝ) := if q.R ≤ 1 then 0 else q.h * q.b d
def loss (d : Ω → ℝ) (x : Ω) := (1 - q.r x) * d x

/-- The two-device test (3). Any certified upper bound R works. -/
def Pass : Prop :=
  q.R ≤ 1 ∨ q.ρ = 0 ∨
  (∃ l : ℝ, 0 < l ∧ ∀ x, 0 < q.L x → q.L x = l) ∧
    (q.R - 1) * (1 - q.η) ≤ (q.η - q.ρ) * (1 - q.ν)

theorem total_mean : E a.w a.T = q.η * q.ν := by
  have ind := q.view.independent (d := fun _ => 0) ⟨fun _ => 0, fun _ _ => rfl⟩
  rw [show a.T = (fun x => q.L x * q.r x) from funext q.factor]
  exact ind (fun l _ => l) (fun r => r)

theorem mean_loss {d : Ω → ℝ} (hd : q.view.Adapted d) :
    E a.w (q.loss d) = (1 - q.ν) * E a.w d := by
  have ind := q.view.independent hd (fun _ v => v) (fun r => r)
  change E a.w (fun x => d x * q.r x) = E a.w d * q.ν at ind
  rw [show q.loss d = fun x => d x - d x * q.r x from funext fun x => by
    unfold loss; ring, E_sub, ind]
  ring

theorem rho_pos (ht : ∃ x, 0 < a.T x) : 0 < q.ρ := by
  obtain ⟨x, hx⟩ := ht
  rw [q.factor] at hx
  have hl := pos_of_mul_pos_left hx (q.rn x)
  apply sum_pos'
  · intro y _
    exact mul_nonneg (a.wn y) (by dsimp only [live]; split <;> norm_num)
  · exact ⟨x, mem_univ _, by simp [live, hl, a.pos]⟩

theorem b_bounds {d : Ω → ℝ} (hd : ∀ x, 0 ≤ d x) (hp : 0 < q.ρ) :
    0 ≤ q.b d ∧ q.ρ * q.b d ≤ E a.w d := by
  constructor
  · exact div_nonneg (E_nonneg a.wn (fun x =>
      mul_nonneg (by unfold live; split <;> norm_num) (hd x))) hp.le
  · unfold b
    rw [mul_div_cancel₀ _ hp.ne']
    apply E_mono a.wn
    intro x
    unfold live
    split <;> simp [hd x]

/-- Equation (9), before dividing by the mass of a class. -/
theorem same_mean {d : Ω → ℝ} (hd : q.view.Adapted d) (hp : 0 < q.ρ)
    {l : ℝ} (hl : 0 < l) (onlyL : ∀ x, 0 < q.L x → q.L x = l)
    {t : ℝ} (ht : 0 < t) :
    E (a.fiber t) d = mass (a.fiber t) * q.b d := by
  let g := fun r : ℝ => if l * r = t then (1:ℝ) else 0
  have event (x : Ω) :
      a.fiber t x = a.w x * (live (q.L x) * g (q.r x)) := by
    by_cases hx : 0 < q.L x
    · simp [Table.fiber, q.factor x, onlyL x hx, live, hl, g]
    · have hx0 := le_antisymm (not_lt.mp hx) (q.Ln x)
      simp [Table.fiber, q.factor x, hx0, live, ht.ne]
  have hm : mass (a.fiber t) = q.ρ * E a.w (fun x => g (q.r x)) := by
    unfold mass
    simp_rw [event]
    exact q.view.independent hd (fun v _ => live v) g
  have he : E (a.fiber t) d =
      E a.w (fun x => live (q.L x) * d x) * E a.w (fun x => g (q.r x)) := by
    refine Eq.trans ?_ (q.view.independent hd (fun v b => live v * b) g)
    apply sum_congr rfl
    intro x _
    rw [event]
    ring
  rw [he, hm, b, mul_comm q.ρ, mul_assoc, mul_div_cancel₀ _ hp.ne', mul_comm]

theorem loss_on_class {d : Ω → ℝ} (hd : q.view.Adapted d) (hp : 0 < q.ρ)
    {l : ℝ} (hl : 0 < l) (onlyL : ∀ x, 0 < q.L x → q.L x = l)
    (x : Ω) (ht : 0 < a.T x) :
    E (a.fiber (a.T x)) (q.loss d) =
      (1 - q.r x) * (mass (a.fiber (a.T x)) * q.b d) := by
  have common (y : Ω) (hy : a.T y = a.T x) : a.T y = l * q.r y := by
    have hpos : 0 < a.T y := hy.symm ▸ ht
    rw [q.factor] at hpos ⊢
    rw [onlyL y (pos_of_mul_pos_left hpos (q.rn y))]
  rw [← q.same_mean hd hp hl onlyL ht, a.on_fiber (a.T x)
    (f := q.loss d) (g := fun y => (1 - q.r x) * d y) (by
      intro y hy
      have eqr := mul_left_cancel₀ hl.ne' ((common y hy).symm.trans (hy.trans (common x rfl)))
      unfold loss
      rw [eqr])]
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring
end Cut


/-! Scalar part of the proof. The identity at R gives both bounds in (4). -/
theorem coefficients {ρ η ν R l h : ℝ}
    (hp : 0 < ρ) (hp1 : ρ ≤ 1) (he : η = ρ * l) (hn : ν ≤ 1) (hr : 1 < R)
    (test : (R - 1) * (1 - η) ≤ (η - ρ) * (1 - ν))
    (dh : h = ρ * (R - 1) / (η * R - ρ)) :
    0 ≤ h ∧ h ≤ 1 ∧ (1 - η * ν) * h ≤ ρ * (1 - ν) ∧
    ∀ r, 0 ≤ r → r ≤ R →
      0 ≤ 1 - r - (1 - l * r) * h ∧ 1 - r - (1 - l * r) * h ≤ 1 - h := by
  have hr0 : 0 < R := lt_trans zero_lt_one hr
  have ge : ρ ≤ η := by
    by_contra! hlt
    exact (not_lt_of_ge (test.trans (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hlt.le) (sub_nonneg.mpr hn))))
        (mul_pos (sub_pos.mpr hr) (sub_pos.mpr (hlt.trans_le hp1)))
  have num := mul_pos hp (sub_pos.mpr hr)
  have le : ρ * (R - 1) ≤ η * R - ρ := by
    linarith only [mul_le_mul_of_nonneg_right ge hr0.le]
  have den := num.trans_le le
  have eq : h * (η * R - ρ) = ρ * (R - 1) := (eq_div_iff den.ne').mp dh
  have top : h ≤ 1 := by rw [dh, div_le_iff den, one_mul]; exact le
  refine ⟨dh.symm ▸ (div_pos num den).le, top, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ den
    linarith only [congrArg (fun x => (1 - η * ν) * x) eq,
      mul_le_mul_of_nonneg_left test hp.le]
  · have edge : (1 - l * h) * R = 1 - h := by
      apply mul_left_cancel₀ hp.ne'
      rw [he] at eq
      linarith only [eq]
    have slope : 0 ≤ 1 - l * h := by
      apply le_of_mul_le_mul_right _ hr0
      rw [zero_mul, edge]
      exact sub_nonneg.mpr top
    intro r rn rb
    constructor
    · linarith only [mul_le_mul_of_nonneg_left rb slope, edge]
    · linarith only [mul_nonneg slope rn]

namespace Cut

variable {a : Table Ω} (q : Cut a)

theorem eta_eq {l : ℝ} (onlyL : ∀ x, 0 < q.L x → q.L x = l) : q.η = q.ρ * l := by
  unfold η ρ E
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : 0 < q.L x
  · simp only [live, if_pos h, mul_one]
    rw [onlyL x h]
  · simp [live, h, le_antisymm (not_lt.mp h) (q.Ln x)]

theorem rho_le : q.ρ ≤ 1 := by
  calc
    _ ≤ E a.w (fun _ => 1) := E_mono a.wn fun x => by
      unfold live; split <;> norm_num
    _ = 1 := by rw [E_const, a.total, one_mul]

/-- Contribution of one cut to both class inequalities and the total change. -/
theorem estimates (pass : q.Pass) (ht : ∃ x, 0 < a.T x)
    {d : Ω → ℝ} (hd : q.view.Adapted d) (dn : ∀ x, 0 ≤ d x) :
    0 ≤ q.z d ∧
    (1 - E a.w a.T) * q.z d ≤ E a.w (q.loss d) ∧
    ∀ x, 0 < a.T x →
      let w := a.fiber (a.T x)
      let D := E w (q.loss d) - (1 - a.T x) * (mass w * q.z d)
      0 ≤ D ∧ D ≤ E w d - mass w * q.z d := by
  have hn : 0 ≤ 1 - q.ν := sub_nonneg.mpr q.suffix_mean
  by_cases small : q.R ≤ 1
  · rw [z, if_pos small, q.mean_loss hd, mul_zero]
    refine ⟨le_rfl, mul_nonneg hn (E_nonneg a.wn dn), ?_⟩
    intro x _
    simp only [mul_zero, sub_zero]
    constructor
    · exact E_nonneg (a.fnn _) fun y =>
        mul_nonneg (sub_nonneg.mpr ((q.bound y).trans small)) (dn y)
    · exact E_mono (a.fnn _) fun y => by
        unfold loss
        linarith only [mul_nonneg (q.rn y) (dn y)]
  have hp := q.rho_pos ht
  obtain ⟨⟨l, hl, onlyL⟩, test⟩ :=
    (pass.resolve_left small).resolve_left hp.ne'
  obtain ⟨bh, _, mean, point⟩ := coefficients (ν := q.ν) hp q.rho_le (q.eta_eq onlyL)
    q.suffix_mean (lt_of_not_ge small) test (h := q.h) rfl
  obtain ⟨bn, be⟩ := q.b_bounds dn hp
  rw [z, if_neg small, q.mean_loss hd, q.total_mean]
  refine ⟨mul_nonneg bh bn, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right mean bn, mul_le_mul_of_nonneg_left be hn]
  intro x hx
  have hlx := pos_of_mul_pos_left ((q.factor x) ▸ hx : 0 < q.L x * q.r x) (q.rn x)
  have xt : a.T x = l * q.r x := by rw [q.factor, onlyL x hlx]
  obtain ⟨lo, hi⟩ := point (q.r x) (q.rn x) (q.bound x)
  rw [← xt] at lo hi
  have mb := mul_nonneg (a.fiber_pos x).le bn
  dsimp only
  rw [q.loss_on_class hd hp hl onlyL x hx, q.same_mean hd hp hl onlyL hx]
  constructor
  · linarith only [mul_nonneg lo mb]
  · linarith only [mul_le_mul_of_nonneg_right hi mb]
end Cut


/-! Mass accounting, including the true pathwise budget. -/
variable {a : Table Ω} (q : J → Cut a) (p : I → ℝ) (u : ℝ) (d : J → Ω → ℝ)

def Valid (P : I → ℝ) (s : ℝ) := 0 ≤ s ∧ ∀ i, s ≤ P i

structure Feasible : Prop where
  start : Valid p u
  adapted : ∀ j, (q j).view.Adapted (d j)
  nn : ∀ j x, 0 ≤ d j x
  budget : ∀ x, ∑ j, d j x ≤ u

def S (x : Ω) := u - ∑ j, d j x

/-- Equation (7) literally, in units of the full unread likelihood. -/
def P (x : Ω) (i : I) :=
  a.T x * (p i - u) + (S u d x + ∑ j, (q j).r x * d j x)

def B (a : Table Ω) (p : I → ℝ) (v : ℝ) (x : Ω) (i : I) :=
  a.T x * (p i - v) + v

def change (v : ℝ) (x : Ω) :=
  (∑ j, (q j).loss (d j) x) - (1 - a.T x) * (u - v)

theorem bundled_valid {v : ℝ} (hv : Valid p v) (x : Ω) :
    Valid (B a p v x) v :=
  ⟨hv.1, fun i => le_add_of_nonneg_left (mul_nonneg (a.nn x) (sub_nonneg.mpr (hv.2 i)))⟩

theorem old_valid (ok : Feasible q p u d) (x : Ω) : Valid (P q p u d x) (S u d x) := by
  refine ⟨sub_nonneg.mpr (ok.budget x), fun i => ?_⟩
  exact le_add_of_nonneg_of_le (mul_nonneg (a.nn x) (sub_nonneg.mpr (ok.start.2 i)))
    (le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg ((q j).rn x) (ok.nn j x)))

theorem mass_change (v : ℝ) (x : Ω) (i : I) :
    B a p v x i = P q p u d x i + change q u d v x := by
  simp only [B, P, S, change, Cut.loss, sub_mul, one_mul, sum_sub_distrib]
  ring

theorem class_change (v t : ℝ) :
    E (a.fiber t) (change q u d v) =
    ∑ j, E (a.fiber t) ((q j).loss (d j)) -
      (1 - t) * (mass (a.fiber t) * (u - v)) := by
  unfold change
  rw [E_sub, E_sum _ (fun j => (q j).loss (d j)), a.fiber_const t ((1 - t) * (u - v))
    (f := fun x => (1 - a.T x) * (u - v)) (by intro x hx; simp only [hx])]
  ring

theorem expected_change (v : ℝ) :
    E a.w (change q u d v) =
    ∑ j, E a.w ((q j).loss (d j)) - (1 - E a.w a.T) * (u - v) := by
  have e (f : Ω → ℝ) (c : ℝ) : E a.w (fun x => f x * c) = E a.w f * c := by
    simp only [E, sum_mul, mul_assoc]
  unfold change
  rw [E_sub, E_sum _ (fun j => (q j).loss (d j)), e (fun x => 1 - a.T x),
    E_sub, E_const, a.total, one_mul]

/-- Decrease in the incoming reservation. A globally zero T requires no change. -/
def debit := if ∃ x, 0 < a.T x then ∑ j, (q j).z (d j) else 0

def reserve := u - debit q d

theorem debit_nonneg (pass : ∀ j, (q j).Pass) (ok : Feasible q p u d) :
    0 ≤ debit q d := by
  unfold debit
  split
  · rename_i ht
    exact sum_nonneg fun j _ => ((q j).estimates (pass j) ht (ok.adapted j) (ok.nn j)).1
  · exact le_rfl

/-- Total sign, including the case in which there is no positive class. -/
theorem expected_nonneg (pass : ∀ j, (q j).Pass) (ok : Feasible q p u d) :
    0 ≤ E a.w (change q u d (reserve q u d)) := by
  rw [expected_change, reserve, sub_sub_cancel, debit]
  split
  · rename_i ht
    rw [mul_sum]
    exact sub_nonneg.mpr (sum_le_sum fun j _ =>
      ((q j).estimates (pass j) ht (ok.adapted j) (ok.nn j)).2.1)
  · rw [mul_zero, sub_zero]
    apply sum_nonneg
    intro j _
    rw [(q j).mean_loss (ok.adapted j)]
    exact mul_nonneg (sub_nonneg.mpr (q j).suffix_mean) (E_nonneg a.wn (ok.nn j))

/-- Summing over all gaps gives 0 ≤ D ≤ A on each positive class. -/
theorem class_bounds (pass : ∀ j, (q j).Pass) (ok : Feasible q p u d)
    (x : Ω) (hx : 0 < a.T x) :
    let w := a.fiber (a.T x)
    let v := reserve q u d
    0 ≤ E w (change q u d v) ∧ E w (S u d) + E w (change q u d v) ≤ mass w * v := by
  have ht : ∃ y, 0 < a.T y := ⟨x, hx⟩
  have each (j : J) := ((q j).estimates (pass j) ht (ok.adapted j) (ok.nn j)).2.2 x hx
  have lo := sum_nonneg (s := univ) (fun j _ => (each j).1)
  have hi := sum_le_sum (s := univ) (fun j _ => (each j).2)
  simp only [sum_sub_distrib, ← mul_sum] at lo hi
  dsimp only
  rw [class_change, reserve, sub_sub_cancel, debit, if_pos ht]
  refine ⟨lo, ?_⟩
  unfold S
  rw [E_sub, E_const, E_sum _ d]
  linarith only [hi]

theorem reserve_bounds (pass : ∀ j, (q j).Pass) (ok : Feasible q p u d) :
    0 ≤ reserve q u d ∧ reserve q u d ≤ u := by
  refine ⟨?_, sub_le_self u (debit_nonneg q p u d pass ok)⟩
  by_cases ht : ∃ x, 0 < a.T x
  · obtain ⟨x, hx⟩ := ht
    obtain ⟨lo, hi⟩ := class_bounds q p u d pass ok x hx
    apply le_of_mul_le_mul_left _ (a.fiber_pos x)
    rw [mul_zero]
    exact (add_nonneg (E_nonneg (a.fnn _) (fun y => sub_nonneg.mpr (ok.budget y))) lo).trans hi
  · simpa only [reserve, debit, if_neg ht, sub_zero] using ok.start.1


/-! A continuation is given by its feasible survival amounts. The interface
uses operations on feasible plans. None of its fields compares device policies. -/
namespace Valid

theorem scale {M : I → ℝ} {s k : ℝ} (h : Valid M s) (hk : 0 ≤ k) :
    Valid (fun i => k * M i) (k * s) :=
  ⟨mul_nonneg hk h.1, fun i => mul_le_mul_of_nonneg_left (h.2 i) hk⟩

theorem add {M N : I → ℝ} {s t : ℝ} (h : Valid M s) (g : Valid N t) :
    Valid (fun i => M i + N i) (s + t) :=
  ⟨add_nonneg h.1 g.1, fun i => add_le_add (h.2 i) (g.2 i)⟩

theorem common {k : ℝ} (hk : 0 ≤ k) : Valid (fun _ : I => k) k := ⟨hk, fun _ => le_rfl⟩

end Valid

structure Future (I : Type) where
  plans : (I → ℝ) → ℝ → Set ℝ
  V : (I → ℝ) → ℝ → ℝ
  best : ∀ {M s}, Valid M s → IsGreatest (plans M s) (V M s)
  paid : ∀ {M s}, Valid M s → 0 ∈ plans M s
  cap : ∀ {M s y}, Valid M s → y ∈ plans M s → y ≤ s
  scalePlan : ∀ {M s y k}, Valid M s → y ∈ plans M s → 0 ≤ k →
    k * y ∈ plans (fun i => k * M i) (k * s)
  addPlan : ∀ {M N s t y z}, Valid M s → Valid N t → y ∈ plans M s → z ∈ plans N t →
    y + z ∈ plans (fun i => M i + N i) (s + t)
  payExtra : ∀ {M s t y}, Valid M s → Valid M t → s ≤ t → y ∈ plans M s → y ∈ plans M t

namespace Future

variable (F : Future I) {M N : I → ℝ} {s t k : ℝ}

def c := F.V (fun _ => 1) 1

theorem nonneg (h : Valid M s) : 0 ≤ F.V M s :=
  (F.best h).2 (F.paid h)

theorem c_nonneg : 0 ≤ F.c := F.nonneg (Valid.common zero_le_one)

theorem add (h : Valid M s) (g : Valid N t) :
    F.V M s + F.V N t ≤ F.V (fun i => M i + N i) (s + t) :=
  (F.best (h.add g)).2 (F.addPlan h g (F.best h).1 (F.best g).1)

theorem more (h : Valid M s) (g : Valid M t) (le : s ≤ t) :
    F.V M s ≤ F.V M t :=
  (F.best g).2 (F.payExtra h g le (F.best h).1)

theorem scale (h : Valid M s) (hk : 0 ≤ k) :
    F.V (fun i => k * M i) (k * s) = k * F.V M s := by
  have b := F.best (h.scale hk)
  refine le_antisymm ?_ (b.2 (F.scalePlan h (F.best h).1 hk))
  rcases hk.eq_or_lt with eq | pos
  · subst k
    simpa only [zero_mul] using F.cap (h.scale le_rfl) b.1
  have rev := F.scalePlan (h.scale hk) b.1 (inv_pos.mpr pos).le
  simp only [inv_mul_cancel_left₀ pos.ne'] at rev
  simpa only [mul_inv_cancel_left₀ pos.ne'] using
    mul_le_mul_of_nonneg_left ((F.best h).2 rev) pos.le

theorem common (hk : 0 ≤ k) : F.V (fun _ => k) k = F.c * k := by
  simpa only [c, mul_one, one_mul, mul_comm k] using F.scale (Valid.common zero_le_one) hk

/-- Weighted addition of feasible optima. The summands need not be a probability law. -/
theorem pool (w : Ω → ℝ) (U : Ω → I → ℝ) (s : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ok : ∀ x, Valid (U x) (s x)) :
    Valid (fun i => E w (fun x => U x i)) (E w s) ∧
    E w (fun x => F.V (U x) (s x)) ≤ F.V (fun i => E w (fun x => U x i)) (E w s) := by
  unfold E
  induction (univ : Finset Ω) using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨Valid.common le_rfl, F.nonneg (Valid.common le_rfl)⟩
  | @insert x xs hx ih =>
    simp only [sum_insert hx]
    have f := (ok x).scale (hw x)
    refine ⟨f.add ih.1, ?_⟩
    rw [← F.scale (ok x) (hw x)]
    exact (add_le_add le_rfl ih.2).trans (F.add f ih.1)

/-- The pooled change is affordable when it is nonnegative and fits in the
extra supply. This is a consequence of plan addition and disposal of supply. -/
theorem improve (h : Valid M s) (g : Valid N t) (hk : 0 ≤ k)
    (shift : ∀ i, N i = M i + k) (supply : s + k ≤ t) :
    F.V M s + F.c * k ≤ F.V N t := by
  have e : N = fun i => M i + k := funext shift
  subst N
  rw [← F.common hk]
  exact (F.add h (Valid.common hk)).trans (F.more (h.add (Valid.common hk)) g supply)

/-- When T is zero, old supply may be below common old mass.
There is no sign restriction on the difference of the two masses. -/
theorem zero_class {m v : ℝ} (hs : 0 ≤ s) (sm : s ≤ m) (hv : 0 ≤ v) :
    F.V (fun _ => m) s + F.c * (v - m) ≤ F.V (fun _ => v) v := by
  have hm := hs.trans sm
  have upper := F.more (M := fun _ => m) ⟨hs, fun _ => sm⟩ (Valid.common hm) sm
  rw [F.common hm] at upper
  rw [F.common hv]
  linarith only [upper]

end Future


variable (F : Future I)

def oldPay (x : Ω) := F.V (P q p u d x) (S u d x)
def newPay (a : Table Ω) (p : I → ℝ) (F : Future I) (v : ℝ) (x : Ω) :=
  F.V (B a p v x) v

theorem new_valid (pass : ∀ j, (q j).Pass) (ok : Feasible q p u d) :
    Valid p (reserve q u d) := by
  obtain ⟨lo, hi⟩ := reserve_bounds q p u d pass ok
  exact ⟨lo, fun i => hi.trans (ok.start.2 i)⟩

/-- Pool *before* improving. The old plans on a positive class can differ. -/
theorem positive_class (pass : ∀ j, (q j).Pass) (ok : Feasible q p u d)
    (x : Ω) (hx : 0 < a.T x) :
    let w := a.fiber (a.T x)
    let v := reserve q u d
    E w (oldPay q p u d F) + F.c * E w (change q u d v) ≤ E w (newPay a p F v) := by
  let w := a.fiber (a.T x)
  let v := reserve q u d
  have hw := (a.fiber_pos x).le
  have hv := bundled_valid (a := a) p (new_valid q p u d pass ok) x
  obtain ⟨valid, pool⟩ :=
    F.pool w (P q p u d) (S u d) (a.fnn _) (old_valid q p u d ok)
  obtain ⟨lo, hi⟩ := class_bounds q p u d pass ok x hx
  have shift (i : I) :
      mass w * B a p v x i =
      E w (fun y => P q p u d y i) + E w (change q u d v) := by
    have eq := a.fiber_const (a.T x) (B a p v x i)
      (f := fun y => P q p u d y i + change q u d v y) (by
        intro y hy
        dsimp only
        rw [← mass_change]
        simp only [B, hy])
    symm
    simpa only [E, mul_add, sum_add_distrib] using eq
  refine (add_le_add pool le_rfl).trans ?_
  refine (F.improve valid (hv.scale hw) lo shift hi).trans_eq ?_
  rw [F.scale hv hw]
  symm
  apply a.fiber_const
  intro y hy
  have eq : B a p v y = B a p v x := by funext i; simp only [B, hy]
  exact congrArg (fun N => F.V N v) eq

/-- Unlike the positive classes, the zero class admits a pointwise comparison. -/
theorem at_zero (ok : Feasible q p u d) (v : ℝ) (hv : 0 ≤ v) (x : Ω) (hx : a.T x = 0) :
    oldPay q p u d F x + F.c * change q u d v x ≤ newPay a p F v x := by
  let m := S u d x + ∑ j, (q j).r x * d j x
  have sm : S u d x ≤ m :=
    le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg ((q j).rn x) (ok.nn j x))
  have eq : change q u d v x = v - m := by
    simp only [m, change, hx, Cut.loss, S, sub_mul, one_mul, sum_sub_distrib]
    ring
  have om : P q p u d x = fun _ => m := by
    funext i
    simp only [P, hx, zero_mul, zero_add, m]
  have nm : B a p v x = fun _ => v := by
    funext i
    simp only [B, hx, zero_mul, zero_add]
  rw [eq, oldPay, newPay, om, nm]
  exact F.zero_class (old_valid q p u d ok x).1 sm hv

theorem zero_fiber (ok : Feasible q p u d) (v : ℝ) (hv : 0 ≤ v) :
    E (a.fiber 0) (oldPay q p u d F) + F.c * E (a.fiber 0) (change q u d v)
      ≤ E (a.fiber 0) (newPay a p F v) := by
  unfold E
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : a.T x = 0
  · rw [mul_left_comm F.c, ← mul_add]
    exact mul_le_mul_of_nonneg_left (at_zero q p u d F ok v hv x hx) (a.fnn _ _)
  · simp [Table.fiber, hx]

/-- The signed correction survives summation across all likelihood classes. -/
theorem signed_gain (pass : ∀ j, (q j).Pass) (ok : Feasible q p u d) :
    let v := reserve q u d
    E a.w (oldPay q p u d F) + F.c * E a.w (change q u d v) ≤ E a.w (newPay a p F v) := by
  dsimp only
  rw [← a.partition, ← a.partition (change q u d _), ← a.partition (newPay a p F _),
    mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  obtain ⟨x, _, rfl⟩ := mem_image.mp ht
  rcases (a.nn x).eq_or_lt with zero | pos
  · rw [← zero]
    exact zero_fiber q p u d F ok _ (reserve_bounds q p u d pass ok).1
  · exact positive_class q p u d F pass ok x pos

/-- A single feasible bundled reservation dominates the entire old policy. -/
theorem allCuts (pass : ∀ j, (q j).Pass) (ok : Feasible q p u d) :
    let v := reserve q u d
    Valid p v ∧ v ≤ u ∧ E a.w (oldPay q p u d F) ≤ E a.w (newPay a p F v) := by
  refine ⟨new_valid q p u d pass ok, (reserve_bounds q p u d pass ok).2, ?_⟩
  exact (le_add_of_nonneg_right
    (mul_nonneg F.c_nonneg (expected_nonneg q p u d pass ok))).trans
      (signed_gain q p u d F pass ok)


/-! Both policy classes use the same upper limit u at entry. This also covers
the case in which a preceding allocation can only release a fixed amount. -/
def openValues : Set ℝ := {y | ∃ v δ, v ≤ u ∧ Feasible q p v δ ∧
    y = E a.w (oldPay q p v δ F)}

def bundleValues (a : Table Ω) (p : I → ℝ) (u : ℝ) (F : Future I) : Set ℝ :=
  {y | ∃ v, v ≤ u ∧ Valid p v ∧ y = E a.w (newPay a p F v)}

theorem bundle_subset : bundleValues a p u F ⊆ openValues q p u F := by
  rintro y ⟨v, h, hv, rfl⟩
  refine ⟨v, fun _ _ => 0, h, ⟨hv, ?_, fun _ _ => le_rfl, ?_⟩, ?_⟩
  · exact fun _ => ⟨fun _ => 0, fun _ _ => rfl⟩
  · intro x
    simpa using hv.1
  · apply congrArg (E a.w)
    funext x
    have eq : P q p v (fun _ _ => 0) x = B a p v x := by
      funext i
      simp [P, B, S]
    simp [newPay, oldPay, eq, S]

/-- If every likelihood is zero, no test at any cut is necessary. -/
theorem zero_maximum (zero : ∀ x, a.T x = 0) (start : Valid p u) :
    IsGreatest (openValues q p u F) (F.c * u) ∧
    IsGreatest (bundleValues a p u F) (F.c * u) := by
  have eq (s : ℝ) (hs : 0 ≤ s) : E a.w (newPay a p F s) = F.c * s := by
    have e : newPay a p F s = fun _ => F.c * s := by
      funext x
      have bs : B a p s x = fun _ => s := by funext i; simp [B, zero]
      rw [newPay, bs, F.common hs]
    rw [e, E_const, a.total, one_mul]
  have mem : F.c * u ∈ bundleValues a p u F := ⟨u, le_rfl, start, (eq u start.1).symm⟩
  have bound : F.c * u ∈ upperBounds (openValues q p u F) := by
    rintro _ ⟨s, δ, le, ok, rfl⟩
    have gain := zero_fiber q p s δ F ok s ok.start.1
    have wf : a.fiber 0 = a.w := by funext x; simp [Table.fiber, zero]
    rw [wf, eq s ok.start.1] at gain
    have pos : 0 ≤ E a.w (change q s δ s) := by
      rw [expected_change, sub_self, mul_zero, sub_zero]
      apply sum_nonneg
      intro j _
      rw [(q j).mean_loss (ok.adapted j)]
      exact mul_nonneg (sub_nonneg.mpr (q j).suffix_mean) (E_nonneg a.wn (ok.nn j))
    exact (le_add_of_nonneg_right (mul_nonneg F.c_nonneg pos)).trans
      (gain.trans (mul_le_mul_of_nonneg_left le F.c_nonneg))
  exact ⟨⟨bundle_subset q p u F mem, bound⟩,
    ⟨mem, fun _ hb => bound (bundle_subset q p u F hb)⟩⟩

theorem cofinal (pass : ∀ j, (q j).Pass) {y : ℝ} (hy : y ∈ openValues q p u F) :
    ∃ b ∈ bundleValues a p u F, y ≤ b := by
  obtain ⟨v, δ, h, hv, rfl⟩ := hy
  obtain ⟨valid, le, gain⟩ := allCuts q p v δ F pass hv
  exact ⟨_, ⟨_, le.trans h, valid, rfl⟩, gain⟩

theorem optimum_iff (pass : ∀ j, (q j).Pass) (b : ℝ) :
    IsGreatest (openValues q p u F) b ↔ IsGreatest (bundleValues a p u F) b := by
  constructor
  · rintro ⟨mem, best⟩
    obtain ⟨z, hz, le⟩ := cofinal q p u F pass mem
    rw [le_antisymm le (best (bundle_subset q p u F hz))]
    exact ⟨hz, fun _ ha => (best (bundle_subset q p u F ha)).trans le⟩
  · rintro ⟨mem, best⟩
    refine ⟨bundle_subset q p u F mem, fun y hy => ?_⟩
    obtain ⟨z, hz, le⟩ := cofinal q p u F pass hy
    exact le.trans (best hz)


/-! Attainment. Multiplying a valid plan by 1 - ε/s removes at least ε
from every total mass, and costs at most ε survival. This yields continuity
at the boundary too, with no regularity assumption on the supplied solver. -/
namespace Future

variable {M N : I → ℝ} {s t ε : ℝ}

theorem more_mass (h : Valid M s) (g : Valid N t) (le : s ≤ t) (mn : ∀ i, M i ≤ N i) :
    F.V M s ≤ F.V N t := by
  have extra : Valid (fun i => N i - M i) 0 :=
    ⟨le_rfl, fun i => sub_nonneg.mpr (mn i)⟩
  have b := (le_add_of_nonneg_right (a := F.V M s) (F.nonneg extra)).trans (F.add h extra)
  have eq : (fun i => M i + (N i - M i)) = N := by funext i; ring
  rw [eq, add_zero] at b
  exact b.trans (F.more ⟨h.1, fun i => (h.2 i).trans (mn i)⟩ g le)

theorem perturb (h : Valid M s) (g : Valid N t) (e : 0 ≤ ε)
    (st : s - t ≤ ε) (mn : ∀ i, M i - N i ≤ ε) : F.V M s - F.V N t ≤ ε := by
  have cap := F.cap h (F.best h).1
  by_cases small : s ≤ ε
  · linarith only [small, cap, F.nonneg g]
  have hs := e.trans_lt (lt_of_not_ge small)
  have r : 0 ≤ ε / s := div_nonneg e hs.le
  have k : 0 ≤ 1 - ε / s := sub_nonneg.mpr ((div_le_iff hs).mpr (by
    rw [one_mul]; exact (lt_of_not_ge small).le))
  have eq := div_mul_cancel₀ ε hs.ne'
  have close := F.more_mass (h.scale k) g (by linarith only [eq, st])
    (fun i => by linarith only [eq, mn i, mul_le_mul_of_nonneg_left (h.2 i) r])
  rw [F.scale h k] at close
  linarith only [close, eq, mul_le_mul_of_nonneg_left cap r]

end Future

def bundled (a : Table Ω) (p : I → ℝ) (F : Future I) (v : ℝ) :=
  E a.w (newPay a p F v)

theorem bundle_bound (a : Table Ω) {v z : ℝ} (hv : Valid p v) (hz : Valid p z) :
    bundled a p F v - bundled a p F z ≤ |v - z| * (1 + E a.w a.T) := by
  have point (x : Ω) :
      newPay a p F v x - newPay a p F z x ≤ |v - z| * (1 + a.T x) := by
    have h := mul_nonneg (abs_nonneg (v - z)) (a.nn x)
    have sl := le_abs_self (v - z)
    refine F.perturb (bundled_valid p hv x) (bundled_valid p hz x)
      (by linarith only [h, abs_nonneg (v - z)]) (by linarith only [h, sl]) ?_
    intro i
    unfold B
    linarith only [sl, mul_le_mul_of_nonneg_left (neg_le_abs (v-z)) (a.nn x)]
  unfold bundled
  rw [← E_sub]
  refine (E_mono a.wn point).trans_eq ?_
  calc
    _ = |v - z| * (mass a.w + E a.w a.T) := by
      unfold E mass
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [a.total]

theorem continuous_bundle (a : Table Ω) (start : Valid p u) :
    ContinuousOn (bundled a p F) (Set.Icc 0 u) := by
  have valid (v) (h : v ∈ Set.Icc 0 u) : Valid p v :=
    ⟨h.1, fun i => h.2.trans (start.2 i)⟩
  have pos := add_pos_of_pos_of_nonneg zero_lt_one (E_nonneg a.wn a.nn)
  rw [Metric.continuousOn_iff]
  intro z hz ε he
  refine ⟨ε / (1 + E a.w a.T), div_pos he pos, ?_⟩
  intro v hv near
  rw [Real.dist_eq, lt_div_iff pos] at near
  rw [Real.dist_eq, abs_lt]
  have vz := bundle_bound p F a (valid v hv) (valid z hz)
  have zv := bundle_bound p F a (valid z hz) (valid v hv)
  rw [abs_sub_comm z v] at zv
  exact ⟨by linarith only [zv, near], vz.trans_lt near⟩

/-- Equality of attained optima. The same statement works with no available gaps. -/
theorem same_maximum (pass : ∀ j, (q j).Pass) (start : Valid p u) :
    ∃ b, IsGreatest (openValues q p u F) b ∧ IsGreatest (bundleValues a p u F) b := by
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr start.1)
    (continuous_bundle p u F a start)
  have best : IsGreatest (bundleValues a p u F) (bundled a p F v) := by
    refine ⟨⟨v, hv.2, ⟨hv.1, fun i => hv.2.trans (start.2 i)⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, le, ok, rfl⟩
    exact hmax (show z ∈ Set.Icc 0 u from ⟨ok.1, le⟩)
  exact ⟨_, (optimum_iff q p u F pass _).mpr best, best⟩

theorem same_price (pass : ∀ j, (q j).Pass) (start : Valid p u) (base : ℝ) :
    ∃ price, IsLeast ((fun y => base - y) '' openValues q p u F) price ∧
      IsLeast ((fun y => base - y) '' bundleValues a p u F) price := by
  obtain ⟨b, ho, hb⟩ := same_maximum q p u F pass start
  have dual {s : Set ℝ} (h : IsGreatest s b) :
      IsLeast ((fun y => base - y) '' s) (base - b) := by
    refine ⟨⟨b, h.1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact sub_le_sub_left (h.2 hy) base
  exact ⟨_, dual ho, dual hb⟩


/-! A real continuation for two inputs and any finite final alphabet.
Each output can keep at most the smaller demand; supply caps their sum.
The interface permits unnormalised nonnegative rows. We check normalisation
separately for the example. -/

namespace LastBlock

variable {Y : Type} [Fintype Y] (f g : Y → ℝ)

def overlap (M : Bool → ℝ) := ∑ y, min (M false * f y) (M true * g y)

theorem superadd (M N : Bool → ℝ) :
    overlap f g M + overlap f g N ≤ overlap f g (fun i => M i + N i) := by
  unfold overlap
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  simp only [add_mul]
  exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    (add_le_add (min_le_right _ _) (min_le_right _ _))

theorem scaled (M : Bool → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    k * overlap f g M ≤ overlap f g (fun i => k * M i) := by
  unfold overlap
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  simp only [mul_assoc]
  exact le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) hk)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hk)

def solver (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) : Future Bool where
  plans M s := {z | z ≤ s ∧ z ≤ overlap f g M ∧ 0 ≤ z}
  V M s := min s (overlap f g M)
  best := by
    intro M s h
    have pos : 0 ≤ overlap f g M := sum_nonneg fun y _ =>
      le_min (mul_nonneg (h.1.trans (h.2 false)) (hf y))
        (mul_nonneg (h.1.trans (h.2 true)) (hg y))
    exact ⟨⟨min_le_left _ _, min_le_right _ _, le_min h.1 pos⟩,
      fun _ hz => le_min hz.1 hz.2.1⟩
  paid := by
    intro M s h
    exact ⟨h.1, sum_nonneg (fun y _ =>
      le_min (mul_nonneg (h.1.trans (h.2 false)) (hf y))
        (mul_nonneg (h.1.trans (h.2 true)) (hg y))), le_rfl⟩
  cap := fun _ h => h.1
  scalePlan := by
    intro M s y k _ h hk
    exact ⟨mul_le_mul_of_nonneg_left h.1 hk,
      (mul_le_mul_of_nonneg_left h.2.1 hk).trans (scaled f g M hk), mul_nonneg hk h.2.2⟩
  addPlan := by
    intro M N s t y z _ _ a b
    exact ⟨add_le_add a.1 b.1, (add_le_add a.2.1 b.2.1).trans (superadd f g M N),
      add_nonneg a.2.2 b.2.2⟩
  payExtra := fun _ _ le h => ⟨h.1.trans le, h.2⟩

end LastBlock

/-! A sharper failed weakening. Even preserving the first mixed moment
and the budget does not permit d to look at the suffix. -/

namespace Moment

abbrev Three := Option Bool
def tri (x y z : ℝ) : Three → ℝ
  | none => x
  | some false => y
  | some true => z

def w := tri (10/16) (5/16) (1/16)
def r := tri 0 2 6
def read := tri (1/10) (1/5) 0

theorem average (f : Three → ℝ) :
    E w f = (10 * f none + 5 * f (some false) + f (some true)) / 16 := by
  simp only [E, Fintype.sum_option, Fintype.sum_bool, w, tri]
  ring

theorem norm_w : mass w = 1 := by
  norm_num [mass, w, tri, Fintype.sum_option, Fintype.sum_bool]

theorem norm_r : E w r = 1 := by rw [average]; norm_num [r, tri]

def table : Table Three where
  w := w
  pos := by rintro (_ | (_ | _)) <;> norm_num [w, tri]
  total := norm_w
  T := r
  nn := by rintro (_ | (_ | _)) <;> norm_num [r, tri]

def cut : Cut table where
  L _ := 1
  r := r
  view := {
    X := Unit
    Y := Three
    e := ⟨Prod.snd, fun x => ((), x), fun _ => rfl, fun _ => rfl⟩
    left := fun _ => 1
    right := w
    l := fun _ => 1
    s := r
    left_sum := by simp [mass]
    right_sum := norm_w
    weights := fun _ _ => (one_mul _).symm
    prefix_eq := fun _ _ => rfl
    suffix_eq := fun _ _ => rfl
  }
  Ln _ := zero_le_one
  rn := table.nn
  factor _ := (one_mul _).symm
  prefix_mean := by rw [E_const, table.total, one_mul]
  suffix_mean := norm_r.le
  R := 6
  bound := by rintro (_ | (_ | _)) <;> norm_num [r, tri]

theorem passes : cut.Pass := by
  refine Or.inr (Or.inr ⟨⟨1, zero_lt_one, fun _ _ => rfl⟩, ?_⟩)
  have e : cut.η = 1 := by
    change E w (fun _ => 1) = 1
    rw [E_const, norm_w, one_mul]
  have n : cut.ν = 1 := norm_r
  rw [e, n, sub_self, mul_zero, mul_zero]

def inputs (i : Bool) : ℝ := if i then 2 else 1
def cuts (_ : Unit) := cut
def schedule (_ : Unit) := read
def f := tri (7/10) (2/10) (1/10)
def g := tri (1/10) (1/10) (8/10)
def last : Future Bool := LastBlock.solver f g
  (by rintro (_ | (_ | _)) <;> norm_num [f, tri])
  (by rintro (_ | (_ | _)) <;> norm_num [g, tri])

theorem rows : mass f = 1 ∧ mass g = 1 := by
  norm_num [mass, f, g, tri, Fintype.sum_option, Fintype.sum_bool]

theorem budget : Valid inputs 1 ∧ (∀ j x, 0 ≤ schedule j x) ∧
    ∀ x, ∑ j, schedule j x ≤ 1 := by
  refine ⟨⟨zero_le_one, ?_⟩, ?_, ?_⟩
  · intro i; cases i <;> norm_num [inputs]
  · rintro _ (_ | (_ | _)) <;> norm_num [schedule, read, tri]
  · rintro (_ | (_ | _)) <;> norm_num [schedule, read, tri]

theorem mixed_moment : E w (fun x => r x * read x) = E w read := by
  rw [average, average]
  norm_num [r, read, tri]

theorem conservation (i : Bool) :
    E table.w (fun x => P cuts inputs 1 schedule x i) = inputs i := by
  change E w _ = _
  rw [average]
  cases i <;> norm_num [P, S, table, inputs, cuts, cut, schedule, r, read, tri]

theorem anticipates : ¬cut.view.Adapted read := by
  rintro ⟨δ, h⟩
  have eq : read none = read (some true) := (h () none).trans (h () (some true)).symm
  norm_num [read, tri] at eq

theorem old_score : E table.w (oldPay cuts inputs 1 schedule last) = 71/160 := by
  change E w _ = _
  rw [average]
  norm_num [oldPay, P, S, inputs, table, cuts, cut, schedule, r, read,
    last, LastBlock.solver, LastBlock.overlap, f, g, tri, Fintype.sum_option,
    Fintype.sum_bool, min_def]


theorem cap_pair (M : Bool → ℝ) (s : ℝ) :
    last.V M s ≤ M true * (1/10) + M false * (2/10) + M false * (1/10) ∧
    last.V M s ≤ M true * (1/10) + M true * (1/10) + M false * (1/10) ∧
    last.V M s ≤ s := by
  change min s (LastBlock.overlap f g M) ≤ _ ∧
    min s (LastBlock.overlap f g M) ≤ _ ∧ min s (LastBlock.overlap f g M) ≤ s
  simp only [LastBlock.overlap, f, g, Fintype.sum_option, Fintype.sum_bool, tri]
  have a := min_le_right (M false * (7/10)) (M true * (1/10))
  have b := min_le_left (M false * (1/10)) (M true * (8/10))
  refine ⟨(min_le_right _ _).trans ?_, (min_le_right _ _).trans ?_, min_le_left _ _⟩
  · linarith only [a, b, min_le_left (M false * (2/10)) (M true * (1/10))]
  · linarith only [a, b, min_le_right (M false * (2/10)) (M true * (1/10))]

theorem bundle_upper (v : ℝ) (h : v ≤ 1) : bundled table inputs last v ≤ 7/16 := by
  have lo := (cap_pair (B table inputs v none) v).2.1
  have mid := (cap_pair (B table inputs v (some false)) v).1
  have hi := (cap_pair (B table inputs v (some true)) v).2.2
  change E w _ ≤ _
  rw [average]
  simp only [newPay, B, table, inputs, r, tri, Bool.false_eq_true, if_false, if_true]
    at lo mid hi ⊢
  linarith only [lo, mid, hi, h]

theorem attained : bundled table inputs last 1 = 7/16 := by
  change E w _ = _
  rw [average]
  norm_num [newPay, B, inputs, table, r, last, LastBlock.solver, LastBlock.overlap,
    f, g, tri, Fintype.sum_option, Fintype.sum_bool, min_def]

theorem mixed_moment_insufficient :
    cut.Pass ∧ ¬cut.view.Adapted read ∧ E w (fun x => r x * read x) = E w read ∧
    IsGreatest (bundleValues table inputs 1 last) (7/16) ∧
    7/16 < E table.w (oldPay cuts inputs 1 schedule last) := by
  refine ⟨passes, anticipates, mixed_moment, ⟨⟨1, le_rfl, budget.1, attained.symm⟩, ?_⟩, ?_⟩
  · rintro _ ⟨v, le, _, rfl⟩
    exact bundle_upper v le
  · rw [old_score]; norm_num

/-- The genuine optimum with the gap is also 7/16. The larger number belongs
only to the invalid, anticipating rule, despite conservation on both inputs. -/
theorem comparison :
    IsGreatest (openValues cuts inputs 1 last) (7/16) ∧
    ¬Feasible cuts inputs 1 schedule ∧
    (∀ i, E table.w (fun x => P cuts inputs 1 schedule x i) = inputs i) ∧
    E table.w (oldPay cuts inputs 1 schedule last) = 71/160 := by
  exact ⟨(optimum_iff cuts inputs 1 last (fun _ => passes) _).mpr
    mixed_moment_insufficient.2.2.2.1, fun h => anticipates (h.adapted ()),
    conservation, old_score⟩

end Moment

end AllCuts

#print axioms AllCuts.rectangle
#print axioms AllCuts.Cut.same_mean
#print axioms AllCuts.coefficients
#print axioms AllCuts.Cut.estimates
#print axioms AllCuts.reserve_bounds
#print axioms AllCuts.expected_nonneg
#print axioms AllCuts.Future.pool
#print axioms AllCuts.positive_class
#print axioms AllCuts.zero_fiber
#print axioms AllCuts.signed_gain
#print axioms AllCuts.allCuts
#print axioms AllCuts.optimum_iff
#print axioms AllCuts.same_maximum
#print axioms AllCuts.same_price
#print axioms AllCuts.zero_maximum
#print axioms AllCuts.futureLeak
#print axioms AllCuts.Moment.mixed_moment_insufficient
#print axioms AllCuts.Moment.comparison
