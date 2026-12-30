import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Price space, §§3.5–3.6

A purchase is counted before its reply. All expectations use fair masses.
The extra bilinear term in the letter inequality cancels by the zero first
moment. This gives a direct proof for arbitrary finite experiments.
-/

noncomputable section
open scoped BigOperators
namespace PriceDelay

def update (x y : ℝ) : ℝ := (x + y) / (1 + x*y)

def term (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 + x*y) * f (update x y)

theorem zero_predictive (f : ℝ → ℝ) {x y : ℝ} (h : 1 + x*y = 0) :
    term f x y = 0 := by rw [term, h, zero_mul]

/-- The item has replies -u and w, where u and w are positive magnitudes. -/
def avg (u w : ℝ) (g : ℝ → ℝ) : ℝ :=
  w / (u+w) * g (-u) + u / (u+w) * g w

def price (f : ℝ → ℝ) (u w : ℝ) : ℝ := avg u w f
def drift (f : ℝ → ℝ) (x u w : ℝ) : ℝ := avg u w (term f x) - f x
def gap (f : ℝ → ℝ) (c x u w : ℝ) : ℝ :=
  (1 + c*x) * price f u w - drift f x u w

theorem at_root (f : ℝ → ℝ) (hf : f 0 = 0) (c u w : ℝ) :
    gap f c 0 u w = 0 := by
  simp [gap, price, drift, avg, term, update, hf]

def a : ℝ := 1/2
def b : ℝ := 4/5

/-! ## §3.5. A genuine interval of billing priors -/

namespace Prior

def potential (x : ℝ) : ℝ := |x| + 4/3 * max (x-a) 0
def knot (x : ℝ) : Prop := x = -1 ∨ x = 0 ∨ x = a ∨ x = 1
def feasible (c : ℝ) : Prop :=
  |c| ≤ 1 ∧ ∀ x, knot x → ∀ w, w = a ∨ w = 1 → 0 ≤ gap potential c x 1 w

theorem data_at_half :
    price potential 1 a = 2/3 ∧ price potential 1 1 = 4/3 ∧
    drift potential a 1 a = 2/3 ∧ drift potential a 1 1 = 1 := by
  norm_num [price, drift, avg, term, update, potential, a, abs_eq_max_neg, max_def]

theorem half_gaps (c : ℝ) :
    gap potential c a 1 a = c/3 ∧ gap potential c a 1 1 = (1+2*c)/3 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := data_at_half
  unfold gap
  rw [h₁,h₂,h₃,h₄,a]
  constructor <;> ring

theorem pole_gaps (c : ℝ) :
    gap potential c (-1) 1 a = (1-c)*(2/3) ∧
    gap potential c (-1) 1 1 = (1-c)*(4/3) ∧
    gap potential c 1 1 a = (1+c)*(2/3) ∧
    gap potential c 1 1 1 = (1+c)*(4/3) := by
  norm_num [gap, price, drift, avg, term, update, potential, a, abs_eq_max_neg, max_def]
  repeat' constructor

theorem interval (c : ℝ) : feasible c ↔ 0 ≤ c ∧ c ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := half_gaps c
  obtain ⟨h₃,h₄,h₅,h₆⟩ := pole_gaps c
  constructor
  · rintro ⟨hc,h⟩
    exact ⟨by linarith [h a (.inr (.inr (.inl rfl))) a (.inl rfl)], (abs_le.mp hc).2⟩
  · rintro ⟨hl,hr⟩
    refine ⟨abs_le.mpr ⟨by linarith,hr⟩, ?_⟩
    intro x hx w hw
    rcases hx with rfl | rfl | rfl | rfl
    · rcases hw with rfl | rfl <;> linarith
    · rw [at_root potential (by norm_num [potential, a, max_def])]
    · rcases hw with rfl | rfl <;> linarith
    · rcases hw with rfl | rfl <;> linarith

theorem endpoint_and_interior :
    gap potential 0 a 1 a = 0 ∧ 0 < gap potential 0 a 1 1 ∧
    ∀ c : ℝ, 0 < c → c < 1 →
      ∀ x, knot x → x ≠ 0 → ∀ w, w = a ∨ w = 1 → 0 < gap potential c x 1 w := by
  refine ⟨by rw [(half_gaps 0).1]; norm_num, by rw [(half_gaps 0).2]; norm_num, ?_⟩
  intro c hl hr x hx hn w hw
  obtain ⟨h₁,h₂⟩ := half_gaps c
  obtain ⟨h₃,h₄,h₅,h₆⟩ := pole_gaps c
  rcases hx with rfl | rfl | rfl | rfl
  · rcases hw with rfl | rfl <;> linarith
  · exact (hn rfl).elim
  · rcases hw with rfl | rfl <;> linarith
  · rcases hw with rfl | rfl <;> linarith

end Prior

/-! ## A general criterion for excluding immediate repetitions -/

/-- For zero-mean replies the correction k*x*y costs nothing in expectation. -/
def residual (f : ℝ → ℝ) (k x y : ℝ) : ℝ :=
  f x + f y + k*x*y - term f x y

theorem residual_symm (f : ℝ → ℝ) (k x y : ℝ) :
    residual f k x y = residual f k y x := by
  unfold residual term update
  rw [add_comm x y, mul_comm x y]
  ring

variable {ι : Type*} [Fintype ι]

/-- The fair mass and posterior coordinates in §1.1. Null letters are allowed. -/
structure Experiment (ι : Type*) [Fintype ι] where
  mass : ι → ℝ
  reply : ι → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  unit : ∀ i, |reply i| ≤ 1
  total : ∑ i, mass i = 1
  mean : ∑ i, mass i * reply i = 0

def tariff (f : ℝ → ℝ) (e : Experiment ι) : ℝ :=
  ∑ i, e.mass i * f (e.reply i)

def gain (f : ℝ → ℝ) (e : Experiment ι) (x : ℝ) : ℝ :=
  (∑ i, e.mass i * term f x (e.reply i)) - f x

theorem gap_sum (f : ℝ → ℝ) (e : Experiment ι) (k x : ℝ) :
    tariff f e - gain f e x = ∑ i, e.mass i * residual f k x (e.reply i) := by
  have h (i : ι) :
      e.mass i * residual f k x (e.reply i) =
      f x * e.mass i + e.mass i * f (e.reply i) + k*x * (e.mass i * e.reply i)
        - e.mass i * term f x (e.reply i) := by unfold residual; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, e.total, e.mean]
  unfold tariff gain
  ring

theorem strict_of_diagonal {f : ℝ → ℝ} {k : ℝ}
    (hn : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → 0 ≤ residual f k x y)
    (hd : ∀ x : ℝ, |x| ≤ 1 → x ≠ 0 → 0 < residual f k x x)
    (e : Experiment ι) (i : ι) (hm : 0 < e.mass i) (hx : e.reply i ≠ 0) :
    gain f e (e.reply i) < tariff f e := by
  rw [← sub_pos, gap_sum f e k]
  exact Finset.sum_pos'
    (fun j _ => mul_nonneg (e.nonneg j) (hn _ _ (e.unit i) (e.unit j)))
    ⟨i, Finset.mem_univ _, mul_pos hm (hd _ (e.unit i) hx)⟩

/-- A chord with positive weights. A knot may use itself as both ends. -/
def splitAt (f : ℝ → ℝ) (grid : ℝ → Prop) (x : ℝ) : Prop :=
  ∃ l r p q : ℝ, grid l ∧ grid r ∧ 0 < p ∧ 0 < q ∧ p+q = 1 ∧
    x = p*l + q*r ∧ f x = p*f l + q*f r

/-- Separate concavity along the affine pieces suffices. On the diagonal
the very same split is used twice, so a positive corner survives. -/
theorem extend_grid {f : ℝ → ℝ} {grid : ℝ → Prop} {k : ℝ}
    (domain : ∀ z, grid z → |z| ≤ 1)
    (split : ∀ z, |z| ≤ 1 → splitAt f grid z)
    (chord : ∀ x y l r p q : ℝ, |x| ≤ 1 → |y| ≤ 1 → |l| ≤ 1 → |r| ≤ 1 →
      0 < p → 0 < q → p+q = 1 → x = p*l + q*r → f x = p*f l + q*f r →
      p * residual f k l y + q * residual f k r y ≤ residual f k x y)
    (corners : ∀ x y, grid x → grid y → 0 ≤ residual f k x y)
    (diagonal : ∀ x, grid x → x ≠ 0 → 0 < residual f k x x) :
    (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → 0 ≤ residual f k x y) ∧
    (∀ x : ℝ, |x| ≤ 1 → x ≠ 0 → 0 < residual f k x x) := by
  have row (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
      (h : ∀ z, grid z → 0 ≤ residual f k z y) : 0 ≤ residual f k x y := by
    obtain ⟨l,r,p,q,hl,hr,hp,hq,hs,he,ha⟩ := split x hx
    exact le_trans (add_nonneg (mul_nonneg hp.le (h l hl)) (mul_nonneg hq.le (h r hr)))
      (chord x y l r p q hx hy (domain l hl) (domain r hr) hp hq hs he ha)
  have all (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : 0 ≤ residual f k x y := by
    apply row x y hx hy
    intro z hz
    rw [residual_symm]
    exact row y z hy (domain z hz) (fun t ht => corners t z ht hz)
  refine ⟨all, ?_⟩
  intro x hx hne
  obtain ⟨l,r,p,q,hl,hr,hp,hq,hs,he,ha⟩ := split x hx
  have step (y : ℝ) (hy : |y| ≤ 1) :=
    chord x y l r p q hx hy (domain l hl) (domain r hr) hp hq hs he ha
  refine lt_of_lt_of_le ?_ (step x hx)
  by_cases h : l = 0
  · have hr0 : r ≠ 0 := by
      intro e
      apply hne
      simpa [h,e] using he
    have pos : 0 < residual f k r x := by
      rw [residual_symm]
      exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos
        (mul_nonneg hp.le (corners l r hl hr)) (mul_pos hq (diagonal r hr hr0)))
        (step r (domain r hr))
    exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (all l x (domain l hl) hx))
      (mul_pos hq pos)
  · have pos : 0 < residual f k l x := by
      rw [residual_symm]
      exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg
        (mul_pos hp (diagonal l hl h)) (mul_nonneg hq.le (corners r l hr hl)))
        (step l (domain l hl))
    exact add_pos_of_pos_of_nonneg (mul_pos hp pos)
      (mul_nonneg hq.le (all r x (domain r hr) hx))

/-! ## §3.6. The perspective, including its zero-mass boundary -/

def phi (x : ℝ) : ℝ :=
  |x| + 50/27 * max (|x|-a) 0 + 50/9 * max (|x|-b) 0

theorem even_phi (x : ℝ) : phi (-x) = phi x := by simp [phi]
theorem phi_zero : phi 0 = 0 := by norm_num [phi, a, b, max_def]

def hinge (t z d : ℝ) : ℝ := max (|z| - t*d) 0
def homogeneous (z d : ℝ) : ℝ := |z| + 50/27 * hinge a z d + 50/9 * hinge b z d

theorem predictive_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x+y| ≤ 1+x*y := by
  obtain ⟨xl,xr⟩ := abs_le.mp hx
  obtain ⟨yl,yr⟩ := abs_le.mp hy
  apply abs_le.mpr
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr yl)]
  · linarith only [mul_nonneg (sub_nonneg.mpr xr) (sub_nonneg.mpr yr)]

theorem perspective {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    term phi x y = homogeneous (x+y) (1+x*y) := by
  have h := predictive_bound hx hy
  have hd := (abs_nonneg _).trans h
  rcases hd.eq_or_lt with he | hp
  · have hz : x+y = 0 := abs_nonpos_iff.mp (h.trans_eq he.symm)
    rw [zero_predictive phi he.symm, hz, ← he]
    simp [homogeneous, hinge]
  · have scale : (1+x*y) * |update x y| = |x+y| := by
      rw [← abs_of_pos hp, ← abs_mul, update, mul_div_cancel₀ _ hp.ne']
    have hh (t : ℝ) : (1+x*y) * max (|update x y| - t) 0 = hinge t (x+y) (1+x*y) := by
      rw [mul_max_of_nonneg _ _ hp.le, mul_sub, scale, mul_zero, mul_comm (1+x*y) t]
      rfl
    rw [term, phi, mul_add, mul_add, scale, mul_left_comm (1+x*y) (50/27), hh,
      mul_left_comm (1+x*y) (50/9), hh]
    rfl

theorem homogeneous_chord {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (u v d e : ℝ) :
    homogeneous (p*u + q*v) (p*d + q*e) ≤
      p * homogeneous u d + q * homogeneous v e := by
  have ha : |p*u+q*v| ≤ p*|u| + q*|v| := by
    simpa only [abs_mul, abs_of_nonneg hp, abs_of_nonneg hq] using abs_add (p*u) (q*v)
  have hh (t : ℝ) :
      hinge t (p*u + q*v) (p*d + q*e) ≤ p * hinge t u d + q * hinge t v e := by
    apply max_le
    · have hl : |u| - t*d ≤ hinge t u d := le_max_left _ _
      have hr : |v| - t*e ≤ hinge t v e := le_max_left _ _
      linarith only [ha, mul_le_mul_of_nonneg_left hl hp, mul_le_mul_of_nonneg_left hr hq]
    · exact add_nonneg (mul_nonneg hp (le_max_right _ _)) (mul_nonneg hq (le_max_right _ _))
  unfold homogeneous
  linarith only [ha, hh a, hh b]

theorem residual_chord (k x y l r p q : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hl : |l| ≤ 1) (hr : |r| ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hs : p+q = 1) (he : x = p*l + q*r) (ha : phi x = p*phi l + q*phi r) :
    p * residual phi k l y + q * residual phi k r y ≤ residual phi k x y := by
  have ht : term phi x y ≤ p * term phi l y + q * term phi r y := by
    have hz : x+y = p*(l+y) + q*(r+y) := by rw [he]; linarith only [congrArg (· * y) hs]
    have hd : 1+x*y = p*(1+l*y) + q*(1+r*y) := by rw [he]; linarith only [hs]
    rw [perspective hx hy, perspective hl hy, perspective hr hy, hz, hd]
    exact homogeneous_chord hp.le hq.le _ _ _ _
  unfold residual
  rw [ha, he]
  rw [he] at ht
  linarith only [ht, congrArg (· * phi y) hs]

/-! ## The actual knots and the interpolation witnesses -/

inductive Radius where
  | A | B | pole
  deriving DecidableEq

open Radius

def rad : Radius → ℝ
  | A => a
  | B => b
  | pole => 1

def grid (x : ℝ) : Prop := x = 0 ∨ ∃ i, x = rad i ∨ x = -rad i

theorem radius_bounds (i : Radius) : 0 < rad i ∧ rad i ≤ 1 := by
  cases i <;> norm_num [rad, a, b]

theorem grid_domain (x : ℝ) (hx : grid x) : |x| ≤ 1 := by
  rcases hx with rfl | ⟨i, rfl | rfl⟩
  · norm_num
  · exact (abs_of_pos (radius_bounds i).1).trans_le (radius_bounds i).2
  · rw [abs_neg, abs_of_pos (radius_bounds i).1]
    exact (radius_bounds i).2

theorem knot_split (x : ℝ) (hx : grid x) : splitAt phi grid x := by
  refine ⟨x,x,1/2,1/2,hx,hx,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;> ring

theorem positive_split (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : splitAt phi grid x := by
  have h0 : grid 0 := .inl rfl
  have ha : grid a := .inr ⟨A,.inl rfl⟩
  have hb : grid b := .inr ⟨B,.inl rfl⟩
  have h1 : grid 1 := .inr ⟨pole,.inl rfl⟩
  have f₀ := phi_zero
  have f₁ : phi a = 1/2 := by norm_num [phi, a, b, abs_eq_max_neg, max_def]
  have f₂ : phi b = 61/45 := by norm_num [phi, a, b, abs_eq_max_neg, max_def]
  have f₃ : phi 1 = 82/27 := by norm_num [phi, a, b, max_def]
  have hab : a < b := by norm_num [a,b]
  rcases hx.eq_or_lt with rfl | hx0
  · exact knot_split _ h0
  rcases lt_trichotomy x a with h | rfl | h
  · refine ⟨0,a,1-2*x,2*x,h0,ha,?_,?_,?_,?_,?_⟩
    · unfold a at h; linarith
    · linarith
    · ring
    · unfold a; ring
    · rw [f₀,f₁,phi,abs_of_pos hx0,max_eq_right (sub_nonpos.mpr h.le),
        max_eq_right (sub_nonpos.mpr (h.trans hab).le)]
      ring
  · exact knot_split _ ha
  rcases lt_trichotomy x b with k | rfl | k
  · refine ⟨a,b,(8-10*x)/3,(10*x-5)/3,ha,hb,?_,?_,?_,?_,?_⟩
    · unfold b at k; linarith
    · unfold a at h; linarith
    · ring
    · unfold a b; ring
    · rw [f₁,f₂,phi,abs_of_pos hx0,max_eq_left (sub_nonneg.mpr h.le),
        max_eq_right (sub_nonpos.mpr k.le), a]
      ring
  · exact knot_split _ hb
  rcases hx'.eq_or_lt with rfl | hx1
  · exact knot_split _ h1
  refine ⟨b,1,5-5*x,5*x-4,hb,h1,?_,?_,?_,?_,?_⟩
  · linarith
  · unfold b at k; linarith
  · ring
  · unfold b; ring
  · rw [f₂,f₃,phi,abs_of_pos hx0,max_eq_left (sub_nonneg.mpr h.le),
      max_eq_left (sub_nonneg.mpr k.le),a,b]
    ring

theorem reflect_grid {x : ℝ} (hx : grid x) : grid (-x) := by
  rcases hx with rfl | ⟨i, rfl | rfl⟩
  · exact .inl neg_zero
  · exact .inr ⟨i,.inr rfl⟩
  · exact .inr ⟨i,.inl (neg_neg _)⟩

theorem split_phi (x : ℝ) (hx : |x| ≤ 1) : splitAt phi grid x := by
  rcases le_total 0 x with h | h
  · exact positive_split x h (abs_le.mp hx).2
  obtain ⟨l,r,p,q,hl,hr,hp,hq,hs,he,ha⟩ :=
    positive_split (-x) (neg_nonneg.mpr h) (by linarith [(abs_le.mp hx).1])
  refine ⟨-l,-r,p,q,reflect_grid hl,reflect_grid hr,hp,hq,hs,?_,?_⟩
  · linarith only [he]
  · rw [even_phi,even_phi,← ha,even_phi]

/-! ## Letter arithmetic on the grid

Each ordered pair gives the corrected residual for a negative and a
positive reply, respectively. No table entry is assumed.
-/

def letters : Radius → Radius → ℝ × ℝ
  | A, A => (1/36, 5/18)
  | A, B => (0, 0)
  | A, pole => (2/27, 25/27)
  | B, A => (0, 0)
  | B, B => (2/9, 5/9)
  | B, pole => (91/135, 55/27)
  | pole, A => (2/27, 25/27)
  | pole, B => (91/135, 55/27)
  | pole, pole => (59/27, 35/9)

theorem reflect_term (x y : ℝ) : term phi (-x) (-y) = term phi x y := by
  rw [term, term, update, update, neg_mul_neg, ← neg_add, neg_div, even_phi]

theorem reflect_residual (x y : ℝ) :
    residual phi (35/9) (-x) (-y) = residual phi (35/9) x y := by
  rw [residual, residual, even_phi x, even_phi y, reflect_term]
  ring

set_option maxHeartbeats 1400000 in
theorem letter_values (i j : Radius) :
    residual phi (35/9) (rad i) (-rad j) = (letters i j).1 ∧
    residual phi (35/9) (rad i) (rad j) = (letters i j).2 := by
  cases i <;> cases j <;>
    norm_num [letters, residual, term, update, rad, phi, a, b, abs_eq_max_neg, max_def]

theorem corrected_zero (x : ℝ) : residual phi (35/9) 0 x = 0 := by
  simp [residual, phi_zero, term, update]

theorem corner_nonneg (x y : ℝ) (hx : grid x) (hy : grid y) :
    0 ≤ residual phi (35/9) x y := by
  have tab (i j : Radius) : 0 ≤ (letters i j).1 ∧ 0 ≤ (letters i j).2 := by
    cases i <;> cases j <;> norm_num [letters]
  rcases hx with rfl | ⟨i,hi⟩
  · exact (corrected_zero y).symm.le
  rcases hy with rfl | ⟨j,hj⟩
  · rw [residual_symm, corrected_zero]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rw [(letter_values i j).2]; exact (tab i j).2
  · rw [(letter_values i j).1]; exact (tab i j).1
  · rw [← reflect_residual, neg_neg, (letter_values i j).1]; exact (tab i j).1
  · rw [reflect_residual, (letter_values i j).2]; exact (tab i j).2

theorem corner_strict (x : ℝ) (hx : grid x) (hne : x ≠ 0) :
    0 < residual phi (35/9) x x := by
  rcases hx with rfl | ⟨i,hi⟩
  · exact (hne rfl).elim
  have pos : 0 < (letters i i).2 := by cases i <;> norm_num [letters]
  rcases hi with rfl | rfl
  · rw [(letter_values i i).2]; exact pos
  · rw [reflect_residual, (letter_values i i).2]; exact pos

theorem certificate :
    (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → 0 ≤ residual phi (35/9) x y) ∧
    (∀ x : ℝ, |x| ≤ 1 → x ≠ 0 → 0 < residual phi (35/9) x x) :=
  extend_grid grid_domain split_phi (residual_chord (35/9)) corner_nonneg corner_strict

theorem all_experiments (e : Experiment ι) (x : ℝ) (hx : |x| ≤ 1) :
    gain phi e x ≤ tariff phi e := by
  rw [← sub_nonneg, gap_sum phi e (35/9)]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (e.nonneg i) (certificate.1 _ _ hx (e.unit i))

theorem no_immediate_repeat (e : Experiment ι) (i : ι)
    (hm : 0 < e.mass i) (hn : e.reply i ≠ 0) :
    gain phi e (e.reply i) < tariff phi e :=
  strict_of_diagonal certificate.1 certificate.2 e i hm hn

/-! ## From letters to the nine actual items -/

structure Item where
  left : Radius
  right : Radius
  deriving DecidableEq

def sym (i : Radius) : Item := ⟨i,i⟩
def flip (i : Item) : Item := ⟨i.right,i.left⟩
def cost (i : Item) : ℝ := price phi (rad i.left) (rad i.right)
def slack (c x : ℝ) (i : Item) : ℝ := gap phi c x (rad i.left) (rad i.right)

theorem item_residual (f : ℝ → ℝ) (k x u w : ℝ) (h : u+w ≠ 0) :
    gap f 0 x u w = avg u w (residual f k x) := by
  unfold gap drift price avg residual
  field_simp
  ring

theorem slack_eq (x : ℝ) (i : Item) :
    slack 0 x i = avg (rad i.left) (rad i.right) (residual phi (35/9) x) :=
  item_residual _ _ _ _ _
    (add_pos (radius_bounds i.left).1 (radius_bounds i.right).1).ne'

theorem slack_nonneg (x : ℝ) (hx : |x| ≤ 1) (i : Item) : 0 ≤ slack 0 x i := by
  obtain ⟨hu,h₁⟩ := radius_bounds i.left
  obtain ⟨hw,h₂⟩ := radius_bounds i.right
  have hd := add_pos hu hw
  rw [slack_eq,avg]
  exact add_nonneg
    (mul_nonneg (div_pos hw hd).le
      (certificate.1 _ _ hx (by rw [abs_neg, abs_of_pos hu]; exact h₁)))
    (mul_nonneg (div_pos hu hd).le
      (certificate.1 _ _ hx (by rw [abs_of_pos hw]; exact h₂)))

theorem reflect_slack (x : ℝ) (i : Item) : slack 0 (-x) i = slack 0 x (flip i) := by
  have h (y : ℝ) : residual phi (35/9) (-x) y = residual phi (35/9) x (-y) := by
    rw [← reflect_residual, neg_neg]
  rw [slack_eq, slack_eq, avg, avg, reflect_residual, h]
  simp only [flip, add_comm (rad i.right) (rad i.left)]
  rw [add_comm]

theorem at_pole (i : Item) : slack 0 1 i = cost i ∧ slack 0 (-1) i = cost i := by
  have pos (r : Radius) : term phi 1 (rad r) = (1+rad r) * phi 1 ∧
      term phi 1 (-rad r) = (1-rad r) * phi 1 := by
    cases r <;> norm_num [term, update, rad, a, b]
  have hp (j : Item) : drift phi 1 (rad j.left) (rad j.right) = 0 := by
    have hd := (add_pos (radius_bounds j.left).1 (radius_bounds j.right).1).ne'
    rw [drift,avg,(pos j.left).2,(pos j.right).1]
    field_simp
    ring
  have hs (j : Item) : slack 0 1 j = cost j := by simp [slack,gap,cost,hp]
  refine ⟨hs i, ?_⟩
  rw [reflect_slack, hs]
  simp only [cost,price,avg,flip,even_phi,add_comm (rad i.right) (rad i.left)]
  rw [add_comm]

/-- Ordered by negative magnitude first. Coordinates are gaps at a and b. -/
def table : Radius → Radius → ℝ × ℝ
  | A, A => (11/72, 0)
  | A, B => (2/117, 25/117)
  | A, pole => (53/162, 55/81)
  | B, A => (20/117, 10/117)
  | B, B => (0, 7/18)
  | B, pole => (100/243, 250/243)
  | pole, A => (17/81, 91/405)
  | pole, B => (8/243, 739/1215)
  | pole, pole => (1/2, 61/45)

theorem gap_table (i j : Radius) :
    slack 0 a ⟨i,j⟩ = (table i j).1 ∧ slack 0 b ⟨i,j⟩ = (table i j).2 := by
  change slack 0 (rad A) ⟨i,j⟩ = _ ∧ slack 0 (rad B) ⟨i,j⟩ = _
  rw [slack_eq, slack_eq, avg, avg,
    (letter_values A i).1, (letter_values A j).2, (letter_values B i).1, (letter_values B j).2]
  cases i <;> cases j <;> norm_num [table, letters, rad, a, b]

theorem item_cost_pos (i : Item) : 0 < cost i := by
  have h (r : Radius) : 0 < phi (rad r) := by
    cases r <;> norm_num [phi, rad, a, b, abs_eq_max_neg, max_def]
  have hu := (radius_bounds i.left).1
  have hw := (radius_bounds i.right).1
  have hd := add_pos hu hw
  rw [cost,price,avg,even_phi]
  exact add_pos (mul_pos (div_pos hw hd) (h i.left)) (mul_pos (div_pos hu hd) (h i.right))

theorem symmetric_prices : cost (sym A) = 1/2 ∧ cost (sym B) = 61/45 := by
  norm_num [cost, sym, price, avg, rad, phi, a, b, abs_eq_max_neg, max_def]

theorem root_tight (i : Item) : slack 0 0 i = 0 := at_root _ phi_zero _ _ _

theorem tight_positive (i : Item) :
    (slack 0 a i = 0 ↔ i = sym B) ∧ (slack 0 b i = 0 ↔ i = sym A) := by
  rcases i with ⟨u,w⟩
  rw [(gap_table u w).1, (gap_table u w).2]
  cases u <;> cases w <;> norm_num [table,sym]

theorem tight_negative (i : Item) :
    (slack 0 (-a) i = 0 ↔ i = sym B) ∧ (slack 0 (-b) i = 0 ↔ i = sym A) := by
  rw [reflect_slack, reflect_slack, (tight_positive (flip i)).1, (tight_positive (flip i)).2]
  rcases i with ⟨u,w⟩
  simp [flip,sym,and_comm]

def feasible (c : ℝ) : Prop :=
  |c| ≤ 1 ∧ ∀ x, grid x → ∀ i, 0 ≤ slack c x i

theorem tilt (c x : ℝ) (i : Item) : slack c x i = slack 0 x i + c*x*cost i := by
  unfold slack gap cost
  ring

theorem unique_prior (c : ℝ) : feasible c ↔ c = 0 := by
  constructor
  · intro hc
    have h₁ := hc.2 a (.inr ⟨A,.inl rfl⟩) (sym B)
    have h₂ := hc.2 (-a) (.inr ⟨A,.inr rfl⟩) (sym B)
    rw [tilt, ((tight_positive _).1.mpr rfl), symmetric_prices.2, a] at h₁
    rw [tilt, ((tight_negative _).1.mpr rfl), symmetric_prices.2, a] at h₂
    linarith
  · rintro rfl
    exact ⟨by norm_num, fun x hx => slack_nonneg x (grid_domain x hx)⟩

/-! ## Paths, with the last purchase counted before its observation -/

def reply (i : Item) (y : ℝ) : Prop :=
  y = -rad i.left ∨ y = rad i.right

def allowed (x : ℝ) (i : Item) : Prop := |x| < 1 ∧ slack 0 x i = 0

/-- Both fair masses are strictly positive by radius_bounds.
The last inequality on y checks positive predictive mass. -/
def step (x : ℝ) (i : Item) (z : ℝ) : Prop :=
  allowed x i ∧ ∃ y, reply i y ∧ 0 < 1+x*y ∧ z = update x y

def path : ℝ → List Item → Prop
  | _, [] => True
  | x, [i] => allowed x i
  | x, i :: j :: rest => ∃ z, step x i z ∧ path z (j :: rest)

theorem root_step (i : Item) (z : ℝ) : step 0 i z ↔ reply i z := by
  simp [step, allowed, root_tight, update]

theorem own_reply_strict (i : Item) (z : ℝ) (hz : reply i z) :
    0 < slack 0 z i := by
  have hu := (radius_bounds i.left).1
  have hw := (radius_bounds i.right).1
  have hd := add_pos hu hw
  have hl := grid_domain (-rad i.left) (.inr ⟨i.left,.inr rfl⟩)
  have hr := grid_domain (rad i.right) (.inr ⟨i.right,.inl rfl⟩)
  rw [slack_eq, avg]
  rcases hz with rfl | rfl
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (div_pos hw hd) (certificate.2 _ hl (neg_ne_zero.mpr hu.ne')))
      (mul_nonneg (div_pos hu hd).le (certificate.1 _ _ hl hr))
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (div_pos hw hd).le (certificate.1 _ _ hr hl))
      (mul_pos (div_pos hu hd) (certificate.2 _ hr hw.ne'))

theorem short_paths (items : List Item) (hp : path 0 items) (h : items.length < 3) :
    items.Nodup := by
  match items with
  | [] => simp
  | [i] => simp
  | [i,j] =>
    obtain ⟨z,hz,hj⟩ := hp
    have hne : i ≠ j := by
      rintro rfl
      exact (own_reply_strict i z ((root_step i z).mp hz)).ne' hj.2
    simp [hne]
  | _ :: _ :: _ :: _ => simp only [List.length_cons] at h; omega

/-- The two possible successors, in both orders of purchase. -/
theorem second_steps (z : ℝ) :
    (step a (sym B) z ↔ z = -a ∨ z = 13/14) ∧
    (step (-a) (sym B) z ↔ z = -(13/14) ∨ z = a) ∧
    (step b (sym A) z ↔ z = a ∨ z = 13/14) ∧
    (step (-b) (sym A) z ↔ z = -(13/14) ∨ z = -a) := by
  simp only [step,allowed,(tight_positive _).1,(tight_positive _).2,
    (tight_negative _).1,(tight_negative _).2,reply,or_and_right,exists_or]
  norm_num [sym,rad,update,a,b,abs_eq_max_neg,max_def]

/-- On agreement even the best of the nine continuations has positive slack.
The interpolation weights of b and 1 at 13/14 are 5/14 and 9/14. -/
theorem agreement_strict (i : Item) :
    0 < slack 0 (13/14) i ∧ 0 < slack 0 (-(13/14)) i := by
  have strict (y : ℝ) (hy : |y| ≤ 1) (ht : 0 < residual phi (35/9) 1 y) :
      0 < residual phi (35/9) (13/14) y := by
    have hb : |b| ≤ 1 := by norm_num [b,abs_eq_max_neg,max_def]
    have h := residual_chord (35/9) (13/14) y b 1 (5/14) (9/14)
      (by norm_num [abs_eq_max_neg,max_def]) hy hb (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [b])
      (by norm_num [phi,a,b,abs_eq_max_neg,max_def])
    exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos
      (mul_nonneg (by norm_num) (certificate.1 _ _ hb hy)) (mul_pos (by norm_num) ht)) h
  have both (j : Radius) :
      0 < residual phi (35/9) 1 (-rad j) ∧ 0 < residual phi (35/9) 1 (rad j) := by
    change 0 < residual phi (35/9) (rad pole) _ ∧ 0 < residual phi (35/9) (rad pole) _
    rw [(letter_values pole j).1,(letter_values pole j).2]
    cases j <;> norm_num [letters]
  have pos (j : Item) : 0 < slack 0 (13/14) j := by
    have hu := (radius_bounds j.left).1
    have hw := (radius_bounds j.right).1
    have hd := add_pos hu hw
    rw [slack_eq,avg]
    exact add_pos
      (mul_pos (div_pos hw hd)
        (strict _ (grid_domain _ (.inr ⟨j.left,.inr rfl⟩)) (both j.left).1))
      (mul_pos (div_pos hu hd)
        (strict _ (grid_domain _ (.inr ⟨j.right,.inl rfl⟩)) (both j.right).2))
  rw [reflect_slack]
  exact ⟨pos i, pos (flip i)⟩

theorem disagreement_paths :
    path 0 [sym A, sym B, sym B] ∧ path 0 [sym B, sym A, sym B] := by
  have ha : |a| < 1 := by norm_num [a,abs_eq_max_neg,max_def]
  constructor
  · exact ⟨a, (root_step _ _).mpr (.inr rfl), -a,
      (second_steps _).1.mpr (.inl rfl), by rw [abs_neg]; exact ha,
      (tight_negative _).1.mpr rfl⟩
  · exact ⟨b, (root_step _ _).mpr (.inr rfl), a,
      (second_steps _).2.2.1.mpr (.inl rfl), ha, (tight_positive _).1.mpr rfl⟩

theorem first_repeat_at_three :
    (∀ items, path 0 items → items.length < 3 → items.Nodup) ∧
    (∃ items, path 0 items ∧ items.length = 3 ∧ ¬items.Nodup) := by
  exact ⟨short_paths, [sym A, sym B, sym B], disagreement_paths.1, rfl, by simp⟩

/-! ## The balanced strategy in §3.6

A record stores the first sign. The second agrees exactly when the
optional third reply is absent. Conditional on the hidden sign each
purchase is fresh, so its factor is the item's conditional row.
-/

namespace Strategy

abbrev Record := Bool × Option Bool

def observed (r : ℝ) (positive : Bool) : ℝ := if positive then r else -r

def prob (s r : ℝ) (positive : Bool) : ℝ := (1 + s * observed r positive) / 2

def row (s : ℝ) (t : Record) : ℝ :=
  prob s a t.1 * match t.2 with
    | none => prob s b t.1
    | some last => prob s b (!t.1) * prob s b last

def mass (t : Record) : ℝ := (row 1 t + row (-1) t) / 2

def posterior (t : Record) : ℝ :=
  (row 1 t - row (-1) t) / (row 1 t + row (-1) t)

theorem sum_records (f : Record → ℝ) :
    ∑ t, f t = (f (true,none) + (f (true,some true) + f (true,some false))) +
      (f (false,none) + (f (false,some true) + f (false,some false))) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option]

theorem support (t : Record) :
    0 < row 1 t ∧ 0 < row (-1) t ∧ 0 < mass t ∧ |posterior t| < 1 := by
  rcases t with ⟨i, _ | j⟩
  · cases i <;> norm_num [mass,posterior,row,prob,observed,a,b,abs_eq_max_neg,max_def]
  · cases i <;> cases j <;> norm_num [mass,posterior,row,prob,observed,a,b,abs_eq_max_neg,max_def]

theorem row_total (s : ℝ) : ∑ t, row s t = 1 := by
  rw [sum_records]
  simp only [row,prob,observed,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false]
  ring

theorem moment (t : Record) : mass t * posterior t = (row 1 t - row (-1) t) / 2 := by
  have hd := (add_pos (support t).1 (support t).2.1).ne'
  unfold mass posterior
  field_simp
  ring

def record : Experiment Record where
  mass := mass
  reply := posterior
  nonneg t := (support t).2.2.1.le
  unit t := (support t).2.2.2.le
  total := by
    simp only [mass, ← Finset.sum_div, Finset.sum_add_distrib, row_total]
    norm_num
  mean := by
    simp only [moment, ← Finset.sum_div, Finset.sum_sub_distrib, row_total]
    norm_num

/-- Conditional probability of paying for the third item. -/
def repeatProb (s : ℝ) : ℝ :=
  ∑ t : Record, if t.2.isSome then row s t else 0

def bill (s : ℝ) : ℝ :=
  ∑ t : Record, row s t *
    (cost (sym A) + cost (sym B) + if t.2.isSome then cost (sym B) else 0)

theorem conditional_bills (s : ℝ) (hs : s = 1 ∨ s = -1) :
    repeatProb s = 3/10 ∧ bill s = 1/2 + (13/10)*(61/45) := by
  rw [repeatProb,bill,sum_records,sum_records]
  rcases hs with rfl | rfl <;>
    norm_num [symmetric_prices.1, symmetric_prices.2, row, prob, observed, a, b]

set_option maxHeartbeats 600000 in
theorem record_tariff : tariff phi record = 509/225 := by
  rw [tariff,sum_records]
  norm_num [record,mass,posterior,row,prob,observed,phi,a,b,abs_eq_max_neg,max_def]

theorem balanced :
    bill 1 = tariff phi record ∧ bill (-1) = tariff phi record ∧
    0 < repeatProb 1 ∧ 0 < repeatProb (-1) := by
  obtain ⟨p,h⟩ := conditional_bills 1 (.inl rfl)
  obtain ⟨q,k⟩ := conditional_bills (-1) (.inr rfl)
  rw [p,q,h,k,record_tariff]
  norm_num

def secondSign (t : Record) : Bool := if t.2.isSome then !t.1 else t.1

def afterTwo (t : Record) : ℝ :=
  update (observed a t.1) (observed b (secondSign t))

/-- Every record follows the same rule, with the actual signed replies.
At a terminal agreement every further purchase is slack. -/
theorem transcript_path (t : Record) :
    step 0 (sym A) (observed a t.1) ∧
    step (observed a t.1) (sym B) (afterTwo t) ∧
    match t.2 with
    | none => posterior t = afterTwo t ∧ ∀ i, 0 < slack 0 (afterTwo t) i
    | some v => allowed (afterTwo t) (sym B) ∧
        0 < 1 + afterTwo t * observed b v ∧
        posterior t = update (afterTwo t) (observed b v) := by
  have hr (r : Radius) (v : Bool) : reply (sym r) (observed (rad r) v) := by
    cases v
    · exact .inl rfl
    · exact .inr rfl
  have can (v : Bool) : allowed (observed a v) (sym B) := by
    have ha : |a| < 1 := by norm_num [a,abs_eq_max_neg,max_def]
    cases v
    · exact ⟨by simpa [observed] using ha, (tight_negative _).1.mpr rfl⟩
    · exact ⟨ha, (tight_positive _).1.mpr rfl⟩
  have pos (u v : Bool) : 0 < 1 + observed a u * observed b v := by
    cases u <;> cases v <;> norm_num [observed,a,b]
  refine ⟨(root_step _ _).mpr (hr A t.1), ⟨can t.1, observed b (secondSign t),
    hr B (secondSign t), pos t.1 (secondSign t), rfl⟩, ?_⟩
  rcases t with ⟨i, _ | v⟩
  · have e : afterTwo (i,none) = observed (13/14) i := by
      cases i <;> norm_num [afterTwo,update,secondSign,observed,a,b]
    simp only [e]
    constructor
    · cases i <;> norm_num [posterior,row,prob,observed,a,b]
    · intro j
      cases i
      · exact (agreement_strict j).2
      · exact (agreement_strict j).1
  · have e : afterTwo (i,some v) = observed a (!i) := by
      cases i <;> norm_num [afterTwo,update,secondSign,observed,a,b]
    simp only [e]
    refine ⟨can (!i),pos (!i) v,?_⟩
    cases i <;> cases v <;> norm_num [posterior,row,prob,update,observed,a,b]

end Strategy

end PriceDelay

#print axioms PriceDelay.Prior.interval
#print axioms PriceDelay.Prior.endpoint_and_interior
#print axioms PriceDelay.extend_grid
#print axioms PriceDelay.certificate
#print axioms PriceDelay.all_experiments
#print axioms PriceDelay.no_immediate_repeat
#print axioms PriceDelay.gap_table
#print axioms PriceDelay.at_pole
#print axioms PriceDelay.tight_positive
#print axioms PriceDelay.tight_negative
#print axioms PriceDelay.unique_prior
#print axioms PriceDelay.second_steps
#print axioms PriceDelay.agreement_strict
#print axioms PriceDelay.first_repeat_at_three
#print axioms PriceDelay.Strategy.transcript_path
#print axioms PriceDelay.Strategy.conditional_bills
#print axioms PriceDelay.Strategy.balanced
