import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The cubic probe score

The coordinates on a band are dimensionless. A point stores its *physical*
ratio and score. A support is indexed by the positive magnitude of its fall.
This file takes the continuous option on X and Y.
-/
noncomputable section
open Finset
namespace QPCubic

def D (r : ℝ) := 64 * r ^ 2
def h (r : ℝ) := 1 / D r
def ρ (r : ℝ) := r * h r
def b (r : ℝ) := h r / 64
def δ (r : ℝ) := h r ^ 2 / 64
def α (r : ℝ) := δ r / (32 * r)
def Q (r : ℝ) := 1 + 1 / α r
def q (r : ℝ) := 1 / Q r
def θ (r : ℝ) := δ r / (4 * r)
def X : ℝ := 1 / 16
def Y : ℝ := 1 / 64

variable {r t s d e u v : ℝ}

theorem scale_identities (hr : 3 ≤ r) :
    ρ r ^ 2 = b r ∧ δ r = 1 / (64 * D r ^ 2) ∧
    θ r = 8 * α r ∧ q r = (1 - q r) * α r := by
  have ap : 0 < α r := by unfold α δ h D; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ρ b h D
    field_simp
    ring
  · unfold δ h
    ring
  · unfold θ α
    ring
  · have qm := div_mul_cancel₀ (1 : ℝ) (show Q r ≠ 0 by unfold Q; positivity)
    have am := div_mul_cancel₀ (1 : ℝ) ap.ne'
    change q r * Q r = 1 at qm
    unfold Q at qm
    linarith only [congrArg (· * α r) qm, congrArg (q r * ·) am]

theorem scales (hr : 3 ≤ r) :
    0 < h r ∧ h r ≤ ρ r ∧ ρ r ≤ 1 / 192 ∧
    0 < δ r ∧ δ r ≤ 1 / 10000 ∧ 0 < θ r ∧ θ r ≤ 1 / 10000 ∧
    0 < q r ∧ q r ≤ 1 / 10000 := by
  have rp : 0 < r := by linarith
  have hp : 0 < h r := by unfold h D; positivity
  have hρ : h r ≤ ρ r := by
    unfold ρ
    linarith only [hp, mul_le_mul_of_nonneg_right hr hp.le]
  have up : ρ r ≤ 1 / 192 := by
    unfold ρ h
    rw [← mul_div_assoc, div_le_iff (show 0 < D r by unfold D; positivity)]
    unfold D
    linarith only [mul_le_mul_of_nonneg_right hr rp.le]
  have dp : 0 < δ r := by unfold δ; positivity
  have du : δ r ≤ 1 / 10000 := by
    unfold δ
    linarith only [mul_self_le_mul_self hp.le (hρ.trans up)]
  have tp : 0 < θ r := by unfold θ; positivity
  have tu : θ r ≤ 1 / 10000 := by
    unfold θ
    rw [div_le_iff (by positivity)]
    linarith
  have ap : 0 < α r := by unfold α; positivity
  have qp : 0 < q r := by unfold q Q; positivity
  obtain ⟨_, _, ta, qa⟩ := scale_identities hr
  exact ⟨hp, hρ, up, dp, du, tp, tu, qp, by linarith only [ta, tu, qa, mul_pos qp ap]⟩

def φ (t : ℝ) := -t + t ^ 2 / 2 - t ^ 3 / 3
def tangent (t : ℝ) := -1 + t - t ^ 2
def defect (r d : ℝ) := if d = 0 then δ r else 0
def small (r d u : ℝ) := 10 + φ d + (d - 1) * (u - 1 - d) - defect r d
def inside (r d u : ℝ) : Prop := 1 + d - b r ≤ u ∧ u ≤ 1 + d

theorem cubic (t s : ℝ) :
    φ t + φ s = φ (t + s) + (t + s - 1) * t * s := by
  unfold φ
  ring

theorem product_score (r t s : ℝ) :
    small r (t+s) ((1+t)*(1+s)) = 10 + φ t + φ s - defect r (t+s) := by
  unfold small
  linarith only [cubic t s]

theorem in_segment (hr : 3 ≤ r) (ht : 0 ≤ t ∧ t ≤ ρ r) (hs : -ρ r ≤ s ∧ s ≤ 0) :
    inside r (t+s) ((1+t)*(1+s)) := by
  unfold inside
  constructor
  · linarith only [(scale_identities hr).1, mul_le_mul ht.2
      (neg_le.mpr hs.1) (neg_nonneg.mpr hs.2) (ht.1.trans ht.2)]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos ht.1 hs.2]

/-- The error term also controls how much a projection to a mean loses. -/
theorem strong_support (ht : t ≤ 1 / 192) (hs : s ≤ 1 / 192) :
    φ t + tangent t * (s-t) + 49 / 100 * (s-t)^2 ≤ φ s := by
  have : 0 ≤ (1 / 100 - (2*t+s) / 3) * (s-t)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  unfold φ tangent
  linarith only [this]

theorem local_bounds (ht : -1 / 192 ≤ t ∧ t ≤ 1 / 192) :
    -1 / 100 ≤ φ t ∧ φ t ≤ 1 / 100 ∧
    -101 / 100 ≤ tangent t ∧ tangent t ≤ -99 / 100 := by
  have ts : t^2 ≤ 1 / 36864 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2)
      (show 0 ≤ t + 1 / 192 by linarith [ht.1])]
  have tl := mul_le_mul_of_nonneg_right ht.1 (sq_nonneg t)
  have tu := mul_le_mul_of_nonneg_right ht.2 (sq_nonneg t)
  unfold φ tangent
  constructor
  · linarith only [ht.2, tu, ts, sq_nonneg t]
  constructor
  · linarith only [ht.1, tl, ts]
  constructor <;> linarith only [ht.1, ht.2, ts, sq_nonneg t]

def center (r d : ℝ) : Prop :=
  ∃ z : ℤ, d = (z : ℝ) * h r ∧ -r < z ∧ (z : ℝ) < r

theorem center.bound (hd : center r d) (hr : 3 ≤ r) : -ρ r ≤ d ∧ d ≤ ρ r := by
  obtain ⟨z, rfl, l, u⟩ := hd
  have hp := (scales hr).1
  unfold ρ
  rw [← neg_mul]
  exact ⟨(mul_lt_mul_of_pos_right l hp).le, (mul_lt_mul_of_pos_right u hp).le⟩

theorem center.sep (hd : center r d) (he : center r e) (hr : 3 ≤ r)
    (de : d < e) : h r ≤ e-d := by
  obtain ⟨i, rfl, _⟩ := hd
  obtain ⟨j, rfl, _⟩ := he
  have hp := (scales hr).1
  have ij : i < j := by exact_mod_cast (lt_of_mul_lt_mul_right de hp.le)
  have step : (i : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.mpr ij
  linarith only [mul_le_mul_of_nonneg_right step hp.le]

theorem defect_range (hr : 3 ≤ r) (d : ℝ) : 0 ≤ defect r d ∧ defect r d ≤ δ r := by
  have dp := (scales hr).2.2.2.1
  unfold defect
  split <;> constructor <;> linarith

private theorem radius_sq (hd : -ρ r ≤ d ∧ d ≤ ρ r) (hr : 3 ≤ r) : d^2 ≤ b r := by
  linarith only [(scale_identities hr).1,
    mul_nonneg (sub_nonneg.mpr hd.2) (show 0 ≤ ρ r + d by linarith [hd.1])]

/-- The secant of the cubic is the mean of the two segment slopes
minus a strictly positive quadratic, itself strictly below the segment width. -/
theorem cubic_secant (hr : 3 ≤ r) (hd : -ρ r ≤ d ∧ d ≤ ρ r)
    (he : -ρ r ≤ e ∧ e ≤ ρ r) (de : d < e) :
    0 < (d^2+d*e+e^2)/3 ∧ (d^2+d*e+e^2)/3 < b r ∧
    φ e - φ d = (e-d) * ((d+e)/2 - 1 - (d^2+d*e+e^2)/3) := by
  have ss := sq_pos_of_ne_zero (sub_ne_zero.mpr de.ne)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [ss, sq_nonneg (d+e)]
  · linarith only [ss, radius_sq hd hr, radius_sq he hr]
  · unfold φ
    ring

def excess (r d e : ℝ) :=
  small r e (1+e-b r) - small r d (1+d) - (d-1) * (e-d-b r)

/-- Even for nonconsecutive centers, the connector uses strictly between
29/63 and 32/63 of the available rise in slope. -/
theorem gap_excess (hr : 3 ≤ r) (hd : -ρ r ≤ d ∧ d ≤ ρ r)
    (he : -ρ r ≤ e ∧ e ≤ ρ r) (hk : h r ≤ e-d) :
    0 < e-d-b r ∧
    29 / 63 * (e-d) * (e-d-b r) < excess r d e ∧
    excess r d e < 32 / 63 * (e-d) * (e-d-b r) := by
  have hp := (scales hr).1
  have kp := hp.trans_le hk
  obtain ⟨lp, up, eq⟩ := cubic_secant hr hd he (by linarith)
  have id : excess r d e =
      (e-d) * ((e-d)/2 - (d^2+d*e+e^2)/3 - b r) + defect r d - defect r e := by
    unfold excess small
    linarith only [eq]
  have bk : 64 * b r * (e-d) ≤ (e-d)^2 := by
    unfold b
    linarith only [mul_le_mul_of_nonneg_right hk kp.le]
  have dk : δ r ≤ (e-d) * b r := by
    unfold δ b
    linarith only [mul_le_mul_of_nonneg_right hk hp.le]
  obtain ⟨dl, du⟩ := defect_range hr d
  obtain ⟨el, eu⟩ := defect_range hr e
  rw [id]
  refine ⟨by unfold b; linarith only [hk, hp], ?_, ?_⟩
  · linarith only [bk, dk, dl, eu, mul_lt_mul_of_pos_left up kp]
  · linarith only [bk, dk, du, el, mul_pos kp lp]

theorem gap_slope (hr : 3 ≤ r) (hd : center r d) (he : center r e) (de : d < e) :
    let m := (small r e (1+e-b r) - small r d (1+d)) / (e-d-b r)
    d-1 + 29 / 63 * (e-d) < m ∧ m < d-1 + 32 / 63 * (e-d) := by
  obtain ⟨w, l, u⟩ := gap_excess hr (hd.bound hr) (he.bound hr) (hd.sep he hr de)
  unfold excess at l u
  exact ⟨(lt_div_iff w).mpr (by linarith only [l]),
    (div_lt_iff w).mpr (by linarith only [u])⟩

/-- Moving either endpoint back into its segment keeps both inequalities strict. -/
theorem cross_segments (hr : 3 ≤ r) (hd : center r d) (he : center r e) (de : d < e)
    (hu : inside r d u) (hv : inside r e v) :
    u < v ∧ (d-1)*(v-u) < small r e v - small r d u ∧
    small r e v - small r d u < (e-1)*(v-u) := by
  obtain ⟨w, l, a⟩ := gap_excess hr (hd.bound hr) (he.bound hr) (hd.sep he hr de)
  have p := mul_pos (sub_pos.mpr de) w
  have dl := mul_nonneg (sub_nonneg.mpr de.le) (sub_nonneg.mpr hu.2)
  have er := mul_nonneg (sub_nonneg.mpr de.le) (sub_nonneg.mpr hv.1)
  unfold excess small at l a
  unfold small
  exact ⟨by linarith only [w, hu.2, hv.1], by linarith only [l, er, p],
    by linarith only [a, dl, p]⟩

/-! ## Gluing supports along ordered bands -/

structure Knot where
  x : ℝ
  y : ℝ
  fall : ℝ

def Supports (p w : Knot) := p.y - p.fall * (w.x-p.x) ≤ w.y
def Across (p w : Knot) := p.x < w.x ∧
  w.fall * (w.x-p.x) < p.y-w.y ∧ p.y-w.y < p.fall * (w.x-p.x)
def Drop (a c : ℝ) (p w : Knot) := p.x < w.x ∧
  a * (w.x-p.x) < p.y-w.y ∧ p.y-w.y < c * (w.x-p.x)
def Box (C A : ℝ) (p : Knot) :=
  49/50*C < p.x ∧ p.x < 51/50*C ∧ A-1/50 < p.y ∧ p.y < A+1/50 ∧
  49/50 ≤ p.fall*C ∧ p.fall*C ≤ 51/50

variable {p w z : Knot} {S T U : Set Knot}

theorem Across.trans (hp : Across p w) (hw : Across w z) : Across p z := by
  obtain ⟨lt, l, a⟩ := hp
  obtain ⟨lt', l', a'⟩ := hw
  have pw := lt_of_mul_lt_mul_right (l.trans a) (sub_nonneg.mpr lt.le)
  have wz := lt_of_mul_lt_mul_right (l'.trans a') (sub_nonneg.mpr lt'.le)
  exact ⟨lt.trans lt',
    by linarith only [l, l', mul_lt_mul_of_pos_right wz (sub_pos.mpr lt)],
    by linarith only [a, a', mul_lt_mul_of_pos_right pw (sub_pos.mpr lt')]⟩

theorem Drop.across {a c : ℝ} (hd : Drop a c p w) (hl : w.fall ≤ a)
    (hu : c ≤ p.fall) : Across p w := by
  obtain ⟨lt, l, u⟩ := hd
  have gap := sub_nonneg.mpr lt.le
  exact ⟨lt, (mul_le_mul_of_nonneg_right hl gap).trans_lt l,
    u.trans_le (mul_le_mul_of_nonneg_right hu gap)⟩

structure Fits (S : Set Knot) : Prop where
  bounded : ∀ p ∈ S, 0 ≤ p.fall ∧ p.fall ≤ 2000
  supports : ∀ p ∈ S, ∀ w ∈ S, Supports p w

structure Chain (S T : Set Knot) : Prop where
  toFits : Fits S
  last : T.Nonempty
  reach : ∀ p ∈ S, p ∈ T ∨ ∀ w ∈ T, Across p w

theorem Fits.start (hs : Fits S) (ne : S.Nonempty) : Chain S S :=
  ⟨hs, ne, fun _ hp => Or.inl hp⟩

theorem Chain.join (hs : Chain S T) (hu : Fits U) (ne : U.Nonempty)
    (step : ∀ p ∈ T, ∀ w ∈ U, Across p w) : Chain (S ∪ U) U := by
  have cross : ∀ p ∈ S, ∀ w ∈ U, Across p w := by
    intro p hp w hw
    rcases hs.reach p hp with h | h
    · exact step p h w hw
    · obtain ⟨t, ht⟩ := hs.last
      exact (h t ht).trans (step t ht w hw)
  refine ⟨⟨?_, ?_⟩, ne, ?_⟩
  · intro p hp
    exact Or.elim hp (hs.toFits.bounded p) (hu.bounded p)
  · intro p hp w hw
    rcases hp with hp | hp <;> rcases hw with hw | hw
    · exact hs.toFits.supports p hp w hw
    · unfold Supports
      linarith only [(cross p hp w hw).2.2]
    · unfold Supports
      linarith only [(cross w hw p hp).2.1]
    · exact hu.supports p hp w hw
  · intro p hp
    exact Or.elim hp (fun h => Or.inr (cross p h)) Or.inl

def origin : Knot := ⟨0, 23/2, 2000⟩
def stop : Knot := ⟨1, 0, 0⟩

theorem first_connector (ha : Box (X*Y) 10 p) :
    Drop 1400 1700 origin p ∧ Across origin p := by
  unfold Box X Y at ha
  obtain ⟨a,b,c,d,_,f⟩ := ha
  have l : Drop 1400 1700 origin p := by
    unfold Drop origin
    dsimp
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [a,b,c,d]
  exact ⟨l, l.across (by linarith only [f]) (by norm_num [origin])⟩

theorem second_connector (ha : Box (X*Y) 10 p) (hb : Box (X^2) (31/4) w) :
    Drop 700 840 p w ∧ Across p w := by
  unfold Box X Y at ha
  unfold Box X at hb
  obtain ⟨a,b,c,d,k,_⟩ := ha
  obtain ⟨e,f,g,i,_,l⟩ := hb
  have dl : Drop 700 840 p w := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [a,b,c,d,e,f,g,i]
  exact ⟨dl, dl.across (by linarith only [l]) (by linarith only [k])⟩

theorem third_connector (ha : Box (X^2) (31/4) p) (hb : Box Y 6 w) :
    Drop 130 170 p w ∧ Across p w := by
  unfold Box X at ha
  unfold Box Y at hb
  obtain ⟨a,b,c,d,k,_⟩ := ha
  obtain ⟨e,f,g,i,_,l⟩ := hb
  have dl : Drop 130 170 p w := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [a,b,c,d,e,f,g,i]
  exact ⟨dl, dl.across (by linarith only [l]) (by linarith only [k])⟩

theorem fourth_connector (ha : Box Y 6 p) (hb : Box X 4 w) :
    Drop 38 48 p w ∧ Across p w := by
  unfold Box Y at ha
  unfold Box X at hb
  obtain ⟨a,b,c,d,k,_⟩ := ha
  obtain ⟨e,f,g,i,_,l⟩ := hb
  have dl : Drop 38 48 p w := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [a,b,c,d,e,f,g,i]
  exact ⟨dl, dl.across (by linarith only [l]) (by linarith only [k])⟩

theorem last_connector (ha : Box X 4 p) :
    Drop 4 5 p stop ∧ Across p stop := by
  unfold Box X at ha
  obtain ⟨a,b,c,d,k,_⟩ := ha
  have l : Drop 4 5 p stop := by
    unfold Drop stop
    dsimp
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [a,b,c,d]
  exact ⟨l, l.across (by norm_num [stop]) (by linarith only [k])⟩

def xy (r d u : ℝ) : Knot := ⟨X*Y*u, small r d u, 1024*(1-d)⟩
def xx (u : ℝ) : Knot := ⟨X^2*u, 31/4-(u-1), 256⟩
def y (r s : ℝ) : Knot := ⟨Y*(1+s), 6+φ s-θ r, -64*tangent s⟩
def x (r t : ℝ) : Knot := ⟨X*(1+t), (1-q r)*(4+φ t), -16*(1-q r)*tangent t⟩

def XYband (r : ℝ) : Set Knot := {p | ∃ d u, center r d ∧ inside r d u ∧ p = xy r d u}
def XXband (r : ℝ) : Set Knot := {p | ∃ u, 1 ≤ u ∧ u ≤ (1+ρ r)^2 ∧ p = xx u}
def Yband (r : ℝ) : Set Knot := {p | ∃ s, -ρ r ≤ s ∧ s ≤ 0 ∧ p = y r s}
def Xband (r : ℝ) : Set Knot := {p | ∃ t, 0 ≤ t ∧ t ≤ ρ r ∧ p = x r t}
def knots (r : ℝ) : Set Knot :=
  {origin} ∪ XYband r ∪ XXband r ∪ Yband r ∪ Xband r ∪ {stop}

theorem xy_box (hr : 3 ≤ r) (hp : p ∈ XYband r) : Box (X*Y) 10 p := by
  obtain ⟨d, u, hd, ⟨l, a⟩, rfl⟩ := hp
  obtain ⟨_, hρ, ρu, _, du, _⟩ := scales hr
  obtain ⟨dl, dh⟩ := hd.bound hr
  have lo : -1/192 ≤ d := by linarith
  have hi := dh.trans ρu
  obtain ⟨fl, fu, _⟩ := local_bounds ⟨lo, hi⟩
  obtain ⟨el, eu⟩ := defect_range hr d
  have bu : b r ≤ 1/10000 := by unfold b; linarith
  have ml : 0 ≤ (d-1)*(u-1-d) := by
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have mu : (d-1)*(u-1-d) ≤ 2*(1/10000) := by
    linarith only [mul_le_mul (show 1-d ≤ 2 by linarith)
      (show 1+d-u ≤ 1/10000 by linarith) (sub_nonneg.mpr a) (by norm_num : (0:ℝ) ≤ 2)]
  unfold Box xy X Y small
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [l,a,lo,hi,bu,fl,fu,ml,mu,el,eu,du]

theorem xx_box (hr : 3 ≤ r) (hp : p ∈ XXband r) : Box (X^2) (31/4) p := by
  obtain ⟨u,l,a,rfl⟩ := hp
  obtain ⟨h0,hρ,ρu,_⟩ := scales hr
  have up := mul_self_le_mul_self (show 0 ≤ 1+ρ r by linarith)
    (show 1+ρ r ≤ 193/192 by linarith)
  unfold Box xx X
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [l,a,up]

theorem y_box (hr : 3 ≤ r) (hp : p ∈ Yband r) : Box Y 6 p := by
  obtain ⟨s,l,a,rfl⟩ := hp
  obtain ⟨_,_,ρu,_,_,tp,tu,_⟩ := scales hr
  obtain ⟨fl,fu,tl,ta⟩ := local_bounds (t := s) ⟨by linarith, by linarith⟩
  unfold Box y Y
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [l,a,ρu,tp,tu,fl,fu,tl,ta]

theorem x_box (hr : 3 ≤ r) (hp : p ∈ Xband r) : Box X 4 p := by
  obtain ⟨t,l,a,rfl⟩ := hp
  obtain ⟨_,_,ρu,_,_,_,_,qp,qu⟩ := scales hr
  obtain ⟨fl,fu,tl,ta⟩ := local_bounds (t := t) ⟨by linarith, a.trans ρu⟩
  have qp' : 0 ≤ 1-q r := by linarith
  unfold Box x X
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [l,a,ρu,qp,qu,
    mul_le_mul_of_nonneg_left fl qp', mul_le_mul_of_nonneg_left fu qp',
    mul_le_mul_of_nonneg_left tl qp', mul_le_mul_of_nonneg_left ta qp']

theorem xy_fits (hr : 3 ≤ r) : Fits (XYband r) := by
  constructor
  · intro p hp
    obtain ⟨_,_,_,_,l,a⟩ := xy_box hr hp
    unfold X Y at l a
    constructor <;> linarith
  · rintro _ ⟨d,u,hd,hu,rfl⟩ _ ⟨e,v,he,hv,rfl⟩
    unfold Supports xy X Y
    dsimp
    rcases lt_trichotomy d e with lt | eq | gt
    · linarith only [(cross_segments hr hd he lt hu hv).2.1]
    · subst e
      unfold small
      linarith
    · linarith only [(cross_segments hr he hd gt hv hu).2.2]

theorem xx_fits (r : ℝ) : Fits (XXband r) := by
  constructor
  · rintro _ ⟨u,_,_,rfl⟩
    norm_num [xx]
  · rintro _ ⟨u,_,_,rfl⟩ _ ⟨v,_,_,rfl⟩
    unfold Supports xx X
    dsimp
    linarith

theorem y_fits (hr : 3 ≤ r) : Fits (Yband r) := by
  constructor
  · intro p hp
    obtain ⟨_,_,_,_,l,a⟩ := y_box hr hp
    unfold Y at l a
    constructor <;> linarith
  · rintro _ ⟨t,_,ht,rfl⟩ _ ⟨s,_,hs,rfl⟩
    unfold Supports y Y
    dsimp
    linarith only [strong_support (t := t) (s := s) (by linarith) (by linarith),
      sq_nonneg (s-t)]

theorem x_support (hr : 3 ≤ r) (ht : t ≤ ρ r) (hs : s ≤ ρ r) :
    (x r t).y + (1-q r)*tangent t*(s-t) + 2/5*(s-t)^2 ≤ (x r s).y := by
  obtain ⟨_,_,ρu,_,_,_,_,_,qu⟩ := scales hr
  have l := strong_support (ht.trans ρu) (hs.trans ρu)
  have a : 0 ≤ (1-q r) * (49/100) - 2/5 := by linarith
  unfold x
  dsimp
  linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ 1-q r by linarith),
    mul_nonneg a (sq_nonneg (s-t))]

theorem x_fits (hr : 3 ≤ r) : Fits (Xband r) := by
  constructor
  · intro p hp
    obtain ⟨_,_,_,_,l,a⟩ := x_box hr hp
    unfold X at l a
    constructor <;> linarith
  · rintro _ ⟨t,_,ht,rfl⟩ _ ⟨s,_,hs,rfl⟩
    have a := x_support hr ht hs
    unfold Supports x X
    unfold x at a
    dsimp at a ⊢
    linarith only [a, sq_nonneg (s-t)]

private theorem one_knot (k : Knot) (hk : 0 ≤ k.fall ∧ k.fall ≤ 2000) : Fits {k} := by
  constructor
  · intro p hp
    rw [Set.mem_singleton_iff.mp hp]
    exact hk
  · intro p hp w hw
    rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hw]
    simp [Supports]

theorem full_chain (hr : 3 ≤ r) : Chain (knots r) {stop} := by
  obtain ⟨hp,hρ,_⟩ := scales hr
  have rp := hp.trans_le hρ
  have s := (one_knot origin (by norm_num [origin])).start ⟨origin,rfl⟩
  have a : (XYband r).Nonempty := by
    refine ⟨xy r 0 1, 0, 1, ⟨0, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩
    all_goals norm_num [b] <;> linarith
  have s₁ := s.join (xy_fits hr) a (by
    intro p h₁ w hw
    rw [Set.mem_singleton_iff.mp h₁]
    exact (first_connector (xy_box hr hw)).2)
  have c : (XXband r).Nonempty :=
    ⟨xx 1, 1, le_rfl, by linarith only [rp, sq_nonneg (ρ r)], rfl⟩
  have s₂ := s₁.join (xx_fits r) c fun _ h₁ _ h₂ =>
    (second_connector (xy_box hr h₁) (xx_box hr h₂)).2
  have s₃ := s₂.join (y_fits hr) ⟨y r 0, 0, by linarith, le_rfl, rfl⟩
    fun _ h₁ _ h₂ => (third_connector (xx_box hr h₁) (y_box hr h₂)).2
  have s₄ := s₃.join (x_fits hr) ⟨x r 0, 0, le_rfl, rp.le, rfl⟩
    fun _ h₁ _ h₂ => (fourth_connector (y_box hr h₁) (x_box hr h₂)).2
  exact s₄.join (one_knot stop (by norm_num [stop])) ⟨stop,rfl⟩ (by
    intro p h₁ w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact (last_connector (x_box hr h₁)).2)

/-! ## Interpolation, including empty gaps

Allow all bounded affine minorants. Between consecutive knots the chord
itself is a minorant, which need not be a tangent at a prescribed point.
-/
def lines (S : Set Knot) (u : ℝ) : Set ℝ :=
  {v | ∃ m c : ℝ, 0 ≤ m ∧ m ≤ 2000 ∧ (∀ p ∈ S, c-m*p.x ≤ p.y) ∧ v = c-m*u}

def H (r u : ℝ) : ℝ := sSup (lines (knots r) u)

theorem origin_mem (r : ℝ) : origin ∈ knots r := by simp [knots]
theorem stop_mem (r : ℝ) : stop ∈ knots r := by simp [knots]

theorem line_zero (hr : 3 ≤ r) (u : ℝ) : 0 ∈ lines (knots r) u := by
  refine ⟨0,0,le_rfl,by norm_num,?_,by ring⟩
  intro p hp
  simpa [Supports, stop] using (full_chain hr).toFits.supports stop (stop_mem r) p hp

theorem line_le (hv : v ∈ lines (knots r) u) : v ≤ H r u := by
  refine le_csSup ?_ hv
  refine ⟨23/2 + 2000 * |u|, ?_⟩
  rintro _ ⟨m,c,ml,mu,hc,rfl⟩
  have l := hc origin (origin_mem r)
  simp [origin] at l
  linarith only [l, mul_le_mul_of_nonneg_left (neg_le_abs u) ml,
    mul_le_mul_of_nonneg_right mu (abs_nonneg u)]

theorem H_at (hr : 3 ≤ r) (hp : p ∈ knots r) : H r p.x = p.y := by
  have f := (full_chain hr).toFits
  apply le_antisymm
  · apply csSup_le ⟨0,line_zero hr _⟩
    rintro _ ⟨m,c,_,_,hc,rfl⟩
    exact hc p hp
  · refine line_le ⟨p.fall,p.y+p.fall*p.x,(f.bounded p hp).1,
      (f.bounded p hp).2,?_,by ring⟩
    intro w hw
    have a := f.supports p hp w hw
    unfold Supports at a
    linarith only [a]

theorem H_convex (hr : 3 ≤ r) (u v : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    H r ((1-t)*u+t*v) ≤ (1-t)*H r u + t*H r v := by
  apply csSup_le ⟨0,line_zero hr _⟩
  rintro _ ⟨m,c,ml,mu,hc,rfl⟩
  have h₁ : c-m*u ≤ H r u := line_le ⟨m,c,ml,mu,hc,rfl⟩
  have h₂ : c-m*v ≤ H r v := line_le ⟨m,c,ml,mu,hc,rfl⟩
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₂ ht]

theorem H_drop (hr : 3 ≤ r) (hu : u ≤ v) :
    H r v ≤ H r u ∧ H r u - H r v ≤ 2000 * (v-u) := by
  constructor
  · apply csSup_le ⟨0,line_zero hr _⟩
    rintro _ ⟨m,c,ml,mu,hc,rfl⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hu ml) c).trans
      (line_le ⟨m,c,ml,mu,hc,rfl⟩)
  · rw [sub_le_iff_le_add]
    apply csSup_le ⟨0,line_zero hr _⟩
    rintro _ ⟨m,c,ml,mu,hc,rfl⟩
    have h₂ : c-m*v ≤ H r v := line_le ⟨m,c,ml,mu,hc,rfl⟩
    linarith only [h₂, mul_le_mul_of_nonneg_right mu (sub_nonneg.mpr hu)]

theorem H_ends (hr : 3 ≤ r) : H r 0 = 23/2 ∧ ∀ u, 1 ≤ u → H r u = 0 := by
  refine ⟨H_at hr (origin_mem r), ?_⟩
  intro u hu
  have a : H r 1 = 0 := H_at hr (stop_mem r)
  exact le_antisymm ((H_drop hr hu).1.trans a.le) (line_le (line_zero hr u))

theorem H_gap (hr : 3 ≤ r) (hp : p ∈ knots r) (hw : w ∈ knots r)
    (lt : p.x < w.x) (empty : ∀ z ∈ knots r, z.x ≤ p.x ∨ w.x ≤ z.x)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    H r ((1-t)*p.x + t*w.x) = (1-t)*p.y + t*w.y := by
  apply le_antisymm
  · simpa only [H_at hr hp, H_at hr hw] using H_convex hr p.x w.x ht hu
  have f := (full_chain hr).toFits
  let m := (p.y-w.y)/(w.x-p.x)
  have l := f.supports p hp w hw
  have a := f.supports w hw p hp
  unfold Supports at l a
  have lo : w.fall ≤ m := (le_div_iff (sub_pos.mpr lt)).mpr (by linarith only [a])
  have hi : m ≤ p.fall := (div_le_iff (sub_pos.mpr lt)).mpr (by linarith only [l])
  have eq : m * (w.x-p.x) = p.y-w.y := div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
  refine line_le ⟨m,p.y+m*p.x,(f.bounded w hw).1.trans lo,
    hi.trans (f.bounded p hp).2,?_,?_⟩
  · intro z hz
    rcases empty z hz with left | right
    · have hz' := f.supports p hp z hz
      unfold Supports at hz'
      linarith only [hz',mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr left)]
    · have hz' := f.supports w hw z hz
      unfold Supports at hz'
      linarith only [eq,hz',mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr right)]
  · linarith only [congrArg (t * ·) eq]

theorem H_xy (hr : 3 ≤ r) (hd : center r d) (hu : inside r d u) :
    H r (X*Y*u) = small r d u := by
  have a : xy r d u ∈ XYband r := ⟨d,u,hd,hu,rfl⟩
  exact H_at hr (p := xy r d u) (by simp [knots, a])

theorem H_xx (hr : 3 ≤ r) (hl : 1 ≤ u) (hu : u ≤ (1+ρ r)^2) :
    H r (X^2*u) = 31/4-(u-1) := by
  have a : xx u ∈ XXband r := ⟨u,hl,hu,rfl⟩
  exact H_at hr (p := xx u) (by simp [knots, a])

theorem H_y (hr : 3 ≤ r) (hl : -ρ r ≤ s) (hu : s ≤ 0) :
    H r (Y*(1+s)) = 6+φ s-θ r := by
  have a : y r s ∈ Yband r := ⟨s,hl,hu,rfl⟩
  exact H_at hr (p := y r s) (by simp [knots, a])

theorem H_x (hr : 3 ≤ r) (hl : 0 ≤ t) (hu : t ≤ ρ r) :
    H r (X*(1+t)) = (1-q r)*(4+φ t) := by
  have a : x r t ∈ Xband r := ⟨t,hl,hu,rfl⟩
  exact H_at hr (p := x r t) (by simp [knots, a])

theorem H_product (hr : 3 ≤ r) (ht : 0 ≤ t ∧ t ≤ ρ r)
    (hs : -ρ r ≤ s ∧ s ≤ 0) (hd : center r (t+s)) :
    H r (X*(1+t) * (Y*(1+s))) = 10 + φ t + φ s - defect r (t+s) := by
  rw [show X*(1+t) * (Y*(1+s)) = X*Y*((1+t)*(1+s)) by ring,
    H_xy hr hd (in_segment hr ht hs), product_score]

/-- Any weighted class of products within one segment is lossless under
aggregation. The argument allows repeated values and zero weights. -/
theorem H_merge (hr : 3 ≤ r) (hd : center r d) {ι : Type*} (A : Finset ι)
    (μ f : ι → ℝ) (hm : ∀ i ∈ A, 0 ≤ μ i) (mass : ∑ i ∈ A, μ i = 1)
    (hf : ∀ i ∈ A, inside r d (f i)) :
    H r (∑ i ∈ A, μ i * (X*Y*f i)) = ∑ i ∈ A, μ i * H r (X*Y*f i) := by
  have low := sum_le_sum (s := A) fun i hi =>
    mul_le_mul_of_nonneg_left (hf i hi).1 (hm i hi)
  have high := sum_le_sum (s := A) fun i hi =>
    mul_le_mul_of_nonneg_left (hf i hi).2 (hm i hi)
  rw [← sum_mul, mass, one_mul] at low high
  have mul : (∑ i ∈ A, μ i * (X*Y*f i)) = X*Y * (∑ i ∈ A, μ i*f i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [mul, H_xy hr hd ⟨low,high⟩]
  let c := small r d 0
  calc
    _ = (∑ i ∈ A, μ i)*c + (d-1)*(∑ i ∈ A, μ i*f i) := by
      rw [mass]
      dsimp only [c, small]
      ring
    _ = _ := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro i hi
      rw [H_xy hr hd (hf i hi)]
      dsimp only [c, small]
      ring

/-! ## The uniform plus row and the two tariffs

A Fin n index has manuscript label i.val + 1.
Gains subtract the score before the purchase.
-/
variable {n : ℕ}

def avg (f : Fin n → ℝ) := (∑ i, f i) / (n : ℝ)

theorem avg_const (hn : 3 ≤ (n : ℝ)) (a : ℝ) : avg (fun _ : Fin n => a) = a := by
  have ne : (n : ℝ) ≠ 0 := by linarith
  simp [avg, nsmul_eq_mul, mul_div_cancel_left₀ _ ne]

theorem avg_mono {f g : Fin n → ℝ} (le : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => le i) (by positivity)

theorem avg_add (f g : Fin n → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_sub (f g : Fin n → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_mul (a : ℝ) (f : Fin n → ℝ) : avg (fun i => a*f i) = a*avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

def tval (i : Fin n) := ((i.val : ℝ)+1) * h n
def xi (i : Fin n) := X*(1+tval i)
def yj (j : Fin n) := Y*(1+ -tval j)
def priceI (n : ℕ) := (1-q n)*(4+avg (fun i : Fin n => φ (tval i)))
def priceJ (j : Fin n) := (1-q n)*(6+φ (-tval j)) + q n * H n 0
def gainI (n : ℕ) (z : ℝ) := avg (fun i : Fin n => H n (z * xi i)) - H n z
def gainJ (j : Fin n) (z : ℝ) :=
  (1-q n)*H n (z*yj j) + q n*H n 0 - H n z

theorem t_range (hn : 3 ≤ (n : ℝ)) (i : Fin n) :
    0 < tval i ∧ tval i ≤ ρ n := by
  have hp := (scales hn).1
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  exact ⟨mul_pos (by positivity) hp, mul_le_mul_of_nonneg_right hi hp.le⟩

theorem pair_center (i j : Fin n) :
    center n (tval i + -tval j) := by
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  refine ⟨(i.val : ℤ) - j.val, ?_, ?_, ?_⟩
  · unfold tval
    push_cast
    ring
  · push_cast
    linarith only [hj, Nat.cast_nonneg (α := ℝ) i.val]
  · push_cast
    linarith only [hi, Nat.cast_nonneg (α := ℝ) j.val]

theorem H_pair (hn : 3 ≤ (n : ℝ)) (i j : Fin n) :
    H n (xi i * yj j) = 10 + φ (tval i) + φ (-tval j) - if i = j then δ n else 0 := by
  obtain ⟨il,iu⟩ := t_range hn i
  obtain ⟨jl,ju⟩ := t_range hn j
  rw [xi, yj, H_product hn ⟨il.le,iu⟩ ⟨neg_le_neg ju,neg_nonpos.mpr jl.le⟩ (pair_center i j)]
  have eq : tval i + -tval j = 0 ↔ i = j := by
    constructor
    · intro a
      have b : tval i = tval j := by linarith
      have c := mul_right_cancel₀ (scales hn).1.ne' b
      apply Fin.ext
      exact_mod_cast (add_right_cancel c)
    · rintro rfl
      ring
  simp only [defect, eq]

theorem H_xi (hn : 3 ≤ (n : ℝ)) (i : Fin n) :
    H n (xi i) = (1-q n)*(4+φ (tval i)) :=
  H_x hn (t_range hn i).1.le (t_range hn i).2

theorem H_yj (hn : 3 ≤ (n : ℝ)) (j : Fin n) :
    H n (yj j) = 6+φ (-tval j)-θ n :=
  H_y hn (neg_le_neg (t_range hn j).2) (neg_nonpos.mpr (t_range hn j).1.le)

theorem initial_I (hn : 3 ≤ (n : ℝ)) : gainI n 1 = priceI n := by
  unfold gainI priceI
  simp only [one_mul, H_xi hn, (H_ends hn).2 1 le_rfl, sub_zero]
  rw [avg_mul, avg_add, avg_const hn]

theorem initial_J (hn : 3 ≤ (n : ℝ)) (j : Fin n) :
    gainJ j 1 = priceJ j - (1-q n)*θ n ∧ gainJ j 1 < priceJ j := by
  have a : gainJ j 1 = priceJ j - (1-q n)*θ n := by
    unfold gainJ priceJ
    rw [one_mul, H_yj hn, (H_ends hn).2 1 le_rfl]
    ring
  obtain ⟨_,_,_,_,_,tp,_,_,qu⟩ := scales hn
  exact ⟨a,by linarith only [a, mul_pos (show 0 < 1-q n by linarith) tp]⟩

theorem J_after_I (hn : 3 ≤ (n : ℝ)) (i j : Fin n) :
    gainJ j (xi i) = priceJ j - (1-q n)*(if i = j then δ n else 0) := by
  unfold gainJ priceJ
  rw [H_pair hn, H_xi hn]
  ring

theorem blind_J (hn : 3 ≤ (n : ℝ)) (j : Fin n) :
    avg (fun i : Fin n => gainJ j (xi i)) = priceJ j - (1-q n)*(δ n/n) ∧
    avg (fun i : Fin n => gainJ j (xi i)) < priceJ j - δ n/(2*n) := by
  have a : avg (fun i : Fin n => gainJ j (xi i)) = priceJ j - (1-q n)*(δ n/n) := by
    simp only [J_after_I hn]
    rw [avg_sub, avg_const hn, avg_mul]
    simp [avg]
  obtain ⟨_,_,_,dp,_,_,_,_,qu⟩ := scales hn
  have dn : 0 < δ n/n := div_pos dp (by linarith)
  refine ⟨a,?_⟩
  rw [show δ n/(2*n) = (δ n/n)/2 by ring]
  linarith only [a,mul_pos (show 0 < 1/2-q n by linarith) dn]

theorem priceI_bounds (hn : 3 ≤ (n : ℝ)) :
    199/50 ≤ priceI n ∧ priceI n ≤ 201/50 := by
  have bnd (i : Fin n) : 199/50 ≤ H n (xi i) ∧ H n (xi i) ≤ 201/50 := by
    obtain ⟨p,a⟩ := t_range hn i
    have mem : x n (tval i) ∈ Xband n := ⟨tval i,p.le,a,rfl⟩
    obtain ⟨_,_,l,u,_⟩ := x_box hn mem
    rw [H_xi hn]
    change 199/50 ≤ (x n (tval i)).y ∧ (x n (tval i)).y ≤ 201/50
    constructor <;> linarith
  rw [← initial_I hn, gainI]
  simp only [one_mul,(H_ends hn).2 1 le_rfl,sub_zero]
  have l := avg_mono fun i => (bnd i).1
  have u := avg_mono fun i => (bnd i).2
  rw [avg_const hn] at l u
  exact ⟨l,u⟩

theorem I_after_J (hn : 3 ≤ (n : ℝ)) (j : Fin n) :
    gainI n (yj j) = priceI n + α n * priceI n + θ n - δ n/n ∧
    gainI n (yj j) ≤ priceI n - δ n/(2*n) := by
  have eq : gainI n (yj j) = priceI n + α n * priceI n + θ n - δ n/n := by
    have pair (i : Fin n) :
        H n (yj j * xi i) = 10 + φ (tval i) + φ (-tval j) - if i = j then δ n else 0 := by
      rw [mul_comm,H_pair hn]
    have diag : avg (fun i => if i = j then δ n else 0) = δ n/n := by simp [avg]
    unfold gainI priceI
    simp only [pair,H_yj hn]
    rw [avg_sub, diag, avg_add, avg_add, avg_const hn, avg_const hn]
    have qa := (scale_identities hn).2.2.2
    linarith only [congrArg (· * (4+avg (fun i : Fin n => φ (tval i)))) qa]
  have a : 0 < α n := div_pos (scales hn).2.2.2.1 (by linarith)
  refine ⟨eq, ?_⟩
  rw [show δ n/(2*n) = 16 * α n by unfold α; ring]
  have d : δ n/n = 32 * α n := by unfold α; ring
  linarith only [eq,d,(scale_identities hn).2.2.1,
    mul_le_mul_of_nonneg_left (priceI_bounds hn).2 a.le,a]

theorem J_after_J (hn : 3 ≤ (n : ℝ)) (j k : Fin n) :
    gainJ k (yj j) ≤ H n 0 - H n (yj j) ∧
    H n 0 - H n (yj j) < 28/5 ∧ 28/5 < priceJ k := by
  obtain ⟨_,_,ρu,_,_,_,_,qp,qu⟩ := scales hn
  have bnd (i : Fin n) : 0 < yj i ∧ 6-1/50 < H n (yj i) := by
    obtain ⟨p,a⟩ := t_range hn i
    have mem : y n (-tval i) ∈ Yband n :=
      ⟨-tval i,neg_le_neg a,neg_nonpos.mpr p.le,rfl⟩
    rw [H_yj hn]
    refine ⟨?_, (y_box hn mem).2.2.1⟩
    unfold yj Y
    exact mul_pos (by norm_num) (by linarith)
  have a := (H_drop hn (mul_pos (bnd j).1 (bnd k).1).le).1
  have init := (initial_J hn k).2
  unfold gainJ at init ⊢
  rw [one_mul, (H_ends hn).2 1 le_rfl] at init
  have h₀ := (H_ends hn).1
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 1-q n by linarith)]
  · linarith only [h₀,(bnd j).2]
  · linarith only [init,qu,qp,congrArg (q n * ·) h₀,
      mul_le_mul_of_nonneg_left (bnd k).2.le (show 0 ≤ 1-q n by linarith)]

theorem I_after_I (hn : 3 ≤ (n : ℝ)) (i : Fin n) :
    gainI n (xi i) < priceI n - 1/5 := by
  obtain ⟨il,iu⟩ := t_range hn i
  have bnd (j : Fin n) : H n (xi i * xi j) ≤ 31/4 := by
    obtain ⟨jl,ju⟩ := t_range hn j
    have lo : 1 ≤ (1+tval i)*(1+tval j) := by
      linarith only [il,jl,mul_pos il jl]
    have up : (1+tval i)*(1+tval j) ≤ (1+ρ n)^2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    rw [show xi i * xi j = X^2*((1+tval i)*(1+tval j)) by unfold xi; ring,
      H_xx hn lo up]
    linarith
  have a := avg_mono bnd
  rw [avg_const hn] at a
  have mem : x n (tval i) ∈ Xband n := ⟨tval i,il.le,iu,rfl⟩
  have l : 4-1/50 < H n (xi i) := by rw [H_xi hn]; exact (x_box hn mem).2.2.1
  unfold gainI
  linarith only [a,l,(priceI_bounds hn).1]

theorem after_two (hr : 3 ≤ r) (hu : u ≤ X*(1+ρ r)) (hv : v ≤ X*(1+ρ r))
    (vp : 0 ≤ v) : H r 0 - H r (u*v) < 19/5 := by
  obtain ⟨hp,hρ,ρu,_⟩ := scales hr
  have rp : 0 < ρ r := by linarith
  have prod : u*v ≤ X^2*((1+ρ r)^2) := by
    rw [← mul_pow, sq]
    exact mul_le_mul hu hv vp (vp.trans hv)
  have a := (H_drop hr prod).1
  rw [H_xx hr (by linarith only [rp, sq_nonneg (ρ r)]) le_rfl] at a
  have up := mul_self_le_mul_self (show 0 ≤ 1+ρ r by linarith)
    (show 1+ρ r ≤ 193/192 by linarith)
  linarith only [(H_ends hr).1,a,up]

theorem after_omega (n : ℕ) (j : Fin n) (hn : 3 ≤ (n : ℝ)) :
    gainI n 0 = 0 ∧ gainJ j 0 = 0 := by
  simp only [gainI, gainJ, zero_mul, avg_const hn, sub_self]
  constructor
  · trivial
  · ring

/-! ## Projection onto the mean of the X row -/

theorem grid_mean (n : ℕ) (a : ℝ) :
    (∑ i : Fin n, ((i.val : ℝ)+1)*a) = n*((n : ℝ)+1)*a/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.cast_succ, ih]
    ring

theorem grid_moment (n : ℕ) (a m : ℝ) :
    (∑ i : Fin n, (((i.val : ℝ)+1)*a-m)^2) =
      n * ((((n : ℝ)+1)*a/2-m)^2 + a^2*((n : ℝ)^2-1)/12) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.cast_succ, ih]
    ring

theorem t_mean (hn : 3 ≤ (n : ℝ)) : avg (@tval n) = ((n : ℝ)+1)*h n/2 := by
  have ne : (n : ℝ) ≠ 0 := by linarith
  unfold avg tval
  rw [grid_mean, div_eq_iff ne]
  ring

theorem t_variance (hn : 3 ≤ (n : ℝ)) :
    avg (fun i : Fin n => (tval i - avg (@tval n))^2) =
    h n ^ 2 * ((n : ℝ)^2-1)/12 := by
  have ne : (n : ℝ) ≠ 0 := by linarith
  rw [t_mean hn]
  unfold avg tval
  rw [grid_moment, sub_self, div_eq_iff ne]
  ring

theorem projection (hn : 3 ≤ (n : ℝ)) :
    2/5 * (h n ^ 2 * ((n : ℝ)^2-1)/12) ≤ priceI n - H n (avg (@xi n)) := by
  let m := avg (@tval n)
  have ml : 0 ≤ m := by
    rw [← avg_const hn 0]
    exact avg_mono fun i => (t_range hn i).1.le
  have mu : m ≤ ρ n := by
    have a := avg_mono fun i : Fin n => (t_range hn i).2
    rwa [avg_const hn] at a
  have eq : avg (@xi n) = X*(1+m) := by
    unfold xi
    rw [avg_mul, avg_add, avg_const hn]
  have a := avg_mono fun i : Fin n => x_support hn mu (t_range hn i).2
  rw [avg_add,avg_add,avg_const hn,avg_mul,avg_sub,avg_const hn,
    avg_mul, t_variance hn] at a
  rw [eq, H_x hn ml mu]
  have bill : avg (fun i : Fin n => (x n (tval i)).y) = priceI n := by
    simp only [x]
    rw [avg_mul,avg_add,avg_const hn]
    rfl
  rw [bill,show avg (@tval n) - m = 0 from sub_self _, mul_zero, add_zero] at a
  exact le_sub_iff_add_le'.mpr a

/-! ## Scalar margins for the length argument -/

def cells (r : ℝ) := 32*r*D r
def slots (r : ℝ) := 2048*r/δ r
def searchCost (a : ℝ) := (a+1)/2 - 1/a
def η (n : ℕ) := 6*priceI n / (searchCost (slots n)+6)

theorem perturbation (hr : 3 ≤ r) : 8048/cells r < 3/20 := by
  have d : 576 ≤ D r := by
    unfold D
    linarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3) hr]
  unfold cells
  have bd : (32:ℝ)*3*576 ≤ 32*r*D r :=
    mul_le_mul (by linarith) d (by norm_num) (by linarith)
  rw [div_lt_iff (by linarith)]
  linarith

theorem charge (hn : 3 ≤ (n : ℝ)) : 0 < η n ∧ η n < α n ∧ α n < 1/10000 := by
  obtain ⟨_,_,_,dp,du,_⟩ := scales hn
  have ap : 0 < α n := div_pos dp (by linarith)
  have a : α n < 1/10000 := by
    unfold α
    rw [div_lt_iff (by linarith)]
    linarith
  have z : 1 ≤ slots n := by
    unfold slots
    rw [le_div_iff dp]
    linarith
  have l : slots n/2 < searchCost (slots n)+6 := by
    have u := one_div_le_one_div_of_le zero_lt_one z
    unfold searchCost
    linarith
  have u : 0 < searchCost (slots n)+6 := by linarith
  obtain ⟨pl,pu⟩ := priceI_bounds hn
  have id : α n * slots n = 64 := by
    unfold α slots
    field_simp
    ring
  unfold η
  refine ⟨div_pos (by linarith) u, (div_lt_iff u).mpr ?_, a⟩
  linarith only [mul_lt_mul_of_pos_left l ap,id,pu]

theorem projection_margin (hn : 3 ≤ (n : ℝ)) :
    η n < priceI n - H n (avg (@xi n)) := by
  have a : α n ≤ δ n := by
    unfold α
    rw [div_le_iff (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left hn (scales hn).2.2.2.1.le,
      (scales hn).2.2.2.1]
  apply ((charge hn).2.1.trans_le a).trans_le
  apply le_trans _ (projection hn)
  unfold δ
  have m := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3) hn
  linarith only [mul_le_mul_of_nonneg_left m (sq_nonneg (h n)),sq_nonneg (h n)]

theorem repeat_margin (hn : 3 ≤ (n : ℝ)) (i : Fin n) :
    gainI n (xi i) + 8048/cells n < priceI n - η n - 1/25 := by
  obtain ⟨_,a,b⟩ := charge hn
  linarith only [a,b,I_after_I hn i, perturbation hn]

/-! ## Perspective stability

The origin already caps the intercept of every support. This gives
a smaller constant for perturbations of the plus row.
-/
def perspective (r a b : ℝ) := a * H r (b/a)

theorem perspective_le (hr : 3 ≤ r) {a b K : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K)
    (bound : ∀ m c : ℝ, 0 ≤ m → m ≤ 2000 → 0 ≤ c →
      (∀ p ∈ knots r, c-m*p.x ≤ p.y) → a*c-m*b ≤ K) (hb : 0 ≤ b) :
    perspective r a b ≤ K := by
  rcases ha.eq_or_lt with e | p
  · simp [perspective, ← e,hK]
  unfold perspective
  rw [mul_comm, ← le_div_iff p]
  apply csSup_le ⟨0,line_zero hr _⟩
  rintro _ ⟨m,c,ml,mu,hc,rfl⟩
  rw [le_div_iff p, sub_mul, mul_assoc, div_mul_cancel₀ _ p.ne']
  by_cases h : 0 ≤ c
  · rw [mul_comm c]
    exact bound m c ml mu h hc
  · linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) p.le,
      mul_nonneg ml hb,hK]

theorem perspective_change (hr : 3 ≤ r) {a b a' b' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    perspective r a b - perspective r a' b' ≤ 23/2*|a-a'| + 2000*|b-b'| := by
  have k : 0 ≤ perspective r a' b' := mul_nonneg ha' (line_le (line_zero hr _))
  rw [sub_le_iff_le_add]
  refine perspective_le hr ha (by positivity) ?_ hb
  intro m c ml mu cl hc
  have cu := hc origin (origin_mem r)
  simp [origin] at cu
  have cmp : a'*c-m*b' ≤ perspective r a' b' := by
    rcases ha'.eq_or_lt with e | p
    · rw [← e, zero_mul]
      rw [← e] at k
      linarith only [k, mul_nonneg ml hb']
    have l : c-m*(b'/a') ≤ H r (b'/a') := line_le ⟨m,c,ml,mu,hc,rfl⟩
    have a₁ := mul_le_mul_of_nonneg_right l p.le
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ p.ne'] at a₁
    unfold perspective
    linarith only [a₁]
  linarith only [cmp,mul_le_mul_of_nonneg_left (le_abs_self (a-a')) cl,
    mul_le_mul_of_nonneg_right cu (abs_nonneg (a-a')),
    mul_le_mul_of_nonneg_left (neg_le_abs (b-b')) ml,
    mul_le_mul_of_nonneg_right mu (abs_nonneg (b-b'))]

theorem row_change (hr : 3 ≤ r) {ι : Type*} (A : Finset ι)
    (a b a' b' : ι → ℝ) (nonneg : ∀ i ∈ A,
      0 ≤ a i ∧ 0 ≤ b i ∧ 0 ≤ a' i ∧ 0 ≤ b' i)
    (plus : ∑ i ∈ A, |a i-a' i| ≤ 2/cells r)
    (minus : ∑ i ∈ A, |b i-b' i| ≤ 2/cells r)
    (hl : 0 ≤ t) (hu : t ≤ 1) :
    (∑ i ∈ A, perspective r (a i) (t*b i)) -
      (∑ i ∈ A, perspective r (a' i) (t*b' i)) ≤ 4023/cells r := by
  have one (i : ι) (hi : i ∈ A) :
      perspective r (a i) (t*b i) - perspective r (a' i) (t*b' i) ≤
      23/2 * |a i-a' i| + 2000 * |b i-b' i| := by
    obtain ⟨ap,bp,ap',bp'⟩ := nonneg i hi
    have c := perspective_change hr ap (mul_nonneg hl bp) ap' (mul_nonneg hl bp')
    rw [← mul_sub,abs_mul,abs_of_nonneg hl] at c
    linarith only [c,mul_le_mul_of_nonneg_right hu (abs_nonneg (b i-b' i))]
  have a₁ := sum_le_sum one
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum] at a₁
  rw [show 4023/cells r = 23/2*(2/cells r)+2000*(2/cells r) by ring]
  linarith only [a₁,plus,minus]

theorem sharper_repeat_margin (hn : 3 ≤ (n : ℝ)) (i : Fin n) :
    gainI n (xi i) + 4023/cells n < priceI n - η n - 3/25 := by
  obtain ⟨_,a,b⟩ := charge hn
  have c : 4023/cells n ≤ (8048/cells n)/2 := by
    rw [show (8048/cells n)/2 = 4024/cells n by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by unfold cells D; positivity)
  linarith only [a,b,c,I_after_I hn i,perturbation hn]

/-- Conditional probabilities after observing letter k once in a table of N cells. -/
def depleted {ι : Type*} [DecidableEq ι] (N : ℝ) (a : ι → ℝ) (k i : ι) :=
  (N*a i - if i=k then 1 else 0)/(N-1)

theorem deletion {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (a : ι → ℝ) {N : ℝ} (hN : 1 < N) {k : ι} (hk : k ∈ A)
    (nonneg : ∀ i ∈ A, 0 ≤ a i) (mass : ∑ i ∈ A, a i = 1) (present : 1 ≤ N*a k) :
    (∀ i ∈ A, 0 ≤ depleted N a k i) ∧ (∑ i ∈ A, depleted N a k i) = 1 ∧
    (∑ i ∈ A, |depleted N a k i - a i|) ≤ 2/N := by
  have np : 0 < N := by linarith
  have p := sub_pos.mpr hN
  have nn (i : ι) (hi : i ∈ A) : 0 ≤ depleted N a k i := by
    unfold depleted
    apply div_nonneg _ p.le
    split
    · next h => subst i; exact sub_nonneg.mpr present
    · simpa using mul_nonneg np.le (nonneg i hi)
  have sum₁ : (∑ i ∈ A, depleted N a k i) = 1 := by
    unfold depleted
    rw [← sum_div, sum_sub_distrib,← mul_sum,mass]
    simp [hk,p.ne']
  refine ⟨nn,sum₁,?_⟩
  have bnd (i : ι) (hi : i ∈ A) :
      |depleted N a k i - a i| * N ≤ depleted N a k i + if i=k then 1 else 0 := by
    have eq := div_mul_cancel₀ (N*a i - if i=k then 1 else 0) p.ne'
    change depleted N a k i * (N-1) = _ at eq
    rw [show |depleted N a k i - a i| * N = |(depleted N a k i-a i)*N| by
          rw [abs_mul,abs_of_pos np], abs_le]
    have pos : (0 : ℝ) ≤ if i=k then 1 else 0 := by split <;> norm_num
    constructor <;> linarith only [nn i hi,eq,pos]
  rw [le_div_iff np,sum_mul]
  refine (sum_le_sum bnd).trans ?_
  rw [sum_add_distrib,sum₁]
  norm_num [hk]

theorem repeat_row_bound (hr : 3 ≤ r) {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (a b : ι → ℝ) {k : ι} (hk : k ∈ A)
    (na : ∀ i ∈ A, 0 ≤ a i) (nb : ∀ i ∈ A, 0 ≤ b i)
    (ma : ∑ i ∈ A, a i = 1) (mb : ∑ i ∈ A, b i = 1)
    (pa : 1 ≤ cells r * a k) (pb : 1 ≤ cells r * b k) (hl : 0 ≤ t) (hu : t ≤ 1) :
    (∑ i ∈ A, perspective r (depleted (cells r) a k i) (t*depleted (cells r) b k i)) -
      (∑ i ∈ A, perspective r (a i) (t*b i)) ≤ 4023/cells r := by
  have hN : 1 < cells r := by
    have d : 576 ≤ D r := by
      unfold D
      linarith only [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3) hr]
    unfold cells
    linarith only [mul_le_mul (show (32:ℝ)*3 ≤ 32*r by linarith) d
      (by norm_num) (by linarith)]
  obtain ⟨na',_,da⟩ := deletion A a hN hk na ma pa
  obtain ⟨nb',_,db⟩ := deletion A b hN hk nb mb pb
  exact row_change hr A _ _ a b (fun i hi => ⟨na' i hi,nb' i hi,na i hi,nb i hi⟩)
    da db hl hu

/-! ## Strictness on the two smooth bands

These bounds use physical chords. An affine component of XY or XX
cannot satisfy such an inequality between two of its own points.
-/
theorem x_chord (hr : 3 ≤ r) (ht : 0 ≤ t) (lt : t < s) (hs : s ≤ ρ r) :
    Drop (49/50*16) (51/50*16) (x r t) (x r s) ∧ Across (x r t) (x r s) := by
  obtain ⟨_,_,_,_,_,tu⟩ := x_box hr (p := x r t) ⟨t,ht,lt.le.trans hs,rfl⟩
  obtain ⟨_,_,_,_,sl,_⟩ := x_box hr (p := x r s) ⟨s,ht.trans lt.le,hs,rfl⟩
  have ac : Across (x r t) (x r s) := by
    have a := x_support hr (lt.le.trans hs) hs
    have c := x_support hr hs (lt.le.trans hs)
    unfold Across x X
    unfold x at a c
    dsimp at a c ⊢
    refine ⟨?_,?_,?_⟩ <;> linarith only [a,c,lt,sq_pos_of_ne_zero (sub_ne_zero.mpr lt.ne)]
  unfold X at tu sl
  have p := sub_pos.mpr ac.1
  exact ⟨⟨ac.1,(mul_le_mul_of_nonneg_right (show 49/50*16 ≤ (x r s).fall by
      linarith only [sl]) p.le).trans_lt ac.2.1,
    ac.2.2.trans_le (mul_le_mul_of_nonneg_right (by linarith only [tu]) p.le)⟩,ac⟩

theorem y_chord (hr : 3 ≤ r) (ht : -ρ r ≤ t) (lt : t < s) (hs : s ≤ 0) :
    Drop (49/50*64) (51/50*64) (y r t) (y r s) ∧ Across (y r t) (y r s) := by
  obtain ⟨_,_,_,_,_,tu⟩ := y_box hr (p := y r t) ⟨t,ht,lt.le.trans hs,rfl⟩
  obtain ⟨_,_,_,_,sl,_⟩ := y_box hr (p := y r s) ⟨s,ht.trans lt.le,hs,rfl⟩
  have ac : Across (y r t) (y r s) := by
    have a : s ≤ 1/192 := by linarith
    have c := lt.le.trans a
    unfold Across y Y
    dsimp
    refine ⟨?_,?_,?_⟩ <;> linarith only [strong_support c a,strong_support a c,lt,
      sq_pos_of_ne_zero (sub_ne_zero.mpr lt.ne)]
  unfold Y at tu sl
  have p := sub_pos.mpr ac.1
  exact ⟨⟨ac.1,(mul_le_mul_of_nonneg_right (show 49/50*64 ≤ (y r s).fall by
      linarith only [sl]) p.le).trans_lt ac.2.1,
    ac.2.2.trans_le (mul_le_mul_of_nonneg_right (by linarith only [tu]) p.le)⟩,ac⟩

/-- A strict chord inequality at every interior point follows from strict
separation on the two subchords. -/
theorem strict_chord (l : Across p w) (a : Across w z) :
    w.y * (z.x-p.x) < p.y * (z.x-w.x) + z.y * (w.x-p.x) := by
  linarith only [mul_lt_mul_of_pos_right l.2.1 (sub_pos.mpr a.1),
    mul_lt_mul_of_pos_right a.2.2 (sub_pos.mpr l.1)]

/-! ## The actual interpolated line across an adjacent XY gap -/

theorem adjacent_gap (hr : 3 ≤ r) (hd : center r d) (he : center r e)
    (step : e-d = h r) (ht : 0 ≤ t) (hu : t ≤ 1) :
    H r ((1-t)*(X*Y*(1+d)) + t*(X*Y*(1+e-b r))) =
    (1-t)*small r d (1+d) + t*small r e (1+e-b r) := by
  have hp := (scales hr).1
  have bp : 0 ≤ b r := by unfold b; positivity
  let a := xy r d (1+d)
  let c := xy r e (1+e-b r)
  have am : a ∈ XYband r := ⟨d,1+d,hd,⟨by linarith,le_rfl⟩,rfl⟩
  have cm : c ∈ XYband r := ⟨e,1+e-b r,he,⟨le_rfl,by linarith⟩,rfl⟩
  have ab : a.x < c.x := by
    dsimp only [a,c,xy,X,Y,b]
    linarith only [step,hp]
  refine H_gap hr (p := a) (w := c) (by simp [knots,am])
    (by simp [knots,cm]) ab ?_ ht hu
  intro w hw
  have l := (xy_box hr am).1
  have u := (xy_box hr cm).2.1
  unfold X Y at l u
  rcases hw with (((((h | h) | h) | h) | h) | h)
  · left
    rw [Set.mem_singleton_iff.mp h]
    change 0 ≤ a.x
    linarith only [l]
  · obtain ⟨f,v,hf,⟨vl,vu⟩,rfl⟩ := h
    dsimp only [a,c,xy,X,Y]
    rcases lt_or_ge f e with fe | ef
    · left
      linarith only [hf.sep he hr fe,step,vu]
    · right
      linarith only [ef,vl]
  · exact Or.inr (second_connector (xy_box hr cm) (xx_box hr h)).1.1.le
  · right
    have m := (y_box hr h).1
    unfold Y at m
    linarith only [u,m]
  · right
    have m := (x_box hr h).1
    unfold X at m
    linarith only [u,m]
  · right
    rw [Set.mem_singleton_iff.mp h]
    change c.x ≤ 1
    linarith only [u]

/-- Two distinct inputs with equality at their midpoint rule out global
strict convexity even within the smallest band. -/
theorem affine_witness (hr : 3 ≤ r) :
    ∃ l a : ℝ, 0 < l ∧ l < a ∧ a < 1 ∧
      H r ((l+a)/2) = (H r l + H r a)/2 := by
  obtain ⟨hp,hρ,ρu,_⟩ := scales hr
  have c : center r 0 := by
    refine ⟨0,?_,?_,?_⟩ <;> norm_num <;> linarith
  have bp : 0 < b r := by unfold b; positivity
  have bu : b r < 1 := by unfold b; linarith
  refine ⟨X*Y*(1-b r),X*Y*1,?_,?_,?_,?_⟩
  · unfold X Y
    linarith
  · unfold X Y
    linarith
  · norm_num [X,Y]
  rw [show (X*Y*(1-b r)+X*Y*1)/2 = X*Y*(1-b r/2) by ring,
    H_xy hr c (u := 1-b r/2) ⟨by linarith,by linarith⟩,
    H_xy hr c (u := 1-b r) ⟨by linarith,by linarith⟩,
    H_xy hr c (u := 1) ⟨by linarith,by linarith⟩]
  unfold small
  ring

/-! ## The score after erasing the pair of labels

Sum first in unnormalized units, one per admissible ordered pair.
The zero-ratio exit has score H(0) regardless of the group.
-/

abbrev Pair (n : ℕ) := Fin n × Fin n
def pairs (n : ℕ) : Finset (Pair n) :=
  (univ ×ˢ univ).filter fun a : Pair n => a.1 ≠ a.2
def code (a : Pair n) : ℤ := a.1.val - (a.2.val : ℤ)
def ratio (a : Pair n) := xi a.1 * yj a.2
def merged (A : Finset (Pair n)) :=
  (1-q n)*perspective n A.card (∑ a ∈ A, ratio a) + (A.card : ℝ)*(q n*H n 0)
def Zscore (n : ℕ) :=
  (∑ z ∈ (pairs n).image code, merged ((pairs n).filter (fun a => code a = z))) /
    ((n : ℝ)*((n : ℝ)-1))

theorem group_merge (hn : 3 ≤ (n : ℝ)) (A : Finset (Pair n)) {z : ℤ}
    (same : ∀ a ∈ A, code a = z) :
    perspective n A.card (∑ a ∈ A, ratio a) = ∑ a ∈ A, H n (ratio a) := by
  rcases A.eq_empty_or_nonempty with e | ne
  · simp [e,perspective]
  have cp : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  let d := (z : ℝ)*h n
  have eq (a : Pair n) (ha : a ∈ A) : tval a.1 + -tval a.2 = d := by
    dsimp only [d]
    rw [← same a ha]
    unfold tval code
    push_cast
    ring
  obtain ⟨a,ha⟩ := ne
  have hd : center n d := by rw [← eq a ha]; exact pair_center a.1 a.2
  let f (a : Pair n) := (1+tval a.1)*(1+ -tval a.2)
  have val (a : Pair n) : X*Y*f a = ratio a := by
    dsimp only [f,ratio,xi,yj]
    ring
  have good (a : Pair n) (ha : a ∈ A) : inside n d (f a) := by
    obtain ⟨il,iu⟩ := t_range hn a.1
    obtain ⟨jl,ju⟩ := t_range hn a.2
    rw [← eq a ha]
    exact in_segment hn ⟨il.le,iu⟩ ⟨neg_le_neg ju,neg_nonpos.mpr jl.le⟩
  have mass : (∑ _a ∈ A, 1/(A.card : ℝ)) = 1 := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ cp.ne']
  have m := H_merge hn hd A (fun _ => 1/A.card) f (fun _ _ => by positivity) mass good
  simp only [val, ← mul_sum, one_div, ← div_eq_inv_mul] at m
  rw [← sum_div,← sum_div] at m
  unfold perspective
  rw [m,mul_div_cancel₀ _ cp.ne']

theorem marginal_sums (f g : Fin n → ℝ) :
    (∑ a ∈ pairs n, (f a.1 + g a.2)) =
    ((n : ℝ)-1) * ((∑ i, f i) + (∑ j, g j)) := by
  have row (i : Fin n) : (∑ j : Fin n, if i ≠ j then f i else 0) =
      ((n : ℝ)-1)*f i := by
    have eq (j : Fin n) : (if i ≠ j then f i else 0) =
        f i - (if i = j then f i else 0) := by by_cases h : i=j <;> simp [h]
    simp only [eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp [sub_mul]
  have col (j : Fin n) : (∑ i : Fin n, if i ≠ j then g j else 0) =
      ((n : ℝ)-1)*g j := by
    have eq (i : Fin n) : (if i ≠ j then g j else 0) =
        g j - (if i = j then g j else 0) := by by_cases h : i=j <;> simp [h]
    simp only [eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp [sub_mul]
  unfold pairs
  rw [sum_add_distrib,sum_filter,sum_filter,sum_product,sum_product_right]
  simp only [row,col,← mul_sum,mul_add]

theorem Z_bill (hn : 3 ≤ (n : ℝ)) :
    Zscore n = priceI n + avg (@priceJ n) := by
  let F (a : Pair n) := H n (xi a.1) + priceJ a.2
  have classEq (z : ℤ) :
      merged ((pairs n).filter (fun a => code a = z)) =
      ∑ a ∈ (pairs n).filter (fun a => code a = z), F a := by
    let A := (pairs n).filter (fun a => code a = z)
    have same : ∀ a ∈ A, code a = z := fun a ha => (mem_filter.mp ha).2
    change merged A = ∑ a ∈ A, F a
    unfold merged
    rw [group_merge hn A same,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro a ha
    have off : a.1 ≠ a.2 := (mem_filter.mp (mem_filter.mp ha).1).2
    have j := J_after_I hn a.1 a.2
    rw [if_neg off] at j
    unfold gainJ at j
    dsimp only [F,ratio]
    linarith only [j]
  have map : ∀ a ∈ pairs n, code a ∈ (pairs n).image code :=
    fun a ha => mem_image_of_mem code ha
  have b : avg (fun i : Fin n => H n (xi i)) = priceI n := by
    have hi := initial_I hn
    simpa only [gainI,one_mul,(H_ends hn).2 1 le_rfl,sub_zero] using hi
  unfold Zscore
  simp only [classEq]
  rw [sum_fiberwise_of_maps_to map F]
  dsimp only [F]
  rw [marginal_sums (fun i : Fin n => H n (xi i)) (@priceJ n),← b]
  unfold avg
  have np : (0 : ℝ) < n := by linarith
  have den := mul_pos np (show (0:ℝ) < (n:ℝ)-1 by linarith)
  rw [← add_div, div_eq_div_iff den.ne' np.ne']
  ring

end QPCubic

#print axioms QPCubic.product_score
#print axioms QPCubic.gap_slope
#print axioms QPCubic.cross_segments
#print axioms QPCubic.full_chain
#print axioms QPCubic.H_at
#print axioms QPCubic.H_gap
#print axioms QPCubic.adjacent_gap
#print axioms QPCubic.affine_witness
#print axioms QPCubic.H_convex
#print axioms QPCubic.H_drop
#print axioms QPCubic.H_merge
#print axioms QPCubic.x_chord
#print axioms QPCubic.y_chord
#print axioms QPCubic.H_pair
#print axioms QPCubic.initial_I
#print axioms QPCubic.initial_J
#print axioms QPCubic.J_after_I
#print axioms QPCubic.blind_J
#print axioms QPCubic.I_after_J
#print axioms QPCubic.J_after_J
#print axioms QPCubic.I_after_I
#print axioms QPCubic.after_two
#print axioms QPCubic.projection
#print axioms QPCubic.projection_margin
#print axioms QPCubic.repeat_row_bound
#print axioms QPCubic.sharper_repeat_margin
#print axioms QPCubic.Z_bill
