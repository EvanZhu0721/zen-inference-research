import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Strict separation for two sequential reports

The ratios live on the positive unread supports. All expectations below are
finite sums over those supports. The proof uses two supporting lines at one
reservation and a finite family of strict affine inequalities.
-/

noncomputable section
namespace BundleBad

open Finset

/-- A strict constraint can hold for all sufficiently small positive changes. -/
def Small (p : ℝ → Prop) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ d : ℝ, 0 < d → d ≤ b → p d

namespace Small

theorem pick {p : ℝ → Prop} (h : Small p) : ∃ d : ℝ, 0 < d ∧ p d := by
  obtain ⟨b, hb, hp⟩ := h
  exact ⟨b, hb, hp b hb le_rfl⟩

theorem imp {p q : ℝ → Prop} (h : Small p) (f : ∀ d, p d → q d) : Small q := by
  obtain ⟨b, hb, hp⟩ := h
  exact ⟨b, hb, fun d hd hdb => f d (hp d hd hdb)⟩

theorem both {p q : ℝ → Prop} (h : Small p) (k : Small q) :
    Small (fun d => p d ∧ q d) := by
  obtain ⟨b, hb, hp⟩ := h
  obtain ⟨c, hc, hq⟩ := k
  exact ⟨min b c, lt_min hb hc, fun d hd hdc =>
    ⟨hp d hd (le_min_iff.mp hdc).1, hq d hd (le_min_iff.mp hdc).2⟩⟩

theorem all {I : Type} [Fintype I] {p : I → ℝ → Prop} (h : ∀ i, Small (p i)) :
    Small (fun d => ∀ i, p i d) := by
  classical
  suffices hs : ∀ s : Finset I, Small (fun d => ∀ i ∈ s, p i d) from
    (hs univ).imp (fun _ hd i => hd i (mem_univ _))
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s _ ih =>
    exact ((h a).both ih).imp fun d hd i hi => by
      rcases mem_insert.mp hi with rfl | hi
      · exact hd.1
      · exact hd.2 i hi

theorem affine {a b : ℝ} (h : a < b) (m n : ℝ) :
    Small (fun d => a + m * d < b + n * d) := by
  by_cases hmn : n < m
  · refine ⟨((b-a)/2)/(m-n), div_pos (half_pos (sub_pos.mpr h)) (sub_pos.mpr hmn), ?_⟩
    intro d _ hd
    have := (le_div_iff (sub_pos.mpr hmn)).mp hd
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro d hd _
    exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_right (le_of_not_gt hmn) hd.le)

end Small

structure Device (I : Type) [Fintype I] where
  a : I → ℝ
  r : I → ℝ
  pos : ∀ i, 0 < a i
  nn : ∀ i, 0 ≤ r i
  total : ∑ i, a i = 1
  mean_le : ∑ i, a i * r i ≤ 1

variable {I J : Type} [Fintype I] [Fintype J]

namespace Device

variable (E : Device I)

def avg (f : I → ℝ) := ∑ i, E.a i * f i
def mean := E.avg E.r
def rho := E.avg fun i => if 0 < E.r i then 1 else 0
def onePositive := ∃ i, 0 < E.r i ∧ ∀ j, 0 < E.r j → E.r j = E.r i

theorem avg_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : E.avg f = E.avg g :=
  congrArg E.avg (funext h)

theorem mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : E.avg f ≤ E.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (E.pos i).le

theorem strict {f g : I → ℝ} (h : ∀ i, f i ≤ g i) (i : I) (hi : f i < g i) :
    E.avg f < E.avg g :=
  sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (E.pos j).le)
    ⟨i, mem_univ i, mul_lt_mul_of_pos_left hi (E.pos i)⟩

theorem atom {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (i : I) : E.a i * f i ≤ E.avg f :=
  single_le_sum (f := fun j => E.a j * f j)
    (fun j _ => mul_nonneg (E.pos j).le (hf j)) (mem_univ i)

theorem const (k : ℝ) : E.avg (fun _ => k) = k := by
  rw [avg, ← sum_mul, E.total, one_mul]

theorem add (f g : I → ℝ) :
    E.avg (fun i => f i + g i) = E.avg f + E.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : I → ℝ) :
    E.avg (fun i => f i - g i) = E.avg f - E.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem scale (k : ℝ) (f : I → ℝ) : E.avg (fun i => k * f i) = k * E.avg f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem affine (f g : I → ℝ) (d : ℝ) :
    E.avg (fun i => f i + g i * d) = E.avg f + E.avg g * d := by
  simp only [avg, mul_add, sum_add_distrib, sum_mul, mul_assoc]

theorem mean_nn : 0 ≤ E.mean :=
  sum_nonneg fun i _ => mul_nonneg (E.pos i).le (E.nn i)


end Device

variable (E : Device I) (W : Device J)

def joint (f : I → J → ℝ) := E.avg fun i => W.avg (f i)

theorem joint_affine (f g : I → J → ℝ) (k : ℝ) :
    joint E W (fun i j => f i j + g i j * k) = joint E W f + joint E W g * k := by
  simp only [joint, Device.affine]

theorem joint_cost (f g : I → J → ℝ) (h : ∀ i j, f i j ≤ g i j) (i : I) (j : J) :
    E.a i * W.a j * (g i j - f i j) ≤ joint E W g - joint E W f := by
  have hw (i : I) (j : J) : 0 ≤ g i j - f i j := sub_nonneg.mpr (h i j)
  have h0 (i : I) : 0 ≤ W.avg (fun j => g i j - f i j) := by
    rw [W.sub]
    exact sub_nonneg.mpr (W.mono (h i))
  have h1 := (mul_le_mul_of_nonneg_left (W.atom (hw i) j) (E.pos i).le).trans
    (E.atom h0 i)
  simpa only [joint, Device.sub, mul_assoc] using h1


/-- The two safe alternatives of Theorem 1, for a supplied maximum R. -/
def casesOfTheorem (R : ℝ) : Prop :=
  R ≤ 1 ∨ E.rho = 0 ∨
    (E.onePositive ∧ (R-1)*(1-E.mean) ≤ (E.mean-E.rho)*(1-W.mean))

section Slopes

/-- The scale a will turn these two coefficients into probabilities a*x and a*(x+1). -/
def factor (x cut t : ℝ) : ℝ := if t < cut then x else x+1

def early (x cut : ℝ) :=
  joint E W fun i j => factor x cut (E.r i * W.r j) * (1 - E.r i * W.r j)

def late (x cut l : ℝ) :=
  W.avg fun j => factor x cut (l * W.r j) * (1 - W.r j)

def peak (R : ℝ) := W.avg fun j => if W.r j = R then 1 else 0

theorem peak_pos (z : J) : 0 < peak W (W.r z) := by
  have h := W.atom (f := fun j => if W.r j = W.r z then 1 else 0)
    (fun _ => by dsimp only; split <;> norm_num) z
  simpa only [if_true, mul_one] using lt_of_lt_of_le (by simpa using W.pos z) h

theorem peak_line {R l : ℝ} (hR : ∀ j, W.r j ≤ R) (hl : 0 < l) (x y : ℝ) :
    W.avg (fun j => factor x (l*R) (l*W.r j) * (1 - y*W.r j)) =
      x*(1-y*W.mean) + (1-y*R)*peak W R := by
  calc
    _ = W.avg (fun j => x*(1-y*W.r j) + (1-y*R)*(if W.r j = R then 1 else 0)) := by
      apply W.avg_congr
      intro j
      rcases (hR j).eq_or_lt with hj | hj
      · simp [factor, hj]
        ring
      · simp [factor, mul_lt_mul_of_pos_left hj hl, hj.ne]
    _ = _ := by
      rw [W.add, W.scale, W.scale, W.sub, W.const, W.scale]
      rfl

theorem late_line {R l : ℝ} (hR : ∀ j, W.r j ≤ R) (hl : 0 < l) (x : ℝ) :
    late W x (l*R) l = x*(1-W.mean) - peak W R*(R-1) := by
  have h := peak_line W hR hl x 1
  simp only [one_mul] at h
  rw [late, h]
  ring

theorem early_line {R l : ℝ} (hR : ∀ j, W.r j ≤ R) (hr : 0 < R) (hl : 0 < l)
    (hone : ∀ i, 0 < E.r i → E.r i = l) (x : ℝ) :
    early E W x (l*R) = x*(1-E.mean*W.mean) - peak W R*(E.mean*R-E.rho) := by
  calc
    _ = E.avg (fun i => x*(1-W.mean*E.r i) +
        peak W R*((if 0 < E.r i then 1 else 0) - R*E.r i)) := by
      apply E.avg_congr
      intro i
      rcases (E.nn i).eq_or_lt with hi | hi
      · simp only [← hi, zero_mul, factor, if_pos (mul_pos hl hr)]
        simp [W.const]
      · dsimp only
        rw [if_pos hi, hone i hi, peak_line W hR hl]
        ring
    _ = _ := by
      rw [E.add, E.scale, E.scale, E.sub, E.sub, E.const, E.scale, E.scale]
      unfold Device.mean Device.rho
      ring

/-- A strict feasible interval, including the case B = 0. -/
theorem wedge {A B C F : ℝ} (ha : 0 < A) (hf : 0 < F) (hc : C*B < F*A) :
    ∃ x : ℝ, 0 < x ∧ C < x*A ∧ x*B < F := by
  let t := max 0 (C/A)
  have ht : 0 ≤ t := le_max_left _ _
  have htA : C ≤ t*A := (div_le_iff ha).mp (le_max_right _ _)
  have htB : t*B < F := by
    dsimp only [t]
    rcases le_total 0 (C/A) with h | h
    · rw [max_eq_right h, div_mul_eq_mul_div]
      exact (div_lt_iff ha).mpr hc
    · rwa [max_eq_left h, zero_mul]
  obtain ⟨d, hd, hdB⟩ := (Small.affine htB B 0).pick
  exact ⟨t+d, by linarith, by linarith [mul_pos hd ha], by linarith⟩

theorem single_slopes {R l : ℝ} (hR : ∀ j, W.r j ≤ R) (hr : 1 < R) (hl : 0 < l)
    (hp : 0 < peak W R) (hone : ∀ i, 0 < E.r i → E.r i = l)
    (hbad : (E.mean-E.rho)*(1-W.mean) < (R-1)*(1-E.mean)) :
    ∃ x, 0 < x ∧ late W x (l*R) l < 0 ∧ 0 ≤ early E W x (l*R) := by
  have he : E.mean ≤ 1 := E.mean_le
  have hw : W.mean ≤ 1 := W.mean_le
  have hA : 0 < 1 - E.mean*W.mean := by
    rcases he.eq_or_lt with h | h
    · rw [h, one_mul]
      rcases hw.eq_or_lt with h' | h'
      · rw [h, h'] at hbad
        linarith
      · linarith
    · linarith [mul_le_mul_of_nonneg_left hw E.mean_nn]
  have hcross : peak W R*(E.mean*R-E.rho)*(1-W.mean) <
      peak W R*(R-1)*(1-E.mean*W.mean) := by
    linarith only [mul_lt_mul_of_pos_left hbad hp]
  obtain ⟨x, hx, ha, hb⟩ := wedge hA (mul_pos hp (sub_pos.mpr hr)) hcross
  exact ⟨x, hx, by rw [late_line W hR hl]; linarith,
    by rw [early_line E W hR (by linarith) hl hone]; linarith⟩

/-- A report to improve, with either a nonnegative global slope or a strictly
larger product elsewhere. Equal ratios may occur on many symbols. -/
theorem select_report (im : I) (z : J) (hm : ∀ i, E.r i ≤ E.r im)
    (hz : ∀ j, W.r j ≤ W.r z) (bad : ¬ casesOfTheorem E W (W.r z)) :
    ∃ i x, 0 < E.r i ∧ 0 < x ∧ late W x (E.r i * W.r z) (E.r i) < 0 ∧
      (0 ≤ early E W x (E.r i * W.r z) ∨ E.r i < E.r im) := by
  have hr : 1 < W.r z := lt_of_not_ge fun h => bad (.inl h)
  have hp := peak_pos W z
  have htop : 0 < E.r im := by
    by_contra h
    have he : E.rho = 0 := by
      refine (E.avg_congr (g := fun _ => 0) fun i => ?_).trans (E.const 0)
      exact if_neg (not_lt.mpr ((hm i).trans (le_of_not_gt h)))
    exact bad (.inr (.inl he))
  by_cases h : ∀ i, 0 < E.r i → E.r i = E.r im
  · have hbad : (E.mean-E.rho)*(1-W.mean) < (W.r z-1)*(1-E.mean) :=
      lt_of_not_ge fun he => bad (.inr (.inr ⟨⟨im, htop, h⟩, he⟩))
    obtain ⟨x, hx, hl, ha⟩ := single_slopes E W hz hr htop hp h hbad
    exact ⟨im, x, htop, hx, hl, .inl ha⟩
  · push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    obtain ⟨x, hx, hd⟩ := (Small.affine (mul_pos hp (sub_pos.mpr hr)) (1-W.mean) 0).pick
    exact ⟨i, x, hi, hx, by rw [late_line W hz hi]; linarith,
      .inr ((hm i).lt_of_ne hne)⟩

end Slopes


section Geometry

/-- Input mass after two bundled reports with product t. -/
def bm (p t u : ℝ) := u + t*(p-u)

/-- Compare the two common demands, before scaling them by a. -/
def separated (x cut P U t : ℝ) : Prop :=
  if t < cut then x * bm P t U < (x+1)*bm 1 t U
  else (x+1)*bm 1 t U < x * bm P t U

/-- Construct a strict switch even when the cutoff itself is an atom.
K is just above U/cut, uniformly for the finitely many products below cut. -/
theorem choose_P {U x cut : ℝ} (hu : 0 < U) (hu1 : U ≤ 1)
    (hx : 0 < x) (hc : 0 < cut) :
    ∃ P, 1 < P ∧ ∀ i j, separated x cut P U (E.r i * W.r j) := by
  have hs : Small (fun d => ∀ i j, E.r i * W.r j < cut →
      E.r i * W.r j * (U/cut+d) < U) := by
    apply Small.all
    intro i
    apply Small.all
    intro j
    by_cases h : E.r i * W.r j < cut
    · have h0 : E.r i * W.r j * (U/cut) < U := by
        have := mul_lt_mul_of_pos_right h (div_pos hu hc)
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      exact (Small.affine h0 (E.r i * W.r j) 0).imp fun d hd _ => by linarith
    · exact ⟨1, by norm_num, fun _ _ _ h' => (h h').elim⟩
  obtain ⟨d, hd, hd'⟩ := hs.pick
  let K := U/cut + d
  have hk : 0 < K := add_pos (div_pos hu hc) hd
  have hcut : U < cut * K := by
    dsimp only [K]
    rw [mul_add, mul_div_cancel₀ _ hc.ne']
    linarith [mul_pos hc hd]
  let P := 1 + (1-U+K)/x
  have hp : 1 < P := lt_add_of_pos_right _ (div_pos (by linarith) hx)
  have he : x*(P-1) = 1-U+K := by
    dsimp only [P]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hx.ne']
  refine ⟨P, hp, fun i j => ?_⟩
  let t := E.r i * W.r j
  have hid : x*bm P t U - (x+1)*bm 1 t U = t*K - U := by
    unfold bm
    linarith only [congrArg (fun b => t*b) he]
  change separated x cut P U t
  unfold separated
  split
  next ht =>
    have hh : t*K < U := hd' i j ht
    linarith only [hh, hid]
  next ht =>
    have hh := hcut.trans_le (mul_le_mul_of_nonneg_right (le_of_not_gt ht) hk.le)
    linarith only [hh, hid]

/-- A bundled upper bound that is tight at U. The second option charges
one maximum-product atom of probability p for exceeding its supply. -/
def supported (a x U T D p : ℝ) : Prop :=
  (U = 1 ∧ 0 ≤ D) ∨
  (D < 0 ∧ a*(x+1)*bm 1 T U = U ∧ 0 ≤ a*D + p*(1-a*(x+1)*(1-T)))

theorem choose_anchor {x T p : ℝ} (hx : 0 < x) (ht : 0 < T) (hp : 0 < p) (D : ℝ) :
    ∃ a U : ℝ, 0 < a ∧ a*(x+1) < 1 ∧ 0 < U ∧ U ≤ 1 ∧
      a*(x+1)*bm 1 T U ≤ U ∧ supported a x U T D p := by
  have hs := (Small.affine (zero_lt_one : (0:ℝ) < 1) (x+1) 0).both
    (Small.affine hp 0 (D-p*(x+1)*(1-T)))
  obtain ⟨a, ha, ha1, ha2⟩ := hs.pick
  have h1 : a*(x+1) < 1 := by linarith only [ha1]
  rcases le_or_gt 0 D with hd | hd
  · exact ⟨a, 1, ha, h1, one_pos, le_rfl, by simpa [bm] using h1.le, .inl ⟨rfl, hd⟩⟩
  · let h := a*(x+1)
    have hh : 0 < h := by dsimp only [h]; positivity
    have hd0 : 0 < 1-h+h*T := add_pos (sub_pos.mpr h1) (mul_pos hh ht)
    let U := (h*T)/(1-h+h*T)
    have hu : 0 < U := div_pos (mul_pos hh ht) hd0
    have hu1 : U ≤ 1 := (div_le_iff hd0).mpr (by change h < 1 at h1; linarith)
    have he : h*bm 1 T U = U := by
      unfold bm
      have : U*(1-h+h*T) = h*T := div_mul_cancel₀ _ hd0.ne'
      linarith only [this]
    exact ⟨a, U, ha, h1, hu, hu1, he.le, .inr ⟨hd, he, by linarith only [ha2]⟩⟩

theorem supply_le {a x U T t : ℝ} (ha : 0 < a) (hx : 0 < x) (hu : U ≤ 1)
    (hs : a*(x+1)*bm 1 T U ≤ U) (ht : t ≤ T) : a*(x+1)*bm 1 t U ≤ U := by
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_left (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hu)) _

theorem supply_lt {a x U T t : ℝ} (ha : 0 < a) (hx : 0 < x) (hh : a*(x+1) < 1)
    (hu : U ≤ 1) (hs : a*(x+1)*bm 1 T U ≤ U) (ht : U = 1 ∨ t < T) :
    a*(x+1)*bm 1 t U < U := by
  rcases hu.eq_or_lt with h | h
  · simpa [h, bm] using hh
  · have h' := ht.resolve_left h.ne
    apply lt_of_lt_of_le _ hs
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact add_lt_add_left (mul_lt_mul_of_pos_right h' (sub_pos.mpr h)) _

/-- Normalized post-report mass, with a possible read between reports. -/
def mass (p l r u w : ℝ) := w + r*((u-w) + l*(p-u))

theorem mass_idle (p l r u : ℝ) : mass p l r u u = bm p (l*r) u := by
  unfold mass bm
  ring

theorem mass_step (p l r U d : ℝ) :
    mass p l r U (U-d) = bm p (l*r) U + (r-1)*d := by
  unfold mass bm
  ring

/-- Only column one overlaps for the initial rows. -/
def cap (a x w A B : ℝ) := min w (min (a*(x+1)*A) (a*x*B))

def line (a x cut P t u : ℝ) :=
  if t < cut then a*x*bm P t u else a*(x+1)*bm 1 t u

theorem line_shift (a x cut P t U u : ℝ) :
    line a x cut P t u = line a x cut P t U +
      factor x cut t * (1-t) * (a*(u-U)) := by
  unfold line factor bm
  split <;> ring

theorem cap_le (a x cut P t u : ℝ) :
    cap a x u (bm 1 t u) (bm P t u) ≤ line a x cut P t u := by
  apply le_trans (min_le_right _ _)
  unfold line
  split
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem cap_eq {a x cut P t U : ℝ} (ha : 0 < a) (hsep : separated x cut P U t)
    (hs : a*(x+1)*bm 1 t U ≤ U) :
    cap a x U (bm 1 t U) (bm P t U) = line a x cut P t U := by
  unfold cap line
  rw [min_eq_right ((min_le_left _ _).trans hs)]
  unfold separated at hsep
  split <;> rename_i ht
  · rw [if_pos ht] at hsep
    exact min_eq_right (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hsep.le ha.le))
  · rw [if_neg ht] at hsep
    exact min_eq_left (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hsep.le ha.le))

end Geometry


section Comparison

def bare (a x P u : ℝ) (w : I → ℝ) :=
  joint E W fun i j => cap a x (w i)
    (mass 1 (E.r i) (W.r j) u (w i)) (mass P (E.r i) (W.r j) u (w i))

def bound (a x cut P U : ℝ) :=
  joint E W fun i j => line a x cut P (E.r i * W.r j) U

theorem bound_shift (a x cut P U u : ℝ) :
    bound E W a x cut P u = bound E W a x cut P U +
      early E W x cut * (a*(u-U)) := by
  unfold bound early
  rw [← joint_affine]
  apply E.avg_congr
  intro i
  apply W.avg_congr
  intro j
  exact line_shift _ _ _ _ _ _ _

/-- The same bound applies to every bundled choice. For a negative slope,
the one atom at (im,z) pays for the entire change to the left of U. -/
theorem bundled_le (im : I) (z : J) {a x cut P U : ℝ}
    (ha : 0 < a) (hc : cut ≤ E.r im * W.r z)
    (hs : supported a x U (E.r im * W.r z) (early E W x cut) (E.a im * W.a z))
    (u : ℝ) (hu : u ≤ 1) :
    bare E W a x P u (fun _ => u) ≤ bound E W a x cut P U := by
  let f := fun i j => cap a x u (bm 1 (E.r i * W.r j) u) (bm P (E.r i * W.r j) u)
  let g := fun i j => line a x cut P (E.r i * W.r j) u
  have hfg : ∀ i j, f i j ≤ g i j := fun i j => cap_le _ _ _ _ _ _
  have hle : joint E W f ≤ joint E W g :=
    E.mono fun i => W.mono (hfg i)
  have heq : joint E W g = bound E W a x cut P U + early E W x cut * (a*(u-U)) :=
    bound_shift E W _ _ _ _ _ _
  simp only [bare, mass_idle]
  change joint E W f ≤ _
  rcases hs with ⟨rfl, hd⟩ | ⟨hd, he, hp⟩
  · have h := mul_nonpos_of_nonneg_of_nonpos hd
      (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hu))
    linarith only [hle, heq, h]
  · rcases le_total U u with h | h
    · have h' := mul_nonpos_of_nonpos_of_nonneg hd.le
        (mul_nonneg ha.le (sub_nonneg.mpr h))
      linarith only [hle, heq, h']
    · have hgap := joint_cost E W f g hfg im z
      have hf : f im z ≤ u := min_le_left _ _
      have hg : g im z = U + a*(x+1)*(1-E.r im * W.r z)*(u-U) := by
        dsimp only [g, line]
        rw [if_neg (not_lt.mpr hc)]
        unfold bm at he ⊢
        linarith only [he]
      have hcost := mul_le_mul_of_nonneg_left hf (mul_pos (E.pos im) (W.pos z)).le
      rw [hg] at hgap
      linarith only [hgap, heq, hcost, mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr h)]

/-- Exact local change for a read of size d on one report. The strict
inequalities keep both the winning column and the supply constraint fixed. -/
theorem step_eq {a x cut P U l r : ℝ} (ha : 0 < a)
    (hsep : separated x cut P U (l*r)) (hs : a*(x+1)*bm 1 (l*r) U < U) :
    Small (fun d => cap a x (U-d) (mass 1 l r U (U-d)) (mass P l r U (U-d)) =
      line a x cut P (l*r) U + factor x cut (l*r) * (1-r) * (-(a*d))) := by
  have h1 := Small.affine hs (a*(x+1)*(r-1)) (-1)
  unfold separated at hsep
  split at hsep <;> rename_i ht
  · have h2 := Small.affine (mul_lt_mul_of_pos_left hsep ha) (a*x*(r-1)) (a*(x+1)*(r-1))
    apply (h1.both h2).imp
    rintro d ⟨hd, hd'⟩
    rw [cap, mass_step, mass_step, line, factor, if_pos ht, if_pos ht]
    rw [min_eq_right (show a*x*(bm P (l*r) U + (r-1)*d) ≤
        a*(x+1)*(bm 1 (l*r) U + (r-1)*d) by linarith only [hd'])]
    rw [min_eq_right (by linarith only [hd, hd'])]
    ring
  · have h2 := Small.affine (mul_lt_mul_of_pos_left hsep ha) (a*(x+1)*(r-1)) (a*x*(r-1))
    apply (h1.both h2).imp
    rintro d ⟨hd, hd'⟩
    rw [cap, mass_step, mass_step, line, factor, if_neg ht, if_neg ht]
    rw [min_eq_left (show a*(x+1)*(bm 1 (l*r) U + (r-1)*d) ≤
        a*x*(bm P (l*r) U + (r-1)*d) by linarith only [hd'])]
    rw [min_eq_right (by linarith only [hd])]
    ring

/-- w is chosen after E and before W. It depends on just one equality test. -/
theorem improve (i : I) {a x cut P U : ℝ} (ha : 0 < a) (hu : 0 < U)
    (hsep : ∀ k j, separated x cut P U (E.r k * W.r j))
    (hs : ∀ k j, a*(x+1)*bm 1 (E.r k * W.r j) U ≤ U)
    (hlt : ∀ j, a*(x+1)*bm 1 (E.r i * W.r j) U < U)
    (hd : late W x cut (E.r i) < 0) :
    ∃ w : I → ℝ, (∀ k, 0 ≤ w k ∧ w k ≤ U) ∧
      bound E W a x cut P U < bare E W a x P U w := by
  classical
  have steps := Small.all (fun j => step_eq ha (hsep i j) (hlt j))
  obtain ⟨d, hd0, hdU, hd'⟩ := ((Small.affine hu 1 0).both steps).pick
  have hd1 : d < U := by linarith only [hdU]
  let w : I → ℝ := fun k => if k = i then U-d else U
  let f := fun k j => line a x cut P (E.r k * W.r j) U
  let g := fun k j => cap a x (w k) (mass 1 (E.r k) (W.r j) U (w k))
    (mass P (E.r k) (W.r j) U (w k))
  have hi : W.avg (f i) < W.avg (g i) := by
    have he : W.avg (g i) = W.avg (f i) + late W x cut (E.r i) * (-(a*d)) := by
      rw [late, ← W.affine]
      apply W.avg_congr
      intro j
      simpa only [g, w, if_true, f] using hd' j
    rw [he]
    exact lt_add_of_pos_right _ (mul_pos_of_neg_of_neg hd (neg_neg_of_pos (mul_pos ha hd0)))
  refine ⟨w, ?_, E.strict (f := fun k => W.avg (f k)) (g := fun k => W.avg (g k)) ?_ i hi⟩
  · intro k
    dsimp only [w]
    split <;> constructor <;> linarith only [hd1, hd0, hu]
  · intro k
    by_cases hk : k = i
    · exact hk ▸ hi.le
    · apply le_of_eq
      apply W.avg_congr
      intro j
      simp only [g, w, if_neg hk, mass_idle, f]
      exact (cap_eq ha (hsep k j) (hs k j)).symm


/-- Uniform strict separation on the unscaled first block. -/
theorem raw_gap (im : I) (z : J) (hm : ∀ i, E.r i ≤ E.r im)
    (hz : ∀ j, W.r j ≤ W.r z) (bad : ¬ casesOfTheorem E W (W.r z)) :
    ∃ (a x P U b : ℝ) (w : I → ℝ), 0 < a ∧ 0 < x ∧ a*(x+1) < 1 ∧ 1 < P ∧
      0 < U ∧ U ≤ 1 ∧ (∀ k, 0 ≤ w k ∧ w k ≤ U) ∧
      (∀ u, 0 ≤ u → u ≤ 1 → bare E W a x P u (fun _ => u) ≤ b) ∧
      b < bare E W a x P U w := by
  obtain ⟨i, x, hi, hx, hd, hor⟩ := select_report E W im z hm hz bad
  let cut := E.r i * W.r z
  let T := E.r im * W.r z
  have hr : 0 < W.r z := lt_trans one_pos (lt_of_not_ge fun h => bad (.inl h))
  have hc : 0 < cut := mul_pos hi hr
  have htop (k : I) (j : J) : E.r k * W.r j ≤ T :=
    mul_le_mul (hm k) (hz j) (W.nn j) (E.nn im)
  obtain ⟨a, U, ha, hh, hu, hu1, hs, hsup⟩ :=
    choose_anchor hx (hc.trans_le (htop i z)) (mul_pos (E.pos im) (W.pos z))
      (early E W x cut)
  obtain ⟨P, hp, hsep⟩ := choose_P E W hu hu1 hx hc
  have slack (j : J) : a*(x+1)*bm 1 (E.r i * W.r j) U < U := by
    apply supply_lt ha hx hh hu1 hs
    rcases hsup with h | h
    · exact .inl h.1
    · have hi' := hor.resolve_left (not_le.mpr h.1)
      exact .inr ((mul_le_mul_of_nonneg_left (hz j) hi.le).trans_lt
        (mul_lt_mul_of_pos_right hi' hr))
  obtain ⟨w, hw, hgap⟩ := improve E W i ha hu hsep
    (fun k j => supply_le ha hx hu1 hs (htop k j)) slack hd
  exact ⟨a, x, P, U, bound E W a x cut P U, w, ha, hx, hh, hp, hu, hu1, hw,
    fun u _ h => bundled_le E W im z ha (htop i z) hsup u h, hgap⟩

end Comparison


section Rows

/-- An actual strictly positive law on three ordered outcomes. -/
structure Row where
  x : ℝ
  y : ℝ
  z : ℝ
  xpos : 0 < x
  ypos : 0 < y
  zpos : 0 < z
  total : x + y + z = 1

/-- Final unread survival with supply w and input masses A,B.
Each of the three minima is taken across the two inputs. -/
def cell (s t : Row) (w A B : ℝ) :=
  min w (min (s.x*A) (t.x*B) + min (s.y*A) (t.y*B) + min (s.z*A) (t.z*B))

/-- Exact two-report objective on one first block. -/
def score (p q : ℝ) (s t : Row) (u : ℝ) (w : I → ℝ) :=
  joint E W fun i j => cell s t (w i) (mass p (E.r i) (W.r j) u (w i))
    (mass q (E.r i) (W.r j) u (w i))

theorem mass_ge {p l r u w : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hp : u ≤ p) (hw : w ≤ u) : w ≤ mass p l r u w :=
  le_add_of_nonneg_right (mul_nonneg hr
    (add_nonneg (sub_nonneg.mpr hw) (mul_nonneg hl (sub_nonneg.mpr hp))))

/-- Keep column one fixed, move δ from column two to three on the first
input and from three to two on the other. This gives a one-sided bound. -/
theorem smooth_cell {a x δ : ℝ} (s t : Row) (hs : s.x = a*(x+1)) (ht : t.x = a*x)
    (hs' : s.z = δ) (ht' : t.y = δ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (w : ℝ) :
    cap a x w A B ≤ cell s t w A B ∧
    cell s t w A B ≤ cap a x w A B + (A+B)*δ := by
  have h2 := le_min (mul_nonneg s.ypos.le hA) (mul_nonneg t.ypos.le hB)
  have h3 := le_min (mul_nonneg s.zpos.le hA) (mul_nonneg t.zpos.le hB)
  have hu2 : min (s.y*A) (t.y*B) ≤ δ*B := ht' ▸ min_le_right _ _
  have hu3 : min (s.z*A) (t.z*B) ≤ δ*A := hs' ▸ min_le_left _ _
  rw [cell, cap, hs, ht]
  constructor
  · exact min_le_min le_rfl (by linarith only [h2, h3])
  · rcases le_total w (min (a*(x+1)*A) (a*x*B)) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (by linarith only [h2,h3,hu2,hu3]))
    · rw [min_eq_right h]
      apply (min_le_right _ _).trans
      linarith only [hu2, hu3]

theorem avg_bm {p u : ℝ} (hu : u ≤ p) :
    joint E W (fun i j => bm p (E.r i * W.r j) u) ≤ p := by
  have he : joint E W (fun i j => E.r i * W.r j) = E.mean * W.mean := by
    unfold joint
    simp only [Device.scale]
    rw [show (fun i => E.r i * W.avg W.r) = (fun i => W.mean * E.r i) from
      funext fun i => mul_comm _ _, E.scale, mul_comm]
    rfl
  have hc : joint E W (fun _ _ => u) = u := by simp only [joint, Device.const]
  have h1 : E.mean * W.mean ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (show W.mean ≤ 1 from W.mean_le) E.mean_nn
    exact (by simpa only [mul_one] using h : E.mean * W.mean ≤ E.mean).trans E.mean_le
  unfold bm
  rw [joint_affine, hc, he]
  linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hu)]

/-- A uniform estimate over all legal bundled reservations. -/
theorem smooth_upper {a x δ P u : ℝ} (s t : Row) (hs : s.x = a*(x+1)) (ht : t.x = a*x)
    (hs' : s.z = δ) (ht' : t.y = δ) (hd : 0 < δ) (hp : 1 < P) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    score E W 1 P s t u (fun _ => u) ≤ bare E W a x P u (fun _ => u) + (1+P)*δ := by
  let f := fun i j => cap a x u (mass 1 (E.r i) (W.r j) u u) (mass P (E.r i) (W.r j) u u)
  let g := fun i j => mass 1 (E.r i) (W.r j) u u + mass P (E.r i) (W.r j) u u
  have hg : joint E W g ≤ 1+P := by
    simp only [g, mass_idle, joint, Device.add]
    exact add_le_add (avg_bm E W hu1) (avg_bm E W (hu1.trans hp.le))
  calc
    _ ≤ joint E W (fun i j => f i j + g i j * δ) := by
      apply E.mono
      intro i
      apply W.mono
      intro j
      exact (smooth_cell s t hs ht hs' ht'
        (hu.trans (mass_ge (E.nn i) (W.nn j) hu1 le_rfl))
        (hu.trans (mass_ge (E.nn i) (W.nn j) (hu1.trans hp.le) le_rfl)) u).2
    _ ≤ _ := by
      rw [joint_affine]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hg hd.le)

theorem smooth_gap {a x P U b : ℝ} {w : I → ℝ} (ha : 0 < a) (hx : 0 < x)
    (hh : a*(x+1) < 1) (hp : 1 < P) (hu : U ≤ 1) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ U)
    (hub : ∀ u, 0 ≤ u → u ≤ 1 → bare E W a x P u (fun _ => u) ≤ b)
    (hgap : b < bare E W a x P U w) :
    ∃ (s t : Row) (b' : ℝ),
      (∀ u, 0 ≤ u → u ≤ 1 → score E W 1 P s t u (fun _ => u) ≤ b') ∧
      b' < score E W 1 P s t U w := by
  obtain ⟨δ, hd, hh', hgap'⟩ :=
    ((Small.affine hh 1 0).both (Small.affine hgap (1+P) 0)).pick
  let s : Row := ⟨a*(x+1), 1-a*(x+1)-δ, δ, by positivity, by linarith only [hh'], hd, by ring⟩
  let t : Row := ⟨a*x, δ, 1-a*x-δ, mul_pos ha hx, hd, by linarith only [ha, hh'], by ring⟩
  refine ⟨s, t, b+(1+P)*δ, ?_, ?_⟩
  · intro u h h'
    exact (smooth_upper E W (a := a) (x := x) s t rfl rfl rfl rfl hd hp h h').trans
      (add_le_add (hub u h h') le_rfl)
  · apply lt_of_lt_of_le (show b+(1+P)*δ < bare E W a x P U w by linarith only [hgap'])
    apply E.mono
    intro i
    apply W.mono
    intro j
    have h (p : ℝ) (hup : U ≤ p) : 0 ≤ mass p (E.r i) (W.r j) U (w i) :=
      (hw i).1.trans (mass_ge (E.nn i) (W.nn j) hup (hw i).2)
    exact (smooth_cell (a := a) (x := x) (δ := δ) s t rfl rfl rfl rfl
      (h 1 hu) (h P (hu.trans hp.le)) (w i)).1

end Rows


section Attainment

/-- Common unread flow in a column must fit each input's demand. -/
def fits (a b k : ℝ) : Prop := 0 ≤ k ∧ k ≤ a ∧ k ≤ b

def canKeep (s t : Row) (w A B v : ℝ) : Prop :=
  ∃ x y z, fits (s.x*A) (t.x*B) x ∧ fits (s.y*A) (t.y*B) y ∧
    fits (s.z*A) (t.z*B) z ∧ x+y+z = v ∧ v ≤ w

theorem split_supply {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hab : v ≤ a+b) : ∃ x y : ℝ, (0 ≤ x ∧ x ≤ a) ∧ (0 ≤ y ∧ y ≤ b) ∧ x+y = v := by
  rcases le_total v a with h | h
  · exact ⟨v, 0, ⟨hv, h⟩, ⟨le_rfl, hb⟩, add_zero _⟩
  · exact ⟨a, v-a, ⟨ha, le_rfl⟩, ⟨sub_nonneg.mpr h, by linarith⟩, by ring⟩

/-- A scalar survival is achievable exactly up to the three-column formula. -/
theorem cell_exact (s t : Row) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (w v : ℝ) :
    canKeep s t w A B v ↔ 0 ≤ v ∧ v ≤ cell s t w A B := by
  constructor
  · rintro ⟨x, y, z, ⟨hx, hx1, hx2⟩, ⟨hy, hy1, hy2⟩, ⟨hz, hz1, hz2⟩, rfl, hw⟩
    exact ⟨add_nonneg (add_nonneg hx hy) hz, le_min hw
      (add_le_add (add_le_add (le_min hx1 hx2) (le_min hy1 hy2)) (le_min hz1 hz2))⟩
  · rintro ⟨hv, h⟩
    have hx := le_min (mul_nonneg s.xpos.le hA) (mul_nonneg t.xpos.le hB)
    have hy := le_min (mul_nonneg s.ypos.le hA) (mul_nonneg t.ypos.le hB)
    have hz := le_min (mul_nonneg s.zpos.le hA) (mul_nonneg t.zpos.le hB)
    obtain ⟨hw, hv'⟩ := le_min_iff.mp h
    obtain ⟨a, z, ⟨ha, ha'⟩, ⟨hz0, hz'⟩, he⟩ := split_supply (add_nonneg hx hy) hz hv hv'
    obtain ⟨x, y, ⟨hx0, hx'⟩, ⟨hy0, hy'⟩, he'⟩ := split_supply hx hy ha ha'
    exact ⟨x, y, z, ⟨hx0, le_min_iff.mp hx'⟩, ⟨hy0, le_min_iff.mp hy'⟩,
      ⟨hz0, le_min_iff.mp hz'⟩, by rw [he', he], hw⟩

/-- All normalized survival totals for fixed initial and intermediate choices. -/
def outcomes (p q : ℝ) (s t : Row) (u : ℝ) (w : I → ℝ) : Set ℝ :=
  {v | ∃ k : I → J → ℝ, (∀ i j, canKeep s t (w i)
    (mass p (E.r i) (W.r j) u (w i)) (mass q (E.r i) (W.r j) u (w i)) (k i j)) ∧
    joint E W k = v}

theorem score_exact {p q u : ℝ} {w : I → ℝ} (s t : Row) (hp : u ≤ p) (hq : u ≤ q)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ u) :
    IsGreatest (outcomes E W p q s t u w) (score E W p q s t u w) := by
  have h (a : ℝ) (ha : u ≤ a) (i : I) (j : J) : 0 ≤ mass a (E.r i) (W.r j) u (w i) :=
    (hw i).1.trans (mass_ge (E.nn i) (W.nn j) ha (hw i).2)
  constructor
  · refine ⟨fun i j => cell s t (w i)
      (mass p (E.r i) (W.r j) u (w i)) (mass q (E.r i) (W.r j) u (w i)), ?_, rfl⟩
    intro i j
    apply (cell_exact s t (h p hp i j) (h q hq i j) _ _).mpr
    refine ⟨le_min (hw i).1 (add_nonneg (add_nonneg ?_ ?_) ?_), le_rfl⟩
    · exact le_min (mul_nonneg s.xpos.le (h p hp i j)) (mul_nonneg t.xpos.le (h q hq i j))
    · exact le_min (mul_nonneg s.ypos.le (h p hp i j)) (mul_nonneg t.ypos.le (h q hq i j))
    · exact le_min (mul_nonneg s.zpos.le (h p hp i j)) (mul_nonneg t.zpos.le (h q hq i j))
  · rintro _ ⟨k, hk, rfl⟩
    exact E.mono fun i => W.mono fun j =>
      ((cell_exact s t (h p hp i j) (h q hq i j) _ _).mp (hk i j)).2

end Attainment

section Completion

theorem mass_scale (c p l r u w : ℝ) :
    mass (c*p) l r (c*u) (c*w) = c*mass p l r u w := by
  unfold mass
  ring

theorem cell_scale (s t : Row) {c : ℝ} (hc : 0 ≤ c) (w A B : ℝ) :
    cell s t (c*w) (c*A) (c*B) = c*cell s t w A B := by
  simp only [cell, mul_min_of_nonneg _ _ hc, mul_add, mul_left_comm c]

theorem score_scale {c : ℝ} (hc : 0 ≤ c) (P : ℝ) (s t : Row) (u : ℝ) (w : I → ℝ) :
    score E W c (c*P) s t (c*u) (fun i => c*w i) = c*score E W 1 P s t u w := by
  have h (l r w : ℝ) : mass c l r (c*u) (c*w) = c*mass 1 l r u w := by
    simpa only [mul_one] using mass_scale c 1 l r u w
  simp only [score, joint, h, mass_scale, cell_scale s t hc, Device.scale]

theorem common_cell (s : Row) {u A B : ℝ} (hA : u ≤ A) (hB : u ≤ B) :
    cell s s u A B = u := by
  have h (k : ℝ) (hk : 0 < k) : k*u ≤ min (k*A) (k*B) :=
    le_min (mul_le_mul_of_nonneg_left hA hk.le) (mul_le_mul_of_nonneg_left hB hk.le)
  unfold cell
  apply min_eq_left
  have hsum := add_le_add (add_le_add (h _ s.xpos) (h _ s.ypos)) (h _ s.zpos)
  rwa [← add_mul, ← add_mul, s.total, one_mul] at hsum

theorem common_score (s : Row) {p q u : ℝ} (hp : u ≤ p) (hq : u ≤ q) :
    score E W p q s s u (fun _ => u) = u := by
  unfold score joint
  refine (E.avg_congr (g := fun _ => u) fun i => ?_).trans (E.const u)
  refine (W.avg_congr (g := fun _ => u) fun j => ?_).trans (W.const u)
  exact common_cell s (mass_ge (E.nn i) (W.nn j) hp le_rfl)
    (mass_ge (E.nn i) (W.nn j) hq le_rfl)

/-- Two inputs have first-block laws (p,1-p) and (q,1-q). Their final laws
are s and t on block one and c on block two. All three rows are positive.

Sequential reservations are U then w on block one and a constant 1-q on
block two. Both bundled first-block reservations are independently quantified.
The common real bound b also separates the supremum. -/
def StrictGap : Prop :=
  ∃ (p q : ℝ) (s t c : Row) (U : ℝ) (w : I → ℝ) (b : ℝ),
    0 < p ∧ p < q ∧ q < 1 ∧
    0 < U ∧ U ≤ p ∧ U + (1-q) ≤ 1 ∧
    (∀ i, 0 ≤ w i ∧ w i ≤ U) ∧
    (∀ u v : ℝ, 0 ≤ u → u ≤ p → 0 ≤ v → v ≤ 1-q →
      score E W p q s t u (fun _ => u) +
      score E W (1-p) (1-q) c c v (fun _ => v) ≤ b) ∧
    b < score E W p q s t U w +
      score E W (1-p) (1-q) c c (1-q) (fun _ => 1-q)

theorem complete_task {P U b : ℝ} {w : I → ℝ} (s t : Row) (hp : 1 < P)
    (hu : 0 < U) (hu1 : U ≤ 1) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ U)
    (hub : ∀ u, 0 ≤ u → u ≤ 1 → score E W 1 P s t u (fun _ => u) ≤ b)
    (hg : b < score E W 1 P s t U w) : StrictGap E W := by
  let p := 1/(1+P)
  have hp0 : 0 < p := one_div_pos.mpr (by linarith)
  have hq : p < p*P := by simpa using mul_lt_mul_of_pos_left hp hp0
  have hq1 : p*P < 1 := by
    dsimp only [p]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff (by linarith : 0 < 1+P)).mpr (by linarith)
  have hU : p*U ≤ p := by simpa using mul_le_mul_of_nonneg_left hu1 hp0.le
  refine ⟨p, p*P, s, t, s, p*U, fun i => p*w i, p*b+(1-p*P),
    hp0, hq, hq1, mul_pos hp0 hu, hU, by linarith, ?_, ?_, ?_⟩
  · exact fun i => ⟨mul_nonneg hp0.le (hw i).1, mul_le_mul_of_nonneg_left (hw i).2 hp0.le⟩
  · intro u v hu0 hup _ hv
    rw [common_score E W s (by linarith : v ≤ 1-p) hv]
    have h := mul_le_mul_of_nonneg_left
      (hub (u/p) (div_nonneg hu0 hp0.le) ((div_le_iff hp0).mpr (by simpa))) hp0.le
    rw [← score_scale E W hp0.le] at h
    simp only [mul_div_cancel₀ _ hp0.ne'] at h
    exact add_le_add h hv
  · rw [score_scale E W hp0.le, common_score E W s (by linarith : 1-p*P ≤ 1-p) le_rfl]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hg hp0) le_rfl

/-- Necessity in Theorem 1. No assumptions about the number of maximizers,
the size of the alphabets or equality of the two ratio means to one. -/
theorem necessity (z : J) (hz : ∀ j, W.r j ≤ W.r z)
    (bad : ¬ casesOfTheorem E W (W.r z)) : StrictGap E W := by
  have hne : (univ : Finset I).Nonempty := by
    by_contra h
    have h' := E.total
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at h'
    exact zero_ne_one h'
  obtain ⟨im, _, hm⟩ := exists_max_image univ E.r hne
  obtain ⟨a, x, P, U, b, w, ha, hx, hh, hp, hu, hu1, hw, hub, hg⟩ :=
    raw_gap E W im z (fun i => hm i (mem_univ i)) hz bad
  obtain ⟨s, t, _, h, h'⟩ := smooth_gap E W ha hx hh hp hu1 hw hub hg
  exact complete_task E W s t hp hu hu1 hw h h'

end Completion

#print axioms raw_gap
#print axioms smooth_gap
#print axioms score_exact
#print axioms necessity

end BundleBad
