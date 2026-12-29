import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The three-leaf experiment as a finite linear program in unread masses.
The report has an arbitrary finite alphabet. Inputs are indexed by I.
The leaves are 0 (outside), 10 (left) and 11 (right).
-/

open Finset

namespace Zen.Three
noncomputable section

variable {Z I : Type*} [Fintype Z] {q : ℝ}

structure Rows (Z : Type*) [Fintype Z] where
  a : Z → ℝ
  b : Z → ℝ
  ha : ∀ z, 0 ≤ a z
  hb : ∀ z, 0 ≤ b z
  sa : ∑ z, a z = 1
  sb : ∑ z, b z = 1

def tv (W : Rows Z) := (∑ z, |W.a z - W.b z|) / 2

theorem tv_nonneg (W : Rows Z) : 0 ≤ tv W :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_pos_part (W : Rows Z) : ∑ z, max (W.a z - W.b z) 0 = tv W := by
  have h : ∑ z, (W.a z - W.b z) = 0 := by rw [sum_sub_distrib, W.sa, W.sb, sub_self]
  have e (x : ℝ) : max x 0 = (|x| + x) / 2 := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · rw [max_eq_right hx, abs_of_nonpos hx]
      ring
  simp only [tv, e, ← sum_div, sum_add_distrib, h, add_zero]

def Minimum (f : I → ℝ) (a : ℝ) := (∀ i, a ≤ f i) ∧ ∃ i, f i = a

structure Law (I : Type*) (q : ℝ) where
  left : I → ℝ
  right : I → ℝ
  O : ℝ
  L : ℝ
  H : ℝ
  outside : Minimum (fun i => 1 - (left i + right i)) O
  lower : Minimum left L
  upper : Minimum right H
  posO : 0 < O
  posL : 0 < L
  posH : 0 < H
  common : O + (L + H) = 1 - q

def Law.branch (P : Law I q) (i : I) := P.left i + P.right i

theorem branch_range (P : Law I q) (i : I) :
    P.L + P.H ≤ P.branch i ∧ P.branch i ≤ P.L + P.H + q := by
  unfold Law.branch
  have ho : P.O ≤ 1 - (P.left i + P.right i) := P.outside.1 i
  exact ⟨add_le_add (P.lower.1 i) (P.upper.1 i), by linarith only [ho, P.common]⟩

/-- Total mass at a child is its input mass times this coefficient.
Here t is the input's branch mass and s is the arriving unread mass. -/
def coeff (a b t s : ℝ) := b + (a-b)*s/t

structure Plan (Z : Type*) where
  x : ℝ
  s : ℝ
  u : Z → ℝ
  v : Z → ℝ

/-- Root capacities, then supply and the two input-indexed demand caps.
No restriction forces an optimizer to use all the incoming supply. -/
structure Feasible (W : Rows Z) (P : Law I q) (B : Plan Z) : Prop where
  x0 : 0 ≤ B.x
  s0 : 0 ≤ B.s
  outCap : ∀ i, B.x ≤ 1 - P.branch i
  inCap : ∀ i, B.s ≤ P.branch i
  u0 : ∀ z, 0 ≤ B.u z
  v0 : ∀ z, 0 ≤ B.v z
  supply : ∀ z, B.u z + B.v z ≤ W.a z * B.s
  leftCap : ∀ z i, B.u z ≤ coeff (W.a z) (W.b z) (P.branch i) B.s * P.left i
  rightCap : ∀ z i, B.v z ≤ coeff (W.a z) (W.b z) (P.branch i) B.s * P.right i

def ratio (q : ℝ) (B : Plan Z) := (1 - (B.x + ∑ z, (B.u z + B.v z))) / q

def costs (W : Rows Z) (P : Law I q) : Set ℝ :=
  {k | ∃ B, Feasible W P B ∧ ratio q B = k}

/-- A common lower coefficient for both children when s is the common branch mass. -/
def keep (a b q m : ℝ) := a - max (a-b) 0 * q / (m+q)

theorem keep_pos_case {a b q m : ℝ} (h : b ≤ a) (hp : 0 < m+q) :
    keep a b q m = coeff a b (m+q) m := by
  unfold keep coeff
  rw [max_eq_left (sub_nonneg.mpr h)]
  field_simp
  ring

theorem keep_bounds {a b q m t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q)
    (hm : 0 < m) (ht : m ≤ t) (ht' : t ≤ m+q) :
    0 ≤ keep a b q m ∧ keep a b q m ≤ a ∧ keep a b q m ≤ coeff a b t m := by
  have hp := add_pos hm hq
  have htp := hm.trans_le ht
  have hu : keep a b q m ≤ a :=
    sub_le_self _ (div_nonneg (mul_nonneg (le_max_right _ _) hq.le) hp.le)
  rcases le_total b a with h | h
  · refine ⟨?_, hu, ?_⟩ <;> rw [keep_pos_case h hp] <;> unfold coeff
    · exact add_nonneg hb (div_nonneg (mul_nonneg (sub_nonneg.mpr h) hm.le) hp.le)
    exact add_le_add_left (div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr h) hm.le) htp ht') _
  have he : keep a b q m = a := by
    simp [keep, max_eq_right (sub_nonpos.mpr h)]
  rw [he]
  refine ⟨ha, le_rfl, ?_⟩
  unfold coeff
  rw [← sub_le_iff_le_add', le_div_iff htp]
  exact mul_le_mul_of_nonpos_left ht (sub_nonpos.mpr h)

/-- When u and v have this total, their split no longer matters for cost. -/
theorem ratio_formula (W : Rows Z) {B : Plan Z} {m x : ℝ}
    (hq : 0 < q) (hc : B.x + m = 1 - q)
    (h : ∀ z, B.u z + B.v z = keep (W.a z) (W.b z) q m * x + W.a z * (m-x)) :
    ratio q B = 1 + tv W * x / (m+q) := by
  have e (z : Z) : B.u z + B.v z =
      W.a z * m - max (W.a z - W.b z) 0 * q / (m+q) * x := by
    rw [h]
    unfold keep
    ring
  unfold ratio
  simp only [e, sum_sub_distrib, ← sum_mul, ← sum_div, W.sa, tv_pos_part]
  apply (div_eq_iff hq.ne').mpr
  rw [show B.x = 1 - q - m by linarith only [hc]]
  ring


def commonPlan (W : Rows Z) (P : Law I q) : Plan Z where
  x := P.O
  s := P.L + P.H
  u z := keep (W.a z) (W.b z) q (P.L + P.H) * P.L
  v z := keep (W.a z) (W.b z) q (P.L + P.H) * P.H

theorem common_feasible (W : Rows Z) (P : Law I q) (hq : 0 < q) :
    Feasible W P (commonPlan W P) := by
  have hm := add_pos P.posL P.posH
  have h (z : Z) := keep_bounds (W.ha z) (W.hb z) hq hm (le_refl _)
    (le_add_of_nonneg_right hq.le)
  have hc (z : Z) (i : I) := (keep_bounds (W.ha z) (W.hb z) hq hm
    (branch_range P i).1 (branch_range P i).2).2.2
  refine ⟨P.posO.le, hm.le, P.outside.1, fun i => (branch_range P i).1,
    fun z => mul_nonneg (h z).1 P.posL.le, fun z => mul_nonneg (h z).1 P.posH.le,
    ?_, ?_, ?_⟩
  · intro z
    simp only [commonPlan, ← mul_add]
    exact mul_le_mul_of_nonneg_right (h z).2.1 hm.le
  · exact fun z i => mul_le_mul (hc z i) (P.lower.1 i) P.posL.le ((h z).1.trans (hc z i))
  · exact fun z i => mul_le_mul (hc z i) (P.upper.1 i) P.posH.le ((h z).1.trans (hc z i))

theorem coeff_sum (W : Rows Z) (t s : ℝ) :
    ∑ z, coeff (W.a z) (W.b z) t s = 1 := by
  simp only [coeff, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib,
    W.sa, W.sb, sub_self, zero_mul, zero_div, add_zero]

/-- Total unread mass at each leaf is bounded by its minimum over inputs.
The input witnessing each minimum can be different. -/
theorem cost_floor {W : Rows Z} {P : Law I q} {B : Plan Z} (hq : 0 < q)
    (hf : Feasible W P B) : 1 ≤ ratio q B := by
  obtain ⟨i, hi⟩ := P.lower.2
  obtain ⟨j, hj⟩ := P.upper.2
  obtain ⟨k, hk⟩ := P.outside.2
  have hx : B.x ≤ P.O := (hf.outCap k).trans_eq hk
  have hu := sum_le_sum (s := univ) (fun z _ => hf.leftCap z i)
  have hv := sum_le_sum (s := univ) (fun z _ => hf.rightCap z j)
  rw [← sum_mul, coeff_sum, one_mul, hi] at hu
  rw [← sum_mul, coeff_sum, one_mul, hj] at hv
  unfold ratio
  rw [le_div_iff hq, sum_add_distrib]
  linarith only [P.common, hx, hu, hv]

/-- Every family has feasible costs and a well-defined real infimum. -/
theorem cost_set (W : Rows Z) (P : Law I q) (hq : 0 < q) :
    (costs W P).Nonempty ∧ BddBelow (costs W P) := by
  refine ⟨⟨_, _, common_feasible W P hq, rfl⟩, 1, ?_⟩
  rintro _ ⟨B, hf, rfl⟩
  exact cost_floor hq hf

/-- Valid for any number of inputs. Outside positivity gives a strict
inequality whenever the report has positive variation. -/
theorem universal (W : Rows Z) (P : Law I q) (hq : 0 < q) :
    sInf (costs W P) ≤ 1 + tv W * (1-q) ∧
    (0 < tv W → sInf (costs W P) < 1 + tv W * (1-q)) := by
  let m := P.L + P.H
  have hm : 0 < m := add_pos P.posL P.posH
  have hc : (commonPlan W P).x + m = 1 - q := P.common
  have h := csInf_le (cost_set W P hq).2 (show ratio q (commonPlan W P) ∈ costs W P from
    ⟨_, common_feasible W P hq, rfl⟩)
  have he : ratio q (commonPlan W P) = 1 + tv W * m / (m+q) := by
    apply ratio_formula W hq hc
    intro z
    simp only [commonPlan, sub_self, mul_zero, add_zero, m, mul_add]
  rw [he, mul_div_assoc] at h
  have hl : m / (m+q) < 1-q := by
    apply (div_lt_iff (add_pos hm hq)).mpr
    have ho : P.O + m = 1 - q := P.common
    linarith only [mul_pos hq P.posO, congrArg (fun x : ℝ => q*x) ho]
  exact ⟨h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hl.le (tv_nonneg W)) _),
    fun ht => h.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_left hl ht) _)⟩


section Example

variable {e r : ℝ}

/-- false adds q outside, true adds q at 11. -/
def pair (hq : 0 < q) (he : 0 < e) (hr : e < r) (hc : e+r = 1-q) : Law Bool q where
  left _ := r-e
  right i := if i then e+q else e
  O := e
  L := r-e
  H := e
  outside := by
    constructor
    · intro i
      cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    · exact ⟨true, by simp only [↓reduceIte]; linarith⟩
  lower := ⟨fun _ => le_rfl, false, rfl⟩
  upper := by
    refine ⟨?_, false, rfl⟩
    intro i
    cases i <;> simp [hq.le]
  posO := he
  posL := sub_pos.mpr hr
  posH := he
  common := by linarith

def trial (W : Rows Z) (q e r : ℝ) : Plan Z where
  x := e
  s := r
  u z := keep (W.a z) (W.b z) q r * (r-e)
  v z := W.a z * e

theorem coeff_full (a b : ℝ) (hr : 0 < r) : coeff a b r r = a := by
  unfold coeff
  rw [mul_div_cancel_right₀ _ hr.ne']
  ring

theorem right_slack {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 < q) (he : 0 < e) (hr : e < r) :
    a * e ≤ coeff a b (r+q) r * (e+q) := by
  have hp := add_pos (he.trans hr) hq
  unfold coeff
  rw [add_div' _ _ _ hp.ne', div_mul_eq_mul_div, le_div_iff hp]
  linarith only [mul_nonneg hq.le (add_nonneg
    (mul_nonneg hb (add_pos he hq).le) (mul_nonneg ha (sub_nonneg.mpr hr.le)))]

theorem trial_feasible (W : Rows Z) (hq : 0 < q) (he : 0 < e)
    (hr : e < r) (hc : e+r = 1-q) :
    Feasible W (pair hq he hr hc) (trial W q e r) := by
  have hp := he.trans hr
  have h (z : Z) := keep_bounds (W.ha z) (W.hb z) hq hp (le_refl _)
    (le_add_of_nonneg_right hq.le)
  have h' (z : Z) := keep_bounds (W.ha z) (W.hb z) hq hp
    (le_add_of_nonneg_right hq.le) (le_refl _)
  refine ⟨he.le, hp.le, (pair hq he hr hc).outside.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [pair, sub_add_cancel, trial] using (branch_range (pair hq he hr hc) i).1
  · exact fun z => mul_nonneg (h z).1 (sub_nonneg.mpr hr.le)
  · exact fun z => mul_nonneg (W.ha z) he.le
  · intro z
    simp only [trial]
    linarith only [mul_le_mul_of_nonneg_right (h z).2.1 (sub_nonneg.mpr hr.le)]
  · intro z i
    cases i <;> simp only [trial, Law.branch, pair, Bool.false_eq_true, ↓reduceIte,
      ← add_assoc, sub_add_cancel]
    · exact mul_le_mul_of_nonneg_right (h z).2.2 (sub_nonneg.mpr hr.le)
    · exact mul_le_mul_of_nonneg_right (h' z).2.2 (sub_nonneg.mpr hr.le)
  · intro z i
    cases i <;> simp only [trial, Law.branch, pair, Bool.false_eq_true, ↓reduceIte,
      ← add_assoc, sub_add_cancel]
    · rw [coeff_full _ _ hp]
    exact right_slack (W.ha z) (W.hb z) hq he hr

theorem coeff_mono {a b t s S : ℝ} (h : b ≤ a) (ht : 0 < t) (hs : s ≤ S) :
    coeff a b t s ≤ coeff a b t S :=
  add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)) ht.le) _

/-- Opposite input demands bind at the two children when a ≥ b. -/
theorem letter_cap {W : Rows Z} {B : Plan Z} {hq : 0 < q} {he : 0 < e}
    {hr : e < r} {hc : e+r = 1-q} (hf : Feasible W (pair hq he hr hc) B) (z : Z) :
    B.u z + B.v z ≤ (trial W q e r).u z + (trial W q e r).v z := by
  have hp := he.trans hr
  have hs : B.s ≤ r := by
    simpa [Law.branch, pair] using hf.inCap false
  simp only [trial]
  rcases le_total (W.b z) (W.a z) with h | h
  · have hL := hf.leftCap z true
    have hH := hf.rightCap z false
    simp only [Law.branch, pair, Bool.false_eq_true, ↓reduceIte,
      ← add_assoc, sub_add_cancel] at hL hH
    rw [keep_pos_case h (add_pos hp hq)]
    apply add_le_add
    · exact hL.trans (mul_le_mul_of_nonneg_right (coeff_mono h (add_pos hp hq) hs)
        (sub_nonneg.mpr hr.le))
    · have hl := coeff_mono h hp hs
      rw [coeff_full _ _ hp] at hl
      exact hH.trans (mul_le_mul_of_nonneg_right hl he.le)
  · simp only [keep, max_eq_right (sub_nonpos.mpr h), zero_mul, zero_div, sub_zero,
      ← mul_add, sub_add_cancel]
    exact (hf.supply z).trans (mul_le_mul_of_nonneg_left hs (W.ha z))

theorem example_optimal (W : Rows Z) (hq : 0 < q) (he : 0 < e)
    (hr : e < r) (hc : e+r = 1-q) :
    IsLeast (costs W (pair hq he hr hc)) (1 + tv W * (r-e) / (r+q)) := by
  have h : ratio q (trial W q e r) = 1 + tv W * (r-e) / (r+q) := by
    apply ratio_formula W (B := trial W q e r) (m := r) hq hc
    intro z
    simp [trial]
  rw [← h]
  refine ⟨⟨_, trial_feasible W hq he hr hc, rfl⟩, ?_⟩
  rintro k ⟨B, hf, rfl⟩
  have hx : B.x ≤ e := by
    have ho := hf.outCap true
    simp only [Law.branch, pair, ↓reduceIte] at ho
    linarith only [ho, hc]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (add_le_add hx (sum_le_sum fun z _ => letter_cap hf z)) _) hq.le

end Example


/-- For any proposed smaller bound, choose a positive outside mass that
violates it. This includes the case of identical report rows. -/
theorem sharp_lub (W : Rows Z) (hq : 0 < q) (h1 : q < 1) :
    IsLUB (Set.range (fun P : Law Bool q => sInf (costs W P)))
      (1 + tv W * (1-q)) := by
  constructor
  · rintro _ ⟨P, rfl⟩
    exact (universal W P hq).1
  intro b hb
  by_contra hn
  have hlt := lt_of_not_ge hn
  let gap := 1 + tv W * (1-q) - b
  let slope := 2 * tv W + 1 - b
  let A := max slope 0 + 1
  have hg : 0 < gap := sub_pos.mpr hlt
  have ha : 0 < A := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  let e := min ((1-q)/3) (gap/A)
  have he : 0 < e := lt_min (div_pos (sub_pos.mpr h1) (by norm_num)) (div_pos hg ha)
  have he1 : e ≤ (1-q)/3 := min_le_left _ _
  have he2 : e*A ≤ gap := (le_div_iff ha).mp (min_le_right _ _)
  have hs : slope < A := (le_max_left slope 0).trans_lt (lt_add_of_pos_right _ one_pos)
  have hsmall := (mul_lt_mul_of_pos_left hs he).trans_le he2
  let r := 1-q-e
  have hr : e < r := by dsimp only [r]; linarith only [he1, he]
  have hc : e+r = 1-q := by dsimp only [r]; ring
  have hopt := example_optimal W hq he hr hc
  have hcap : 1 + tv W * (r-e) / (r+q) ≤ b := hb ⟨_, hopt.csInf_eq⟩
  have hbad : b - 1 < tv W * (r-e) / (r+q) := by
    apply (lt_div_iff (add_pos (he.trans hr) hq)).mpr
    dsimp only [r]
    dsimp only [gap, slope] at hsmall
    linarith only [hsmall]
  linarith only [hcap, hbad]

end
end Zen.Three


#print axioms Zen.Three.tv_nonneg
#print axioms Zen.Three.tv_pos_part
#print axioms Zen.Three.branch_range
#print axioms Zen.Three.keep_pos_case
#print axioms Zen.Three.keep_bounds
#print axioms Zen.Three.ratio_formula
#print axioms Zen.Three.common_feasible
#print axioms Zen.Three.coeff_sum
#print axioms Zen.Three.cost_floor
#print axioms Zen.Three.cost_set
#print axioms Zen.Three.universal
#print axioms Zen.Three.coeff_full
#print axioms Zen.Three.right_slack
#print axioms Zen.Three.trial_feasible
#print axioms Zen.Three.coeff_mono
#print axioms Zen.Three.letter_cap
#print axioms Zen.Three.example_optimal
#print axioms Zen.Three.sharp_lub
