import Stability

/-! Each replacement may charge its right neighbor for a shortfall in variation.
That shortfall is paid at most once. The linear terms cancel at the global mean. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I Z : Type} [Fintype I] [Fintype Z]

def below (e : Device Z) (d : ℝ) : ℝ :=
  ∑ z, mu e z * max (d - width e z) 0

def rightTV : List Sensor → ℝ
  | [] => 1
  | s :: _ => tv s

theorem rightTV_nn (t : List Sensor) : 0 ≤ rightTV t := by
  cases t with
  | nil => exact zero_le_one
  | cons s _ => exact tv_nn s

theorem below_nn (e : Device Z) (d : ℝ) : 0 ≤ below e d :=
  sum_nonneg fun _ _ => mul_nonneg (mu_nn _ _) (le_max_right _ _)

theorem below_ge (e : Device Z) (d : ℝ) :
    max (d - variation e) 0 ≤ below e d := by
  refine max_le ?_ (below_nn e d)
  conv =>
    lhs
    arg 1
    rw [← one_mul d, ← mu_total e, sum_mul]
  unfold below variation
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro z _
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mu_nn _ _)

theorem above_below (e : Device Z) (d : ℝ) :
    above e d + below e d = deviation e d := by
  unfold above below deviation
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [← mul_add]
  rcases le_total (width e z) d with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h), zero_add, neg_sub]
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h), add_zero]

theorem deviations {w : List Sensor} {d : ℝ} (h : Mean w d) :
    2 * tally (fun s => above s.dev d) w = A w d ∧
    2 * tally (fun s => below s.dev d) w = A w d := by
  have ht := above_sum w d
  unfold Mean at h
  rw [h, sub_self, add_zero] at ht
  have hs : tally (fun s => above s.dev d) w +
      tally (fun s => below s.dev d) w = A w d := by
    unfold A
    clear h ht
    induction w with
    | nil => simp
    | cons e t ih =>
      rw [tally_cons, tally_cons, tally_cons, ← above_below e.dev d]
      linarith only [ih]
  exact ⟨ht, by linarith only [ht,hs]⟩

theorem account (s : Sensor) {d a b r : ℝ} (hd1 : d ≤ 1) (hb : 0 ≤ b)
    (f : Sensor → ℝ)
    (h : ∀ (k : ℕ) (t : List Sensor) (e : Sensor),
      r * (J (List.replicate k s ++ e :: t) - J (List.replicate k s ++ s :: t)) ≤
        a * f e + b * max (d - rightTV t) 0) (w : List Sensor) :
    r * (J w - J (List.replicate w.length s)) ≤
      a * tally f w + b * tally (fun e => below e.dev d) w := by
  have hx : ∀ (t : List Sensor) (k : ℕ),
      r * (J (List.replicate k s ++ t) -
        J (List.replicate k s ++ List.replicate t.length s)) +
        b * max (d - rightTV t) 0 ≤
      a * tally f t + b * tally (fun e => below e.dev d) t := by
    intro t
    induction t with
    | nil =>
      intro k
      simp [rightTV, max_eq_right (sub_nonpos.mpr hd1)]
    | cons e t ih =>
      intro k
      specialize ih (k+1)
      rw [List.replicate_succ', List.append_assoc, List.singleton_append,
        List.append_assoc, List.singleton_append] at ih
      have he : b * max (d - rightTV (e :: t)) 0 ≤ b * below e.dev d :=
        mul_le_mul_of_nonneg_left (below_ge e.dev d) hb
      rw [List.length_cons, List.replicate_succ, tally_cons, tally_cons]
      linarith only [h k t e, he, ih]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hb
    (le_max_right (d - rightTV w) 0))) (hx w 0)

theorem tv_abs (e : Device Z) :
    variation e = ∑ z, |e.a z - e.b z| / 2 := by
  apply sum_congr rfl
  intro z _
  unfold mu
  rw [← Chord.mass_width]
  ring

theorem swap_tv (e : Device Z) : variation (swap e) = variation e := by
  rw [tv_abs, tv_abs]
  exact sum_congr rfl fun z _ => congrArg (· / 2) (abs_sub_comm (e.b z) (e.a z))

theorem flip_tv (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    variation (flip d hd hd1) = d := by
  rw [tv_abs, Fintype.sum_bool]
  simp only [flip, Repeat.bern, Bool.false_eq_true, ↓reduceIte]
  rw [show (1+d)/2 - (1-d)/2 = d by ring, abs_of_nonneg hd,
    show 1 - (1+d)/2 - (1 - (1-d)/2) = -d by ring, abs_neg, abs_of_nonneg hd]
  ring

end Switch.Cut
