import Ceiling
import Neighbor
import NearUpper
import NearLower

/-! Uniform comparison under a mean variation constraint. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I O : Type} [Fintype I] [Fintype O] {d u : ℝ}

theorem left_estimate (k : ℕ) (q : EndLaw O) (hq : controlled q)
    (hd : 0 < d) (hd1 : d < 1) (hu : 0 ≤ u) (hud : u ≤ d) :
    overlap (read nilLaw (List.replicate k (sensor (flip d hd.le hd1.le)))).law q
      (1+u) (1-u) ≤ (1-u) + 2*(1-u^2) := by
  have hu1 := lt_of_le_of_lt hud hd1
  cases k with
  | zero =>
    exact le_trans (neighbor_empty q hu hu1) (le_add_of_nonneg_right (by nlinarith))
  | succ k =>
    let e := flip d hd.le hd1.le
    rw [List.replicate_succ', read_append]
    have h := neighbor _ q
      (controlled_read (List.replicate k (sensor e)) nilLaw empty_controlled) hq e hu hu1
    rw [show variation e = d from flip_tv d hd.le hd1.le, max_eq_right (show u^2 - d^2 ≤ 0
      by nlinarith), add_zero] at h
    exact h

theorem right_estimate (p : EndLaw I) (hp : controlled p) (t : List Sensor)
    (hu : 0 ≤ u) (hu1 : u < 1) :
    overlap p (back t).law (1-u) (1+u) ≤
      (1-u) + 2*(1-u^2) + max (u^2 - rightTV t ^ 2) 0 := by
  rw [reflect_overlap]
  cases t with
  | nil =>
    exact le_trans (neighbor_empty p hu hu1)
      (le_trans (le_add_of_nonneg_right (by nlinarith)) (le_add_of_nonneg_right (le_max_right _ _)))
  | cons e t =>
    have h := neighbor _ _ (controlled_back t) hp (swap e.dev) hu hu1
    rw [swap_tv] at h
    exact h

theorem uniform_compare {w : List Sensor} (hd : 0 < d) (hd1 : d < 1) (hm : Mean w d) :
    -4 * A w d ≤ J w - (Repeat.fr d w.length - 1) ∧
    J w - (Repeat.fr d w.length - 1) ≤ 3 * A w d := by
  let s := sensor (flip d hd.le hd1.le)
  obtain ⟨high,low⟩ := deviations hm
  have hc := add_pos one_pos hd
  have hup := account s (a := 2*(1/(1+d)+2)) (r := 1) hd1.le
    (show 0 ≤ 2*d/(1+d) by positivity) (fun e => above e.dev d) (by
      intro k t e
      rw [one_mul, pivot, pivot]
      exact near_upper _ _ e.dev hd hd1 (rightTV_nn t)
        (left_estimate k _ (controlled_back t) hd hd1 hd.le le_rfl)
        (right_estimate _ (controlled_read _ nilLaw empty_controlled) t hd.le hd1)) w
  have hlo := account s (a := 6) (r := -1) hd1.le
    (show (0:ℝ) ≤ 2 by norm_num) (fun e => below e.dev d) (by
      intro k t e
      rw [neg_one_mul, neg_sub, pivot, pivot]
      apply near_lower _ _ e.dev hd hd1 (rightTV_nn t)
      · intro u hu hud
        exact le_trans (left_estimate k _ (controlled_back t) hd hd1 hu hud)
          (le_add_of_nonneg_right (le_max_right _ _))
      · intro u hu hud
        exact right_estimate _ (controlled_read _ nilLaw empty_controlled) t hu
          (lt_of_le_of_lt hud hd1)) w
  dsimp only [s] at hlo hup
  rw [homogeneous] at hlo hup
  have ha : tally (fun s => above s.dev d) w = A w d / 2 := by linarith only [high]
  have hb : tally (fun s => below s.dev d) w = A w d / 2 := by linarith only [low]
  rw [ha, hb, one_mul] at hup
  rw [hb] at hlo
  have hcoef : 2*(1/(1+d)+2)*(A w d/2) + 2*d/(1+d)*(A w d/2) = 3*A w d := by
    field_simp [hc.ne']
    ring
  rw [hcoef] at hup
  change -4 * A w d ≤ J w - (Repeat.R (flip d hd.le hd1.le).a
    (flip d hd.le hd1.le).b w.length - 1) ∧ _
  exact ⟨by linarith only [hlo],hup⟩

end Switch.Cut
