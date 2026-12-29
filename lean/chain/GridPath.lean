import Grid

/-! Two reductions on finite words. For an upper bound, first upgrade
each report preserving the two budgets. Next pay the signed difference
from a fixed reference in admissible environments only. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {d : ℝ}

def gridPrice (d : ℝ) (e : Sensor) : ℝ :=
  2 * above e.dev d - (1 - 1/base d) * below e.dev d

def gridWord (d : ℝ) (w : List Sensor) : Prop :=
  ∀ e ∈ w, OnGrid (base d) e.dev

theorem upgrade_word (d : ℝ)
    (liftSite : ∀ e : Sensor, ∃ f : Sensor, OnGrid (base d) f.dev ∧
      gridPrice d f = gridPrice d e ∧
      ∀ p q : Record, mid p.law q.law e.dev ≤ mid p.law q.law f.dev)
    (w : List Sensor) :
    ∃ v : List Sensor, gridWord d v ∧ v.length = w.length ∧
      tally (gridPrice d) v = tally (gridPrice d) w ∧
      ∀ u : List Sensor, J (u ++ w) ≤ J (u ++ v) := by
  induction w with
  | nil => exact ⟨[], by simp [gridWord]⟩
  | cons e t ih =>
    obtain ⟨v, hv, hl, hb, hcmp⟩ := ih
    obtain ⟨f,hf,hc,hm⟩ := liftSite e
    refine ⟨f :: v, ?_, by simp [hl], by simp [hc,hb], ?_⟩
    · exact List.forall_mem_cons.mpr ⟨hf,hv⟩
    · intro u
      specialize hcmp (u ++ [f])
      rw [List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append] at hcmp
      refine le_trans ?_ hcmp
      rw [pivot, pivot]
      exact hm (read nilLaw u) (back t)

theorem grid_telescope (s : Sensor) (hs : OnGrid (base d) s.dev)
    (localBound : ∀ u v : List Sensor, ∀ e : Sensor, gridWord d u → gridWord d v →
        OnGrid (base d) e.dev →
        J (u ++ e :: v) - J (u ++ s :: v) ≤ gridPrice d e)
    (w u : List Sensor) (hw : gridWord d w) (hu : gridWord d u) :
    J (u ++ w) - J (u ++ List.replicate w.length s) ≤ tally (gridPrice d) w := by
  induction w generalizing u with
  | nil => simp
  | cons e t ih =>
    obtain ⟨he,ht⟩ := List.forall_mem_cons.mp hw
    have hf : gridWord d (u ++ [s]) := by
      intro g hg
      rcases List.mem_append.mp hg with h|h
      · exact hu g h
      · have : g = s := List.mem_singleton.mp h
        exact this ▸ hs
    specialize ih (u ++ [s]) ht hf
    rw [List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append] at ih
    rw [List.length_cons,List.replicate_succ,tally_cons]
    linarith only [ih,localBound u t e hu ht he]

theorem grid_total (w : List Sensor) (d : ℝ) :
    tally (gridPrice d) w =
      2 * tally (fun e => above e.dev d) w -
        (1 - 1/base d) * tally (fun e => below e.dev d) w := by
  induction w with
  | nil => simp
  | cons e t ih =>
    rw [tally_cons,tally_cons,tally_cons,ih]
    unfold gridPrice
    ring

theorem grid_mean {w : List Sensor} (hd : 0 < d) (hm : Mean w d) :
    tally (gridPrice d) w = A w d / (1+d) := by
  obtain ⟨high,low⟩ := deviations hm
  rw [grid_total, high, show _ = A w d / 2 from
    (show tally (fun s => below s.dev d) w = A w d/2 by linarith only [low])]
  have hb : 1 / base d = (1-d)/(1+d) := by rw [one_div,base,inv_div]
  rw [hb]
  field_simp [(add_pos one_pos hd).ne']
  ring

end Switch.Cut
