import GridPath
import GridStep
import GridTie
import GridEdge
import GridUpgrade
import GridChord
import GridCenter
import Neighbor

/-! Signed comparison for the optimal identification of one unknown
switch. The reference variation need not equal the observed mean. -/

noncomputable section
open Finset
namespace Switch.Cut

variable {I O : Type} [Fintype I] [Fintype O] {d : ℝ}

theorem grid_read (h : 1 < base d) (w : List Sensor) (p : Record)
    (hw : gridWord d w) (hp : Lattice (base d) p.law) :
    Lattice (base d) (read p w).law := by
  induction w generalizing p with
  | nil => exact hp
  | cons e w ih =>
    obtain ⟨he,ht⟩ := List.forall_mem_cons.mp hw
    exact ih (grow p e) ht (step_lattice h p.law e.dev hp he)

theorem grid_back (h : 1 < base d) (w : List Sensor) (hw : gridWord d w) :
    Lattice (base d) (back w).law := by
  induction w with
  | nil => exact empty_lattice _
  | cons e w ih =>
    obtain ⟨he,ht⟩ := List.forall_mem_cons.mp hw
    exact step_lattice h (back w).law (swap e.dev) (ih ht) (swap_grid he)

theorem grid_local (p : EndLaw I) (q : EndLaw O) (e : Sensor)
    (hd : 0 < d) (h1 : d < 1) (hp : Lattice (base d) p)
    (hq : Lattice (base d) q) (he : OnGrid (base d) e.dev) :
    mid p q e.dev - mid p q (flip d hd.le h1.le) ≤ gridPrice d e := by
  apply grid_site p q e.dev hd h1 he (grid_edge p q hd h1 hp hq)
  · rw [reflect_overlap p q, reflect_overlap p q]
    exact grid_edge q p hd h1 hq hp
  · obtain ⟨a,hp,ha⟩ := hp
    obtain ⟨b,hq,hb⟩ := hq
    exact le_trans (mul_le_mul_of_nonneg_left
      (grid_tie (base_gt hd h1) p.A q.A p.prob q.prob a b ha hb) hd.le)
      (grid_center p q hd.le a b hp hq)

theorem sharp_comparison (w : List Sensor) (hd : 0 < d) (h1 : d < 1) :
    J w - (Repeat.fr d w.length - 1) ≤ tally (gridPrice d) w := by
  obtain ⟨v, hv, hl, hb, hc⟩ := upgrade_word d (by
    intro e
    obtain ⟨f,hf,hu,hv,hm⟩ := grid_upgrade e.dev hd h1
    refine ⟨f,hf,?_,hm⟩
    rw [gridPrice,gridPrice,hu,hv]) w
  have ht := base_gt hd h1
  have hx := grid_telescope (sensor (flip d hd.le h1.le)) (flip_grid hd h1) (by
    intro u v e hu hv he
    rw [pivot, pivot]
    exact grid_local _ _ e hd h1 (grid_read ht u nilLaw hu (empty_lattice _))
      (grid_back ht v hv) he) v [] hv (by simp [gridWord])
  specialize hc []
  simp only [List.nil_append] at hc hx
  rw [hl,hb,homogeneous] at hx
  exact le_trans (sub_le_sub_right hc _) hx

theorem sharp_mean {w : List Sensor} (hd : 0 < d) (h1 : d < 1) (hm : Mean w d) :
    J w - (Repeat.fr d w.length - 1) ≤ A w d / (1+d) := by
  rw [← grid_mean hd hm]
  exact sharp_comparison w hd h1

end Switch.Cut
