import GateProof
import GateHeight
import RayBase

/-!
# Height induction for the two majority gates

At height zero both problems consist of one physical bit. At each
subsequent height the correction has exactly the arity of the gate,
and the scale is updated before passing to the next height.
-/

noncomputable section
namespace Unread

theorem three_cert {k : ℝ} (hk : 0 ≤ k) (hu : k ≤ 1/4) (h : ℕ) :
    Certificate (iterLaw w3 h) (K3 k h) (price3 (seq3 k h).1 (seq3 k h).2)
      (seq3 k h).1 := by
  induction h with
  | zero =>
    exact hinge_base (d := 2) (z := 1) (B := 0) (by norm_num) (by norm_num)
  | succ h ih =>
    obtain ⟨ha,hb,hc⟩ := seq3_invariant hk (by linarith) h
    exact ih.lift (step_three hk hu ha.le hb hc)

theorem four_cert (h : ℕ) :
    Certificate (iterLaw w4 h) (K4 h) (price4 ((45/14)^h)) ((45/14)^h) := by
  induction h with
  | zero =>
    rw [pow_zero]
    exact hinge_base (d := 7/2) (z := 2/3) (B := 1*(5/48)) (by norm_num) (by norm_num)
  | succ h ih =>
    rw [pow_succ]
    exact ih.lift (step_four_scaled ((45/14)^h) (by positivity))

theorem three_visible {k p : ℝ} (hk : 0 ≤ k) (hu : k ≤ 1/4) (h : ℕ)
    (hl : 1/3 ≤ p) (hr : p ≤ 2/3) :
    Visible (price3 (seq3 k h).1 (seq3 k h).2) (seq3 k h).1 p := by
  have ha := (seq3_invariant hk (by linarith) h).1
  apply hinge_visible ha.le <;> linarith

theorem four_visible {p : ℝ} (h : ℕ) (hl : 2/9 ≤ p) (hr : p ≤ 7/9) :
    Visible (price4 ((45/14)^h)) ((45/14)^h) p := by
  apply hinge_visible (by positivity) <;> linarith

theorem stopped_three {k p : ℝ} (hk : 0 ≤ k) (hu : k ≤ 1/4) (h : ℕ)
    (hl : 1/3 ≤ p) (hr : p ≤ 2/3) : AvgTV (iterLaw w3 h) (seq3 k h).1 p :=
  (three_cert hk hu h).tree (three_visible hk hu h hl hr)

theorem stopped_four {p : ℝ} (h : ℕ) (hl : 2/9 ≤ p) (hr : p ≤ 7/9) :
    AvgTV (iterLaw w4 h) ((45/14)^h) p :=
  (four_cert h).tree (four_visible h hl hr)

end Unread

#print axioms Unread.three_cert
#print axioms Unread.four_cert
#print axioms Unread.stopped_three
#print axioms Unread.stopped_four
