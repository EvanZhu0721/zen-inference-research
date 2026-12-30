import BDRApplication

/-! A pathwise check on the accounting. Changing uncalled outcomes does not
change the final coin probability or the bill. No distribution is needed. -/
noncomputable section
open FCSum Finset
namespace BDRat

variable {Γ Ω : Type*} {n K : ℕ} {X : Scores Ω}

/-- A stopped block depends only on its charged score prefix. -/
theorem same_block (X : Scores Ω) (n : ℕ) (x y : Ω)
    (e : ∀ i < (run X threshold n x).count, X i x = X i y) :
    run X threshold n x = run X threshold n y := by
  induction n with
  | zero => rfl
  | succ j ih =>
    by_cases h : |(run X threshold j x).total| < 1
    · have he : (run X threshold (j+1) x).count = (run X threshold j x).count+1 := by
        simp [run, threshold, h]
      rw [he] at e
      have heq := ih (fun i hi => e i (Nat.lt_succ_of_lt hi))
      have hc : j ≤ (run X threshold j x).count :=
        le_of_not_gt fun hl => h.not_le (early_hit X j x hl)
      simp only [run, threshold, ← heq, e j (Nat.lt_succ_of_le hc)]
    · have he : (run X threshold (j+1) x).count = (run X threshold j x).count := by
        simp [run, threshold, h]
      rw [he] at e
      simp [run, threshold, ← ih e, h]

namespace Tape

/-- Two outcomes agree on gate coins and on the paid steps of the first outcome. -/
def Seen (a : Tape Γ) (R : ℕ → Γ → ℝ) (L : ℕ) (x y : Γ) : Prop :=
  ∀ j < L, a.gate j x = a.gate j y ∧
    ((a.post j x).isSome = true → a.up j x = a.up j y ∧ R j x = R j y)

theorem trace {a : Tape Γ} {R : ℕ → Γ → ℝ} {L : ℕ} {x y : Γ}
    (h : a.Seen R L x y) :
    a.live L x = a.live L y ∧ a.success L x = a.success L y ∧
    a.expense L R x = a.expense L R y := by
  induction L with
  | zero => simp [live, success, expense]
  | succ j ih =>
    obtain ⟨hl, hs, he⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨hg, hu⟩ := h j (Nat.lt_succ_self _)
    have ht : a.post j x = a.post j y := by rw [post, post, hg, hl]
    refine ⟨?_, ?_, ?_⟩
    · change move (a.up j x) (a.post j x) = move (a.up j y) (a.post j y)
      rw [← ht]
      cases e : a.post j x with
      | none => rfl
      | some d => rw [(hu (by simp [e])).1]
    · rw [success, success, hs, wins, wins, hg, hl]
    · unfold expense at he ⊢
      rw [sum_range_succ, sum_range_succ, he, ← ht]
      cases e : a.post j x with
      | none => simp [ind]
      | some d => rw [(hu (by simp [e])).2]

end Tape

namespace Sources
variable {s : Sources Γ Ω} {x y : Γ}

/-- Costs of sample and fallback are checked separately even on the overlap. -/
theorem skip (ha : s.a.Seen (s.charges X n).first (2*K+1) x y)
    (hb : s.b.Seen (s.charges X n).second (2*K) x y)
    (hg : s.b.gate (2*K) x = s.b.gate (2*K) y)
    (hy : s.b.success (2*K+1) x = true →
      s.y X n x = s.y X n y ∧ (s.charges X n).sample x = (s.charges X n).sample y)
    (hz : s.a.survives (2*K+1) x = true → s.rescue x = s.rescue y) :
    s.roundRate K X n x = s.roundRate K X n y ∧
    ∀ c d, s.cost K X n (x,c) = s.cost K X n (y,d) := by
  obtain ⟨al, _, ac⟩ := Tape.trace ha
  obtain ⟨bl, bs, bc⟩ := Tape.trace hb
  have ea : s.a.survives (2*K+1) x = s.a.survives (2*K+1) y :=
    congrArg Option.isSome al
  have eb : s.b.success (2*K+1) x = s.b.success (2*K+1) y := by
    rw [Tape.success, Tape.success, bs, Tape.wins, Tape.wins, hg, bl]
  have ey : ind (s.b.success (2*K+1) x) * s.y X n x =
      ind (s.b.success (2*K+1) y) * s.y X n y ∧
      ind (s.b.success (2*K+1) x) * (s.charges X n).sample x =
      ind (s.b.success (2*K+1) y) * (s.charges X n).sample y := by
    rw [← eb]
    cases e : s.b.success (2*K+1) x with
    | false => simp [ind]
    | true => rw [(hy e).1, (hy e).2]; exact ⟨rfl, rfl⟩
  have ez : ind (s.a.survives (2*K+1) x) * s.z x =
      ind (s.a.survives (2*K+1) y) * s.z y ∧
      ind (s.a.survives (2*K+1) x) * (s.charges X n).fallback x =
      ind (s.a.survives (2*K+1) y) * (s.charges X n).fallback y := by
    rw [← ea]
    cases e : s.a.survives (2*K+1) x with
    | false => simp [ind]
    | true => simp only [z, charges, hz e, and_self]
  constructor
  · simp only [roundRate, positive, value, mix, ey.1, ez.1]
  · intro _ _
    simp only [cost, Charges.total, ac, bc, ey.2, ez.2]

#print axioms same_block
#print axioms Tape.trace
#print axioms skip
end Sources
end BDRat
