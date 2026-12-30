import BDRWitness

/-! End-to-end result for finite score blocks and a supplied finite fallback.
All output and cost claims refer to the same rounded experiment. -/
noncomputable section
open FCSum
namespace BDRat

variable {Ω Λ Γ : Type} [Fintype Ω] [Fintype Λ] [Fintype Γ]
  {P : Law Γ} {Q : Law Ω} {n K : ℕ} {C σ : ℝ} {X : Scores Ω}

/-- Assumptions on a single fresh block, without reference to the two walks. -/
structure ScoresOK (Q : Law Ω) (X : Scores Ω) (n : ℕ) (σ : ℝ) : Prop where
  fresh : ∀ i < n, Fresh Q (history X i) (X i)
  first : ∀ i < n, Q.E (X i) = σ/(32*n)
  second : ∀ i < n, Q.E (fun w => X i w ^ 2) ≤ 2/(32*n)
  label : |σ| ≤ 1
  bounded : ∀ i < n, ∀ w, |X i w| ≤ 1

namespace Sources

/-- The probability law is obtained by one final sign coin.
Cost, events and accuracy are evaluated on this law, including the overlap. -/
structure Guarantee (P : Law Γ) (s : Sources Γ Ω) (Q : Law Ω)
    (X : Scores Ω) (n K : ℕ) (C σ : ℝ) (R : Law (Γ × Bool)) : Prop where
  rounded : ∃ h : InUnit (s.roundRate K X n), R = flipLaw P _ h
  signMean : R.E sign = σ/4096
  signPlus : R.E (fun t => ind t.2) = (1+σ/4096)/2
  blockP : 7/8 ≤ p Q X n
  usedY : R.E (fun t => ind (s.b.success (2*K+1) t.1)) =
    (1 - s.a.alive P (2*K+1))/(4*p Q X n)
  usedZ : R.E (fun t => ind (s.a.survives (2*K+1) t.1)) ≤
    Real.exp (-9 * ((2*K+1 : ℕ) : ℝ) / 32)
  cap : ∀ t, 0 ≤ s.cost K X n t ∧ s.cost K X n t ≤ n * ((4+C)*K+2)
  exactCost : R.E (s.cost K X n) =
    Q.E (T X threshold n) *
      (P.E (s.a.steps (2*K+1)) + P.E (s.b.steps (2*K)) + s.b.won P (2*K+1)) +
    P.E (fun w => (s.rescue w).2) * s.a.alive P (2*K+1)
  expected : R.E (s.cost K X n) ≤ n * (7+3*C)
  tail : ∀ z : ℝ, R.E (above (s.cost K X n) (n*z)) ≤
    (2*Real.exp (1/2)) * Real.exp (-z / (3*(2+C)))

theorem Draws.guarantee {s : Sources Γ Ω} {hn : 0 < n}
    (h : s.Draws P Q X hn K) (hx : ScoresOK Q X n σ)
    (hz : ∀ w, |s.z w| ≤ 3/5) (ez : P.E s.z = σ/4096) (hc : 0 ≤ C)
    (ht : ∀ w, 0 ≤ (s.rescue w).2 ∧ (s.rescue w).2 ≤ n*C*K) :
    ∃ R, Guarantee P s Q X n K C σ R := by
  obtain ⟨hp, hm⟩ := h.payoff hx.fresh hx.first hx.second hx.label hx.bounded hz ez
  obtain ⟨ha, hb⟩ := h.walks
  obtain ⟨_, he, es⟩ := hm.exact ha hb
  have bd := s.bounded X ht
  have h0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have lift := flip_lift P hm.unit
  refine ⟨flipLaw P _ hm.unit, ⟨hm.unit, rfl⟩, es, he, hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lift (fun w => ind (s.b.success (2*K+1) w))).trans
      (Tape.prob_B ha hb (by linarith only [hp]))
  · exact (lift (fun w => ind (s.a.survives (2*K+1) w))).trans_le
      (ha.exp_survival hp le_rfl)
  · exact fun t => ⟨bd.nonneg s.a s.b t.1, bd.cap h0 hc s.a s.b t.1⟩
  · exact (lift ((s.charges X n).total s.a s.b K)).trans (Charges.exact_cost h.costs)
  · exact (lift ((s.charges X n).total s.a s.b K)).trans_le (bd.expected h0 hc ha hb hp)
  · intro z
    exact (lift (above ((s.charges X n).total s.a s.b K) (n*z))).trans_le
      (bd.tail h0 hc ha hb hp z)

end Sources

/-- Existence from two finite input laws only. The fallback provides a pair
of value and cost. Neither the law of the output nor any walk probability is assumed. -/
theorem application (hn : 0 < n) (hx : ScoresOK Q X n σ) (hc : 0 ≤ C)
    (F : Law Λ) (Z : Λ → ℝ × ℝ)
    (hz : ∀ x, |(Z x).1| ≤ 3/5) (ez : F.E (fun x => (Z x).1) = σ/4096)
    (ht : ∀ x, 0 ≤ (Z x).2 ∧ (Z x).2 ≤ n*C*K) :
    ∃ (Γ : Type) (_ : Fintype Γ) (P : Law Γ) (s : Sources Γ Ω) (f : Γ → Λ)
      (R : Law (Γ × Bool)),
      s.Draws P Q X hn K ∧ Copy P F f ∧ (∀ w, s.rescue w = Z (f w)) ∧
      Sources.Guarantee P s Q X n K C σ R := by
  obtain ⟨Γ, inst, P, s, f, hd, hf, he⟩ := Witness.draws_exist Q X hn K F Z
  have hv : s.z = fun w => (Z (f w)).1 := by
    funext w
    rw [Sources.z, he]
  have hvb : ∀ w, |s.z w| ≤ 3/5 := by rw [hv]; exact fun w => hz (f w)
  have hve : P.E s.z = σ/4096 := by
    rw [hv]
    exact (hf (fun x => (Z x).1)).trans ez
  have hvt : ∀ w, 0 ≤ (s.rescue w).2 ∧ (s.rescue w).2 ≤ n*C*K := by
    intro w
    rw [he]
    exact ht (f w)
  obtain ⟨R, hR⟩ := hd.guarantee hx hvb hve hc hvt
  exact ⟨Γ, inst, P, s, f, R, hd, hf, he, hR⟩

#print axioms Sources.Draws.guarantee
#print axioms application
end BDRat
