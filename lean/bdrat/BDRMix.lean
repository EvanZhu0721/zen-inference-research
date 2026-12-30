import BDRCoin
import BDRRatio

/-! Exact sign sampling and a check on the proposed shortcut of using exclusive branches. -/
noncomputable section
open FCSum
namespace BDRat

variable {Ω : Type*} [Fintype Ω] {P : Law Ω}
  {A B : Ω → Bool} {Y Z : Ω → ℝ} {μ p : ℝ}

/-- Both terms are paid on the intersection. -/
def mix (A B : Ω → Bool) (Y Z : Ω → ℝ) (w : Ω) : ℝ :=
  4 * (ind (B w) * Y w) + ind (A w) * Z w

theorem mix_bound (A B : Ω → Bool) {y z : ℝ} (hy : ∀ w, |Y w| ≤ y)
    (hz : ∀ w, |Z w| ≤ z) (w : Ω) : |mix A B Y Z w| ≤ 4*y + z := by
  have term {v x : ℝ} (b : Bool) (e : |v| ≤ x) : |ind b * v| ≤ x := by
    cases b
    · simpa [ind] using (abs_nonneg v).trans e
    · simpa [ind] using e
  refine (abs_add _ _).trans (add_le_add ?_ (term _ (hz w)))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  exact mul_le_mul_of_nonneg_left (term _ (hy w)) (by norm_num)

theorem mix_range (A B : Ω → Bool) (hy : ∀ w, |Y w| ≤ 1/16)
    (hz : ∀ w, |Z w| ≤ 3/5) (w : Ω) : |mix A B Y Z w| ≤ 17/20 := by
  exact (mix_bound A B hy hz w).trans (by norm_num)

/-- The only fact about independence used in the expectation calculation. -/
theorem gated (h : Fresh P A Z) :
    P.E (fun w => ind (A w) * Z w) = P.E Z * P.E (fun w => ind (A w)) :=
  fresh_factor h (fun _ _ e => congrArg ind e)

theorem mix_mean (hy : Fresh P B Y) (hz : Fresh P A Z)
    (ey : P.E Y = p * μ) (ez : P.E Z = μ)
    (e : P.E (fun w => ind (A w)) + 4*p*P.E (fun w => ind (B w)) = 1) :
    P.E (mix A B Y Z) = μ := by
  unfold mix
  rw [P.add, P.scale, gated hy, gated hz, ey, ez]
  linear_combination μ*e

variable {a b : Tape Ω} {N : ℕ}

/-- Inputs to (6) for the two actual walks. No assumption about their hit probabilities. -/
structure Payoff (P : Law Ω) (a b : Tape Ω) (N : ℕ) (p μ : ℝ) (Y Z : Ω → ℝ) : Prop where
  yFresh : Fresh P (b.success N) Y
  zFresh : Fresh P (a.survives N) Z
  yMean : P.E Y = p * μ
  zMean : P.E Z = μ
  yBound : ∀ w, |Y w| ≤ 1/16
  zBound : ∀ w, |Z w| ≤ 3/5

def value (a b : Tape Ω) (N : ℕ) (Y Z : Ω → ℝ) :=
  mix (a.survives N) (b.success N) Y Z

theorem Payoff.unit (h : Payoff P a b N p μ Y Z) :
    InUnit (positive (value a b N Y Z)) :=
  valid_round fun w => (mix_range _ _ h.yBound h.zBound w).trans (by norm_num)

theorem Payoff.exact (h : Payoff P a b N p μ Y Z)
    (ha : a.Plain P N p) (hb : b.Fair P N p Tape.rate) :
    P.E (value a b N Y Z) = μ ∧
    (flipLaw P _ h.unit).E (fun t => ind t.2) = (1+μ)/2 ∧
    (flipLaw P _ h.unit).E sign = μ := by
  have e : P.E (value a b N Y Z) = μ :=
    mix_mean h.yFresh h.zFresh h.yMean h.zMean (Tape.balance ha hb le_rfl)
  exact ⟨e, by simpa only [e] using round_exact P h.unit⟩

/-! A falsification test. Giving the Y branch priority can lose nonzero mass
even with the full independence promised in the text. -/

def priority (A B : Ω → Bool) (Y Z : Ω → ℝ) (w : Ω) :=
  if B w then 4*Y w else ind (A w)*Z w

theorem priority_loss (h : Fresh P (fun w => A w && B w) Z) :
    P.E (priority A B Y Z) =
      P.E (mix A B Y Z) - P.E Z * P.E (fun w => ind (A w && B w)) := by
  rw [← gated h, ← P.sub]
  congr 1
  funext w
  unfold priority mix
  cases A w <;> cases B w <;> simp [ind]

theorem survival_pos (ha : a.Plain P N p) (hp : 0 ≤ p) (hu : p < 1)
    {j : ℕ} (hj : j ≤ N) : 0 < a.alive P j := by
  induction j with
  | zero => rw [Tape.alive_zero]; norm_num
  | succ j ih =>
    have ht : a.mass P j 0 ≤ a.alive P j := by
      apply P.mono
      intro w
      unfold Tape.survives
      cases a.live j w with
      | none => exact le_rfl
      | some d => cases d <;> norm_num [Tape.obs, Tape.test, ind]
    rw [ha.alive_succ hj, Tape.plain_left ha hj, ha.gain_eq hj]
    linarith only [mul_le_mul_of_nonneg_left ht hp,
      mul_pos (sub_pos.mpr hu) (ih (Nat.le_of_succ_le hj))]

theorem overlap_pos (ha : a.Plain P N p) (hb : b.Fair P N p Tape.rate)
    (hp : 7/8 ≤ p) (hu : p < 1) (hn : 0 < N)
    (hi : Fresh P (a.survives N) (fun w => ind (b.success N w))) :
    0 < P.E (fun w => ind (a.survives N w && b.success N w)) := by
  have e : (fun w => ind (a.survives N w && b.success N w)) =
      fun w => ind (a.survives N w) * ind (b.success N w) := by
    funext w
    cases a.survives N w <;> cases b.success N w <;> norm_num [ind]
  have hp' : 0 < p := by linarith
  have hr : a.alive P N < 1 :=
    (ha.survival hp le_rfl).trans_lt
      (pow_lt_one (by norm_num) (by norm_num) hn.ne')
  rw [e, gated hi]
  change 0 < b.won P N * a.alive P N
  rw [Tape.prob_B ha hb hp']
  exact mul_pos (div_pos (sub_pos.mpr hr) (by positivity))
    (survival_pos ha hp'.le hu le_rfl)

theorem priority_biased (h : Payoff P a b N p μ Y Z)
    (ha : a.Plain P N p) (hb : b.Fair P N p Tape.rate)
    (hp : 7/8 ≤ p) (hu : p < 1) (hn : 0 < N) (hm : μ ≠ 0)
    (hi : Fresh P (a.survives N) (fun w => ind (b.success N w)))
    (hz : Fresh P (fun w => a.survives N w && b.success N w) Z) :
    P.E (priority (a.survives N) (b.success N) Y Z) ≠ μ := by
  have e := (h.exact ha hb).1
  unfold value at e
  rw [priority_loss hz, e, h.zMean]
  intro hbad
  exact (mul_ne_zero hm (overlap_pos ha hb hp hu hn hi).ne') (by linarith only [hbad])

/-- Dropping fallback freshness is also unsound. Even a bounded, mean-zero
fallback can be positively biased when charged only on its own high outcomes. -/
theorem reused_fallback (P : Law Ω) (A : Ω → Bool) {x : ℝ}
    (hx : P.E (fun w => ind (A w)) = x) (hl : 0 < x) (hu : x < 1) :
    ∃ Z : Ω → ℝ, (∀ w, |Z w| ≤ 3/5) ∧ P.E Z = 0 ∧
      0 < P.E (fun w => ind (A w) * Z w) := by
  let z := fun w => (1/2:ℝ) * (ind (A w) - x)
  refine ⟨z, ?_, ?_, ?_⟩
  · intro w
    have h := ind_range (A w)
    dsimp only [z]
    rw [abs_le]
    constructor <;> linarith
  · dsimp only [z]
    rw [P.scale, P.sub, hx, P.const]
    ring
  · have e : (fun w => ind (A w) * z w) =
        fun w => ((1-x)/2) * ind (A w) := by
      funext w
      dsimp only [z]
      cases A w <;> simp [ind]
      ring
    rw [e, P.scale, hx]
    exact mul_pos (half_pos (sub_pos.mpr hu)) hl

#print axioms mix_range
#print axioms mix_mean
#print axioms Payoff.exact
#print axioms priority_biased
#print axioms reused_fallback
end BDRat
