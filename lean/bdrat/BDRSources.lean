import BDRBlock
import BDRTail

/-!
A block law Q lives on Ω. The complete experiment lives on Γ.
Each potential walk step has the law of a stopped block and its count coin.
Randomness is specified by its marginals and local independence from the states
that decide which costs to pay. Unused coordinates are never charged.
-/
noncomputable section
open FCSum Finset
open scoped Classical
namespace BDRat

variable {Γ Ω H D : Type*} [Fintype Γ] [Fintype Ω] {P : Law Γ} {Q : Law Ω}

/-- Equality in distribution against all real-valued tests. -/
def Copy (P : Law Γ) (Q : Law Ω) (f : Γ → Ω) : Prop :=
  ∀ g : Ω → ℝ, P.E (fun w => g (f w)) = Q.E g

/-- Factorization of all product tests, before choosing the statistics of interest. -/
def Independent (P : Law Γ) (s : Γ → H) (f : Γ → D) : Prop :=
  ∀ (u : H → ℝ) (v : D → ℝ),
    P.E (fun w => u (s w) * v (f w)) =
    P.E (fun w => u (s w)) * P.E (fun w => v (f w))

theorem Independent.fresh {s : Γ → H} {f : Γ → D}
    (h : Independent P s f) (g : D → ℝ) :
    Fresh P s (fun w => g (f w)) := by
  intro y z
  have e (U : Γ → ℝ) : P.onFibre s y U =
      P.E (fun w => (if s w = y then 1 else 0) * U w) := by
    simp [Law.onFibre, Law.E, sum_filter, ite_mul, mul_ite]
  rw [e, e, mul_comm (P.E _)]
  simp only [mul_one]
  exact h (fun x => if x = y then 1 else 0) (fun x => if g x = z then 1 else 0)

theorem independent_const (P : Law Γ) (s : Γ → H) (d : D) :
    Independent P s (fun _ => d) := by
  intro u v
  rw [P.const, mul_comm _ (v d), ← P.scale]
  congr 1
  funext w
  exact mul_comm _ _

structure Sources (Γ Ω : Type*) where
  first : ℕ → Γ → Ω × Bool
  second : ℕ → Γ → Ω × Bool
  gate : ℕ → Γ → Bool
  sample : Γ → Ω
  rescue : Γ → ℝ × ℝ

namespace Sources
variable (s : Sources Γ Ω) {K n : ℕ} {X : Scores Ω}

def a : Tape Γ := ⟨fun j w => (s.first j w).2, fun _ _ => false⟩
def b : Tape Γ := ⟨fun j w => (s.second j w).2, s.gate⟩

def y (X : Scores Ω) (n : ℕ) (w : Γ) := scoreY X n (s.sample w)
def z (w : Γ) := (s.rescue w).1

def charges (X : Scores Ω) (n : ℕ) : Charges Γ where
  first j w := T X threshold n (s.first j w).1
  second j w := T X threshold n (s.second j w).1
  sample w := T X threshold n (s.sample w)
  fallback w := (s.rescue w).2

/-- The conditional probability of a positive output needs no knowledge of p or σ. -/
def roundRate (K : ℕ) (X : Scores Ω) (n : ℕ) :=
  positive (value s.a s.b (2*K+1) (s.y X n) s.z)

def cost (K : ℕ) (X : Scores Ω) (n : ℕ) (t : Γ × Bool) :=
  (s.charges X n).total s.a s.b K t.1

/-- A virtual final step on the second tape simplifies the common horizon.
Only its gate can be used, with no block expense at time 2K. -/
structure Draws (P : Law Γ) (Q : Law Ω) (X : Scores Ω) (hn : 0 < n) (K : ℕ) : Prop where
  lawA : ∀ j < 2*K+1, Copy P (flipLaw Q (countRate X n) (count_coin Q X hn).1) (s.first j)
  lawB : ∀ j < 2*K+1, Copy P (flipLaw Q (countRate X n) (count_coin Q X hn).1) (s.second j)
  lawGate : ∀ j < 2*K+1, P.E (fun w => ind (s.gate j w)) = Tape.rate j
  lawY : Copy P Q s.sample
  freshA : ∀ j < 2*K+1, Independent P (s.a.post j) (s.first j)
  freshB : ∀ j < 2*K+1, Independent P (s.b.post j) (s.second j)
  freshGate : ∀ j < 2*K+1, Independent P (s.b.live j) (s.gate j)
  freshY : Independent P (s.b.success (2*K+1)) s.sample
  freshZ : Independent P (s.a.survives (2*K+1)) s.rescue

variable {s} {hn : 0 < n} {C σ : ℝ}

theorem Draws.walks (h : s.Draws P Q X hn K) :
    s.a.Plain P (2*K+1) (p Q X n) ∧ s.b.Fair P (2*K+1) (p Q X n) Tape.rate := by
  constructor
  · constructor
    · exact fun j hj => (h.freshA j hj).fresh (fun t => ind t.2)
    · intro j hj
      exact (h.lawA j hj (fun t => ind t.2)).trans (count_exact Q X hn)
    · exact fun j _ => (independent_const P (s.a.live j) false).fresh ind
    · exact fun _ _ => P.const 0
  · constructor
    · exact fun j hj => (h.freshB j hj).fresh (fun t => ind t.2)
    · intro j hj
      exact (h.lawB j hj (fun t => ind t.2)).trans (count_exact Q X hn)
    · exact fun j hj => (h.freshGate j hj).fresh ind
    · exact h.lawGate

theorem Draws.costs (h : s.Draws P Q X hn K) :
    (s.charges X n).FreshCosts P s.a s.b K (Q.E (T X threshold n)) := by
  have hl {j : ℕ} (hj : j < 2*K) : j < 2*K+1 := Nat.lt_succ_of_lt hj
  constructor
  · exact fun j hj => (h.freshA j hj).fresh (fun t => T X threshold n t.1)
  · exact fun j hj => (h.freshB j (hl hj)).fresh (fun t => T X threshold n t.1)
  · exact h.freshY.fresh (T X threshold n)
  · exact h.freshZ.fresh Prod.snd
  · intro j hj
    exact (h.lawA j hj (fun t => T X threshold n t.1)).trans (flip_lift Q _ _)
  · intro j hj
    exact (h.lawB j (hl hj) (fun t => T X threshold n t.1)).trans (flip_lift Q _ _)
  · exact h.lawY (T X threshold n)

theorem bounded (s : Sources Γ Ω) (X : Scores Ω)
    (hc : ∀ w, 0 ≤ (s.rescue w).2 ∧ (s.rescue w).2 ≤ n*C*K) :
    (s.charges X n).Bounded n C K := by
  have ht (w : Ω) := And.intro (T_nonneg threshold X n w) (T_le threshold X n w)
  exact ⟨fun _ _ _ => ht _, fun _ _ _ => ht _, fun _ => ht _, hc⟩

theorem Draws.payoff (h : s.Draws P Q X hn K)
    (hi : ∀ i < n, Fresh Q (history X i) (X i))
    (hm : ∀ i < n, Q.E (X i) = σ/(32*n))
    (hq : ∀ i < n, Q.E (fun w => X i w ^ 2) ≤ 2/(32*n))
    (hs : |σ| ≤ 1) (hx : ∀ i < n, ∀ w, |X i w| ≤ 1)
    (hz : ∀ w, |s.z w| ≤ 3/5) (ez : P.E s.z = σ/4096) :
    7/8 ≤ p Q X n ∧ Payoff P s.a s.b (2*K+1) (p Q X n) (σ/4096) (s.y X n) s.z := by
  obtain ⟨hp, _, hy, ey⟩ := block_fresh hi hm hq hn hs hx
  exact ⟨hp, h.freshY.fresh (scoreY X n), h.freshZ.fresh Prod.fst,
    (h.lawY (scoreY X n)).trans ey, ez,
    fun w => (hy (s.sample w)).trans (by norm_num), hz⟩

#print axioms Independent.fresh
#print axioms Draws.walks
#print axioms Draws.costs
#print axioms Draws.payoff
end Sources
end BDRat
