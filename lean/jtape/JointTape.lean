import JointLower
import TapeFinish

/-!
# Joint pricing on a private random tape

The prior p is the weight on the true root when charging work. Error budgets
are always balanced. The finite protocol preserves distinct reads. The
original request count, including repetitions, can have infinite mean.
-/

noncomputable section
namespace JointTape

open MeasureTheory HistoryCut TapeFinish M3Paid.Ternary M3Coins JointCost Finset
open scoped ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {Y : Type} {h : ℕ}

-- TapeFinish keeps its path enumeration private. Use the same product here.
private def paths : (k : ℕ) → Fintype (Address k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 =>
    letI := paths k
    inferInstanceAs (Fintype (J × Address k))

attribute [local instance] paths

def prior (h : ℕ) (p : ℝ) (x : Input h) : ℝ :=
  (1-p) * law h false x + p * law h true x

theorem prior_half (h : ℕ) : prior h (1/2) = SevenCoins.blend (law h) := by
  funext x
  unfold prior SevenCoins.blend
  ring

/-- The two means use the same input distribution. A single supported
input witnesses both worst-case bounds, after averaging over the tape. -/
structure ReadBound [Nonempty Y] (μ : Measure Ω) (s : Ω → Strategy (Address h) Y)
    (p L : ℝ) : Prop where
  distinct : L ≤ ∑ x, prior h p x * cost μ s (probe h x)
  repeated : ENNReal.ofReal L ≤ ∑ x, ENNReal.ofReal (prior h p x) * queries μ s (probe h x)
  hard : ∃ x, law h (value h x) x ≠ 0 ∧ L ≤ cost μ s (probe h x) ∧
    ENNReal.ofReal L ≤ queries μ s (probe h x)

section Transfer
variable [Fintype Y] [Nonempty Y] {μ : Measure Ω} {s : Ω → Strategy (Address h) Y}
  {p L : ℝ}

theorem ReadBound.mono {l : ℝ} (b : ReadBound μ s p L) (hle : l ≤ L) :
    ReadBound μ s p l := by
  obtain ⟨x, hx, hd, hq⟩ := b.hard
  have hle' := ENNReal.ofReal_le_ofReal hle
  exact ⟨hle.trans b.distinct, hle'.trans b.repeated, x, hx, hle.trans hd, hle'.trans hq⟩

private theorem transfer [IsProbabilityMeasure μ] (hs : MeasurableSteps s)
    (lo : 1/3 ≤ p) (hi : p ≤ 2/3)
    (lower : L ≤ (1-p) * (∑ x, law h false x * cost μ s (probe h x)) +
      p * (∑ x, law h true x * cost μ s (probe h x))) :
    ReadBound μ s p L := by
  have hn (x) : 0 ≤ prior h p x :=
    add_nonneg (mul_nonneg (by linarith only [hi]) (law_nonneg h false x))
      (mul_nonneg (by linarith only [lo]) (law_nonneg h true x))
  have ht : ∑ x, prior h p x = 1 := by
    simp only [prior, sum_add_distrib, ← mul_sum, law_total]
    ring
  have hd : L ≤ ∑ x, prior h p x * cost μ s (probe h x) := by
    simpa only [prior, add_mul, mul_assoc, sum_add_distrib, ← mul_sum] using lower
  have hq (x) := cost_le_queries μ s hs (probe h x)
  refine ⟨hd, ?_, ?_⟩
  · refine (ENNReal.ofReal_le_ofReal hd).trans ?_
    have hc (x) : 0 ≤ cost μ s (probe h x) :=
      integral_nonneg fun _ => Nat.cast_nonneg _
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hn x) (hc x))]
    refine sum_le_sum fun x _ => ?_
    rw [ENNReal.ofReal_mul (hn x)]
    exact mul_le_mul_left' (hq x) _
  · obtain ⟨x, hx, hw⟩ := support_witness _ (fun x => cost μ s (probe h x)) hn ht
    have hd' := hd.trans hw
    refine ⟨x, ?_, hd', (ENNReal.ofReal_le_ofReal hd').trans (hq x)⟩
    by_cases hf : law h false x = 0
    · have ht' : law h true x ≠ 0 := fun hz => hx (by simp [prior, hf, hz])
      rwa [law_support h true x ht']
    · rwa [law_support h false x hf]

end Transfer

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

section Decision
variable (s : Ω → Strategy (Address h) Bool)
  (hs : MeasurableSteps s) (ha : ∀ x, ∀ᵐ ω ∂μ, Halts (s ω) (probe h x))

/-- Only the balanced mean of the actual error probabilities is constrained.
The cost prior may vary throughout the central interval. -/
theorem average {ε : ℝ} (ok : ∑ x, SevenCoins.blend (law h) x *
    probability μ s (probe h x) (!(value h x)) ≤ ε)
    (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    ReadBound μ s p ((1 - 2*ε) * rate^h) := by
  obtain ⟨R, iR, A, hc, he⟩ := toProtocol μ (probe h) s hs ha
  have err (b) : error A b = ∑ x, law h b x * probability μ s (probe h x) (!(value h x)) := by
    unfold error sideLaw output
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : law h b x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [law_support h b x hx, hc]
  have hb : (error A false + error A true) / 2 ≤ ε := by
    rw [err, err]
    rwa [SevenCoins.blend_mean] at ok
  apply transfer hs lo hi
  simpa only [sideCost, Protocol.average, he] using
    prior_error_bound rates_sqrt (witness h) A ε hb p lo hi

theorem average_zero_error (ok : ∑ x, SevenCoins.blend (law h) x *
    probability μ s (probe h x) (!(value h x)) = 0)
    (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) : ReadBound μ s p (rate^h) := by
  simpa only [mul_zero, sub_zero, one_mul] using average μ s hs ha ok.le p lo hi

theorem pointwise {ε : ℝ} (ok : ∀ x, probability μ s (probe h x) (!(value h x)) ≤ ε) :
    ∃ x, law h (value h x) x ≠ 0 ∧ (1 - 2*ε) * rate^h ≤ cost μ s (probe h x) ∧
      ENNReal.ofReal ((1 - 2*ε) * rate^h) ≤ queries μ s (probe h x) := by
  obtain ⟨R, iR, A, hc, he⟩ := toProtocol μ (probe h) s hs ha
  obtain ⟨x, hx, hd⟩ := JointCost.pointwise A ε (fun x => (hc x _).trans_le (ok x))
  rw [he] at hd
  exact ⟨x, hx, hd, (ENNReal.ofReal_le_ofReal hd).trans (cost_le_queries μ s hs _)⟩

theorem zero_error (ok : ∀ x, probability μ s (probe h x) (!(value h x)) = 0) :
    ∃ x, law h (value h x) x ≠ 0 ∧ rate^h ≤ cost μ s (probe h x) ∧
      ENNReal.ofReal (rate^h) ≤ queries μ s (probe h x) := by
  simpa only [mul_zero, sub_zero, one_mul] using
    pointwise μ s hs ha (ε := 0) (fun x => (ok x).le)

end Decision

/-- The infimum ranges over all admissible tape spaces in universe u. -/
theorem minimax.{u} (h : ℕ) (ε : ℝ) :
    ENNReal.ofReal ((1 - 2*ε) * ((29 + Real.sqrt 1177) / 24)^h) ≤
      queryComplexity.{u} h ε := by
  apply le_sInf
  rintro c ⟨W, m, ν, iν, s, hs, ha, ok, rfl⟩
  obtain ⟨x, _, _, hq⟩ := pointwise ν s hs ha ok
  exact hq.trans (le_iSup (fun z => queries ν s (probe h z)) x)

theorem minimax_zero.{u} (h : ℕ) :
    ENNReal.ofReal (rate^h) ≤ queryComplexity.{u} h 0 ∧
      queryComplexity.{u} h 0 ≤ 3^h := by
  refine ⟨?_, feasible h le_rfl⟩
  simpa only [mul_zero, sub_zero, one_mul] using minimax.{u} h 0

section Variation
variable [Fintype Y]

/-- Mixing the rows cannot increase their weighted TV discrepancy. -/
theorem tv_output_le {X : Type} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (K P : X → Y → ℝ) :
    tv (output w K) (output w P) ≤ ∑ x, w x * tv (K x) (P x) := by
  unfold tv output
  simp_rw [← sum_sub_distrib, ← mul_sub, ← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  simp_rw [mul_sum]
  rw [sum_comm (f := fun x y => w x * |K x y - P x y|)]
  refine sum_le_sum fun y _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [abs_mul, abs_of_nonneg (hw x)]

theorem tv_perturb (a b c d : Y → ℝ) :
    tv a b - (tv a c + tv b d) ≤ tv c d := by
  have step (y) : |a y - b y| ≤ |a y - c y| + (|c y - d y| + |b y - d y|) := by
    rw [abs_sub_comm (b y) (d y)]
    exact (abs_sub_le _ _ _).trans (add_le_add_left (abs_sub_le _ _ _) _)
  have bound := sum_le_sum (s := univ) (fun y _ => step y)
  simp only [sum_add_distrib] at bound
  unfold tv
  linarith only [bound]

/-- Center a bounded test so the factor 1/2 in TV is retained. -/
theorem test_le_tv (a b : Y → ℝ) (mass : ∑ y, a y = ∑ y, b y)
    (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    |∑ y, f y * (a y - b y)| ≤ tv a b := by
  have center : ∑ y, (f y - 1/2) * (a y - b y) = ∑ y, f y * (a y - b y) := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, mass, sub_self, mul_zero, sub_zero]
  rw [← center, tv, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul, div_eq_mul_one_div |a y - b y|, mul_comm |a y - b y|]
  exact mul_le_mul_of_nonneg_right
    (abs_le.mpr ⟨by linarith only [(hf y).1], by linarith only [(hf y).2]⟩) (abs_nonneg _)

end Variation

section Sampling
variable [Fintype Y] [Nonempty Y] (s : Ω → Strategy (Address h) Y)
  (hs : MeasurableSteps s) (ha : ∀ x, ∀ᵐ ω ∂μ, Halts (s ω) (probe h x))

/-- Average the channel on each root class before taking total variation. -/
theorem exact_sampling (K : Input h → Y → ℝ)
    (ok : ∀ x y, probability μ s (probe h x) y = K x y)
    (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    ReadBound μ s p (rate^h * tv (output (law h false) K) (output (law h true) K)) := by
  obtain ⟨R, iR, A, hc, he⟩ := toProtocol μ (probe h) s hs ha
  have hk (x) : A.channel (probe h) x = K x := funext fun y => (hc x y).trans (ok x y)
  apply transfer hs lo hi
  simpa only [sideCost, Protocol.average, he] using JointCost.exact_sampling A K hk p lo hi

/-- Distribution of the reported symbol conditional on the root class. -/
def reported (b : Bool) : Y → ℝ :=
  output (law h b) (fun x => probability μ s (probe h x))

/-- Even closeness of the two class averages suffices. -/
theorem approximate_sides (D : Bool → Y → ℝ) {ε : ℝ}
    (ok : tv (D false) (reported μ s false) + tv (D true) (reported μ s true) ≤ 2*ε)
    (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    ReadBound μ s p (rate^h * (tv (D false) (D true) - 2*ε)) := by
  have actual := exact_sampling μ s hs ha (fun x => probability μ s (probe h x))
    (fun _ _ => rfl) p lo hi
  refine actual.mono (mul_le_mul_of_nonneg_left ?_ (pow_nonneg rates_sqrt.2.2.1.le h))
  exact (sub_le_sub_left ok _).trans (tv_perturb _ _ _ _)

/-- A balanced mean TV budget on individual input rows also suffices. -/
theorem approximate_sampling (K : Input h → Y → ℝ) {ε : ℝ}
    (ok : ∑ x, SevenCoins.blend (law h) x * tv (K x) (probability μ s (probe h x)) ≤ ε)
    (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    ReadBound μ s p (rate^h * (tv (output (law h false) K) (output (law h true) K) - 2*ε)) := by
  apply approximate_sides μ s hs ha (fun b => output (law h b) K) _ p lo hi
  have side (b) := tv_output_le (law h b) (law_nonneg h b) K
    (fun x => probability μ s (probe h x))
  refine (add_le_add (side false) (side true)).trans ?_
  rw [SevenCoins.blend_mean] at ok
  linarith only [ok]

/-- A single test of the actual output can certify a cost lower bound. -/
theorem test (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (p : ℝ) (lo : 1/3 ≤ p) (hi : p ≤ 2/3) :
    ReadBound μ s p (rate^h * |∑ y, f y * (reported μ s false y - reported μ s true y)|) := by
  obtain ⟨R, iR, A, hc, he⟩ := toProtocol μ (probe h) s hs ha
  have mass := (sideLaw_total A false).trans (sideLaw_total A true).symm
  have gap := test_le_tv _ _ mass f hf
  have bound := (mul_le_mul_of_nonneg_left gap (pow_nonneg rates_sqrt.2.2.1.le h)).trans
    (channel_price rates_sqrt (witness h) A p lo hi)
  have kernel : A.channel (probe h) = fun x => probability μ s (probe h x) :=
    funext fun x => funext (hc x)
  apply transfer hs lo hi
  simpa only [sideLaw, kernel, reported, sideCost, Protocol.average, he] using bound

end Sampling
end JointTape

#print axioms JointTape.prior_half
#print axioms JointTape.ReadBound.mono
#print axioms JointTape.average
#print axioms JointTape.average_zero_error
#print axioms JointTape.pointwise
#print axioms JointTape.zero_error
#print axioms JointTape.minimax
#print axioms JointTape.minimax_zero
#print axioms JointTape.tv_output_le
#print axioms JointTape.tv_perturb
#print axioms JointTape.test_le_tv
#print axioms JointTape.exact_sampling
#print axioms JointTape.approximate_sides
#print axioms JointTape.approximate_sampling
#print axioms JointTape.test
