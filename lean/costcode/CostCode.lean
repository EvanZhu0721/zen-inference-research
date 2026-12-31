import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a two-sided interval code to prices

Conditional on the two code inequalities of §1 of *The cost of a quadratic
Bernoulli factory*. No coin process is assumed to have been constructed here.
All logarithms are natural. The ambient interval alphabet is finite. A test
family can miss some letters, repeat the same input or have open fibers.
-/

noncomputable section

open Finset Real
open scoped BigOperators

namespace CostCode

/-- Finite probability law. Zero entries are allowed. -/
structure Law (I : Type*) [Fintype I] where
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

/-- The charge for an interval of mass w with signed additive error c.
A missing codeword has infinite charge even when c is negative. -/
def charge (w c : ℝ) : WithTop ℝ :=
  if 0 < w then ↑(-log w + c) else ⊤

theorem charge_le_finite {w c v : ℝ} :
    charge w c ≤ ↑v ↔ 0 < w ∧ -log w + c ≤ v := by
  by_cases h : 0 < w
  · simp only [charge, if_pos h, WithTop.coe_le_coe, and_iff_right h]
  · simp [charge, h, WithTop.not_top_le_coe]

theorem charge_le_exp {w : ℝ} (hw : 0 ≤ w) (c u d : ℝ) :
    charge w c ≤ ↑(u + d) ↔ exp (-u) ≤ w * exp (d - c) := by
  rw [charge_le_finite]
  rcases hw.eq_or_lt with h | h
  · subst w
    simp [not_le.mpr (exp_pos (-u))]
  · have he : w * exp (d - c) = exp (log w + (d - c)) := by
      rw [exp_add, exp_log h]
    rw [he, exp_le_exp, and_iff_right h]
    constructor <;> intro ha <;> linarith

variable {X I A T : Type*}

section Fibers

/-- Prices g(x) observed on the part of interval i under test. -/
def prices (k : X → I) (g : X → ℝ) (i : I) : Set ℝ :=
  {v | ∃ x, k x = i ∧ g x = v}

/-- The summand in (7). No use of a default real infimum for missed intervals. -/
def demand (k : X → I) (g : X → ℝ) (i : I) : ℝ := by
  classical
  exact if (prices k g i).Nonempty then exp (-sInf (prices k g i)) else 0

theorem demand_nonneg (k : X → I) (g : X → ℝ) (i : I) : 0 ≤ demand k g i := by
  unfold demand
  split
  · exact (exp_pos _).le
  · exact le_rfl

/-- The same cap must cover every member of a fiber. In the backward
direction a lower bound on *all* prices suffices, even without a minimizer. -/
theorem demand_le_iff (k : X → I) {g : X → ℝ} (hg : BddBelow (Set.range g))
    (i : I) {b : ℝ} (hb : 0 ≤ b) :
    demand k g i ≤ b ↔ ∀ x, k x = i → exp (-g x) ≤ b := by
  have hsub : prices k g i ⊆ Set.range g := by
    rintro v ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  unfold demand
  constructor
  · intro h x hx
    have hmem : g x ∈ prices k g i := ⟨x, hx, rfl⟩
    rw [if_pos (Set.nonempty_of_mem hmem)] at h
    exact (exp_le_exp.mpr (neg_le_neg (csInf_le (hg.mono hsub) hmem))).trans h
  · intro h
    split
    · next hs =>
      obtain ⟨_, x, hx, _⟩ := hs
      have hb' : 0 < b := (exp_pos _).trans_le (h x hx)
      apply (le_log_iff_exp_le hb').mp
      rw [neg_le]
      refine le_csInf ⟨g x, x, hx, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact neg_le.mp ((le_log_iff_exp_le hb').mpr (h y hy))
    · exact hb

variable [Fintype I]

def partitionSum (k : X → I) (g : X → ℝ) : ℝ := ∑ i, demand k g i

theorem partitionSum_pos [Nonempty X] (k : X → I) (g : X → ℝ) :
    0 < partitionSum k g := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine sum_pos' (fun i _ => demand_nonneg k g i) ⟨k x, mem_univ _, ?_⟩
  have hs : (prices k g (k x)).Nonempty := ⟨g x, x, rfl, rfl⟩
  unfold demand
  rw [if_pos hs]
  exact exp_pos _

/-- A probability vector for the whole family, including zero on missed intervals. -/
def normalized [Nonempty X] (k : X → I) (g : X → ℝ) : Law I where
  mass i := demand k g i / partitionSum k g
  nonneg i := div_nonneg (demand_nonneg k g i) (partitionSum_pos k g).le
  total := by
    rw [← sum_div]
    exact div_self (partitionSum_pos k g).ne'

/-- Per-interval test for a *specified* allocation, with the sign of the
additive error left free. -/
theorem allocation_iff (k : X → I) {g : X → ℝ} (hg : BddBelow (Set.range g))
    (p : Law I) (c d : ℝ) :
    (∀ x, charge (p.mass (k x)) c ≤ ↑(g x + d)) ↔
    ∀ i, demand k g i ≤ p.mass i * exp (d - c) := by
  constructor
  · intro h i
    apply (demand_le_iff k hg i (mul_nonneg (p.nonneg i) (exp_pos _).le)).mpr
    rintro x rfl
    exact (charge_le_exp (p.nonneg _) c (g x) d).mp (h x)
  · intro h x
    apply (charge_le_exp (p.nonneg _) c (g x) d).mpr
    exact (demand_le_iff k hg (k x)
      (mul_nonneg (p.nonneg _) (exp_pos _).le)).mp (h _) x rfl

/-- Exact feasibility of the code itself. The existential is outside the
input quantifier. This is independent of the coin inequalities. -/
theorem code_iff [Nonempty X] (k : X → I) {g : X → ℝ}
    (hg : BddBelow (Set.range g)) (c d : ℝ) :
    (∃ p : Law I, ∀ x, charge (p.mass (k x)) c ≤ ↑(g x + d)) ↔
    partitionSum k g ≤ exp (d - c) := by
  constructor
  · rintro ⟨p, hp⟩
    have h := sum_le_sum (s := univ) (fun i _ => (allocation_iff k hg p c d).mp hp i)
    rw [← sum_mul, p.total, one_mul] at h
    exact h
  · intro h
    refine ⟨normalized k g, (allocation_iff k hg _ c d).mpr ?_⟩
    intro i
    calc
      demand k g i = (normalized k g).mass i * partitionSum k g :=
        (div_mul_cancel₀ _ (partitionSum_pos k g).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h ((normalized k g).nonneg i)

/-- A finite code forces a lower bound even if the caller supplies none.
Thus an unbounded-below g cannot be priced via a default real infimum. -/
theorem code_iff_all [Nonempty X] (k : X → I) (g : X → ℝ) (c d : ℝ) :
    (∃ p : Law I, ∀ x, charge (p.mass (k x)) c ≤ ↑(g x + d)) ↔
    BddBelow (Set.range g) ∧ partitionSum k g ≤ exp (d - c) := by
  constructor
  · rintro ⟨p, hp⟩
    have hg : BddBelow (Set.range g) := by
      refine ⟨c - d, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hmass : p.mass (k x) ≤ 1 := by
        rw [← p.total]
        exact single_le_sum (fun i _ => p.nonneg i) (mem_univ (k x))
      have h := (charge_le_finite.mp (hp x)).2
      have hl := log_nonpos (p.nonneg _) hmass
      linarith
    exact ⟨hg, (code_iff k hg c d).mp ⟨p, hp⟩⟩
  · rintro ⟨hg, h⟩
    exact (code_iff k hg c d).mpr h

end Fibers

section RulePrices

/-- Hypothesis (5), quantified over all admissible rules A. -/
def Converse [Fintype I] (j : T → I) (r : A → T → WithTop ℝ) (C : ℝ) : Prop :=
  ∀ a, ∃ p : Law I, ∀ t, charge (p.mass (j t)) (-C) ≤ r a t

/-- Hypothesis (6). The optional guarantee (for example, a horizon bound)
and every input inequality must hold for the very same witness. -/
def Construction [Fintype I] (j : T → I) (r : A → T → WithTop ℝ)
    (good : A → Prop) (C : ℝ) : Prop :=
  ∀ p : Law I, ∃ a, good a ∧ ∀ t, r a t ≤ charge (p.mass (j t)) C

/-- A candidate rule meets all the proposed finite allowances simultaneously. -/
def Fits (r : A → T → WithTop ℝ) (test : X → T) (g : X → ℝ) (d : ℝ) (a : A) : Prop :=
  ∀ x, r a (test x) ≤ ↑(g x + d)

/-- Rule-level supremum in the extended order, including unbounded profiles. -/
def worst (r : A → T → WithTop ℝ) (test : X → T) (g : X → ℝ) (a : A) : WithTop ℝ :=
  ⨆ x, r a (test x) + ↑(-g x)

theorem worst_le_iff [Nonempty X] {r : A → T → WithTop ℝ}
    {test : X → T} {g : X → ℝ} {a : A} {d : ℝ} :
    worst r test g a ≤ ↑d ↔ Fits r test g d a := by
  have shift (w : WithTop ℝ) (v : ℝ) : w + ↑(-v) ≤ ↑d ↔ w ≤ ↑(v + d) := by
    induction w using WithTop.recTopCoe with
    | top => simp only [WithTop.top_add, WithTop.not_top_le_coe]
    | coe b =>
      rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
      constructor <;> intro h <;> linarith
  unfold worst
  constructor
  · intro h x
    apply (shift _ _).mp
    exact (le_ciSup (f := fun y => r a (test y) + ↑(-g y)) ⟨⊤, fun _ _ => le_top⟩ x).trans h
  · intro h
    exact ciSup_le (fun x => (shift _ _).mpr (h x))

/-- Finite upper allowances suffice to bound the true infimum. The lower
test also covers a candidate whose bill is infinite, vacuously. -/
theorem infimum_bounds {bill : A → WithTop ℝ} {l u : ℝ}
    (lo : ∀ a, ∀ d : ℝ, bill a ≤ ↑d → l ≤ d)
    (hi : ∃ a, bill a ≤ ↑u) :
    ↑l ≤ ⨅ a, bill a ∧ (⨅ a, bill a) ≤ ↑u := by
  obtain ⟨a, ha⟩ := hi
  letI : Nonempty A := ⟨a⟩
  have lb (b : A) : (↑l : WithTop ℝ) ≤ bill b :=
    WithTop.coe_le_iff.mpr (fun d hd => lo b d hd.le)
  have hbdd : BddBelow (Set.range bill) := by
    refine ⟨↑l, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact lb b
  exact ⟨le_ciInf lb, (ciInf_le hbdd a).trans ha⟩

variable [Fintype I] [Nonempty X] {j : T → I} {r : A → T → WithTop ℝ}
  {good : A → Prop} {C : ℝ} {test : X → T} {g : X → ℝ}

/-- Any single witness meeting g + d forces the exponential sum bound of §1. -/
theorem necessary (low : Converse j r C) (hg : BddBelow (Set.range g))
    {a : A} {d : ℝ} (ha : Fits r test g d a) :
    partitionSum (j ∘ test) g ≤ exp (d + C) := by
  obtain ⟨p, hp⟩ := low a
  rw [← sub_neg_eq_add, ← code_iff (j ∘ test) hg]
  exact ⟨p, fun x => (hp (test x)).trans (ha x)⟩

/-- The reverse implication with the opposite error sign. In particular,
the equality case yields a witness, even for open fibers. -/
theorem sufficient (high : Construction j r good C) (hg : BddBelow (Set.range g))
    {d : ℝ} (h : partitionSum (j ∘ test) g ≤ exp (d - C)) :
    ∃ a, good a ∧ Fits r test g d a := by
  obtain ⟨p, hp⟩ := (code_iff (j ∘ test) hg C d).mpr h
  obtain ⟨a, ha, hu⟩ := high p
  exact ⟨a, ha, fun x => (hu (test x)).trans (hp x)⟩

theorem upper_witness (high : Construction j r good C) (test : X → T)
    (hg : BddBelow (Set.range g)) :
    ∃ a, good a ∧ Fits r test g (log (partitionSum (j ∘ test) g) + C) a := by
  apply sufficient high hg
  rw [add_sub_cancel_right, exp_log (partitionSum_pos _ _)]

/-- Formula (7) as two exact inequalities. There is no optimizer assumption
on either the test inputs or the rule class. The errors may even differ. -/
theorem minimax {D : ℝ} (low : Converse j r C) (high : Construction j r good D)
    (test : X → T) (hg : BddBelow (Set.range g)) :
    ↑(log (partitionSum (j ∘ test) g) - C) ≤ (⨅ a, worst r test g a) ∧
    (⨅ a, worst r test g a) ≤ ↑(log (partitionSum (j ∘ test) g) + D) := by
  apply infimum_bounds
  · intro a d hd
    have h := necessary low hg (worst_le_iff.mp hd)
    exact sub_le_iff_le_add.mpr ((log_le_iff_le_exp (partitionSum_pos _ _)).mpr h)
  · obtain ⟨a, _, ha⟩ := upper_witness high test hg
    exact ⟨a, worst_le_iff.mpr ha⟩

/-- With exact code hypotheses there is also a sharp rule-level threshold. -/
theorem fits_iff (low : Converse j r 0) (high : Construction j r good 0)
    (test : X → T) (hg : BddBelow (Set.range g)) (d : ℝ) :
    (∃ a, Fits r test g d a) ↔ partitionSum (j ∘ test) g ≤ exp d := by
  constructor
  · rintro ⟨a, ha⟩
    simpa only [add_zero] using necessary low hg ha
  · intro h
    obtain ⟨a, _, ha⟩ := sufficient high hg (test := test) (d := d) (by rwa [sub_zero])
    exact ⟨a, ha⟩

end RulePrices

section Entropy

/-- For use inside expectations. The off-support value never serves as a
finite allowance for a zero-weight codeword. -/
def surprisal (w : ℝ) : ℝ := if 0 < w then -log w else 0

variable [Fintype I]

def entropy (q : Law I) : ℝ := ∑ i, q.mass i * surprisal (q.mass i)

/-- A finite lower bound on the charge before adding c. When p vanishes the
charge is infinite, so we may choose a convenient finite bound at that letter. -/
def minorant (q p : ℝ) : ℝ := if 0 < p then -log p else surprisal q + 1

theorem minorant_le (q p c : ℝ) : ↑(minorant q p + c) ≤ charge p c := by
  by_cases h : 0 < p
  · rw [minorant, if_pos h, charge, if_pos h]
  · rw [charge, if_neg h]
    exact le_top

/-- The linear correction q - p sums to zero. This form still works if q
is positive at a missing letter of the comparison code. -/
theorem gibbs_term {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) :
    q * surprisal q + (q - p) ≤ q * minorant q p := by
  rcases hq.eq_or_lt with h | h
  · subst q
    simpa using hp
  rcases hp.eq_or_lt with k | k
  · subst p
    rw [minorant, if_neg (lt_irrefl _)]
    exact le_of_eq (by ring)
  · have hlog := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos k h)) h.le
    rw [log_div k.ne' h.ne', mul_sub q _ (1 : ℝ), mul_div_cancel₀ _ h.ne', mul_one] at hlog
    rw [surprisal, if_pos h, minorant, if_pos k]
    linarith

theorem entropy_le_minorant (q p : Law I) :
    entropy q ≤ ∑ i, q.mass i * minorant (q.mass i) (p.mass i) := by
  have h := sum_le_sum (s := univ) (fun i _ => gibbs_term (q.nonneg i) (p.nonneg i))
  rw [sum_add_distrib, sum_sub_distrib, q.total, p.total, sub_self, add_zero] at h
  exact h

/-- Ordinary Gibbs inequality, with positivity required only on the support. -/
theorem gibbs (q p : Law I) (hp : ∀ i, 0 < q.mass i → 0 < p.mass i) :
    entropy q ≤ ∑ i, q.mass i * surprisal (p.mass i) := by
  apply (entropy_le_minorant q p).trans
  apply sum_le_sum
  intro i _
  rcases (q.nonneg i).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [minorant, if_pos (hp i h), surprisal, if_pos (hp i h)]

end Entropy

section ChangeOfLaw

variable [Fintype X] [Fintype I]

/-- Repeated inputs and several inputs in one interval are both allowed. -/
def Law.push (p : Law X) (k : X → I) : Law I := by
  classical
  refine ⟨fun i => ∑ x, if k x = i then p.mass x else 0, ?_, ?_⟩
  · intro i
    exact sum_nonneg fun x _ => ite_nonneg (p.nonneg x) le_rfl
  · rw [sum_comm]
    simpa using p.total

theorem Law.push_pos (p : Law X) (k : X → I) {x : X} (hx : 0 < p.mass x) :
    0 < (p.push k).mass (k x) := by
  classical
  unfold Law.push
  refine sum_pos' (fun y _ => ite_nonneg (p.nonneg y) le_rfl)
    ⟨x, mem_univ x, ?_⟩
  simpa using hx

theorem Law.push_sum (p : Law X) (k : X → I) (v : I → ℝ) :
    ∑ i, (p.push k).mass i * v i = ∑ x, p.mass x * v (k x) := by
  classical
  simp only [Law.push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Mean number of original units per unit of normalized excess. -/
def scale (p : Law X) (L : X → ℝ) : ℝ := ∑ x, p.mass x * L x

theorem scale_pos (p : Law X) {L : X → ℝ} (hL : ∀ x, 0 < L x) :
    0 < scale p L := by
  obtain ⟨x, hx, hn⟩ := exists_ne_zero_of_sum_ne_zero (p.total.trans_ne one_ne_zero)
  exact sum_pos' (fun y _ => mul_nonneg (p.nonneg y) (hL y).le)
    ⟨x, hx, mul_pos ((p.nonneg x).lt_of_ne hn.symm) (hL x)⟩

/-- Weight each input by its conversion factor before aggregating by interval. -/
def tilted (p : Law X) {L : X → ℝ} (hL : ∀ x, 0 < L x) : Law X where
  mass x := p.mass x * L x / scale p L
  nonneg x := div_nonneg (mul_nonneg (p.nonneg x) (hL x).le) (scale_pos p hL).le
  total := by
    rw [← sum_div]
    exact div_self (scale_pos p hL).ne'

theorem tilted_pos (p : Law X) {L : X → ℝ} (hL : ∀ x, 0 < L x)
    {x : X} (hx : 0 < p.mass x) : 0 < (tilted p hL).mass x :=
  div_pos (mul_pos hx (hL x)) (scale_pos p hL)

theorem change_of_law (p : Law X) (k : X → I) (F : X → ℝ)
    {L : X → ℝ} (hL : ∀ x, 0 < L x) (v : I → ℝ) (c : ℝ) :
    ∑ x, p.mass x * (F x + L x * (v (k x) + c)) =
    (∑ x, p.mass x * F x) +
      scale p L * ((∑ i, ((tilted p hL).push k).mass i * v i) + c) := by
  rw [Law.push_sum, mul_add (scale p L), mul_sum, scale, sum_mul, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change p.mass x * (F x + L x * (v (k x) + c)) =
    p.mass x * F x + (scale p L * (p.mass x * L x / scale p L * v (k x)) +
      p.mass x * L x * c)
  rw [← mul_assoc (scale p L), mul_div_cancel₀ _ (scale_pos p hL).ne']
  ring

end ChangeOfLaw

section Expectations

/-- A zero-probability test contributes zero even at infinite cost. Positive
probability preserves infinity. For a finite excess z the term is p(F + Lz). -/
def contribution (p F L : ℝ) (v : WithTop ℝ) : WithTop ℝ :=
  if 0 < p then WithTop.map (fun z => p * (F + L * z)) v else 0

theorem contribution_mono {p F L : ℝ} (hL : 0 < L) {u v : WithTop ℝ}
    (h : 0 < p → u ≤ v) : contribution p F L u ≤ contribution p F L v := by
  unfold contribution
  by_cases hp : 0 < p
  · rw [if_pos hp, if_pos hp]
    induction v using WithTop.recTopCoe with
    | top => exact le_top
    | coe b =>
      obtain ⟨a, rfl, hab⟩ := WithTop.le_coe_iff.mp (h hp)
      rw [WithTop.map_coe, WithTop.map_coe, WithTop.coe_le_coe]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hab hL.le) _) hp.le
  · rw [if_neg hp, if_neg hp]

variable [Fintype X]

def expected (p : Law X) (F L : X → ℝ) (v : X → WithTop ℝ) : WithTop ℝ :=
  ∑ x, contribution (p.mass x) (F x) (L x) (v x)

theorem expected_mono (p : Law X) (F : X → ℝ) {L : X → ℝ} (hL : ∀ x, 0 < L x)
    {u v : X → WithTop ℝ} (h : ∀ x, 0 < p.mass x → u x ≤ v x) :
    expected p F L u ≤ expected p F L v :=
  sum_le_sum (fun x _ => contribution_mono (hL x) (h x))

theorem expected_finite (p : Law X) (F L v : X → ℝ) :
    expected p F L (fun x => ↑(v x)) = ↑(∑ x, p.mass x * (F x + L x * v x)) := by
  rw [WithTop.coe_sum]
  apply sum_congr rfl
  intro x _
  rcases (p.nonneg x).eq_or_lt with h | h
  · simp [contribution, ← h]
  · rw [contribution, if_pos h, WithTop.map_coe]

variable [Fintype I]

theorem expected_interval (p : Law X) (k : X → I) (F : X → ℝ)
    {L : X → ℝ} (hL : ∀ x, 0 < L x) (v : I → ℝ) (c : ℝ) :
    expected p F L (fun x => ↑(v (k x) + c)) =
      ↑((∑ x, p.mass x * F x) +
        scale p L * ((∑ i, ((tilted p hL).push k).mass i * v i) + c)) := by
  rw [expected_finite, change_of_law p k F hL v c]

variable {j : T → I} {r : A → T → WithTop ℝ} {C D : ℝ} {good : A → Prop}

/-- Lower bound in original units, valid also for a rule with infinite mean. -/
theorem mean_lower (low : Converse j r C) (test : X → T) (p : Law X)
    (F : X → ℝ) {L : X → ℝ} (hL : ∀ x, 0 < L x) (a : A) :
    ↑((∑ x, p.mass x * F x) +
        scale p L * (entropy ((tilted p hL).push (j ∘ test)) - C)) ≤
      expected p F L (r a ∘ test) := by
  let k := j ∘ test
  let q := (tilted p hL).push k
  obtain ⟨s, hs⟩ := low a
  let v := fun i => minorant (q.mass i) (s.mass i)
  calc
    _ ≤ (↑((∑ x, p.mass x * F x) +
        scale p L * ((∑ i, q.mass i * v i) + -C)) : WithTop ℝ) := by
      rw [WithTop.coe_le_coe, sub_eq_add_neg]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (add_le_add_right (entropy_le_minorant q s) _) (scale_pos p hL).le) _
    _ = expected p F L (fun x => ↑(v (k x) + -C)) := (expected_interval p k F hL v (-C)).symm
    _ ≤ _ := expected_mono p F hL fun x _ =>
      (minorant_le (q.mass (k x)) (s.mass (k x)) (-C)).trans (hs (test x))

/-- One rule for the entire distribution. The witness only needs to have
finite cost on the support of the test law. -/
theorem mean_upper (high : Construction j r good D) (test : X → T) (p : Law X)
    (F : X → ℝ) {L : X → ℝ} (hL : ∀ x, 0 < L x) :
    ∃ a, good a ∧ expected p F L (r a ∘ test) ≤
      ↑((∑ x, p.mass x * F x) +
        scale p L * (entropy ((tilted p hL).push (j ∘ test)) + D)) := by
  let k := j ∘ test
  let q := (tilted p hL).push k
  let v := fun i => surprisal (q.mass i)
  obtain ⟨a, ha, hu⟩ := high q
  refine ⟨a, ha, ?_⟩
  calc
    _ ≤ expected p F L (fun x => ↑(v (k x) + D)) := by
      apply expected_mono p F hL
      intro x hx
      have hq : 0 < q.mass (k x) := (tilted p hL).push_pos k (tilted_pos p hL hx)
      apply (hu (test x)).trans
      refine charge_le_finite.mpr ⟨hq, ?_⟩
      change -log (q.mass (k x)) + D ≤ surprisal (q.mass (k x)) + D
      rw [surprisal, if_pos hq]
    _ = _ := expected_interval p k F hL v D

/-- Finite-support version of the final display before (9). No assumption
of full support, finiteness for every rule, or attainment of the infimum. -/
theorem mean_original (low : Converse j r C) (high : Construction j r good D)
    (test : X → T) (p : Law X) (F : X → ℝ) {L : X → ℝ} (hL : ∀ x, 0 < L x) :
    let q := (tilted p hL).push (j ∘ test)
    let W := scale p L
    let B := ∑ x, p.mass x * F x
    ↑(B + W * (entropy q - C)) ≤ (⨅ a, expected p F L (r a ∘ test)) ∧
    (⨅ a, expected p F L (r a ∘ test)) ≤ ↑(B + W * (entropy q + D)) := by
  apply infimum_bounds
  · intro a d hd
    exact WithTop.coe_le_coe.mp ((mean_lower low test p F hL a).trans hd)
  · obtain ⟨a, _, ha⟩ := mean_upper high test p F hL
    exact ⟨a, ha⟩

/-- Normalized mean excess. Here q is just the ordinary interval law. -/
theorem mean_excess (low : Converse j r C) (high : Construction j r good D)
    (test : X → T) (p : Law X) :
    let q := p.push (j ∘ test)
    let bill := fun a => expected p (fun _ => 0) (fun _ => 1) (r a ∘ test)
    ↑(entropy q - C) ≤ (⨅ a, bill a) ∧ (⨅ a, bill a) ≤ ↑(entropy q + D) := by
  have hL : ∀ _ : X, (0 : ℝ) < 1 := fun _ => one_pos
  have hW : scale p (fun _ => 1) = 1 := by simpa [scale] using p.total
  have htilt : tilted p hL = p := by
    unfold tilted
    simp only [hW, div_one, mul_one]
  simpa only [htilt, hW, mul_zero, sum_const_zero, zero_add, one_mul] using
    mean_original low high test p (fun _ => 0) hL

end Expectations

section Sharpness

/-! The following models are interval codes, independent of coin sampling.
They test what can and cannot be deduced from the two inequalities alone. -/

variable [Fintype I]

/-- A family of abstract rules, one per allocation, with a fixed price shift. -/
def shifted (s : ℝ) (p : Law I) (i : I) := charge (p.mass i) s

theorem shifted_codes {s C D : ℝ} (hs : -C ≤ s) (ht : s ≤ D) :
    Converse (id : I → I) (shifted s) C ∧
    Construction (id : I → I) (shifted s) (fun _ => True) D := by
  have mono (w u v : ℝ) (h : u ≤ v) : charge w u ≤ charge w v := by
    by_cases hw : 0 < w
    · rw [charge, if_pos hw, charge, if_pos hw, WithTop.coe_le_coe]
      exact add_le_add_left h _
    · rw [charge, if_neg hw, charge, if_neg hw]
  exact ⟨fun p => ⟨p, fun i => mono (p.mass i) _ _ hs⟩,
    fun p => ⟨p, trivial, fun i => mono (p.mass i) _ _ ht⟩⟩

/-- At either endpoint of the permitted shift range the corresponding side
of the minimax bound is exact. Signed constants in the proof fix the shift. -/
theorem shifted_value [Nonempty X] (s : ℝ) (k : X → I) {g : X → ℝ}
    (hg : BddBelow (Set.range g)) :
    (⨅ p, worst (shifted s) k g p) = ↑(log (partitionSum k g) + s) := by
  obtain ⟨lo, hi⟩ := shifted_codes (I := I) (C := -s) (neg_neg s).le (le_refl s)
  obtain ⟨h₁, h₂⟩ := minimax lo hi k hg
  rw [sub_neg_eq_add] at h₁
  exact le_antisymm h₂ h₁

/-- Every fiber contains all strictly positive prices and has no least price.
Even so, its contribution at the open endpoint is exactly one. -/
theorem open_fibers (I : Type*) [Fintype I] :
    partitionSum (fun x : I × Set.Ioi (0 : ℝ) => x.1) (fun x => x.2.val) =
      (Fintype.card I : ℝ) := by
  let k := fun x : I × Set.Ioi (0 : ℝ) => x.1
  let g := fun x : I × Set.Ioi (0 : ℝ) => x.2.val
  have h (i : I) : prices k g i = Set.Ioi 0 := by
    ext v
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.2.property
    · intro hv
      exact ⟨(i, ⟨v, hv⟩), rfl, rfl⟩
  have one (i : I) : demand k g i = 1 := by
    have ne : (prices k g i).Nonempty := by
      rw [h i]
      exact ⟨1, Set.mem_Ioi.mpr one_pos⟩
    unfold demand
    rw [if_pos ne, h i, csInf_Ioi, neg_zero, exp_zero]
  change ∑ i, demand k g i = _
  simp_rw [one]
  simp

/-- Counterexample to swapping the rule and input quantifiers. Each letter
can receive price zero in isolation. Once there are two or more letters,
no single rule satisfies all strictly positive caps at every letter. -/
theorem separate_not_shared [Nonempty I] (hI : 1 < Fintype.card I) :
    (∀ i : I, ∃ p : Law I, shifted 0 p i = ↑(0 : ℝ)) ∧
    ¬ ∃ p : Law I, ∀ x : I × Set.Ioi (0 : ℝ), shifted 0 p x.1 ≤ ↑x.2.val := by
  classical
  constructor
  · intro i
    let p : Law I := ⟨fun j => if i = j then 1 else 0,
      fun _ => ite_nonneg zero_le_one le_rfl, by simp⟩
    exact ⟨p, by simp [shifted, p, charge]⟩
  · rintro ⟨p, hp⟩
    let k := fun x : I × Set.Ioi (0 : ℝ) => x.1
    let g := fun x : I × Set.Ioi (0 : ℝ) => x.2.val
    have hg : BddBelow (Set.range g) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact (Set.mem_Ioi.mp x.2.property).le
    have h := (code_iff k hg 0 0).mp ⟨p, fun x => by rw [add_zero]; exact hp x⟩
    change partitionSum k g ≤ exp (0 - 0) at h
    rw [show partitionSum k g = _ from open_fibers I, sub_zero, exp_zero] at h
    have hc : (1 : ℝ) < Fintype.card I := by exact_mod_cast hI
    exact hc.not_le h

end Sharpness

end CostCode

end

#print axioms CostCode.allocation_iff
#print axioms CostCode.code_iff
#print axioms CostCode.code_iff_all
#print axioms CostCode.worst_le_iff
#print axioms CostCode.necessary
#print axioms CostCode.sufficient
#print axioms CostCode.upper_witness
#print axioms CostCode.minimax
#print axioms CostCode.fits_iff
#print axioms CostCode.gibbs
#print axioms CostCode.mean_lower
#print axioms CostCode.mean_upper
#print axioms CostCode.mean_original
#print axioms CostCode.mean_excess
#print axioms CostCode.shifted_codes
#print axioms CostCode.shifted_value
#print axioms CostCode.open_fibers
#print axioms CostCode.separate_not_shared
