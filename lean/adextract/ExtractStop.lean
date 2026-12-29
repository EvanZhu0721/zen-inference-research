import MarginalCover
import TailThinning

/-!
# One-read tickets from a private tree draw

Section 6, (8), necessity. The input is the full function space `Q → A`.
The only trimming is after taking the tape average. A single input
simultaneously minimizes every coordinate's stopping mass.
-/

open Finset SquareFlow
noncomputable section
namespace PrivateRead.ExtractStop
open TailThinning MarginalCover

variable {Q A Y : Type} [Fintype Q] [DecidableEq Q]

/-- A group at depth one has a unique address. -/
def single : Q ≃ Group Q 1 :=
  Equiv.ofBijective (fun i => ⟨{i}, card_singleton i⟩) (by
    constructor
    · intro i j h
      simpa using congrArg Subtype.val h
    · intro S
      obtain ⟨i, hi⟩ := card_eq_one.mp S.property
      exact ⟨i, Subtype.ext hi.symm⟩)

variable (D : Draw (Tree Q A Y)) (hr : 1 < Fintype.card Q)

/-- Unconditional answer mass on tapes stopping after reading just address
`i`. The constant input is one representative with value `v` at `i`. -/
def stops (i : Q) (v : A) (y : Y) : ℝ :=
  p D hr (fun _ => v) (single i) y

theorem stops_local (x : Q → A) (i : Q) :
    stops D hr i (x i) = p D hr x (single i) := by
  apply group_local
  intro j hj
  change j ∈ ({i} : Finset Q) at hj
  rw [mem_singleton.mp hj]

theorem stops_nonneg (i : Q) (v : A) (y : Y) : 0 ≤ stops D hr i v y :=
  p_nonneg D hr _ _ _

variable {P : (Q → A) → Y → ℝ}

theorem stops_fit (hP : Exact P D) (x : Q → A) (y : Y) :
    ∑ i, stops D hr i (x i) y ≤ P x y - now D y := by
  simp_rw [stops_local]
  rw [Equiv.sum_comp single (fun S => p D hr x S y)]
  exact p_dominated D hr hP x y

variable [Fintype Y]

/-- Root, exactly one distinct read, and at least two distinct reads
partition the tape space, even if the same address is queried repeatedly. -/
theorem balance (x : Q → A) :
    (∑ i, ∑ y, stops D hr i (x i) y) + tail D 1 x = 1 - ∑ y, now D y := by
  simp_rw [stops_local, sum_p]
  rw [Equiv.sum_comp single (m D hr x), m_total, sum_now]

variable [Fintype A] [Nonempty A]

/-- Trim a table at one common input. Choosing the value at each address
independently is the step that needs the full product of alphabets. -/
theorem trim_at_input {R : (Q → A) → Y → ℝ} (u : Q → A → Y → ℝ)
    (hn : ∀ i v y, 0 ≤ u i v y)
    (hb : ∀ x y, ∑ i, u i (x i) y ≤ R x y) :
    ∃ (z : Q → A) (f : Q → A → Y → ℝ),
      Feasible R f (fun i => ∑ y, u i (z i) y) ∧
      ∀ i v y, f i v y ≤ u i v y := by
  let mass (i : Q) (v : A) := ∑ y, u i v y
  choose z hz using fun i => least_attained (mass i)
  have hmin (i : Q) (v : A) : mass i (z i) ≤ mass i v :=
    (hz i).symm.le.trans (least_le (mass i) v)
  obtain ⟨f, hf, hsub⟩ := trim hn hmin hb
  have hpos (i : Q) : 0 ≤ mass i (z i) := sum_nonneg fun y _ => hn _ _ y
  simp only [max_eq_left (hpos _)] at hf
  exact ⟨z, f, hf, hsub⟩

variable {D}

/-- Extraction loses no mass at a worst input of this draw. The witness
`z` is independent of the tail bound and of any subsequent dual certificate. -/
theorem extract (hP : Exact P D) :
    ∃ (z : Q → A) (f : Q → A → Y → ℝ) (c : Q → ℝ),
      Feasible (fun x y => P x y - now D y) f c ∧
      (∀ i v y, f i v y ≤ stops D hr i v y) ∧
      (∑ i, c i) + tail D 1 z = 1 - ∑ y, now D y ∧
      ∀ x, tail D 1 x ≤ tail D 1 z := by
  obtain ⟨z, f, hf, hsub⟩ :=
    trim_at_input (stops D hr) (stops_nonneg D hr) (stops_fit D hr hP)
  refine ⟨z, f, _, hf, hsub, balance D hr z, ?_⟩
  intro x
  have hle : (∑ i, ∑ y, stops D hr i (z i) y) ≤ ∑ i, ∑ y, stops D hr i (x i) y :=
    sum_le_sum fun i _ => (hf.total i (x i)).symm.le.trans
      (sum_le_sum fun y _ => hsub i (x i) y)
  exact le_of_add_le_add_left ((add_le_add_right hle (tail D 1 x)).trans_eq
    ((balance D hr x).trans (balance D hr z).symm))

/-- Equation (8), tree to LP. The requested level is a lower bound on the
objective, so a loose upper bound `t` does not require further trimming. -/
theorem reaches [Nonempty Y] (hP : Exact P D) {a : Y → ℝ} (ha : a = now D)
    {t : ℝ} (ht : ∀ x, tail D 1 x ≤ t) :
    Reaches (fun x y => P x y - a y) (1 - (∑ y, a y) - t) := by
  subst a
  obtain ⟨z, f, c, hf, _, he, _⟩ := extract hr hP
  exact ⟨f, c, hf, sub_le_iff_le_add.mpr (he.ge.trans (add_le_add_left (ht z) _))⟩

/-! ## Necessary bounds from (9)

A cover with at least `s` units of mass for each answer gives slope `s - 1`
in the immediate budget. In particular a probability cover gives a bound
independent of the budget, as used in Section 7.
-/

/-- The same input witnesses every cover bound for this draw. -/
theorem cover_witness (hP : Exact P D) :
    ∃ z, ∀ (ρ : Q → A → ℝ) (μ : Y → (Q → A) → ℝ), Covers ρ μ →
      ∀ s : ℝ, (∀ y, s ≤ ∑ x, μ y x) →
      1 - price P μ + (s - 1) * immediate D ≤ tail D 1 z := by
  obtain ⟨z, f, c, hf, _, he, _⟩ := extract hr hP
  refine ⟨z, ?_⟩
  intro ρ μ hμ s hs
  have hw := weak_duality hf hμ
  have hn (y : Y) : 0 ≤ now D y := by
    apply (D.mean_const 0).symm.le.trans
    apply Draw.mean_mono
    intro T
    cases T with
    | stop u => simp only [Tree.root, hit]; split <;> simp
    | ask _ _ => exact le_rfl
  have hcost : price (fun x y => P x y - now D y) μ =
      price P μ - ∑ y, (∑ x, μ y x) * now D y := by
    simp only [price, mul_sub, sum_sub_distrib, sum_mul]
  have hmass : s * immediate D ≤ ∑ y, (∑ x, μ y x) * now D y := by
    rw [← sum_now, mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hs y) (hn y)
  rw [hcost] at hw
  rw [sum_now] at he
  linarith only [he, hw, hmass]

/-- A uniform lower bound on the second-read frontier at any feasible
budget. No compactness or attainment assumption is needed. -/
theorem frontier_bound {b : ℝ} (hb : (prices P 1 b).Nonempty)
    {ρ : Q → A → ℝ} {μ : Y → (Q → A) → ℝ} (hμ : Covers ρ μ)
    {s : ℝ} (hs : ∀ y, s ≤ ∑ x, μ y x) :
    1 - price P μ + (s - 1) * b ≤ frontier P 1 b := by
  apply le_csInf hb
  rintro t ⟨D, hP, rfl, ht⟩
  obtain ⟨z, hz⟩ := cover_witness hr hP
  exact (hz ρ μ hμ s hs).trans (ht z)

/-! ## Why the product assumption matters

Two addresses contain either a blank or an answer. Inspect a uniformly
chosen address, consulting the other one only if the first was blank.
Remove just the all-blank word from the promised inputs.
-/

private def probe (fallback : Y) (i : Bool) : Tree Bool (Option Y) Y :=
  .ask i fun
    | some y => .stop y
    | none => .ask (!i) fun v => .stop (v.getD fallback)

private def fairDraw (fallback : Y) : Draw (Tree Bool (Option Y) Y) :=
  ⟨Bool, coin (1 / 2) (by norm_num) (by norm_num), probe fallback⟩

private theorem fair_mean (fallback : Y) (g : Tree Bool (Option Y) Y → ℝ) :
    (fairDraw fallback).mean g =
      (g (probe fallback true) + g (probe fallback false)) / 2 := by
  simp [fairDraw, Draw.mean, coin, Fintype.sum_bool]
  ring

/-- A single missing input invalidates extraction. The draw is exact even
on that input. On every promised word its tail is at most one half, but
no positive objective is feasible, even with an arbitrary capacity row
on the omitted word. This works for every finite nontrivial answer type. -/
theorem deleted_corner [Nontrivial Y] (fallback : Y) :
    ∃ (D : Draw (Tree Bool (Option Y) Y)) (P : (Bool → Option Y) → Y → ℝ),
      Exact P D ∧ (∀ y, now D y = 0) ∧
      (∀ x, x ≠ (fun _ => none) → tail D 1 x ≤ 1 / 2) ∧
      tail D 1 (fun _ => none) = 1 ∧
      ∀ (R : (Bool → Option Y) → Y → ℝ) (w : ℝ),
        (∀ x, x ≠ (fun _ => none) → ∀ y, R x y = P x y - now D y) →
        Reaches R w → w ≤ 0 := by
  let P (x : Bool → Option Y) (y : Y) :=
    (hit y ((x true).getD ((x false).getD fallback)) +
      hit y ((x false).getD ((x true).getD fallback))) / 2
  have hn (y : Y) : now (fairDraw fallback) y = 0 := by
    simp [now, fair_mean, probe, Tree.root]
  refine ⟨fairDraw fallback, P, ?_, hn, ?_, ?_, ?_⟩
  · intro x y
    rw [fair_mean]
    cases ht : x true <;> cases hf : x false <;>
      simp [probe, Tree.answer, ht, hf, P]
  · intro x hx
    rw [tail, fair_mean]
    cases ht : x true <;> cases hf : x false
    · exact (hx (by funext i; cases i <;> assumption)).elim
    all_goals norm_num [probe, Tree.reads, Tree.seen, ht, hf]
  · rw [tail, fair_mean]
    norm_num [probe, Tree.reads, Tree.seen]
  · rintro R w hR ⟨f, c, hf, hw⟩
    apply hw.trans
    apply sum_nonpos
    intro i _
    rw [← hf.total i none]
    apply sum_nonpos
    intro y _
    -- Each blank ticket is blocked by a word with a different certain answer.
    obtain ⟨u, hu⟩ := exists_ne y
    let x : Bool → Option Y := fun j => if j = i then none else some u
    have hx : x ≠ (fun _ => none) := by
      intro h
      have he := congrFun h (!i)
      cases i <;> simp [x] at he
    have bound : f i (x i) y ≤ R x y :=
      (single_le_sum (f := fun j => f j (x j) y)
        (fun j _ => hf.nonneg j (x j) y) (mem_univ i)).trans (hf.fits x y)
    rw [hR x hx y, hn y, sub_zero] at bound
    cases i <;> simpa [x, P, hit, Ne.symm hu] using bound

#print axioms PrivateRead.ExtractStop.extract
#print axioms PrivateRead.ExtractStop.reaches
#print axioms PrivateRead.ExtractStop.cover_witness
#print axioms PrivateRead.ExtractStop.frontier_bound
#print axioms PrivateRead.ExtractStop.deleted_corner

end PrivateRead.ExtractStop
