import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Weighted interleaving for the excess tests in reconstruct.md §3.

Fix the potential local outcomes of one proposal. A request advances only its
own test. Only the next request of an unfinished test competes. Failure is
checked after each individual request, even at a tie. Time counts requests.
-/

noncomputable section
namespace ReconstructSchedule

variable {ι : Type*}

/-- The local outcomes if every task were run to completion. A task of
duration zero is already successful. Nothing is charged for skipping it. -/
structure Batch (ι : Type*) where
  τ : ι → ℕ
  bad : ι → Bool
  needsStep : ∀ i, bad i = true → 0 < τ i

/-- True until some failing task has actually completed. -/
def Batch.live (b : Batch ι) (u : ι → ℕ) : Prop :=
  ∀ i, b.bad i = true → u i < b.τ i

def Batch.hit (b : Batch ι) (u : ι → ℕ) (i : ι) : Prop :=
  b.bad i = true ∧ u i = b.τ i

def Batch.done (b : Batch ι) (u : ι → ℕ) : Prop :=
  ¬ b.live u ∨ u = b.τ

def nextTime (s : ι → ℝ) (u : ι → ℕ) (i : ι) : ℝ :=
  ((u i + 1 : ℕ) : ℝ) / s i

/-- The scheduler only needs the counts and the unfinished set. Any minimizer
is legal, so the conclusions cover every deterministic rule for ties. -/
def Pick (s : ι → ℝ) (b : Batch ι) (u : ι → ℕ) (i : ι) : Prop :=
  u i < b.τ i ∧ ∀ j, u j < b.τ j → nextTime s u i ≤ nextTime s u j

variable [DecidableEq ι]

def bump (u : ι → ℕ) (i j : ι) : ℕ := u j + if j = i then 1 else 0

/-- A legal prefix. The extra index counts actual dispatches. -/
inductive Reach (s : ι → ℝ) (b : Batch ι) : ℕ → (ι → ℕ) → Prop
  | start : Reach s b 0 (fun _ => 0)
  | step {n u i} : Reach s b n u → b.live u → Pick s b u i →
      Reach s b (n + 1) (bump u i)

variable {s : ι → ℝ} {b : Batch ι} {n : ℕ} {u : ι → ℕ}

theorem Reach.cap (p : Reach s b n u) : ∀ j, u j ≤ b.τ j := by
  induction p with
  | start => exact fun _ => Nat.zero_le _
  | @step _ u i _ _ pick ih =>
    intro j
    by_cases e : j = i
    · subst j
      simpa [bump] using Nat.succ_le_of_lt pick.1
    · simpa [bump, e] using ih j

theorem Reach.unique_hit (p : Reach s b n u) (st : b.done u)
    (bad : ∃ i, b.bad i = true) : ∃! i, b.hit u i := by
  have found : ∃ i, b.hit u i := by
    rcases st with h | h
    · unfold Batch.live at h
      push_neg at h
      obtain ⟨i, hi, hle⟩ := h
      exact ⟨i, hi, le_antisymm (p.cap i) hle⟩
    · obtain ⟨i, hi⟩ := bad
      exact ⟨i, hi, congrFun h i⟩
  cases p with
  | start =>
    obtain ⟨i, hi, e⟩ := found
    exact ((b.needsStep i hi).ne e).elim
  | @step n u i _ live _ =>
    have only : ∀ j, b.hit (bump u i) j → j = i := by
      intro j hj
      by_contra h
      exact (live j hj.1).ne (by simpa [bump, h] using hj.2)
    obtain ⟨j, hj⟩ := found
    exact ⟨j, hj, fun k hk => (only k hk).trans (only j hj).symm⟩

/-- While failure at i is still possible, its next deadline bounds the
chosen step. Even if a different task fails first, the same cap holds. -/
theorem Reach.deadline (p : Reach s b n u) (hs : ∀ j, 0 < s j)
    {i : ι} (hi : b.bad i = true) (j : ι) :
    (u j : ℝ) / s j ≤ (b.τ i : ℝ) / s i := by
  induction p with
  | start =>
    simp only [Nat.cast_zero, zero_div]
    exact div_nonneg (Nat.cast_nonneg _) (hs i).le
  | @step _ u k _ live pick ih =>
    by_cases e : j = k
    · subst j
      simp only [bump, if_true]
      exact (pick.2 i (live i hi)).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (live i hi)) (hs i).le)
    · simpa [bump, e] using ih

variable [Fintype ι]

theorem Reach.work (p : Reach s b n u) : n = ∑ i, u i := by
  induction p with
  | start => simp
  | step _ _ _ ih => simp [bump, Finset.sum_add_distrib, ih]

theorem Reach.success (p : Reach s b n u) (st : b.done u)
    (ok : ¬ ∃ i, b.bad i = true) : n = ∑ i, b.τ i := by
  have live : b.live u := fun i hi => (ok ⟨i, hi⟩).elim
  rw [p.work, st.resolve_left (not_not.mpr live)]

/-- The online choice is always possible while the run has not stopped. -/
theorem Reach.can_step (p : Reach s b n u) (more : ¬ b.done u) :
    ∃ i, Reach s b (n + 1) (bump u i) := by
  have live : b.live u := by
    by_contra h
    exact more (.inl h)
  have h : (Finset.univ.filter fun i => u i < b.τ i).Nonempty := by
    by_contra hempty
    apply more
    right
    funext i
    exact le_antisymm (p.cap i) (le_of_not_gt fun hi =>
      hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  obtain ⟨i, hi, least⟩ := Finset.exists_min_image _ (nextTime s u) h
  exact ⟨i, p.step live ⟨(Finset.mem_filter.mp hi).2,
    fun j hj => least j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩⟩

theorem Reach.budget (p : Reach s b n u) : n ≤ ∑ i, b.τ i :=
  p.work.trans_le (Finset.sum_le_sum fun i _ => p.cap i)

/-- Finite potential durations suffice for termination, even for tiny shares. -/
theorem exists_terminal (s : ι → ℝ) (b : Batch ι) :
    ∃ n u, Reach s b n u ∧ b.done u := by
  suffices ∀ k n u, Reach s b n u → (∑ i, b.τ i) ≤ n + k →
      ∃ m v, Reach s b m v ∧ b.done v from
    this (∑ i, b.τ i) 0 _ .start (by simp)
  intro k
  induction k with
  | zero =>
    intro n u p h
    refine ⟨n, u, p, ?_⟩
    by_contra more
    obtain ⟨i, q⟩ := p.can_step more
    have := q.budget
    omega
  | succ k ih =>
    intro n u p h
    by_cases st : b.done u
    · exact ⟨n, u, p, st⟩
    obtain ⟨i, q⟩ := p.can_step st
    exact ih _ _ q (by omega)

/-- Keep the integer bound, including the last, failed request. -/
theorem Reach.floor_bound (p : Reach s b n u) (hs : ∀ j, 0 < s j)
    {i : ι} (hi : b.bad i = true) :
    n ≤ ∑ j, ⌊(b.τ i : ℝ) * s j / s i⌋₊ := by
  rw [p.work]
  apply Finset.sum_le_sum
  intro j _
  apply Nat.le_floor
  exact (le_div_iff (hs i)).mpr ((div_le_div_iff (hs j) (hs i)).mp (p.deadline hs hi j))

theorem Reach.failure_bound (p : Reach s b n u) (hs : ∀ j, 0 < s j)
    {i : ι} (hi : b.bad i = true) :
    (n : ℝ) ≤ (∑ j, s j) * b.τ i / s i := by
  calc
    _ ≤ ((∑ j, ⌊(b.τ i : ℝ) * s j / s i⌋₊ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (p.floor_bound hs hi)
    _ ≤ ∑ j, (b.τ i : ℝ) * s j / s i := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun j _ =>
        Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hs j).le) (hs i).le)
    _ = _ := by rw [← Finset.sum_div, ← Finset.mul_sum, mul_comm]

/-- First failure in a terminal run identifies a unique task to charge. -/
theorem first_failure (p : Reach s b n u) (hs : ∀ j, 0 < s j)
    (st : b.done u) (bad : ∃ i, b.bad i = true) :
    ∃! i, b.hit u i ∧ (n : ℝ) ≤ (∑ j, s j) * b.τ i / s i := by
  obtain ⟨i, hi, uniq⟩ := p.unique_hit st bad
  exact ⟨i, ⟨hi, p.failure_bound hs hi.1⟩, fun j hj => uniq j hj.1⟩

/-! ## From deterministic service to mean rejection cost -/

/-- Nominal step share while all tasks compete. It need not be a realized
fraction in a finite prefix, or after some tasks have already finished. -/
def stepShare (s : ι → ℝ) (i : ι) : ℝ := s i / ∑ j, s j

theorem total_pos (hs : ∀ j, 0 < s j) (i : ι) : 0 < ∑ j, s j :=
  (hs i).trans_le (Finset.single_le_sum (f := s) (fun j _ => (hs j).le)
    (Finset.mem_univ i))

theorem share_pos (hs : ∀ j, 0 < s j) (i : ι) : 0 < stepShare s i :=
  div_pos (hs i) (total_pos hs i)

theorem sum_share [Nonempty ι] (hs : ∀ j, 0 < s j) : ∑ i, stepShare s i = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  unfold stepShare
  rw [← Finset.sum_div, div_self (total_pos hs i).ne']

/-- Charge the *potential* duration on each local bottom exit, including
tasks abandoned before that exit. -/
def Batch.loss (b : Batch ι) (i : ι) : ℝ :=
  if b.bad i then (b.τ i : ℝ) else 0

def Batch.waste (b : Batch ι) (n : ℕ) : ℝ := by
  classical
  exact if ∃ i, b.bad i = true then (n : ℝ) else 0

theorem loss_nonneg (b : Batch ι) (i : ι) : 0 ≤ b.loss i := by
  unfold Batch.loss
  split <;> simp

theorem waste_nonneg (b : Batch ι) (n : ℕ) : 0 ≤ b.waste n := by
  unfold Batch.waste
  split <;> simp

def Terminal (s : ι → ℝ) (b : Batch ι) (n : ℕ) : Prop :=
  ∃ u, Reach s b n u ∧ b.done u

theorem path_charge (hs : ∀ j, 0 < s j) (run : Terminal s b n) :
    b.waste n ≤ ∑ i, b.loss i / stepShare s i := by
  have nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ b.loss i / stepShare s i :=
    fun i _ => div_nonneg (loss_nonneg b i) (share_pos hs i).le
  unfold Batch.waste
  split
  · rename_i bad
    obtain ⟨u, p, st⟩ := run
    obtain ⟨i, ⟨hit, h⟩, _⟩ := first_failure p hs st bad
    apply le_trans _ (Finset.single_le_sum nn (Finset.mem_univ i))
    simpa only [Batch.loss, hit.1, if_true, stepShare, div_div_eq_mul_div,
      mul_comm (b.τ i : ℝ)] using h
  · exact Finset.sum_nonneg nn

variable {Ω : Type*} {μ : Ω → ℝ} {x y : Ω → ℝ} {c d : ℝ}

/-- A *convergent* discrete first moment and an upper bound. Works for
subprobabilities too. In particular an undefined sum cannot count as zero. -/
def MeanLE (μ x : Ω → ℝ) (c : ℝ) : Prop :=
  ∃ a, HasSum (fun ω => μ ω * x ω) a ∧ a ≤ c

theorem MeanLE.weaken (hx : MeanLE μ x c) (h : c ≤ d) : MeanLE μ x d := by
  obtain ⟨a, ha, ha'⟩ := hx
  exact ⟨a, ha, ha'.trans h⟩

theorem MeanLE.add (hx : MeanLE μ x c) (hy : MeanLE μ y d) :
    MeanLE μ (fun ω => x ω + y ω) (c + d) := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  exact ⟨a + b, by simpa only [mul_add] using ha.add hb, add_le_add ha' hb'⟩

theorem MeanLE.div (hx : MeanLE μ x c) (hd : 0 < d) :
    MeanLE μ (fun ω => x ω / d) (c / d) := by
  obtain ⟨a, ha, ha'⟩ := hx
  exact ⟨a / d, by simpa only [div_eq_mul_inv, mul_assoc] using ha.mul_right d⁻¹,
    div_le_div_of_nonneg_right ha' hd.le⟩

theorem mean_sum {f : ι → Ω → ℝ} {cost : ι → ℝ}
    (h : ∀ i, MeanLE μ (f i) (cost i)) :
    MeanLE μ (fun ω => ∑ i, f i ω) (∑ i, cost i) := by
  choose a ha hle using h
  refine ⟨∑ i, a i, ?_, Finset.sum_le_sum (fun i _ => hle i)⟩
  simp only [Finset.mul_sum]
  exact hasSum_sum (f := fun i ω => μ ω * f i ω) fun i _ => ha i

/-- The majorant may be a sum of signed terms. Only its final value at
each atom has to dominate the nonnegative target. -/
theorem mean_of_majorant {g : Ω → ℝ} (nn : ∀ ω, 0 ≤ μ ω * x ω)
    (le : ∀ ω, μ ω * x ω ≤ g ω) (hg : HasSum g c) : MeanLE μ x c := by
  have sm : Summable (fun ω => μ ω * x ω) := by
    apply summable_of_sum_le (c := c) nn
    intro t
    refine (Finset.sum_le_sum fun ω _ => le ω).trans ?_
    rw [← hg.tsum_eq]
    exact sum_le_tsum t (fun ω _ => (nn ω).trans (le ω)) hg.summable
  exact ⟨_, sm.hasSum, hasSum_le le sm.hasSum hg⟩

variable {B : Ω → Batch ι} {N : Ω → ℕ}

/-- Arbitrary positive scheduling weights and arbitrary local failure
moments. No product-law assumption on the potential outcomes is needed. -/
theorem mean_step_share (hs : ∀ i, 0 < s i) (hm : ∀ ω, 0 ≤ μ ω)
    (run : ∀ ω, Terminal s (B ω) (N ω)) {m : ι → ℝ}
    (localCost : ∀ i, MeanLE μ (fun ω => (B ω).loss i) (m i)) :
    MeanLE μ (fun ω => (B ω).waste (N ω)) (∑ i, m i / stepShare s i) := by
  have full := mean_sum (f := fun i ω => (B ω).loss i / stepShare s i)
    (fun i => (localCost i).div (share_pos hs i))
  obtain ⟨a, ha, hle⟩ := full
  apply MeanLE.weaken _ hle
  exact mean_of_majorant (fun ω => mul_nonneg (hm ω) (waste_nonneg _ _))
    (fun ω => mul_le_mul_of_nonneg_left (path_charge hs (run ω)) (hm ω)) ha

/-! ## The two orientations of a potential excess walk

For one coordinate, replace just its excess walk by a negatively drifting
walk, keeping the coarse observations and proposal law. The comparison
measure can be different at each coordinate. A null proposal and a skipped
test both have duration and endpoint zero. The identities below are inputs
from probability theory. They involve no scheduling or work bound.
-/

/-- Restrict an atom sum to one value of a Boolean observation. -/
def piece (wrong : Ω → Bool) (a : Bool) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  if wrong ω = a then f ω else 0

theorem sum_by_sign {f : Ω → ℝ} {wrong : Ω → Bool} {v : Bool → ℝ}
    (h : ∀ a, HasSum (piece wrong a f) (v a)) :
    HasSum f (v true + v false) := by
  have e : (fun ω => piece wrong true f ω + piece wrong false f ω) = f := by
    funext ω
    cases hw : wrong ω <;> simp [piece, hw]
  rw [← e]
  exact (h true).add (h false)

/-- Oriented endpoint plus drift correction under negative drift.
The successful endpoint may vary with the proposal. -/
def compensated (b : Batch ι) (i : ι) (l : ℝ) (h d : ℕ) : ℝ :=
  l * b.τ i + if b.bad i then -(h : ℝ) else (d : ℝ)

/-- Coarse error mass, drift identity on each coarse event, and bottom
likelihood ratio. The latter is only required on failed paths. -/
structure ExitLaw (μ : Ω → ℝ) (B : Ω → Batch ι) (i : ι) (r l : ℝ) (h : ℕ) where
  ν : Ω → ℝ
  wrong : Ω → Bool
  goal : Ω → ℕ
  nonneg : ∀ ω, 0 ≤ ν ω
  coarse : ∀ a : Bool, HasSum (piece wrong a ν) ((if a then r else 1) / (1 + r))
  drift : ∀ a, HasSum (piece wrong a
    (fun ω => ν ω * compensated (B ω) i l h (goal ω))) 0
  bottom : ∀ ω, (B ω).bad i = true → μ ω = (if wrong ω then 1 else r) * ν ω

variable {i : ι} {r l : ℝ} {h : ℕ}

/-- Combine the two coarse events before relaxing either probability.
Both contribute the same amount to the comparison sum. -/
theorem ExitLaw.comparison (D : ExitLaw μ B i r l h) :
    HasSum (fun ω => (if D.wrong ω then 1 else r) *
      (D.ν ω * compensated (B ω) i l h (D.goal ω) + (h : ℝ) * D.ν ω))
      (2 * (r / (1 + r)) * h) := by
  have hs (a : Bool) := ((D.drift a).add ((D.coarse a).mul_left (h : ℝ))).mul_left
    (if a then 1 else r)
  let v := fun a : Bool => (if a then 1 else r) *
    (0 + (h : ℝ) * ((if a then r else 1) / (1 + r)))
  have eq : 2 * (r / (1 + r)) * h = v true + v false := by
    simp only [v, if_true, Bool.false_eq_true, if_false]
    ring
  rw [eq]
  apply sum_by_sign (wrong := D.wrong) (v := v)
  intro a
  apply (hs a).congr_fun
  intro ω
  by_cases he : D.wrong ω = a <;> simp [piece, he]

/-- This integrates the full, potential duration times the bottom indicator.
It does not condition on observing a failure or on making a proposal. -/
theorem ExitLaw.loss_mean (D : ExitLaw μ B i r l h)
    (hm : ∀ ω, 0 ≤ μ ω) (hr : 0 < r) (hl : 0 < l) :
    MeanLE μ (fun ω => (B ω).loss i) (2 * (r / (1 + r)) * h / l) := by
  have scaled : MeanLE μ (fun ω => l * (B ω).loss i) (2 * (r / (1 + r)) * h) := by
    apply mean_of_majorant _ _ D.comparison
    · exact fun ω => mul_nonneg (hm ω) (mul_nonneg hl.le (loss_nonneg _ _))
    · intro ω
      cases hb : (B ω).bad i with
      | true =>
        rw [D.bottom ω hb]
        simp only [compensated, Batch.loss, hb, if_true]
        exact le_of_eq (by ring)
      | false =>
        simp only [compensated, Batch.loss, hb, Bool.false_eq_true, if_false, mul_zero]
        have pos : 0 ≤ (if D.wrong ω then (1 : ℝ) else r) := by
          split
          · exact zero_le_one
          · exact hr.le
        exact mul_nonneg pos (add_nonneg
          (mul_nonneg (D.nonneg ω) (add_nonneg
            (mul_nonneg hl.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
          (mul_nonneg (Nat.cast_nonneg _) (D.nonneg ω)))
  simpa only [mul_div_cancel_left₀ _ hl.ne'] using scaled.div hl

/-! ## Heterogeneous setup and failure costs -/

def setupBudget (H : ι → ℕ) (L : ι → ℝ) : ℝ := ∑ j, (H j : ℝ) / L j

/-- From the drift identity of the coarse test, using only its upper
endpoint. The endpoint is oriented toward the true input. -/
theorem coarse_mean (hm : ∀ ω, 0 ≤ μ ω) (total : HasSum μ 1)
    (hl : 0 < l) {T : Ω → ℕ} {endpt : Ω → ℝ}
    (cap : ∀ ω, endpt ω ≤ h)
    (drift : HasSum (fun ω => μ ω * (l * T ω - endpt ω)) 0) :
    MeanLE μ (fun ω => (T ω : ℝ)) (h / l) := by
  have scaled : MeanLE μ (fun ω => l * T ω) (h : ℝ) := by
    have hg := drift.add (total.mul_right (h : ℝ))
    rw [one_mul, zero_add] at hg
    apply mean_of_majorant _ _ hg
    · exact fun ω => mul_nonneg (hm ω) (mul_nonneg hl.le (Nat.cast_nonneg _))
    · intro ω
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((sub_add_cancel _ (endpt ω)).symm.trans_le (add_le_add_left (cap ω) _)) (hm ω)
  simpa only [mul_div_cancel_left₀ _ hl.ne'] using scaled.div hl

variable {H : ι → ℕ} {L : ι → ℝ}

/-- With scheduling weights equal to the error odds, the inverse share
cancels that coordinate's odds. No positive lower bound on them is needed. -/
theorem mean_failure_sharp (hs : ∀ j, 0 < s j) (hl : ∀ j, 0 < L j)
    (hm : ∀ ω, 0 ≤ μ ω) (run : ∀ ω, Terminal s (B ω) (N ω))
    (D : ∀ j, ExitLaw μ B j (s j) (L j) (H j)) :
    MeanLE μ (fun ω => (B ω).waste (N ω))
      (2 * (∑ j, s j) * ∑ j, ((H j : ℝ) / L j) / (1 + s j)) := by
  apply (mean_step_share hs hm run
    (fun j => (D j).loss_mean hm (hs j) (hl j))).weaken
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply le_of_eq
  rw [stepShare, div_div_eq_mul_div]
  have hsj := (hs j).ne'
  have hlj := (hl j).ne'
  have h1 : 1 + s j ≠ 0 := (add_pos zero_lt_one (hs j)).ne'
  field_simp
  ring

theorem mean_failure (hs : ∀ j, 0 < s j) (hl : ∀ j, 0 < L j)
    (hm : ∀ ω, 0 ≤ μ ω) (run : ∀ ω, Terminal s (B ω) (N ω))
    (D : ∀ j, ExitLaw μ B j (s j) (L j) (H j)) :
    MeanLE μ (fun ω => (B ω).waste (N ω))
      (2 * (∑ j, s j) * setupBudget H L) := by
  apply (mean_failure_sharp hs hl hm run D).weaken
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => (hs j).le))
  exact Finset.sum_le_sum fun j _ => div_le_self
    (div_nonneg (Nat.cast_nonneg _) (hl j).le) (le_add_of_nonneg_right (hs j).le)

/-- All coarse requests and all wasted excess requests per trial. Unused
proposal mass can be modeled by a batch of successful zero-step tasks. -/
def overhead (C : Ω → ι → ℕ) (B : Ω → Batch ι) (N : Ω → ℕ) (ω : Ω) : ℝ :=
  (∑ j, (C ω j : ℝ)) + (B ω).waste (N ω)

variable {C : Ω → ι → ℕ}

theorem mean_overhead (hs : ∀ j, 0 < s j) (hl : ∀ j, 0 < L j)
    (hm : ∀ ω, 0 ≤ μ ω) (run : ∀ ω, Terminal s (B ω) (N ω))
    (D : ∀ j, ExitLaw μ B j (s j) (L j) (H j))
    (setup : ∀ j, MeanLE μ (fun ω => (C ω j : ℝ)) (H j / L j)) :
    MeanLE μ (overhead C B N) ((1 + 2 * (∑ j, s j)) * setupBudget H L) := by
  rw [add_mul, one_mul]
  exact (mean_sum (f := fun j ω => (C ω j : ℝ)) setup).add
    (mean_failure hs hl hm run D)

/-! ## Sharpness at arbitrarily small shares -/

namespace Sharp

/-- The false task fails on its first request. The true task passes
after k requests. Give the latter k times the former's weight. -/
def pairBatch (k : ℕ) : Batch Bool where
  τ j := if j then k else 1
  bad j := !j
  needsStep := by intro j hj; cases j <;> simp_all

def weights (k : ℕ) (t : ℝ) (j : Bool) : ℝ := if j then k * t else t
def counts (m : ℕ) (j : Bool) : ℕ := if j then m else 0

variable {k : ℕ} {t : ℝ}

/-- At the tie, dispatch the true task first. -/
theorem prefix_run (hk : 0 < k) (ht : 0 < t) (m : ℕ) (hm : m ≤ k) :
    Reach (weights k t) (pairBatch k) m (counts m) := by
  induction m with
  | zero =>
    have eq : counts 0 = fun _ => 0 := by funext j; simp [counts]
    rw [eq]
    exact .start
  | succ m ih =>
    have eq : counts (m+1) = bump (counts m) true := by
      funext j
      cases j <;> simp [counts, bump]
    rw [eq]
    apply (ih (by omega)).step
    · intro j hj
      cases j <;> simp_all [pairBatch, counts]
    constructor
    · simpa [counts, pairBatch] using hm
    · intro j _
      cases j with
      | true => exact le_rfl
      | false =>
        simp only [nextTime, counts, weights, if_true, Bool.false_eq_true, if_false]
        rw [div_le_div_iff (mul_pos (Nat.cast_pos.mpr hk) ht) ht]
        simpa using mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hm : ((m + 1 : ℕ) : ℝ) ≤ k) ht.le

/-- Exact worst case with only two tasks. Scaling t can keep both weights
strictly below one. The failure duration stays fixed at one. -/
theorem tight (hk : 0 < k) (ht : 0 < t) :
    Terminal (weights k t) (pairBatch k) (k + 1) ∧
    stepShare (weights k t) false = 1 / ((k : ℝ) + 1) ∧
    ((k + 1 : ℕ) : ℝ) =
      (∑ j, weights k t j) * (pairBatch k).τ false / weights k t false := by
  constructor
  · refine ⟨bump (counts k) false, (prefix_run hk ht k le_rfl).step ?_ ?_, ?_⟩
    · intro j hj
      cases j <;> simp_all [pairBatch, counts]
    · constructor
      · simp [counts, pairBatch]
      · intro j hj
        cases j with
        | false => exact le_rfl
        | true => simp [counts, pairBatch] at hj
    · right
      funext j
      cases j <;> simp [counts, bump, pairBatch]
  · simp only [stepShare, Fintype.sum_bool, weights, pairBatch, if_true,
      Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_one, mul_one]
    rw [show (k : ℝ) * t + t = ((k : ℝ) + 1) * t by ring,
      mul_div_cancel_right₀ _ ht.ne', mul_comm _ t, ← div_div, div_self ht.ne']
    exact ⟨rfl, rfl⟩

end Sharp

/-! ## Repeated trials

Histories are discrete and finite, with the first attempt indexed by zero.
Only the atom law of a newly reached trial is needed. Its cost can depend
arbitrarily on its own acceptance indicator.
-/

/-- Exchange two discrete sums of nonnegative entries. The row sums are
summable, so the total is finite even for unbounded histories. -/
theorem sum_columns {α β : Type*} {f : α → β → ℝ} {rows : α → ℝ} {cols : β → ℝ}
    (nn : ∀ a b, 0 ≤ f a b) (hr : ∀ a, HasSum (f a) (rows a))
    (hc : ∀ b, HasSum (fun a => f a b) (cols b)) (hs : HasSum rows c) :
    HasSum cols c := by
  have eq : (fun a => ∑' b, f a b) = rows := funext fun a => (hr a).tsum_eq
  have sm : Summable (fun p : α × β => f p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p => nn p.1 p.2)).mpr
    exact ⟨fun a => (hr a).summable, eq.symm ▸ hs.summable⟩
  have tot : HasSum (fun p : α × β => f p.1 p.2) c := by
    rw [← hs.tsum_eq, ← eq, ← tsum_prod sm]
    exact sm.hasSum
  have sw : HasSum (fun p : β × α => f p.2 p.1) c :=
    (Equiv.prodComm β α).hasSum_iff.mpr tot
  exact sw.prod_fiberwise hc

variable {Ξ : Type*} {ρ : Ξ → ℝ} [DecidableEq Ω]

/-- The fresh-trial condition is per atom, before testing the new draw.
Later entries in a history's draw function are never inspected. -/
structure Retries (μ : Ω → ℝ) (ρ : Ξ → ℝ) where
  trial_nn : ∀ ω, 0 ≤ μ ω
  trial_mass : HasSum μ 1
  history_nn : ∀ ξ, 0 ≤ ρ ξ
  last : Ξ → ℕ
  draw : Ξ → ℕ → Ω
  win : Ω → Bool
  retry : ∀ ξ t, t + 1 ≤ last ξ ↔ t ≤ last ξ ∧ win (draw ξ t) = false
  prob : ℕ → ℝ
  start : prob 0 = 1
  fresh : ∀ t ω, HasSum (fun ξ =>
    if t ≤ last ξ ∧ draw ξ t = ω then ρ ξ else 0) (prob t * μ ω)

namespace Retries

variable (Q : Retries μ ρ)

theorem one_draw (t : ℕ) (hx : ∀ ω, 0 ≤ x ω)
    (ha : HasSum (fun ω => μ ω * x ω) c) :
    HasSum (fun ξ => ρ ξ * (if t ≤ Q.last ξ then x (Q.draw ξ t) else 0))
      (Q.prob t * c) := by
  let f := fun ω ξ =>
    (if t ≤ Q.last ξ ∧ Q.draw ξ t = ω then ρ ξ else 0) * x ω
  apply sum_columns (f := f) (rows := fun ω => Q.prob t * μ ω * x ω)
  · intro ω ξ
    apply mul_nonneg _ (hx ω)
    split
    · exact Q.history_nn ξ
    · exact le_rfl
  · exact fun ω => (Q.fresh t ω).mul_right _
  · intro ξ
    apply (hasSum_ite_eq (Q.draw ξ t) _).congr_fun
    intro ω
    by_cases e : ω = Q.draw ξ t
    · subst ω
      by_cases h : t ≤ Q.last ξ <;> simp [f, h]
    · simp [f, e, Ne.symm e]
  · simpa only [mul_assoc] using ha.mul_left (Q.prob t)

theorem reached (t : ℕ) :
    HasSum (fun ξ => if t ≤ Q.last ξ then ρ ξ else 0) (Q.prob t) := by
  simpa only [mul_one, mul_ite, mul_zero] using
    Q.one_draw (x := fun _ => 1) t (fun _ => zero_le_one)
      (by simpa only [mul_one] using Q.trial_mass : HasSum (fun ω => μ ω * 1) 1)

variable {Z : ℝ}

def delivers (Z : ℝ) : Prop :=
  HasSum (fun ω => if Q.win ω then μ ω else 0) Z⁻¹

theorem geometric (hw : Q.delivers Z) (t : ℕ) : Q.prob t = (1 - Z⁻¹) ^ t := by
  have fail : HasSum (fun ω => μ ω * (if Q.win ω then 0 else 1)) (1 - Z⁻¹) := by
    apply (Q.trial_mass.sub hw).congr_fun
    intro ω
    cases h : Q.win ω <;> simp [h]
  induction t with
  | zero => simpa using Q.start
  | succ t ih =>
    rw [pow_succ, ← ih]
    apply (Q.reached (t+1)).unique
    apply (Q.one_draw t (by intro ω; split <;> simp) fail).congr_fun
    intro ξ
    cases h : Q.win (Q.draw ξ t) <;> simp [Q.retry, h, mul_ite]

/-- The history bill includes the successful draw exactly once. -/
def bill (x : Ω → ℝ) (ξ : Ξ) : ℝ :=
  ∑ t ∈ Finset.range (Q.last ξ + 1), x (Q.draw ξ t)

theorem mean_bill (hz : 1 ≤ Z) (hw : Q.delivers Z) (nn : ∀ ω, 0 ≤ x ω)
    (bound : MeanLE μ x c) : MeanLE ρ (Q.bill x) (Z * c) := by
  obtain ⟨a, ha, le⟩ := bound
  have pos : 0 < Z := zero_lt_one.trans_le hz
  have hi : Z⁻¹ ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hz
  have geo := hasSum_geometric_of_lt_one
    (sub_nonneg.mpr hi) (sub_lt_self (1 : ℝ) (inv_pos.mpr pos))
  rw [sub_sub_cancel, inv_inv] at geo
  refine ⟨Z * a, ?_, mul_le_mul_of_nonneg_left le pos.le⟩
  let f := fun t ξ => ρ ξ * (if t ≤ Q.last ξ then x (Q.draw ξ t) else 0)
  apply sum_columns (f := f) (rows := fun t => Q.prob t * a)
  · intro t ξ
    apply mul_nonneg (Q.history_nn ξ)
    split
    · exact nn _
    · exact le_rfl
  · exact fun t => Q.one_draw t nn ha
  · intro ξ
    have col := hasSum_sum_of_ne_finset_zero (f := fun t => f t ξ)
      (s := Finset.range (Q.last ξ + 1)) (by
        intro t ht
        simp only [Finset.mem_range, Nat.lt_succ_iff] at ht
        simp [f, ht])
    unfold bill
    rw [Finset.mul_sum]
    convert col using 1
    apply Finset.sum_congr rfl
    intro t ht
    simp [f, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)]
  · exact (geo.mul_right a).congr_fun fun t => by rw [Q.geometric hw t]

end Retries

/-- The additive term of (3), accumulated across all attempts. -/
theorem total_overhead {Z : ℝ} (Q : Retries μ ρ) (hz : 1 ≤ Z) (hw : Q.delivers Z)
    (hs : ∀ j, 0 < s j) (hl : ∀ j, 0 < L j)
    (run : ∀ ω, Terminal s (B ω) (N ω))
    (D : ∀ j, ExitLaw μ B j (s j) (L j) (H j))
    (setup : ∀ j, MeanLE μ (fun ω => (C ω j : ℝ)) (H j / L j)) :
    MeanLE ρ (Q.bill (overhead C B N)) (Z * (1 + 2 * (∑ j, s j)) * setupBudget H L) := by
  rw [mul_assoc]
  exact Q.mean_bill hz hw (fun ω => add_nonneg
    (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _) (waste_nonneg _ _))
    (mean_overhead hs hl Q.trial_nn run D setup)

/-! ## Joining the accepted-work term of (3)

This section is conditional on the one-trial column masses and on aligned
walk identities. It does not construct the coarse proposal distribution.
-/

/-- For coordinate i, keep proposed paths with all *other* tests successful.
Use the aligned i-walk multiplied by the likelihood ratio at its top exit.
These are unnormalized masses. On a delivered path they agree with μ. -/
structure TopLaw (μ : Ω → ℝ) (B : Ω → Batch ι) (win : Ω → Bool)
    (i : ι) (l : ℝ) (h : ℕ) (goal : Ω → ℕ) where
  ν : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ ν ω
  top : ∀ ω, win ω = true → ν ω = μ ω
  other : ∀ ω, win ω = false → (B ω).bad i = false → ν ω = 0
  drift : HasSum (fun ω => ν ω * (l * (B ω).τ i -
    if (B ω).bad i then -(h : ℝ) else (goal ω : ℝ))) 0

theorem TopLaw.cost {win : Ω → Bool} {goal : Ω → ℕ}
    (D : TopLaw μ B win i l h goal)
    (hm : ∀ ω, 0 ≤ μ ω) (hl : 0 < l)
    (ok : ∀ ω, win ω = true → (B ω).bad i = false)
    (goals : HasSum (fun ω => μ ω * (if win ω then (goal ω : ℝ) else 0)) c) :
    MeanLE μ (fun ω => if win ω then ((B ω).τ i : ℝ) else 0) (c / l) := by
  have scaled : MeanLE μ (fun ω => l * (if win ω then ((B ω).τ i : ℝ) else 0)) c := by
    have hg := D.drift.add goals
    rw [zero_add] at hg
    apply mean_of_majorant _ _ hg
    · intro ω
      apply mul_nonneg (hm ω)
      exact mul_nonneg hl.le (by split <;> simp)
    · intro ω
      cases a : win ω with
      | true =>
        rw [D.top ω a, ok ω a]
        simp only [if_true, Bool.false_eq_true, if_false]
        exact le_of_eq (by ring)
      | false =>
        simp only [Bool.false_eq_true, if_false, mul_zero, add_zero]
        cases e : (B ω).bad i with
        | false => simp [D.other ω a e]
        | true =>
          simp only [if_true, sub_neg_eq_add]
          exact mul_nonneg (D.nonneg ω)
            (add_nonneg (mul_nonneg hl.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  simpa only [mul_div_cancel_left₀ _ hl.ne'] using scaled.div hl

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {label : Ω → κ} {mass : κ → ℝ} {K : κ → ι → ℕ} {Z : ℝ}

/-- The label is inspected only on delivery. It can be arbitrary when the
proposal is absent. Mass stands for α_c K_c(a) at a fixed input. -/
def Columns (μ : Ω → ℝ) (win : Ω → Bool) (label : Ω → κ) (mass : κ → ℝ) (Z : ℝ) : Prop :=
  ∀ k, HasSum (fun ω => if win ω = true ∧ label ω = k then μ ω else 0) (mass k / Z)

theorem Columns.moment {win : Ω → Bool} (hc : Columns μ win label mass Z) (g : κ → ℝ) :
    HasSum (fun ω => μ ω * (if win ω then g (label ω) else 0))
      ((∑ k, mass k * g k) / Z) := by
  have hp := hasSum_sum (s := Finset.univ)
    (f := fun k ω => (if win ω = true ∧ label ω = k then μ ω else 0) * g k)
    (a := fun k => mass k / Z * g k) (fun k _ => (hc k).mul_right _)
  rw [Finset.sum_div]
  simp_rw [div_mul_eq_mul_div] at hp
  apply hp.congr_fun
  intro ω
  cases a : win ω <;> simp [ite_mul, a]

theorem Columns.delivers {Q : Retries μ ρ} (hc : Columns μ Q.win label mass Z)
    (unit : ∑ k, mass k = 1) : Q.delivers Z := by
  simpa only [Retries.delivers, mul_one, unit, one_div, mul_ite, mul_zero]
    using hc.moment (fun _ => 1)

/-- Expected full test price under the delivered column masses. -/
def price (mass : κ → ℝ) (K : κ → ι → ℕ) (L : ι → ℝ) : ℝ :=
  ∑ k, mass k * setupBudget (K k) L

def excess (K : κ → ι → ℕ) (H : ι → ℕ) (k : κ) (j : ι) : ℕ := K k j - H j
def clipped (K : κ → ι → ℕ) (H : ι → ℕ) (k : κ) (j : ι) : ℕ := min (K k j) (H j)

theorem price_difference (mass : κ → ℝ) (K : κ → ι → ℕ) (H : ι → ℕ) (L : ι → ℝ) :
    price mass (excess K H) L = price mass K L - price mass (clipped K H) L := by
  unfold price setupBudget
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have e : excess K H k j = K k j - clipped K H k j := by
    unfold excess clipped
    omega
  rw [e, clipped, Nat.cast_sub (min_le_left _ _), sub_div]

theorem accepted_mean {win : Ω → Bool} (hm : ∀ ω, 0 ≤ μ ω)
    (hl : ∀ j, 0 < L j) (hc : Columns μ win label mass Z)
    (ok : ∀ ω, win ω = true → ∀ j, (B ω).bad j = false)
    (top : ∀ j, TopLaw μ B win j (L j) (H j) (fun ω => excess K H (label ω) j)) :
    MeanLE μ (fun ω => ∑ j, if win ω then ((B ω).τ j : ℝ) else 0)
      (price mass (excess K H) L / Z) := by
  have cost := fun j => (top j).cost hm (hl j) (fun ω h => ok ω h j)
    (hc.moment (fun k => (excess K H k j : ℝ)))
  apply (mean_sum (f := fun j ω => if win ω then ((B ω).τ j : ℝ) else 0) cost).weaken
  apply le_of_eq
  unfold price setupBudget
  simp only [Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Split actual dispatches into work discarded on first failure and work
kept on delivery. No proposal means zero dispatches. -/
theorem dispatch_split (p : Terminal s b n) {win : Bool}
    (ok : win = true → ∀ j, b.bad j = false)
    (empty : win = false → (∀ j, b.bad j = false) → n = 0) :
    (n : ℝ) = (∑ j, if win then (b.τ j : ℝ) else 0) + b.waste n := by
  obtain ⟨u, run, stop⟩ := p
  cases win with
  | true =>
    have good : ¬ ∃ j, b.bad j = true := by simp [ok rfl]
    rw [run.success stop good]
    simp [Batch.waste, ok rfl]
  | false =>
    by_cases bad : ∃ j, b.bad j = true
    · simp [Batch.waste, bad]
    · have good : ∀ j, b.bad j = false := by simpa using bad
      simp [Batch.waste, empty rfl good]

/-- Conditional cost inequality (3). The left side counts every actual query
in the stopped history, including the final successful trial. -/
theorem reconstruction_cost (Q : Retries μ ρ) (hz : 1 ≤ Z)
    (hs : ∀ j, 0 < s j) (hl : ∀ j, 0 < L j)
    (run : ∀ ω, Terminal s (B ω) (N ω))
    (setup : ∀ j, MeanLE μ (fun ω => (C ω j : ℝ)) (H j / L j))
    (D : ∀ j, ExitLaw μ B j (s j) (L j) (H j))
    (unit : ∑ k, mass k = 1) (hc : Columns μ Q.win label mass Z)
    (ok : ∀ ω, Q.win ω = true → ∀ j, (B ω).bad j = false)
    (empty : ∀ ω, Q.win ω = false → (∀ j, (B ω).bad j = false) → N ω = 0)
    (top : ∀ j, TopLaw μ B Q.win j (L j) (H j) (fun ω => excess K H (label ω) j)) :
    MeanLE ρ (Q.bill (fun ω => (∑ j, (C ω j : ℝ)) + N ω))
      (price mass K L - price mass (clipped K H) L +
        Z * (1 + 2 * (∑ j, s j)) * setupBudget H L) := by
  have kept := accepted_mean Q.trial_nn hl hc ok top
  have wasted := mean_overhead hs hl Q.trial_nn run D setup
  have one := kept.add wasted
  have join : (fun ω => (∑ j, if Q.win ω then ((B ω).τ j : ℝ) else 0) +
      overhead C B N ω) = (fun ω => (∑ j, (C ω j : ℝ)) + N ω) := by
    funext ω
    rw [dispatch_split (run ω) (ok ω) (empty ω)]
    exact add_left_comm _ _ _
  rw [join] at one
  have hist := Q.mean_bill hz (hc.delivers unit)
    (fun ω => add_nonneg (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    one
  have pos : 0 < Z := zero_lt_one.trans_le hz
  rw [mul_add, mul_div_cancel₀ _ pos.ne', price_difference, ← mul_assoc] at hist
  exact hist

#print axioms exists_terminal
#print axioms Reach.success
#print axioms Reach.floor_bound
#print axioms Reach.failure_bound
#print axioms first_failure
#print axioms mean_step_share
#print axioms Sharp.tight
#print axioms ExitLaw.loss_mean
#print axioms coarse_mean
#print axioms mean_failure_sharp
#print axioms mean_overhead
#print axioms Retries.mean_bill
#print axioms total_overhead
#print axioms accepted_mean
#print axioms reconstruction_cost

end ReconstructSchedule
end
