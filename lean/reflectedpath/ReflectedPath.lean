import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Sign feedback and the running minimum

Steps are in chronological order. The row convention below makes the input
step the log of the forward first row divided by the forward second row.
-/

noncomputable section
open Real
open scoped BigOperators

namespace ReflectedPath

structure State where
  x : ℝ
  s : ℝ
  m : ℝ

def advance (r : State) (y : ℝ) : State :=
  ⟨|r.x + y|, r.s + y, max r.m (-(r.s + y))⟩

def walk (ys : List ℝ) : State := ys.foldl advance ⟨0, 0, 0⟩

def gap (r : State) : ℝ := r.x - (r.s + r.m)

theorem walk_snoc (ys : List ℝ) (y : ℝ) :
    walk (ys ++ [y]) = advance (walk ys) y := by
  simp [walk, List.foldl_append]

theorem sum_eq (ys : List ℝ) : (walk ys).s = ys.sum := by
  induction ys using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih => simp [walk_snoc, advance, ih]

theorem floor_nonneg (ys : List ℝ) : 0 ≤ (walk ys).s + (walk ys).m := by
  induction ys using List.reverseRecOn with
  | nil => change (0 : ℝ) ≤ 0 + 0; simp
  | append_singleton ys y _ =>
    rw [walk_snoc]
    dsimp [advance]
    linarith [le_max_right (walk ys).m (-((walk ys).s + y))]

/-- The empty prefix is included. -/
theorem record_dominates (u v : List ℝ) : -u.sum ≤ (walk (u ++ v)).m := by
  induction v using List.reverseRecOn with
  | nil =>
    rw [List.append_nil, ← sum_eq]
    linarith [floor_nonneg u]
  | append_singleton v y ih =>
    rw [← List.append_assoc, walk_snoc]
    exact ih.trans (le_max_left _ _)

theorem record_attained (ys : List ℝ) :
    ∃ u v : List ℝ, ys = u ++ v ∧ (walk ys).m = -u.sum := by
  induction ys using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by change (0 : ℝ) = -0; simp⟩
  | append_singleton ys y ih =>
    rw [walk_snoc]
    dsimp [advance]
    rcases le_total (walk ys).m (-((walk ys).s + y)) with h | h
    · exact ⟨ys ++ [y], [], by simp, by rw [max_eq_right h, sum_eq]; simp⟩
    · obtain ⟨u, v, huv, hm⟩ := ih
      exact ⟨u, v ++ [y], by rw [← List.append_assoc, ← huv], (max_eq_left h).trans hm⟩

/-- Only an increase in the record depth can change the error. -/
theorem gap_update (r : State) (y : ℝ) (hg : 0 ≤ gap r) :
    gap (advance r y) = |gap r - ((advance r y).m - r.m)| := by
  unfold gap at *
  dsimp [advance]
  rcases le_total r.m (-(r.s + y)) with h | h
  · rw [max_eq_right h]
    have he : r.x - (r.s + r.m) - (-(r.s + y) - r.m) = r.x + y := by ring
    rw [he]
    ring
  · rw [max_eq_left h, sub_self, sub_zero, abs_of_nonneg hg,
        abs_of_nonneg (show 0 ≤ r.x + y by linarith)]
    ring

theorem gap_step (r : State) (y : ℝ) (hg : 0 ≤ gap r) :
    0 ≤ gap (advance r y) ∧
    gap (advance r y) ≤ max (gap r) ((advance r y).m - r.m) := by
  rw [gap_update r y hg]
  have hm : 0 ≤ (advance r y).m - r.m := sub_nonneg.mpr (le_max_left _ _)
  refine ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact (sub_le_self _ hm).trans (le_max_left _ _)
  · exact (sub_le_self _ hg).trans (le_max_right _ _)

/-- A lower bound on the steps suffices. No restriction on upward jumps. -/
theorem gap_bound {η : ℝ} (hη : 0 ≤ η) (ys : List ℝ)
    (hy : ∀ y ∈ ys, -η ≤ y) : 0 ≤ gap (walk ys) ∧ gap (walk ys) ≤ η := by
  induction ys using List.reverseRecOn with
  | nil => simpa [walk, gap] using hη
  | append_singleton ys y ih =>
    obtain ⟨hg, hu⟩ := ih (fun a ha => hy a (by simp [ha]))
    have hb := hy y (by simp)
    rw [walk_snoc]
    obtain ⟨hl, hr⟩ := gap_step (walk ys) y hg
    refine ⟨hl, hr.trans (max_le hu ?_)⟩
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith) (by linarith [floor_nonneg ys])

theorem reflected_path {η : ℝ} (hη : 0 ≤ η) (ys : List ℝ)
    (hy : ∀ y ∈ ys, |y| ≤ η) :
    0 ≤ (walk ys).x - ((walk ys).s + (walk ys).m) ∧
    (walk ys).x - ((walk ys).s + (walk ys).m) ≤ η :=
  gap_bound hη ys fun y h => (abs_le.mp (hy y h)).1

theorem gap_sharp {η : ℝ} (hη : 0 ≤ η) :
    (∀ y ∈ [-η, η], |y| ≤ η) ∧ gap (walk [-η]) = η ∧ gap (walk [η]) = 0 := by
  simp [gap, walk, advance, abs_of_nonneg hη, max_eq_right hη,
    max_eq_left (neg_nonpos.mpr hη)]

def payoff (δ : ℝ) (r : State) : ℝ := exp (δ * r.s - r.x / 2)

def proxy (δ : ℝ) (r : State) : ℝ :=
  exp (-δ * r.m - (1 / 2 - δ) * (r.s + r.m))

theorem proxy_tilt (w : ℝ) (r : State) :
    proxy (1 / 2 - w) r = exp (-(1 / 2 - w) * r.m - w * (r.s + r.m)) := by
  unfold proxy
  rw [sub_sub_cancel]

theorem payoff_exact (δ : ℝ) (r : State) :
    payoff δ r = exp (-(gap r) / 2) * proxy δ r := by
  unfold payoff proxy gap
  rw [← Real.exp_add]
  congr 1
  ring

theorem payoff_bounds (δ : ℝ) {η : ℝ} (hη : 0 ≤ η) (ys : List ℝ)
    (hy : ∀ y ∈ ys, -η ≤ y) :
    exp (-η / 2) * proxy δ (walk ys) ≤ payoff δ (walk ys) ∧
    payoff δ (walk ys) ≤ proxy δ (walk ys) := by
  obtain ⟨hl, hu⟩ := gap_bound hη ys hy
  have hp : 0 ≤ proxy δ (walk ys) := (Real.exp_pos _).le
  rw [payoff_exact]
  constructor
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hp
  · exact mul_le_of_le_one_left hp (Real.exp_le_one_iff.mpr (by linarith))

/-- Even at fixed length, endpoint and record depth, both factors occur. -/
theorem same_summary_sharp (δ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ u v : List ℝ, u.length = v.length ∧
      (∀ y ∈ u ++ v, |y| ≤ η) ∧
      (walk u).s = (walk v).s ∧ (walk u).m = (walk v).m ∧
      payoff δ (walk u) = exp (-η / 2) * proxy δ (walk u) ∧
      payoff δ (walk v) = proxy δ (walk v) := by
  have hu : walk [-η, 0] = ⟨η, -η, η⟩ := by
    simp [walk, advance, abs_of_nonneg hη, max_eq_right hη]
  have hv : walk [-(η / 2), -(η / 2)] = ⟨0, -η, η⟩ := by
    have h : 0 ≤ η / 2 := by linarith
    have he : -(η / 2) + -(η / 2) = -η := by ring
    simp [walk, advance, abs_of_nonneg h, max_eq_right h, he,
      max_eq_right (show η / 2 ≤ η by linarith)]
  refine ⟨[-η, 0], [-(η / 2), -(η / 2)], rfl, ?_, ?_⟩
  · simp [abs_of_nonneg hη, abs_of_nonneg (show 0 ≤ η / 2 by linarith), hη]
  · rw [hu, hv, payoff_exact, payoff_exact δ ⟨0, -η, η⟩]
    simp [gap]

/-- Weights may depend on the entire path. Unit total mass is unnecessary. -/
theorem finite_bounds {ι : Type*} [Fintype ι] (P : ι → ℝ) (hP : ∀ i, 0 ≤ P i)
    (δ : ℝ) {η : ℝ} (hη : 0 ≤ η) (Y : ι → List ℝ)
    (hy : ∀ i, ∀ y ∈ Y i, -η ≤ y) :
    exp (-η / 2) * (∑ i, P i * proxy δ (walk (Y i))) ≤
      (∑ i, P i * payoff δ (walk (Y i))) ∧
    (∑ i, P i * payoff δ (walk (Y i))) ≤ ∑ i, P i * proxy δ (walk (Y i)) := by
  have h i := payoff_bounds δ hη (Y i) (hy i)
  rw [Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i).1 (hP i)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (hP i)

/-! ## A binary experiment and deterministic causal orientations -/

structure Rows (α : Type*) [Fintype α] where
  p : α → ℝ
  q : α → ℝ
  p_pos : ∀ a, 0 < p a
  q_pos : ∀ a, 0 < q a
  p_sum : ∑ a, p a = 1
  q_sum : ∑ a, q a = 1

structure History (α : Type*) where
  past : List α
  left : ℝ
  right : ℝ

variable {α : Type*}

def History.llr (u : History α) : ℝ := log (u.right / u.left)
def History.center (u : History α) : ℝ := (log u.left + log u.right) / 2

/-- The decision uses the past word and its signed log likelihood. True reverses the rows. -/
abbrev Policy (α : Type*) := List α → ℝ → Bool

def signPolicy (tie : List α → Bool) : Policy α := fun past x =>
  if 0 < x then true else if x < 0 then false else tie past

namespace Rows

variable [Fintype α] (R : Rows α)

def D (a : α) : ℝ := log (R.q a / R.p a)

def steps (z : List α) : List ℝ := z.map fun a => -R.D a

def observe (u : History α) (rev : Bool) (a : α) : History α :=
  if rev then ⟨u.past ++ [a], u.left * R.q a, u.right * R.p a⟩
  else ⟨u.past ++ [a], u.left * R.p a, u.right * R.q a⟩

def run (policy : Policy α) (z : List α) : History α :=
  z.foldl (fun u a => R.observe u (policy u.past u.llr) a) ⟨[], 1, 1⟩

theorem run_snoc (policy : Policy α) (z : List α) (a : α) :
    R.run policy (z ++ [a]) = R.observe (R.run policy z)
      (policy (R.run policy z).past (R.run policy z).llr) a := by
  simp [run, List.foldl_append]

theorem run_past (policy : Policy α) (z : List α) : (R.run policy z).past = z := by
  induction z using List.reverseRecOn with
  | nil => rfl
  | append_singleton z a ih =>
    rw [run_snoc]
    unfold observe
    split <;> simp [ih]

theorem run_pos (policy : Policy α) (z : List α) :
    0 < (R.run policy z).left ∧ 0 < (R.run policy z).right := by
  induction z using List.reverseRecOn with
  | nil => exact ⟨one_pos, one_pos⟩
  | append_singleton z a ih =>
    rw [run_snoc]
    unfold observe
    split
    · exact ⟨mul_pos ih.1 (R.q_pos a), mul_pos ih.2 (R.p_pos a)⟩
    · exact ⟨mul_pos ih.1 (R.p_pos a), mul_pos ih.2 (R.q_pos a)⟩

/-- Consistency on one-letter extensions implies normalization at every depth. -/
theorem word_sum (f : List α → ℝ) (hf : ∀ z, ∑ a, f (z ++ [a]) = f z) (n : ℕ) :
    ∑ z : Fin n → α, f (List.ofFn z) = f [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
      { toFun := fun z => (Fin.init z, z (Fin.last n))
        invFun := fun t => Fin.snoc t.1 t.2
        left_inv := fun z => Fin.snoc_init_self z
        right_inv := fun t => by simp }
    calc
      _ = ∑ t : (Fin n → α) × α, f (List.ofFn t.1 ++ [t.2]) := by
        apply Fintype.sum_equiv e
        intro z
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      _ = f [] := by rw [Fintype.sum_prod_type]; simp only [hf, ih]

theorem run_sum (policy : Policy α) (n : ℕ) :
    (∑ z : Fin n → α, (R.run policy (List.ofFn z)).left) = 1 ∧
    (∑ z : Fin n → α, (R.run policy (List.ofFn z)).right) = 1 := by
  constructor
  · refine word_sum (fun z => (R.run policy z).left) ?_ n
    intro z
    cases hb : policy (R.run policy z).past (R.run policy z).llr <;>
      simp [run_snoc, hb, observe, ← Finset.mul_sum, R.p_sum, R.q_sum]
  · refine word_sum (fun z => (R.run policy z).right) ?_ n
    intro z
    cases hb : policy (R.run policy z).past (R.run policy z).llr <;>
      simp [run_snoc, hb, observe, ← Finset.mul_sum, R.p_sum, R.q_sum]

theorem llr_observe (u : History α) (hl : 0 < u.left) (hr : 0 < u.right)
    (rev : Bool) (a : α) :
    (R.observe u rev a).llr = u.llr + (if rev then -R.D a else R.D a) := by
  have hp := (R.p_pos a).ne'
  have hq := (R.q_pos a).ne'
  cases rev <;>
    simp only [History.llr, observe, D, Bool.false_eq_true, if_false, if_true,
      Real.log_div (mul_ne_zero hr.ne' hp) (mul_ne_zero hl.ne' hq),
      Real.log_div (mul_ne_zero hr.ne' hq) (mul_ne_zero hl.ne' hp),
      Real.log_div hr.ne' hl.ne', Real.log_div hq hp, Real.log_mul hr.ne' hp,
      Real.log_mul hr.ne' hq, Real.log_mul hl.ne' hp, Real.log_mul hl.ne' hq] <;> ring

theorem center_observe (u : History α) (hl : 0 < u.left) (hr : 0 < u.right)
    (rev : Bool) (a : α) :
    (R.observe u rev a).center = u.center + (log (R.p a) + log (R.q a)) / 2 := by
  have hp := (R.p_pos a).ne'
  have hq := (R.q_pos a).ne'
  cases rev <;>
    simp [History.center, observe, Real.log_mul hl.ne' hp, Real.log_mul hl.ne' hq,
      Real.log_mul hr.ne' hp, Real.log_mul hr.ne' hq] <;> ring

theorem fold_sign (tie : List α → Bool) (past : List α) (x d : ℝ) :
    |x + (if signPolicy tie past x then -d else d)| = |abs x + -d| := by
  rcases lt_trichotomy x 0 with hn | hz | hp
  · have hb : signPolicy tie past x = false := by
      simp [signPolicy, not_lt.mpr hn.le, hn]
    rw [hb, abs_of_neg hn, ← neg_add, abs_neg]
    rfl
  · subst x
    cases h : tie past <;> simp [signPolicy, h]
  · simp [signPolicy, hp, abs_of_pos hp]

/-- The folded state is the absolute log ratio of the actual two word masses. -/
theorem sign_llr (tie : List α → Bool) (z : List α) :
    |(R.run (signPolicy tie) z).llr| = (walk (R.steps z)).x := by
  induction z using List.reverseRecOn with
  | nil => simp [run, History.llr, walk, steps]
  | append_singleton z a ih =>
    obtain ⟨hl, hr⟩ := R.run_pos (signPolicy tie) z
    have hs : R.steps (z ++ [a]) = R.steps z ++ [-R.D a] := by simp [steps]
    rw [run_snoc, R.llr_observe _ hl hr, fold_sign, ih, hs, walk_snoc]
    rfl

/-! ## Exponential tilt of the original letter rows -/

def base (w : ℝ) (a : α) : ℝ := R.p a ^ w * R.q a ^ (1 - w)

def h (w : ℝ) : ℝ := -log (∑ a, R.base w a)

def Q (w : ℝ) (a : α) : ℝ := exp (R.h w) * R.base w a

def iid (w : ℝ) (z : List α) : ℝ := (z.map (R.Q w)).prod

theorem base_pos (w : ℝ) (a : α) : 0 < R.base w a :=
  mul_pos (Real.rpow_pos_of_pos (R.p_pos a) _) (Real.rpow_pos_of_pos (R.q_pos a) _)

theorem Q_pos (w : ℝ) (a : α) : 0 < R.Q w a :=
  mul_pos (Real.exp_pos _) (R.base_pos w a)

private theorem univ_nonempty_of_sum_one {P : α → ℝ} (hs : ∑ a, P a = 1) :
    (Finset.univ : Finset α).Nonempty := by
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hs
  exact zero_ne_one hs

theorem Q_sum (w : ℝ) : ∑ a, R.Q w a = 1 := by
  have hn := univ_nonempty_of_sum_one R.p_sum
  have hz : 0 < ∑ a, R.base w a := Finset.sum_pos (fun a _ => R.base_pos w a) hn
  unfold Q h
  rw [← Finset.mul_sum, Real.exp_neg, Real.exp_log hz, inv_mul_cancel hz.ne']

theorem iid_pos (w : ℝ) (z : List α) : 0 < R.iid w z := by
  apply List.prod_pos
  intro t ht
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  exact R.Q_pos w a

theorem iid_sum (w : ℝ) (n : ℕ) :
    ∑ z : Fin n → α, R.iid w (List.ofFn z) = 1 := by
  simpa [iid, List.map_ofFn, List.prod_ofFn, Function.comp_def, R.Q_sum] using
    (Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ => R.Q w)).symm

theorem Q_exp (w : ℝ) (a : α) :
    R.Q w a = exp (R.h w + (log (R.p a) + log (R.q a)) / 2 -
      (1 / 2 - w) * (-R.D a)) := by
  unfold Q base D
  rw [Real.rpow_def_of_pos (R.p_pos a), Real.rpow_def_of_pos (R.q_pos a),
    Real.log_div (R.q_pos a).ne' (R.p_pos a).ne', ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The log geometric mean is independent of every orientation choice. -/
theorem iid_exp (policy : Policy α) (w : ℝ) (z : List α) :
    R.iid w z = exp (z.length * R.h w + (R.run policy z).center -
      (1 / 2 - w) * (R.steps z).sum) := by
  induction z using List.reverseRecOn with
  | nil => simp [iid, run, History.center, steps]
  | append_singleton z a ih =>
    have hw : R.iid w (z ++ [a]) = R.iid w z * R.Q w a := by simp [iid]
    have hs : (R.steps (z ++ [a])).sum = (R.steps z).sum + -R.D a := by simp [steps]
    obtain ⟨hl, hr⟩ := R.run_pos policy z
    rw [hw, ih, R.Q_exp, ← Real.exp_add, hs, run_snoc, R.center_observe _ hl hr,
      List.length_append, Nat.cast_add]
    simp only [List.length_singleton, Nat.cast_one]
    congr 1
    ring

theorem minimum_exp (u : History α) (hl : 0 < u.left) (hr : 0 < u.right) :
    min u.left u.right = exp (u.center - |u.llr| / 2) := by
  unfold History.center History.llr
  rw [Real.log_div hr.ne' hl.ne']
  rcases le_total u.left u.right with hle | hle
  · rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hl hle))]
    convert (Real.exp_log hl).symm using 2
    ring
  · rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hr hle))]
    convert (Real.exp_log hr).symm using 2
    ring

theorem normalized_min (policy : Policy α) (w : ℝ) (z : List α) :
    exp (z.length * R.h w) * min (R.run policy z).left (R.run policy z).right =
      R.iid w z * exp ((1 / 2 - w) * (R.steps z).sum - |(R.run policy z).llr| / 2) := by
  obtain ⟨hl, hr⟩ := R.run_pos policy z
  rw [minimum_exp _ hl hr, R.iid_exp policy, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

def common (policy : Policy α) (n : ℕ) : ℝ :=
  ∑ z : Fin n → α, min (R.run policy (List.ofFn z)).left (R.run policy (List.ofFn z)).right

theorem normalized_common (policy : Policy α) (w : ℝ) (n : ℕ) :
    exp (n * R.h w) * R.common policy n =
      ∑ z : Fin n → α, R.iid w (List.ofFn z) *
        exp ((1 / 2 - w) * (R.steps (List.ofFn z)).sum -
          |(R.run policy (List.ofFn z)).llr| / 2) := by
  unfold common
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by
    simpa only [List.length_ofFn] using R.normalized_min policy w (List.ofFn z)

theorem midpoint_base (a : α) : R.base (1 / 2) a = √(R.p a * R.q a) := by
  unfold base
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.sqrt_mul (R.p_pos a).le,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

theorem midpoint_parameters :
    R.h (1 / 2) = -log (∑ a, √(R.p a * R.q a)) ∧
    ∀ a, R.Q (1 / 2) a = exp (R.h (1 / 2)) * √(R.p a * R.q a) := by
  constructor
  · unfold h
    simp_rw [R.midpoint_base]
  · intro a
    rw [Q, R.midpoint_base]

/-- The midpoint change of measure applies to every causal orientation rule. -/
theorem midpoint_common (policy : Policy α) (n : ℕ) :
    exp (n * R.h (1 / 2)) * R.common policy n =
      ∑ z : Fin n → α, R.iid (1 / 2) (List.ofFn z) *
        exp (-|(R.run policy (List.ofFn z)).llr| / 2) := by
  simp [normalized_common, neg_div]

/-- The same product law works for every convention at zero. -/
theorem feedback_eq (tie : List α → Bool) (w : ℝ) (n : ℕ) :
    exp (n * R.h w) * R.common (signPolicy tie) n =
      ∑ z : Fin n → α, R.iid w (List.ofFn z) *
        payoff (1 / 2 - w) (walk (R.steps (List.ofFn z))) := by
  simp only [normalized_common, sign_llr, payoff, sum_eq]

def comparison (w : ℝ) (n : ℕ) : ℝ :=
  ∑ z : Fin n → α, R.iid w (List.ofFn z) *
    proxy (1 / 2 - w) (walk (R.steps (List.ofFn z)))

theorem feedback_bounds (tie : List α → Bool) (w : ℝ) (n : ℕ)
    {η : ℝ} (hη : 0 ≤ η) (hd : ∀ a, R.D a ≤ η) :
    exp (-η / 2) * R.comparison w n ≤ exp (n * R.h w) * R.common (signPolicy tie) n ∧
    exp (n * R.h w) * R.common (signPolicy tie) n ≤ R.comparison w n := by
  rw [feedback_eq]
  refine finite_bounds (fun z : Fin n → α => R.iid w (List.ofFn z))
    (fun z => (R.iid_pos w (List.ofFn z)).le) (1 / 2 - w) hη
    (fun z => R.steps (List.ofFn z)) ?_
  intro z y hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
  exact neg_le_neg (hd a)

theorem tie_independent (tie₁ tie₂ : List α → Bool) (n : ℕ) :
    R.common (signPolicy tie₁) n = R.common (signPolicy tie₂) n := by
  exact mul_left_cancel₀ (Real.exp_pos _).ne'
    ((R.feedback_eq tie₁ 0 n).trans (R.feedback_eq tie₂ 0 n).symm)

theorem comparison_pos (w : ℝ) (n : ℕ) : 0 < R.comparison w n :=
  Finset.sum_pos (fun z _ => mul_pos (R.iid_pos w (List.ofFn z)) (Real.exp_pos _))
    (univ_nonempty_of_sum_one (R.iid_sum w n))

theorem feedback_ratio (tie : List α → Bool) (w : ℝ) (n : ℕ)
    {η : ℝ} (hη : 0 ≤ η) (hd : ∀ a, |R.D a| ≤ η) :
    exp (-η / 2) ≤ exp (n * R.h w) * R.common (signPolicy tie) n / R.comparison w n ∧
    exp (n * R.h w) * R.common (signPolicy tie) n / R.comparison w n ≤ 1 := by
  have hb := R.feedback_bounds tie w n hη (fun a => (abs_le.mp (hd a)).2)
  have hp := R.comparison_pos w n
  exact ⟨(le_div_iff hp).mpr hb.1, (div_le_iff hp).mpr (by simpa using hb.2)⟩

end Rows

#print axioms sum_eq
#print axioms record_dominates
#print axioms record_attained
#print axioms gap_update
#print axioms gap_bound
#print axioms reflected_path
#print axioms gap_sharp
#print axioms proxy_tilt
#print axioms payoff_exact
#print axioms payoff_bounds
#print axioms same_summary_sharp
#print axioms finite_bounds
#print axioms Rows.run_sum
#print axioms Rows.sign_llr
#print axioms Rows.Q_sum
#print axioms Rows.iid_sum
#print axioms Rows.normalized_min
#print axioms Rows.normalized_common
#print axioms Rows.midpoint_base
#print axioms Rows.midpoint_parameters
#print axioms Rows.midpoint_common
#print axioms Rows.feedback_eq
#print axioms Rows.feedback_bounds
#print axioms Rows.tie_independent
#print axioms Rows.feedback_ratio

end ReflectedPath
