import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A stopped score and its exact conversion to a sign

Finite probability spaces, real scores, discrete time starting at zero.
The hypotheses concern individual draws on history fibres. The stopping
decision and all the predictable multipliers are derived below.
-/

noncomputable section

namespace FCSum

open Finset
open scoped Classical

variable {Ω H : Type*} [Fintype Ω]

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ w, 0 ≤ mass w
  total : ∑ w, mass w = 1

namespace Law

variable (P : Law Ω)

def E (U : Ω → ℝ) : ℝ := ∑ w, P.mass w * U w

theorem const (c : ℝ) : P.E (fun _ => c) = c := by
  rw [E, ← sum_mul, P.total, one_mul]

theorem add (U V : Ω → ℝ) :
    P.E (fun w => U w + V w) = P.E U + P.E V := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (U V : Ω → ℝ) :
    P.E (fun w => U w - V w) = P.E U - P.E V := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem scale (c : ℝ) (U : Ω → ℝ) :
    P.E (fun w => c * U w) = c * P.E U := by
  simp only [E, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mono {U V : Ω → ℝ} (h : ∀ w, U w ≤ V w) : P.E U ≤ P.E V :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (P.nonneg w)

theorem upper {U : Ω → ℝ} {c : ℝ} (h : ∀ w, U w ≤ c) : P.E U ≤ c :=
  (P.mono (V := fun _ => c) h).trans_eq (P.const c)

theorem lower {U : Ω → ℝ} {c : ℝ} (h : ∀ w, c ≤ U w) : c ≤ P.E U :=
  (P.const c).symm.trans_le (P.mono (U := fun _ => c) h)

/-- Unnormalised integral over one fibre, also defined on null histories. -/
def onFibre (hist : Ω → H) (y : H) (U : Ω → ℝ) : ℝ :=
  ∑ w ∈ univ.filter (fun w => hist w = y), P.mass w * U w

theorem partition (hist : Ω → H) (U : Ω → ℝ) :
    P.E U = ∑ y ∈ univ.image hist, P.onFibre hist y U := by
  exact (sum_fiberwise_of_maps_to (g := hist)
    (s := univ) (t := univ.image hist)
    (fun w hw => mem_image_of_mem hist hw) (fun w => P.mass w * U w)).symm

end Law

/-- A multiplier known from the history, with no assumptions about its sign. -/
def Known (hist : Ω → H) (W : Ω → ℝ) : Prop :=
  ∀ u w, hist u = hist w → W u = W w

variable {P : Law Ω} {hist : Ω → H} {X W : Ω → ℝ} {μ q : ℝ}

theorem Known.pull (hw : Known hist W) (P : Law Ω) (u : Ω) (U : Ω → ℝ) :
    P.onFibre hist (hist u) (fun w => W w * U w) =
      W u * P.onFibre hist (hist u) U := by
  unfold Law.onFibre
  rw [mul_sum]
  apply sum_congr rfl
  intro w h
  dsimp only
  rw [hw w u (mem_filter.mp h).2, mul_left_comm]

theorem Known.mass (hw : Known hist W) (P : Law Ω) (u : Ω) :
    P.onFibre hist (hist u) W = W u * P.onFibre hist (hist u) (fun _ => 1) := by
  simpa only [mul_one] using hw.pull P u (fun _ => 1)

/-- Conditional mean and a bound on the conditional raw second moment. -/
structure Moments (P : Law Ω) (hist : Ω → H) (X : Ω → ℝ) (μ q : ℝ) : Prop where
  first : ∀ y, P.onFibre hist y X = μ * P.onFibre hist y (fun _ => 1)
  second : ∀ y, P.onFibre hist y (fun w => X w ^ 2) ≤
    q * P.onFibre hist y (fun _ => 1)

namespace Moments

theorem weighted (m : Moments P hist X μ q) (hw : Known hist W) :
    P.E (fun w => W w * X w) = μ * P.E W := by
  rw [P.partition hist, P.partition hist W, mul_sum]
  apply sum_congr rfl
  intro y hy
  obtain ⟨u, _, rfl⟩ := mem_image.mp hy
  rw [hw.pull, hw.mass, m.first, mul_left_comm]

theorem weightedSq (m : Moments P hist X μ q) (hw : Known hist W)
    (h0 : ∀ w, 0 ≤ W w) :
    P.E (fun w => W w * X w ^ 2) ≤ q * P.E W := by
  rw [P.partition hist, P.partition hist W, mul_sum]
  apply sum_le_sum
  intro y hy
  obtain ⟨u, _, rfl⟩ := mem_image.mp hy
  rw [hw.pull, hw.mass, mul_left_comm q]
  exact mul_le_mul_of_nonneg_left (m.second _) (h0 _)

theorem orthogonal (m : Moments P hist X μ q) (hw : Known hist W) :
    P.E (fun w => W w * (X w - μ)) = 0 := by
  have h : (fun w => W w * (X w - μ)) = (fun w => W w * X w - μ * W w) :=
    funext fun _ => by ring
  rw [h, P.sub, m.weighted hw, P.scale, sub_self]

theorem centeredSq (m : Moments P hist X μ q) (hw : Known hist W)
    (h0 : ∀ w, 0 ≤ W w) :
    P.E (fun w => W w * (X w - μ) ^ 2) ≤ (q - μ ^ 2) * P.E W := by
  have h : (fun w => W w * (X w - μ) ^ 2) =
      (fun w => W w * X w ^ 2 - (2 * μ) * (W w * X w) + μ ^ 2 * W w) :=
    funext fun _ => by ring
  rw [h, P.add, P.sub, P.scale, m.weighted hw, P.scale]
  linarith only [m.weightedSq hw h0]

theorem variance_nonneg (m : Moments P hist X μ q) : 0 ≤ q - μ ^ 2 := by
  have h := m.centeredSq (W := fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one)
  rw [P.const, mul_one] at h
  exact le_trans (P.lower fun w => by simpa only [one_mul] using sq_nonneg (X w - μ)) h

end Moments

/-! ## From independence of atoms to conditional moments -/

/-- Independence of the next score and the observed history. -/
def Fresh (P : Law Ω) (hist : Ω → H) (X : Ω → ℝ) : Prop :=
  ∀ y z, P.onFibre hist y (fun w => if X w = z then 1 else 0) =
    P.E (fun w => if X w = z then 1 else 0) * P.onFibre hist y (fun _ => 1)

private theorem by_atoms (P : Law Ω) (X : Ω → ℝ) (s : Finset Ω) (g : ℝ → ℝ) :
    (∑ w ∈ s, P.mass w * g (X w)) =
      ∑ z ∈ univ.image X, g z * ∑ w ∈ s, P.mass w * (if X w = z then 1 else 0) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp [mul_ite, mem_image_of_mem X (mem_univ w), mul_comm]

theorem Fresh.integrate (h : Fresh P hist X) (y : H) (g : ℝ → ℝ) :
    P.onFibre hist y (fun w => g (X w)) =
      P.E (fun w => g (X w)) * P.onFibre hist y (fun _ => 1) := by
  unfold Law.onFibre Law.E
  rw [by_atoms P X _ g, by_atoms P X univ g, sum_mul]
  apply sum_congr rfl
  intro z _
  rw [mul_assoc]
  exact congrArg (fun a => g z * a) (h y z)

theorem Fresh.moments (h : Fresh P hist X) (hmean : P.E X = μ)
    (hsq : P.E (fun w => X w ^ 2) ≤ q) : Moments P hist X μ q where
  first y := by
    rw [← hmean]
    exact h.integrate y (fun x => x)
  second y := by
    rw [h.integrate y (fun x => x ^ 2)]
    apply mul_le_mul_of_nonneg_right hsq
    exact sum_nonneg fun w _ => mul_nonneg (P.nonneg w) zero_le_one

/-! ## Predictable selection

At clock j the policy can consult the first j scores and the running
state. It cannot see score j. A skipped draw leaves both fields unchanged.
-/

abbrev Scores (Ω : Type*) := ℕ → Ω → ℝ

def history (X : Scores Ω) (j : ℕ) (w : Ω) (i : Fin j) : ℝ := X i w

structure State where
  total : ℝ
  count : ℕ

abbrev Policy := ∀ j : ℕ, (Fin j → ℝ) → State → Bool

variable (X : Scores Ω) (b : Policy)

def run : ℕ → Ω → State
  | 0, _ => ⟨0, 0⟩
  | j + 1, w =>
      let s := run j w
      if b j (history X j w) s then ⟨s.total + X j w, s.count + 1⟩ else s

def keep (j : ℕ) (w : Ω) : ℝ :=
  if b j (history X j w) (run X b j w) then 1 else 0

def A (j : ℕ) (w : Ω) : ℝ := (run X b j w).total

def T (j : ℕ) (w : Ω) : ℝ := (run X b j w).count

def Z (μ : ℝ) (j : ℕ) (w : Ω) : ℝ := A X b j w - μ * T X b j w

theorem run_known (j : ℕ) (u w : Ω) (h : history X j u = history X j w) :
    run X b j u = run X b j w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp : history X j u = history X j w :=
      funext fun i => congrFun h i.castSucc
    have hx : X j u = X j w := congrFun h (Fin.last j)
    simp only [run, ih hp, hp, hx]

theorem keep_known (j : ℕ) : Known (history X j) (keep X b j) := by
  intro u w h
  simp only [keep, h, run_known X b j u w h]

theorem cross_known (μ : ℝ) (j : ℕ) :
    Known (history X j) (fun w => 2 * keep X b j w * Z X b μ j w) := by
  intro u w h
  simp only [Z, A, T, keep_known X b j u w h, run_known X b j u w h]

theorem T_succ (j : ℕ) :
    T X b (j+1) = fun w => T X b j w + keep X b j w := by
  funext w
  simp only [T, run, keep]
  split <;> simp

theorem Z_succ (μ : ℝ) (j : ℕ) :
    Z X b μ (j+1) = fun w => Z X b μ j w + keep X b j w * (X j w - μ) := by
  funext w
  rw [Z, T_succ]
  simp only [Z, A, run, keep]
  split <;> ring

theorem Z_sq_succ (μ : ℝ) (j : ℕ) :
    (fun w => Z X b μ (j+1) w ^ 2) = fun w =>
      Z X b μ j w ^ 2 + (2 * keep X b j w * Z X b μ j w) * (X j w - μ) +
        keep X b j w * (X j w - μ) ^ 2 := by
  funext w
  simp only [Z_succ, keep]
  split <;> ring

def Regular (P : Law Ω) (X : Scores Ω) (n : ℕ) (μ q : ℝ) : Prop :=
  ∀ j < n, Moments P (history X j) (X j) μ q

variable {X : Scores Ω} {n : ℕ}

/-- The centred estimate retains the actual expected number of draws. -/
theorem selection_centered (h : Regular P X n μ q) :
    P.E (Z X b μ n) = 0 ∧
    P.E (fun w => Z X b μ n w ^ 2) ≤ (q - μ ^ 2) * P.E (T X b n) := by
  induction n with
  | zero =>
    unfold Z A T
    simp [run, P.const]
  | succ j ih =>
    obtain ⟨hm, hs⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have m := h j (Nat.lt_succ_self j)
    have hk := keep_known X b j
    constructor
    · rw [Z_succ, P.add, hm, m.orthogonal hk, add_zero]
    · rw [Z_sq_succ, P.add, P.add, m.orthogonal (cross_known X b μ j), add_zero,
        T_succ, P.add, mul_add]
      exact add_le_add hs (m.centeredSq hk (fun w => by unfold keep; split <;> norm_num))

theorem selection_mean (h : Regular P X n μ q) :
    P.E (A X b n) = μ * P.E (T X b n) := by
  have hm := (selection_centered b h).1
  unfold Z at hm
  rw [P.sub, P.scale, sub_eq_zero] at hm
  exact hm

theorem count_le (X : Scores Ω) (n : ℕ) (w : Ω) : (run X b n w).count ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    simp only [run]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

theorem T_nonneg (X : Scores Ω) (n : ℕ) (w : Ω) : 0 ≤ T X b n w :=
  Nat.cast_nonneg _

theorem T_le (X : Scores Ω) (n : ℕ) (w : Ω) : T X b n w ≤ (n : ℝ) :=
  Nat.cast_le.mpr (count_le b X n w)

theorem selection_square (h : Regular P X n μ q) :
    P.E (fun w => A X b n w ^ 2) ≤ 2 * n * q + 2 * ((n : ℝ) * μ) ^ 2 := by
  have hz : P.E (fun w => Z X b μ n w ^ 2) ≤ (n : ℝ) * q := by
    by_cases hn : n = 0
    · subst n
      simp [Z, A, T, run, P.const]
    have hv := (h 0 (Nat.pos_of_ne_zero hn)).variance_nonneg
    calc
      _ ≤ (q - μ ^ 2) * P.E (T X b n) := (selection_centered b h).2
      _ ≤ (q - μ ^ 2) * n := mul_le_mul_of_nonneg_left (P.upper (T_le b X n)) hv
      _ ≤ (n : ℝ) * q := by
        rw [mul_comm (n : ℝ)]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg μ)) (Nat.cast_nonneg _)
  calc
    _ ≤ P.E (fun w => 2 * Z X b μ n w ^ 2 + 2 * ((n : ℝ) * μ) ^ 2) := by
      apply P.mono
      intro w
      have ht := mul_le_mul_of_nonneg_right
        (pow_le_pow_left (T_nonneg b X n w) (T_le b X n w) 2) (sq_nonneg μ)
      unfold Z
      linarith only [ht, sq_nonneg (A X b n w - 2 * μ * T X b n w)]
    _ ≤ _ := by
      rw [P.add, P.scale, P.const]
      linarith only [hz]

/-! ## Stop at the first absolute sum of at least one -/

def threshold : Policy := fun _ _ s => decide (|s.total| < 1)

/-- A skipped draw certifies a hit. Once hit, the same state is retained. -/
theorem early_hit (X : Scores Ω) (n : ℕ) (w : Ω)
    (h : (run X threshold n w).count < n) : 1 ≤ |A X threshold n w| := by
  unfold A
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ j ih =>
    simp only [run, threshold, decide_eq_true_eq] at h ⊢
    split
    · rename_i ha
      rw [if_pos ha] at h
      exact False.elim (ha.not_le (ih (Nat.lt_of_succ_lt_succ h)))
    · rename_i ha
      exact le_of_not_gt ha

theorem overshoot (hb : ∀ j < n, ∀ w, |X j w| ≤ 1) (w : Ω) :
    |A X threshold n w| ≤ 2 := by
  unfold A
  induction n with
  | zero => simp [run]
  | succ j ih =>
    simp only [run, threshold, decide_eq_true_eq]
    split
    · rename_i ha
      exact (abs_add _ _).trans (by linarith only [ha, hb j (Nat.lt_succ_self j) w])
    · exact ih (fun i hi => hb i (Nat.lt_succ_of_lt hi))

def early (X : Scores Ω) (n : ℕ) (w : Ω) : ℝ :=
  if (run X threshold n w).count < n then 1 else 0

theorem early_probability (P : Law Ω) (X : Scores Ω) (n : ℕ) :
    P.E (early X n) ≤ P.E (fun w => A X threshold n w ^ 2) := by
  apply P.mono
  intro w
  unfold early
  split
  · rename_i h
    have h2 := pow_le_pow_left zero_le_one (early_hit X n w h) 2
    simpa only [one_pow, sq_abs] using h2
  · exact sq_nonneg _

/-- Acceptance probability of a fresh run followed by a count/n coin. -/
def p (P : Law Ω) (X : Scores Ω) (n : ℕ) : ℝ := P.E (T X threshold n) / n

theorem count_coin (P : Law Ω) (X : Scores Ω) (hn : 0 < n) :
    (∀ w, 0 ≤ T X threshold n w / n ∧ T X threshold n w / n ≤ 1) ∧
    P.E (fun w => T X threshold n w / n) = p P X n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro w
    exact ⟨div_nonneg (T_nonneg threshold X n w) hn'.le,
      (div_le_iff hn').mpr (by rw [one_mul]; exact T_le threshold X n w)⟩
  · simpa only [p, div_eq_mul_inv, mul_comm] using P.scale (n : ℝ)⁻¹ (T X threshold n)

theorem p_bounds (P : Law Ω) (X : Scores Ω) (hn : 0 < n) :
    1 - P.E (early X n) ≤ p P X n ∧ p P X n ≤ 1 := by
  have hc := count_coin P X hn
  rw [← hc.2]
  refine ⟨?_, P.upper fun w => (hc.1 w).2⟩
  rw [← P.const 1, ← P.sub]
  apply P.mono
  intro w
  unfold early
  split
  · rw [sub_self]
    exact (hc.1 w).1
  · rename_i h
    have he := le_antisymm (count_le threshold X n w) (le_of_not_gt h)
    rw [T, he, sub_zero, div_self (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne']

/-- The constants of the text in fact give 3/32, strictly below 1/4. -/
theorem small_square (h : Regular P X n μ q) (hq : (n : ℝ) * q ≤ 1/32)
    (hm : |(n : ℝ) * μ| ≤ 1/8) :
    P.E (fun w => A X threshold n w ^ 2) ≤ 3/32 := by
  have hs := pow_le_pow_left (abs_nonneg _) hm 2
  rw [sq_abs] at hs
  linarith only [selection_square threshold h, hq, hs]

theorem plentiful (h : Regular P X n μ q) (hn : 0 < n) (hq : (n : ℝ) * q ≤ 1/32)
    (hm : |(n : ℝ) * μ| ≤ 1/8) :
    P.E (early X n) < 1/4 ∧ 29/32 ≤ p P X n ∧ p P X n ≤ 1 := by
  have he := (early_probability P X n).trans (small_square h hq hm)
  have hp := p_bounds P X hn
  exact ⟨by linarith only [he], by linarith only [he, hp.1], hp.2⟩

/-! ## A genuine joint law for the two output coins

The first bit is independent of the stopped path. The second bit gives
a sign of conditional mean s/2 on acceptance and zero on rejection.
-/

def bit (r : ℝ) (c : Bool) : ℝ := if c then r else 1 - r

def plus (s : ℝ) (c : Bool) : ℝ := if c then (1 + s/2)/2 else 1/2

def output (t : Ω × Bool × Bool) : ℝ := if t.2.2 then 1 else -1

theorem output_sign (t : Ω × Bool × Bool) : |output t| = 1 := by
  unfold output
  split <;> norm_num

theorem bit_nonneg {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (c : Bool) : 0 ≤ bit r c := by
  cases c
  · exact sub_nonneg.mpr hr.2
  · exact hr.1

theorem plus_range {s : ℝ} (hs : |s| ≤ 2) (c : Bool) :
    0 ≤ plus s c ∧ plus s c ≤ 1 := by
  cases c
  · norm_num [plus]
  · obtain ⟨hl, hu⟩ := abs_le.mp hs
    simp only [plus, if_true]
    constructor <;> linarith

theorem bit_sum (r : ℝ) : ∑ c, bit r c = 1 := by
  simp [Fintype.sum_bool, bit]

theorem conditional_mean (s : ℝ) (c : Bool) :
    (∑ z : Bool, bit (plus s c) z * (if z then (1 : ℝ) else -1)) =
      if c then s/2 else 0 := by
  cases c <;> simp [Fintype.sum_bool, bit, plus] <;> ring

def signLaw (P : Law Ω) (S : Ω → ℝ) (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1)
    (hs : ∀ w, |S w| ≤ 2) : Law (Ω × Bool × Bool) where
  mass t := P.mass t.1 * (bit r t.2.1 * bit (plus (S t.1) t.2.1) t.2.2)
  nonneg t := mul_nonneg (P.nonneg t.1) (mul_nonneg (bit_nonneg hr t.2.1)
    (bit_nonneg (plus_range (hs t.1) t.2.1) t.2.2))
  total := by
    simp only [Fintype.sum_prod_type, ← mul_sum, bit_sum, mul_one, P.total]

variable {S : Ω → ℝ} {r : ℝ}

theorem signLaw_accept (hr : 0 ≤ r ∧ r ≤ 1) (hs : ∀ w, |S w| ≤ 2)
    (P : Law Ω) (w : Ω) (c : Bool) :
    (∑ z, (signLaw P S r hr hs).mass (w,c,z)) = P.mass w * bit r c := by
  simp only [signLaw, ← mul_sum, bit_sum, mul_one]

theorem signLaw_mean (hr : 0 ≤ r ∧ r ≤ 1) (hs : ∀ w, |S w| ≤ 2) (P : Law Ω) :
    (signLaw P S r hr hs).E output = r / 2 * P.E S := by
  unfold Law.E
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro w _
  simp only [Fintype.sum_prod_type, signLaw, output, mul_assoc, ← mul_sum, conditional_mean]
  simp [Fintype.sum_bool, bit]
  ring

theorem sign_probability (Q : Law (Ω × Bool × Bool)) :
    Q.E (fun t => if t.2.2 then 1 else 0) = (1 + Q.E output) / 2 := by
  have he : (fun t : Ω × Bool × Bool => if t.2.2 then (1 : ℝ) else 0) =
      (fun t => (1/2 : ℝ) * (1 + output t)) := by
    funext t
    unfold output
    split <;> norm_num
  rw [he, Q.scale, Q.add, Q.const]
  ring

def correction (p : ℝ) : ℝ := 1 / (2 * p)

theorem correction_range {p : ℝ} (hl : 3/4 ≤ p) (hu : p ≤ 1) :
    1/2 ≤ correction p ∧ correction p ≤ 2/3 := by
  have hd : 0 < 2 * p := by linarith
  rw [correction, le_div_iff hd, div_le_iff hd]
  constructor <;> linarith

theorem recalibrated (h : Regular P X n μ q) (hn : 0 < n) (hp : 3/4 ≤ p P X n)
    (hr : 0 ≤ correction (p P X n) ∧ correction (p P X n) ≤ 1)
    (hs : ∀ w, |A X threshold n w| ≤ 2) :
    (signLaw P (A X threshold n) (correction (p P X n)) hr hs).E output =
      (n : ℝ) * μ / 4 := by
  have hp' : 0 < p P X n := by linarith
  have ht : p P X n * n = P.E (T X threshold n) :=
    div_mul_cancel₀ _ (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne'
  rw [signLaw_mean, selection_mean threshold h, ← ht, correction]
  field_simp [hp'.ne']
  ring

/-! ## Complete statements, including the substitution from (6) -/

/-- All fields refer to the same stopped process. The law in the last
field is explicit, including the marginal of the independent bit. -/
structure StoppedResult (P : Law Ω) (X : Scores Ω) (n : ℕ) (μ q target : ℝ) : Prop where
  bound : ∀ w, |A X threshold n w| ≤ 2
  mean : P.E (A X threshold n) = μ * P.E (T X threshold n)
  square : P.E (fun w => A X threshold n w ^ 2) ≤
    2 * n * q + 2 * ((n : ℝ) * μ) ^ 2
  small : P.E (fun w => A X threshold n w ^ 2) < 1/4
  rare : P.E (early X n) < 1/4
  rate : 3/4 ≤ p P X n ∧ p P X n ≤ 1
  coin : (∀ w, 0 ≤ T X threshold n w / n ∧ T X threshold n w / n ≤ 1) ∧
    P.E (fun w => T X threshold n w / n) = p P X n
  valid : 0 ≤ correction (p P X n) ∧ correction (p P X n) ≤ 1
  exact_sign : (signLaw P (A X threshold n) (correction (p P X n)) valid bound).E
    output = target

theorem stopped (h : Regular P X n μ q) (hn : 0 < n) (hb : ∀ j < n, ∀ w, |X j w| ≤ 1)
    (hq : (n : ℝ) * q ≤ 1/32) (hm : |(n : ℝ) * μ| ≤ 1/8) :
    StoppedResult P X n μ q ((n : ℝ) * μ / 4) := by
  obtain ⟨he, hl, hu⟩ := plentiful h hn hq hm
  have hp : 3/4 ≤ p P X n := by linarith only [hl]
  obtain ⟨lo, hi⟩ := correction_range hp hu
  have hr : 0 ≤ correction (p P X n) ∧ correction (p P X n) ≤ 1 :=
    ⟨by linarith only [lo], by linarith only [hi]⟩
  exact {
    bound := overshoot hb
    mean := selection_mean threshold h
    square := selection_square threshold h
    small := by linarith only [small_square h hq hm]
    rare := he
    rate := ⟨hp, hu⟩
    coin := count_coin P X hn
    valid := hr
    exact_sign := recalibrated h hn hp hr (overshoot hb)
  }

variable {v f : ℝ}

/-- The drift term in the book is independent of which sign f takes. -/
theorem one_block_square (h : Regular P X n (v / 4 * f) q) (hf : |f| = 1) :
    P.E (fun w => A X threshold n w ^ 2) ≤
      2 * n * q + 2 * ((n : ℝ) * v / 4) ^ 2 := by
  have he : ((n : ℝ) * (v / 4 * f)) ^ 2 = ((n : ℝ) * v / 4) ^ 2 := by
    rw [← mul_assoc, mul_pow _ f, ← sq_abs f, hf, one_pow, mul_one]
    ring
  simpa only [he] using selection_square threshold h

/-- The formula in the book. A positive horizon suffices. -/
theorem one_block (h : Regular P X n (v / 4 * f) q) (hn : 0 < n)
    (hb : ∀ j < n, ∀ w, |X j w| ≤ 1) (hq : (n : ℝ) * q ≤ 1/32)
    (hv : 0 ≤ v) (hnv : (n : ℝ) * v ≤ 1/2) (hf : |f| = 1) :
    StoppedResult P X n (v / 4 * f) q ((n : ℝ) * v / 16 * f) := by
  have hm : |(n : ℝ) * (v / 4 * f)| ≤ 1/8 := by
    rw [abs_mul, abs_mul, hf, mul_one, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (div_nonneg hv (by norm_num : (0 : ℝ) ≤ 4))]
    linarith only [hnv]
  rw [show (n : ℝ) * v / 16 * f = n * (v / 4 * f) / 4 by ring]
  exact stopped h hn hb hq hm

/-- Sufficient conditions phrased solely in terms of fresh draws and
their unconditional moments. The marginal laws may vary with time. -/
theorem one_block_fresh (hi : ∀ j < n, Fresh P (history X j) (X j))
    (hm : ∀ j < n, P.E (X j) = v / 4 * f)
    (hs : ∀ j < n, P.E (fun w => X j w ^ 2) ≤ q)
    (hn : 0 < n) (hb : ∀ j < n, ∀ w, |X j w| ≤ 1) (hq : (n : ℝ) * q ≤ 1/32)
    (hv : 0 ≤ v) (hnv : (n : ℝ) * v ≤ 1/2) (hf : |f| = 1) :
    StoppedResult P X n (v / 4 * f) q ((n : ℝ) * v / 16 * f) :=
  one_block (fun j hj => (hi j hj).moments (hm j hj) (hs j hj)) hn hb hq hv hnv hf

/-! ## Failure with identical one-dimensional marginals -/

namespace Repeated

def law : Law Bool where
  mass w := if w then 1/64 else 63/64
  nonneg w := by cases w <;> norm_num
  total := by norm_num [Fintype.sum_bool]

def scores : Scores Bool := fun _ w => if w then 1 else 0

/-- One Bernoulli observation copied at every time, with v = 1/16 and f = 1. -/
theorem counterexample :
    (∀ j w, |scores j w| ≤ 1) ∧
    (∀ j, law.E (scores j) = 1/64 ∧ law.E (fun w => scores j w ^ 2) = 1/64) ∧
    (2 : ℝ) * (1/64) ≤ 1/32 ∧ (2 : ℝ) * (1/16) ≤ 1/2 ∧
    law.E (A scores threshold 2) = 1/64 ∧
    law.E (T scores threshold 2) = 127/64 ∧
    law.E (A scores threshold 2) ≠ (1/64) * law.E (T scores threshold 2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_⟩
  · intro j w
    cases w <;> norm_num [scores]
  · intro j
    norm_num [Law.E, law, scores, Fintype.sum_bool]
  · norm_num [Law.E, law, Fintype.sum_bool, A, T, run, threshold, scores, decide_eq_true_eq]

theorem not_regular : ¬ Regular law scores 2 (1/64) (1/64) := by
  intro h
  obtain ⟨_, _, _, _, _, _, hne⟩ := counterexample
  exact hne (selection_mean threshold h)

end Repeated

/-! ## A repeated score can even reverse the output bias -/

/-- On a constant path with m steps to the boundary, every horizon at
least m has the same final state. No expansion of a long run is needed. -/
theorem constant_path {w : Ω} {a : ℝ} {m : ℕ} (hx : ∀ j, X j w = a)
    (ha : (m : ℝ) * |a| = 1) (hn : m ≤ n) :
    run X threshold n w = ⟨m * a, m⟩ := by
  have hpos : 0 < |a| := by
    by_contra h
    rw [le_antisymm (le_of_not_gt h) (abs_nonneg a), mul_zero] at ha
    exact zero_ne_one ha
  have before : ∀ k ≤ m, run X threshold k w = ⟨k * a, k⟩ := by
    intro k hk
    induction k with
    | zero => simp [run]
    | succ j ih =>
      have hj : |(j : ℝ) * a| < 1 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← ha]
        exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) hpos
      simp only [run, ih (Nat.le_of_succ_le hk), threshold, decide_eq_true_eq, hj,
        if_true, hx, Nat.cast_succ, add_mul, one_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact before m le_rfl
  | succ j ih =>
    have hit : ¬ |(m : ℝ) * a| < 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ha]
      exact lt_irrefl _
    rw [Nat.add_succ]
    simp only [run, ih, threshold, decide_eq_true_eq, hit, if_false]

namespace Reversal

def law : Law Bool where
  mass w := if w then 7/16 else 9/16
  nonneg w := by cases w <;> norm_num
  total := by norm_num [Fintype.sum_bool]

def scores : Scores Bool := fun _ w => if w then 1/128 else -(1/192)

theorem paths :
    run scores threshold 256 true = ⟨1, 128⟩ ∧
    run scores threshold 256 false = ⟨-1, 192⟩ := by
  constructor
  · have he := constant_path (X := scores) (w := true) (m := 128) (n := 256)
      (a := 1/128) (fun _ => rfl) (by norm_num [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/128)])
      (by norm_num)
    norm_num at he
    exact he
  · have he := constant_path (X := scores) (w := false) (m := 192) (n := 256)
      (a := -(1/192)) (fun _ => rfl) (by norm_num [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/192)])
      (by norm_num)
    norm_num at he
    exact he

/-- All the marginal hypotheses with v = 1/512, f = 1 and n = 256.
The expected stopped sum has the opposite sign from the one-step mean. -/
theorem reversal :
    (∀ j w, |scores j w| ≤ 1) ∧
    (∀ j, law.E (scores j) = 1/2048 ∧
      law.E (fun w => scores j w ^ 2) = 11/262144) ∧
    (256 : ℝ) * (11/262144) ≤ 1/32 ∧ (256 : ℝ) * (1/512) ≤ 1/2 ∧
    law.E (A scores threshold 256) = -(1/8) ∧
    law.E (T scores threshold 256) = 164 ∧
    law.E (fun w => A scores threshold 256 w ^ 2) = 1 ∧
    law.E (early scores 256) = 1 ∧
    p law scores 256 = 41/64 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_⟩
  · intro j w
    cases w <;> norm_num [scores, abs_le]
  · intro j
    norm_num [Law.E, law, scores, Fintype.sum_bool]
  · norm_num [Law.E, law, Fintype.sum_bool, A, T, early, p, paths.1, paths.2]

/-- Even a valid independent reciprocal coin gives the wrong sign when
the conditional mean hypothesis is dropped. The intended mean is 1/32. -/
theorem wrong_sign :
    ∃ (hr : 0 ≤ correction (p law scores 256) ∧ correction (p law scores 256) ≤ 1)
      (hs : ∀ w, |A scores threshold 256 w| ≤ 2),
      (signLaw law (A scores threshold 256) (correction (p law scores 256)) hr hs).E
        output = -(2/41) ∧
      -(2/41 : ℝ) < 0 ∧ (256 : ℝ) * (1/512) / 16 * 1 = 1/32 := by
  obtain ⟨hb, _, _, _, he, _, _, _, hp⟩ := reversal
  refine ⟨by rw [hp]; norm_num [correction], overshoot (fun j _ => hb j), ?_⟩
  rw [signLaw_mean, hp, he]
  norm_num [correction]

end Reversal

#print axioms Fresh.moments
#print axioms Moments.orthogonal
#print axioms selection_centered
#print axioms selection_mean
#print axioms selection_square
#print axioms plentiful
#print axioms output_sign
#print axioms conditional_mean
#print axioms signLaw_accept
#print axioms signLaw_mean
#print axioms sign_probability
#print axioms recalibrated
#print axioms stopped
#print axioms one_block_square
#print axioms one_block
#print axioms one_block_fresh
#print axioms Repeated.counterexample
#print axioms Repeated.not_regular
#print axioms Reversal.reversal
#print axioms Reversal.wrong_sign

end FCSum
