import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin
import Mathlib.Tactic.Ring

/-!
# The binary suffix count in Section 5 of *When is the last answer enough?*

Equation (8) defines a real-valued function by recursion on a word of
(question, answer) pairs. Questions may differ at every position. The arguments
are masses, not odds. Only the final conversion in (10) needs division.
-/

namespace LastCount
noncomputable section

/-- Accuracy of a complementary bit. Both fair and perfect questions are allowed. -/
structure Bit where
  p : ℝ
  q_nonneg : 0 ≤ 1 - p
  ordered : 1 - p ≤ p

def Bit.q (b : Bit) : ℝ := 1 - b.p

theorem Bit.p_nonneg (b : Bit) : 0 ≤ b.p :=
  b.q_nonneg.trans b.ordered

abbrev BitStep := Bit × Bool

/-- First-column recursion. The head is the earliest question. -/
def R : List BitStep → ℝ → ℝ → ℝ
  | [], x, y => max (x - y) 0
  | (b, false) :: z, x, y =>
      if x ≤ y then 0 else R z (x * b.q) (y * b.p)
  | (b, true) :: z, x, y =>
      if x ≤ y then 0 else R z (x * b.p) (y * b.q) - R z (y * b.p) (x * b.q)

variable {x y u v : ℝ}

theorem R_nil (x y : ℝ) : R [] x y = max (x - y) 0 := rfl

theorem R_zero (z : List BitStep) (h : x ≤ y) : R z x y = 0 := by
  cases z with
  | nil => exact max_eq_right (sub_nonpos.mpr h)
  | cons a z =>
    obtain ⟨b,t⟩ := a
    cases t <;> simp only [R, if_pos h]

/-- A zero can be pushed through the cutoff since xq ≤ yp whenever 0 ≤ y and x ≤ y. -/
theorem R_cons_zero (b : Bit) (z : List BitStep) (hy : 0 ≤ y) :
    R ((b, false) :: z) x y = R z (x * b.q) (y * b.p) := by
  rw [R]
  split
  · next h => exact (R_zero z (mul_le_mul h b.ordered b.q_nonneg hy)).symm
  · rfl

/-- At a tie the two recursive calls for a one cancel exactly. -/
theorem R_cons_one (b : Bit) (z : List BitStep) (h : y ≤ x) :
    R ((b, true) :: z) x y =
      R z (x * b.p) (y * b.q) - R z (y * b.p) (x * b.q) := by
  rcases h.eq_or_lt with e | lt
  · subst y
    rw [R_zero _ le_rfl, sub_self]
  · rw [R, if_neg lt.not_le]

/-- Scaling both masses by a nonnegative real scales the count by the same factor. -/
theorem R_homogeneous (z : List BitStep) (x y : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    R z (c * x) (c * y) = c * R z x y := by
  rcases hc.eq_or_lt with e | pos
  · subst c
    simp only [zero_mul, R_zero _ (le_refl (0 : ℝ))]
  induction z generalizing x y with
  | nil => rw [R, R, mul_max_of_nonneg _ _ hc, mul_zero, mul_sub]
  | cons a z ih =>
    obtain ⟨b,t⟩ := a
    cases t <;> simp only [R, mul_le_mul_left pos, mul_assoc, ih, mul_ite, mul_zero, mul_sub]

/-- Joint induction keeps the cutoff case separate from the two recursive comparisons. -/
private theorem order_induction (z : List BitStep) :
    (∀ x y, 0 ≤ R z x y) ∧
    (∀ {x y u v : ℝ}, x ≤ u → v ≤ y → R z x y ≤ R z u v) := by
  induction z with
  | nil =>
    exact ⟨fun _ _ => le_max_right _ _,
      fun hx hy => max_le_max (sub_le_sub hx hy) le_rfl⟩
  | cons a z ih =>
    obtain ⟨b,t⟩ := a
    obtain ⟨nn,mono⟩ := ih
    have nonneg : ∀ x y, 0 ≤ R ((b,t) :: z) x y := by
      intro x y
      by_cases h : x ≤ y
      · exact (R_zero _ h).symm.le
      have hyx := (lt_of_not_ge h).le
      cases t with
      | false =>
        rw [R, if_neg h]
        exact nn _ _
      | true =>
        rw [R, if_neg h]
        exact sub_nonneg.mpr (mono (mul_le_mul_of_nonneg_right hyx b.p_nonneg)
          (mul_le_mul_of_nonneg_right hyx b.q_nonneg))
    refine ⟨nonneg, ?_⟩
    intro x y u v hx hy
    by_cases h : x ≤ y
    · rw [R_zero _ h]
      exact nonneg _ _
    have h' : ¬ u ≤ v := fun e => h (hx.trans (e.trans hy))
    cases t with
    | false =>
      rw [R, if_neg h, R, if_neg h']
      exact mono (mul_le_mul_of_nonneg_right hx b.q_nonneg)
        (mul_le_mul_of_nonneg_right hy b.p_nonneg)
    | true =>
      rw [R, if_neg h, R, if_neg h']
      exact sub_le_sub
        (mono (mul_le_mul_of_nonneg_right hx b.p_nonneg)
          (mul_le_mul_of_nonneg_right hy b.q_nonneg))
        (mono (mul_le_mul_of_nonneg_right hy b.p_nonneg)
          (mul_le_mul_of_nonneg_right hx b.q_nonneg))

theorem R_nonneg (z : List BitStep) (x y : ℝ) : 0 ≤ R z x y :=
  (order_induction z).1 x y

theorem R_mono (z : List BitStep) (hx : x ≤ u) (hy : v ≤ y) :
    R z x y ≤ R z u v :=
  (order_induction z).2 hx hy

theorem R_mono_left (z : List BitStep) (y : ℝ) : Monotone (fun x => R z x y) :=
  fun _ _ hx => R_mono z hx le_rfl

theorem R_anti_right (z : List BitStep) (x : ℝ) : Antitone (fun y => R z x y) :=
  fun _ _ hy => R_mono z le_rfl hy

theorem R_subtraction_fits (b : Bit) (z : List BitStep) (h : y ≤ x) :
    R z (y * b.p) (x * b.q) ≤ R z (x * b.p) (y * b.q) :=
  R_mono z (mul_le_mul_of_nonneg_right h b.p_nonneg) (mul_le_mul_of_nonneg_right h b.q_nonneg)

/-! ## Projection onto a prefix -/

private theorem surplus_difference (a b : ℝ) :
    max (a - b) 0 - max (b - a) 0 = a - b := by
  rcases le_total a b with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]

/-- Sum over the two answers to a new *last* question. At a nonempty prefix
the induction hypothesis must apply also to the subtracted term, with its
own pair of masses. -/
theorem R_append (z : List BitStep) (b : Bit) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    R (z ++ [(b,false)]) x y + R (z ++ [(b,true)]) x y = R z x y := by
  induction z generalizing x y with
  | nil =>
    by_cases h : x ≤ y
    · rw [R_zero _ h, R_zero _ h, R_zero _ h, zero_add]
    have hyx := (lt_of_not_ge h).le
    have hchild : y * b.q ≤ x * b.p := mul_le_mul hyx b.ordered b.q_nonneg hx
    rw [List.nil_append, List.nil_append, R_cons_zero _ _ hy, R_cons_one _ _ hyx,
        R_nil, R_nil, R_nil, R_nil, max_eq_left (sub_nonneg.mpr hchild),
        max_eq_left (sub_nonneg.mpr hyx), ← add_sub_assoc, add_comm, add_sub_assoc,
        surplus_difference]
    unfold Bit.q
    ring
  | cons a z ih =>
    obtain ⟨c,t⟩ := a
    by_cases h : x ≤ y
    · rw [R_zero _ h, R_zero _ h, R_zero _ h, zero_add]
    cases t with
    | false =>
      simp only [List.cons_append, R, if_neg h]
      exact ih (mul_nonneg hx c.q_nonneg) (mul_nonneg hy c.p_nonneg)
    | true =>
      simp only [List.cons_append, R, if_neg h]
      rw [sub_add_sub_comm]
      exact congrArg₂ (· - ·)
        (ih (mul_nonneg hx c.p_nonneg) (mul_nonneg hy c.q_nonneg))
        (ih (mul_nonneg hy c.p_nonneg) (mul_nonneg hx c.q_nonneg))

/-- Marginalize over every Boolean word on an arbitrary finite continuation.
The equivalence splits off the last answer, leaving all earlier answers fixed. -/
theorem R_sum_append (z : List BitStep) {n : ℕ} (b : Fin n → Bit)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑ w : Fin n → Bool, R (z ++ List.ofFn (fun i => (b i, w i))) x y) = R z x y := by
  induction n with
  | zero => rw [Fintype.sum_unique, List.ofFn_zero, List.append_nil]
  | succ n ih =>
    calc
      _ = ∑ a : Bool × (Fin n → Bool),
          R ((z ++ List.ofFn (fun i => (b i.castSucc, a.2 i))) ++ [(b (Fin.last n), a.1)]) x y := by
        refine Fintype.sum_equiv (Equiv.piFinCastSucc n Bool) _ _ ?_
        intro w
        rw [List.ofFn_succ', List.concat_eq_append, Equiv.piFinCastSucc_apply, List.append_assoc]
        rfl
      _ = R z x y := by
        rw [Fintype.sum_prod_type_right, ← ih (fun i => b i.castSucc)]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Fintype.sum_bool, add_comm]
        exact R_append _ _ hx hy

/-- Empty-prefix case, including schedules of length zero. -/
theorem R_total {n : ℕ} (b : Fin n → Bit) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑ w : Fin n → Bool, R (List.ofFn (fun i => (b i, w i))) x y) = max (x - y) 0 := by
  simpa only [List.nil_append, R_nil] using R_sum_append [] b hx hy

/-! ## Repeated probes -/

/-- Move a whole initial block of zero answers into the two masses. -/
theorem R_zeros (b : Bit) (m : ℕ) (z : List BitStep) (x : ℝ) (hy : 0 ≤ y) :
    R (List.replicate m (b,false) ++ z) x y = R z (x * b.q ^ m) (y * b.p ^ m) := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, R_cons_zero _ _ hy,
        ih _ (mul_nonneg hy b.p_nonneg)]
    simp only [pow_succ', mul_assoc]

private theorem child_balances (b : Bit) (hy : 0 ≤ y) (h : y ≤ x) :
    y * b.q ≤ x * b.p ∧ y * b.q * b.p ≤ x * b.p * b.q := by
  refine ⟨mul_le_mul h b.ordered b.q_nonneg (hy.trans h), ?_⟩
  rw [mul_right_comm y]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h b.p_nonneg) b.q_nonneg

/-- If the zero sibling has no deficit, each following one has no subtraction.
The two inequalities are preserved after updating the masses to (xp,yq). -/
theorem R_ones_high (b : Bit) (k : ℕ) (hy : 0 ≤ y) (h : y ≤ x)
    (hs : y * b.p ≤ x * b.q) :
    R (List.replicate k (b,true)) x y = x * b.p ^ k - y * b.q ^ k := by
  induction k generalizing x y with
  | zero => simp only [List.replicate_zero, R_nil, pow_zero, mul_one, max_eq_left (sub_nonneg.mpr h)]
  | succ k ih =>
    obtain ⟨h',hs'⟩ := child_balances b hy h
    rw [List.replicate_succ, R_cons_one _ _ h, R_zero _ hs, sub_zero,
        ih (y := y * b.q) (mul_nonneg hy b.q_nonneg) h' hs']
    simp only [pow_succ', mul_assoc]

/-- After one leading one the positive child is always in the high regime.
Only the reflected term can continue to have a deficit. -/
private theorem ones_succ (b : Bit) (k : ℕ) (hy : 0 ≤ y) (h : y ≤ x) :
    R (List.replicate (k+1) (b,true)) x y =
      x * b.p ^ (k+1) - y * b.q ^ (k+1) - R (List.replicate k (b,true)) (y * b.p) (x * b.q) := by
  obtain ⟨h',hs'⟩ := child_balances b hy h
  rw [List.replicate_succ, R_cons_one _ _ h,
      R_ones_high b k (y := y * b.q) (mul_nonneg hy b.q_nonneg) h' hs']
  simp only [pow_succ', mul_assoc]

private theorem reflected_bound (b : Bit) (h : y ≤ x) :
    y * b.p * b.q ≤ x * b.q * b.p := by
  rw [mul_right_comm y]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h b.q_nonneg) b.p_nonneg

/-- Audit of the interval omitted from (10). Reflection sends (x,y) to (yp,xq),
which stays in this interval. The formula is linear in the initial surplus. -/
theorem R_ones_middle (b : Bit) (hp : b.q < b.p) (k : ℕ) (hy : 0 ≤ y)
    (h : y ≤ x) (hs : x * b.q ≤ y * b.p) :
    R (List.replicate k (b,true)) x y =
      (x - y) * (b.p ^ (k+1) - b.q ^ (k+1)) / (b.p - b.q) := by
  apply (eq_div_iff (sub_ne_zero.mpr hp.ne')).mpr
  induction k generalizing x y with
  | zero =>
    simp only [List.replicate_zero, R_nil, max_eq_left (sub_nonneg.mpr h),
      Nat.zero_add, pow_one]
  | succ k ih =>
    rw [ones_succ b k hy h, sub_mul,
        ih (y := x * b.q) (mul_nonneg (hy.trans h) b.q_nonneg) hs (reflected_bound b h),
        pow_succ b.p (k+1), pow_succ b.q (k+1)]
    ring

/-- Odds. All identities using this ratio require a positive error probability. -/
def Bit.d (b : Bit) : ℝ := b.p / b.q

theorem Bit.d_mul_q (b : Bit) (hq : 0 < b.q) : b.d * b.q = b.p :=
  div_mul_cancel₀ _ hq.ne'

theorem Bit.one_le_d (b : Bit) (hq : 0 < b.q) : 1 ≤ b.d :=
  (one_le_div hq).mpr b.ordered

/-- The odds form of the zero block is valid for every remaining suffix. -/
theorem R_zeros_odds (b : Bit) (hq : 0 < b.q) (m : ℕ) (z : List BitStep)
    (x : ℝ) (hy : 0 ≤ y) :
    R (List.replicate m (b,false) ++ z) x y = b.q ^ m * R z x (b.d ^ m * y) := by
  rw [R_zeros _ _ _ _ hy, ← R_homogeneous z _ _ (pow_nonneg hq.le m),
      ← mul_assoc (b.q ^ m), ← mul_pow, mul_comm b.q b.d, b.d_mul_q hq, mul_comm x, mul_comm y]

/-- All-zero term before cancelling the common factor in (9). -/
theorem R_all_zeros (b : Bit) (hq : 0 < b.q) (m : ℕ) (x : ℝ) (hy : 0 ≤ y) :
    R (List.replicate m (b,false)) x y = b.q ^ m * max (x - b.d ^ m * y) 0 := by
  simpa only [List.append_nil, R_nil] using R_zeros_odds b hq m [] x hy

private theorem threshold (b : Bit) (hq : 0 < b.q) (m : ℕ) (x y : ℝ) :
    b.d ^ (m+1) * y ≤ x ↔ b.d ^ m * y * b.p ≤ x * b.q := by
  rw [← mul_le_mul_right hq, pow_succ', mul_assoc b.d, mul_right_comm b.d, b.d_mul_q hq,
      mul_comm b.p]

private theorem factor_odds (b : Bit) (hq : 0 < b.q) (m k : ℕ) (x y : ℝ) :
    b.q ^ m * (x * b.p ^ k - b.d ^ m * y * b.q ^ k) =
      b.q ^ m * b.p ^ k * (x - b.d ^ ((m : ℤ) - (k : ℤ)) * y) := by
  have hd : 0 < b.d := zero_lt_one.trans_le (b.one_le_d hq)
  have cancel : b.d ^ ((m : ℤ) - (k : ℤ)) * b.p ^ k = b.d ^ m * b.q ^ k := by
    rw [zpow_sub₀ hd.ne', zpow_natCast, zpow_natCast, ← b.d_mul_q hq, mul_pow,
        ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero k hd.ne')]
  rw [mul_right_comm (b.d ^ m) y, ← cancel]
  ring

/-- Equation (10), with m = N - 1. The final power uses subtraction in ℤ
so that k > m gives the reciprocal power, including when m = 0. -/
theorem R_eq10 (b : Bit) (hq : 0 < b.q) (m k : ℕ) (x : ℝ) (hy : 0 ≤ y) :
    let z := List.replicate m (b,false) ++ List.replicate k (b,true)
    (x ≤ b.d ^ m * y → R z x y = 0) ∧
    (b.d ^ (m + 1) * y ≤ x →
      R z x y = b.q ^ m * b.p ^ k * (x - b.d ^ ((m : ℤ) - (k : ℤ)) * y)) := by
  dsimp only
  rw [R_zeros_odds _ hq _ _ _ hy]
  constructor
  · intro low
    rw [R_zero _ low, mul_zero]
  · intro high
    have hd : 0 < b.d := zero_lt_one.trans_le (b.one_le_d hq)
    have hy' := mul_nonneg (pow_nonneg hd.le m) hy
    have hs := (threshold b hq m x y).mp high
    rw [pow_succ', mul_assoc] at high
    have h : b.d ^ m * y ≤ x :=
      (le_mul_of_one_le_left hy' (b.one_le_d hq)).trans high
    rw [R_ones_high b k hy' h hs, factor_odds b hq m k x y]

/-- For a strict interior point and at least one trailing one, both extrapolations
from (10) fail. This tests the role of the choice of probe in the paper. -/
theorem R_eq10_gap (b : Bit) (hq : 0 < b.q) (hp : b.q < b.p) (m k : ℕ)
    (hy : 0 ≤ y) (lo : b.d ^ m * y < x) (hi : x < b.d ^ (m+1) * y) :
    let z := List.replicate m (b,false) ++ List.replicate (k+1) (b,true)
    0 < R z x y ∧
    R z x y < b.q ^ m * b.p ^ (k+1) * (x - b.d ^ ((m : ℤ) - ((k+1 : ℕ) : ℤ)) * y) := by
  have hd : 0 < b.d := zero_lt_one.trans_le (b.one_le_d hq)
  have hy' := mul_nonneg (pow_nonneg hd.le m) hy
  have hs : x * b.q < b.d ^ m * y * b.p :=
    lt_of_not_ge (fun h => hi.not_le ((threshold b hq m x y).mpr h))
  have pos : ∀ {u v : ℝ} (j : ℕ), 0 ≤ v → v < u → u * b.q ≤ v * b.p →
      0 < R (List.replicate j (b,true)) u v := by
    intro u v j hv huv hcross
    rw [R_ones_middle b hp j hv huv.le hcross]
    exact div_pos (mul_pos (sub_pos.mpr huv)
      (sub_pos.mpr (pow_lt_pow_left hp hq.le (Nat.succ_ne_zero j)))) (sub_pos.mpr hp)
  dsimp only
  rw [R_zeros_odds b hq _ _ _ hy, ← factor_odds b hq m (k+1) x y]
  refine ⟨mul_pos (pow_pos hq _) (pos _ hy' lo hs.le), ?_⟩
  rw [ones_succ b k hy' lo.le]
  apply mul_lt_mul_of_pos_left _ (pow_pos hq m)
  apply sub_lt_self
  exact pos k (mul_nonneg (hy'.trans lo.le) hq.le) hs (reflected_bound b lo.le)

/-- For every nondegenerate probe and positive second mass the open interval is
nonempty before imposing the paper's restrictions on the insertion labels. -/
theorem Bit.interior_exists (b : Bit) (hq : 0 < b.q) (hp : b.q < b.p) (m : ℕ)
    (hy : 0 < y) : ∃ x : ℝ, b.d ^ m * y < x ∧ x < b.d ^ (m+1) * y := by
  have hd : 1 < b.d := (one_lt_div hq).mpr hp
  apply exists_between
  rw [pow_succ', mul_assoc]
  exact lt_mul_of_one_lt_left (mul_pos (pow_pos (zero_lt_one.trans hd) m) hy) hd

end

#print axioms Bit.p_nonneg
#print axioms Bit.d_mul_q
#print axioms Bit.one_le_d
#print axioms R_nil
#print axioms R_zero
#print axioms R_cons_zero
#print axioms R_cons_one
#print axioms R_homogeneous
#print axioms R_nonneg
#print axioms R_mono
#print axioms R_mono_left
#print axioms R_anti_right
#print axioms R_subtraction_fits
#print axioms R_append
#print axioms R_sum_append
#print axioms R_total
#print axioms R_zeros
#print axioms R_ones_high
#print axioms R_ones_middle
#print axioms R_zeros_odds
#print axioms R_all_zeros
#print axioms R_eq10
#print axioms R_eq10_gap
#print axioms Bit.interior_exists

end LastCount
