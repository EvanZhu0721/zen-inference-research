import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite compensated tilt

The score and the event use the actual observed prefix. The terminal weights
are computed by (4) for the current sign and a whole list of later signs.
The two signs are paired only after the reader and its records have been fixed.
-/

noncomputable section
open Real Finset

namespace MVTilt

abbrev Weights := ℝ → ℝ

/-- One scale in the geometric schedule. -/
structure Scale where
  a : ℝ
  r : ℝ
  h : ℝ
  ha : 0 < a
  hr : 0 < r
  half : r ≤ 1 / 2
  four : 4 ≤ h

def sign (s : Bool) : ℝ := if s then 1 else -1

def score (a x : ℝ) : ℝ := if x = a then 1 else if x = -a then -1 else 0

theorem cosh_floor (t : ℝ) : 1 ≤ cosh t := by
  rw [cosh_eq]
  linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

namespace Scale

variable (k : Scale)

theorem hh : 0 < k.h := by linarith [k.four]

theorem hsq : 1 ≤ k.h ^ 2 := by nlinarith [k.four]

def next : Scale where
  a := k.a * (16 * k.h ^ 2)
  r := k.r / (16 * k.h ^ 2)
  h := k.h
  ha := mul_pos k.ha (by have := k.hh; positivity)
  hr := div_pos k.hr (by have := k.hh; positivity)
  half := (div_le_iff (by have := k.hh; positivity)).2 (by linarith [k.hsq, k.half])
  four := k.four

theorem grows : k.a < k.next.a := by
  change k.a < k.a * (16 * k.h ^ 2)
  exact lt_mul_of_one_lt_right k.ha (by linarith [k.hsq])

def scored (B : Weights) : Weights := fun x =>
  (1 - k.r) * B x + if |x| = k.a then k.r / 2 else 0

def Z : ℝ := 1 + k.r * (cosh (1 / k.h) - 1)

def rho : ℝ := k.r * sinh (1 / k.h) / (k.h * k.Z)

def atom (s : Bool) := -(sign s * (k.h * k.a))

/-- Equation (4), including the atom of mass rho before renormalization. -/
def compensate (s : Bool) (P : Weights) : Weights := fun x =>
  (P x * exp (sign s * score k.a x / k.h) / k.Z +
   (if x = k.atom s then k.rho else 0)) / (1 + k.rho)

/-- Start at the current scored law, then score and compensate each later pair. -/
def terminal (k : Scale) (P : Weights) (s : Bool) : List Bool → Weights
  | [] => k.compensate s P
  | t :: ts => terminal k.next (k.next.scored (k.compensate s P)) t ts

private theorem inv_range : 0 ≤ 1 / k.h ∧ 1 / k.h ≤ 1 :=
  ⟨by have := k.hh; positivity, (div_le_iff k.hh).2 (by linarith [k.four])⟩

theorem Z_ge : 1 ≤ k.Z := by
  exact le_add_of_nonneg_right (mul_nonneg k.hr.le (sub_nonneg.mpr (cosh_floor _)))

theorem Z_pos : 0 < k.Z := lt_of_lt_of_le zero_lt_one k.Z_ge

theorem rho_nonneg : 0 ≤ k.rho := by
  have hs : 0 ≤ sinh (1 / k.h) := by
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith [k.inv_range.1]))) (by norm_num)
  exact div_nonneg (mul_nonneg k.hr.le hs) (mul_pos k.hh k.Z_pos).le

/-- Bound both normalizers together. No logarithm or small-mass approximation. -/
theorem denominator : k.Z * (1 + k.rho) ≤ exp (3 * k.r / k.h ^ 2) := by
  let t := 1 / k.h
  have ht : 0 ≤ t := k.inv_range.1
  have ht' : t ≤ 1 := k.inv_range.2
  have htAbs : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
  have hp := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le htAbs)).2
  have hm := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -t) (by rwa [abs_neg]))).2
  have hc : cosh t - 1 ≤ t ^ 2 := by rw [cosh_eq]; linarith
  have hs : sinh t ≤ 2 * t := by
    rw [sinh_eq]
    nlinarith [Real.add_one_le_exp (-t)]
  calc
    k.Z * (1 + k.rho) = 1 + k.r * ((cosh t - 1) + t * sinh t) := by
      rw [rho, mul_add, mul_one, ← mul_div_assoc]
      have hz := k.Z_pos.ne'
      have hh := k.hh.ne'
      dsimp [t]
      field_simp
      unfold Z
      ring
    _ ≤ 1 + k.r * (3 * t ^ 2) := by
      gcongr
      · exact k.hr.le
      · linarith [mul_le_mul_of_nonneg_left hs ht]
    _ = 3 * k.r / k.h ^ 2 + 1 := by dsimp [t]; ring
    _ ≤ _ := Real.add_one_le_exp _

/-- A lower bound for one update, before any later signs. -/
theorem retain (P : Weights) (s : Bool) (x : ℝ) (hx : 0 ≤ P x) :
    P x * exp (sign s * score k.a x / k.h - 3 * k.r / k.h ^ 2) ≤
      k.compensate s P x := by
  have hd : 0 < 1 + k.rho := by linarith [k.rho_nonneg]
  have hc : 0 ≤ if x = k.atom s then k.rho else 0 := by
    split
    · exact k.rho_nonneg
    · exact le_rfl
  rw [exp_sub, ← mul_div_assoc]
  calc
    _ ≤ P x * exp (sign s * score k.a x / k.h) / (k.Z * (1 + k.rho)) :=
      div_le_div_of_nonneg_left (mul_nonneg hx (exp_pos _).le)
        (mul_pos k.Z_pos hd) k.denominator
    _ ≤ _ := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hc) hd.le

private theorem keep_old : exp (-(2 * k.r)) ≤ 1 - k.r := by
  rw [exp_neg, inv_eq_one_div]
  apply (div_le_iff (exp_pos _)).2
  calc
    (1 : ℝ) ≤ (1 - k.r) * (2 * k.r + 1) := by nlinarith [k.half, k.hr]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith [k.half])

/-- The entire later cost fits in the difference between two consecutive
    exponent budgets. This step uses the geometric schedule. -/
private theorem budget :
    3 * k.r / k.h ^ 2 + 2 * k.next.r + 8 * k.next.r / k.next.h ^ 2 ≤
      8 * k.r / k.h ^ 2 := by
  have hs := div_le_self (show 0 ≤ 8 * k.next.r by have := k.next.hr; positivity) k.next.hsq
  apply le_trans (add_le_add_left hs _)
  have heq : 3 * k.r / k.h ^ 2 = 48 * k.next.r := by dsimp [next]; ring
  have heq' : 8 * k.r / k.h ^ 2 = 128 * k.next.r := by dsimp [next]; ring
  rw [heq, heq']
  linarith [k.next.hr]

/-- One-draw domination for *every* continuation, on the old support. -/
theorem one_draw (P : Weights) (s : Bool) (ts : List Bool) (x : ℝ)
    (hx : |x| ≤ k.a) (hP : 0 ≤ P x) :
    P x * exp (sign s * score k.a x / k.h - 8 * k.r / k.h ^ 2) ≤
      k.terminal P s ts x := by
  induction ts generalizing k P s with
  | nil =>
    rw [terminal]
    apply le_trans _ (k.retain P s x hP)
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hP
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith [k.hr])
      (sq_nonneg _)) _
  | cons t ts ih =>
    have hg := hx.trans_lt k.grows
    have hzero : score k.next.a x = 0 := by
      have hn := (abs_eq k.next.ha.le).not.mp hg.ne
      simp [score, (not_or.mp hn).1, (not_or.mp hn).2]
    have hstep := mul_le_mul k.next.keep_old (k.retain P s x hP)
      (mul_nonneg hP (exp_pos _).le) (by linarith [k.next.half])
    have heq : k.next.scored (k.compensate s P) x =
        (1 - k.next.r) * k.compensate s P x := by simp [scored, hg.ne]
    rw [← heq] at hstep
    have hp' := le_trans (mul_nonneg (exp_pos _).le (mul_nonneg hP (exp_pos _).le)) hstep
    rw [terminal]
    apply le_trans _ (ih k.next _ t hg.le hp')
    rw [hzero, mul_zero, zero_div, zero_sub]
    apply le_trans _ (mul_le_mul_of_nonneg_right hstep (exp_pos _).le)
    rw [mul_left_comm (exp _) (P x), mul_assoc, ← exp_add, ← exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hP
    linarith [k.budget]

end Scale

/-- Finite stopped data. The coefficient is the mass of auxiliary tapes that
    give this prefix and answer when the listed observations are supplied. -/
structure Record where
  xs : List ℝ
  J : ℝ
  w : ℝ
  bounded : |J| ≤ 1
  nonneg : 0 ≤ w

def likelihood (P : Weights) : List ℝ → ℝ
  | [] => 1
  | x :: xs => P x * likelihood P xs

def sumScore (a : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => score a x + sumScore a xs

theorem likelihood_nonneg {P : Weights} (hP : ∀ x, 0 ≤ P x) (xs : List ℝ) :
    0 ≤ likelihood P xs := by
  induction xs with
  | nil => exact zero_le_one
  | cons x xs ih => exact mul_nonneg (hP x) ih

def mass (P : Weights) (ω : Record) := ω.w * likelihood P ω.xs

theorem mass_nonneg {P : Weights} (hP : ∀ x, 0 ≤ P x) (ω : Record) : 0 ≤ mass P ω :=
  mul_nonneg ω.nonneg (likelihood_nonneg hP _)

def hits (a : ℝ) (ω : Record) : Prop :=
  ω.J ≠ 0 ∧ (∃ x ∈ ω.xs, |x| = a) ∧ ∀ x ∈ ω.xs, |x| ≤ a

open scoped Classical in
def event (R : Finset Record) (a : ℝ) := R.filter (hits a)

theorem mem_event {R : Finset Record} {a : ℝ} {ω : Record} :
    ω ∈ event R a ↔ ω ∈ R ∧ hits a ω := by
  classical
  unfold event
  exact mem_filter

/-- Disjointness at different levels uses every observation in the prefix. -/
theorem event_disjoint (R : Finset Record) {a b : ℝ} (hab : a ≠ b) :
    Disjoint (event R a) (event R b) := by
  apply Finset.disjoint_left.mpr
  intro ω ha hb
  obtain ⟨_, ⟨x, hx, rfl⟩, hxa⟩ := (mem_event.mp ha).2
  obtain ⟨_, ⟨y, hy, rfl⟩, hyb⟩ := (mem_event.mp hb).2
  exact hab (le_antisymm (hyb x hx) (hxa y hy))

variable (k : Scale) (P : Weights)

/-- Stopping only enters through the prefix and its law-independent coefficient. -/
theorem stopped_likelihood (hP : ∀ x, 0 ≤ P x) (s : Bool) (ts : List Bool)
    (xs : List ℝ) (hx : ∀ x ∈ xs, |x| ≤ k.a) :
    likelihood P xs * exp (sign s * sumScore k.a xs / k.h -
      8 * k.r * xs.length / k.h ^ 2) ≤ likelihood (k.terminal P s ts) xs := by
  induction xs with
  | nil => simp [likelihood, sumScore]
  | cons x xs ih =>
    have h1 := k.one_draw P s ts x (hx x (by simp)) (hP x)
    have h2 := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hn : 0 ≤ k.terminal P s ts x := le_trans (mul_nonneg (hP x) (exp_pos _).le) h1
    rw [likelihood, likelihood, sumScore, List.length_cons, Nat.cast_add, Nat.cast_one]
    convert mul_le_mul h1 h2 (mul_nonneg (likelihood_nonneg hP _) (exp_pos _).le)
      hn using 1
    rw [mul_mul_mul_comm (P x) (exp _), ← exp_add]
    congr 2
    ring

def kernel (ω : Record) :=
  exp (-(8 * k.r * ω.xs.length / k.h ^ 2)) * cosh (sumScore k.a ω.xs / k.h)

theorem pair_bound (hP : ∀ x, 0 ≤ P x) (ts : List Bool)
    (ω : Record) (hx : ∀ x ∈ ω.xs, |x| ≤ k.a) :
    mass P ω * kernel k ω ≤
      (mass (k.terminal P true ts) ω + mass (k.terminal P false ts) ω) / 2 := by
  have hp := stopped_likelihood k P hP true ts ω.xs hx
  have hm := stopped_likelihood k P hP false ts ω.xs hx
  simp only [sign, if_true, Bool.false_eq_true, if_false, one_mul, neg_mul, neg_div] at hp hm
  unfold mass kernel
  rw [cosh_eq, ← mul_add]
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add hp hm) ω.nonneg) (by norm_num : (0 : ℝ) ≤ 2))
  rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add]
  exact le_of_eq (by ring)

def total (P : Weights) (S : Finset Record) := ∑ ω ∈ S, mass P ω

/-- A common distribution of future sign lists; the current sign is fair. -/
structure Futures where
  paths : Finset (List Bool)
  weight : List Bool → ℝ
  nonneg : ∀ ts ∈ paths, 0 ≤ weight ts
  norm : ∑ ts ∈ paths, weight ts = 1

def terminalAverage (F : Futures) (S : Finset Record) :=
  ∑ ts ∈ F.paths, F.weight ts *
    ((total (k.terminal P true ts) S + total (k.terminal P false ts) S) / 2)

/-- Equation (8) for the nonzero-answer, exact-maximum event. -/
theorem eq8 (hP : ∀ x, 0 ≤ P x) (F : Futures) (R : Finset Record) :
    ∑ ω ∈ event R k.a, mass P ω * kernel k ω ≤
      terminalAverage k P F (event R k.a) := by
  let b := ∑ ω ∈ event R k.a, mass P ω * kernel k ω
  calc
    b = ∑ ts ∈ F.paths, F.weight ts * b := by rw [← sum_mul, F.norm, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro ts hts
      apply mul_le_mul_of_nonneg_left _ (F.nonneg ts hts)
      unfold total
      rw [← sum_add_distrib, sum_div]
      exact sum_le_sum fun ω hω => pair_bound k P hP ts ω (mem_event.mp hω).2.2.2

/-! ## A single tangent, with no conditioning on a positive event mass -/

/-- Valid for either sign of the score, all real p ≥ 1 and |J| ≤ 1. -/
theorem tangent {p J z : ℝ} (hp : 1 ≤ p) (hJ : |J| ≤ 1) (hz : 0 ≤ z) (t : ℝ) :
    31 + 32 * (J * t) ≤ 64 * (exp (-(z / 32)) * cosh t) + z ^ p := by
  have hcost : z ≤ 1 + z ^ p := by
    rcases le_total z 1 with h | h
    · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hz p))
    · have := Real.rpow_le_rpow_of_exponent_le h hp
      rw [Real.rpow_one] at this
      exact this.trans (le_add_of_nonneg_left zero_le_one)
  have hscore : J * t ≤ |t| := by
    apply (le_abs_self (J * t)).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hJ
  have he : exp (J * t) ≤ exp t + exp (-t) := by
    apply (exp_le_exp.mpr hscore).trans
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (exp_pos _).le
  have htan := Real.add_one_le_exp (J * t + -(z / 32))
  rw [exp_add] at htan
  rw [cosh_eq]
  linarith [mul_le_mul_of_nonneg_right he (exp_pos (-(z / 32))).le]

def cost (R : Finset Record) (p : ℝ) :=
  ∑ ω ∈ R, mass P ω * (ω.xs.length : ℝ) ^ p

def rate := 256 * k.r / k.h ^ 2

theorem rate_pos : 0 < rate k :=
  div_pos (mul_pos (by norm_num) k.hr) (pow_pos k.hh _)

theorem record_charge {p : ℝ} (hp : 1 ≤ p) (hP : ∀ x, 0 ≤ P x) (ω : Record) :
    31 * mass P ω + 32 * (mass P ω * ω.J * sumScore k.a ω.xs) / k.h ≤
      64 * (mass P ω * kernel k ω) +
        rate k ^ p * (mass P ω * (ω.xs.length : ℝ) ^ p) := by
  have hn : 0 ≤ (ω.xs.length : ℝ) := by positivity
  have hz := mul_nonneg (rate_pos k).le hn
  have ht := tangent hp ω.bounded hz (sumScore k.a ω.xs / k.h)
  have heq : rate k * ω.xs.length / 32 = 8 * k.r * ω.xs.length / k.h ^ 2 := by
    unfold rate
    ring
  rw [heq, Real.mul_rpow (rate_pos k).le hn] at ht
  unfold kernel
  convert mul_le_mul_of_nonneg_left ht (mass_nonneg hP ω) using 1 <;> ring

/-- An unnormalized tradeoff. The moment on the right counts every record. -/
theorem charge {p : ℝ} (hp : 1 ≤ p) (hP : ∀ x, 0 ≤ P x) (F : Futures) (R : Finset Record) :
    31 * total P (event R k.a) +
      32 * (∑ ω ∈ event R k.a, mass P ω * ω.J * sumScore k.a ω.xs) / k.h ≤
    64 * terminalAverage k P F (event R k.a) + rate k ^ p * cost P R p := by
  have hm : cost P (event R k.a) p ≤ cost P R p := by
    apply sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_event.mp h).1)
    intro ω _ _
    exact mul_nonneg (mass_nonneg hP ω) (Real.rpow_nonneg (by positivity) _)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (eq8 k P hP F R) (by norm_num : (0 : ℝ) ≤ 64))
    (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg (rate_pos k).le _)))
  unfold total cost
  rw [mul_sum, mul_sum, sum_div, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun ω _ => record_charge k P hp hP ω

/-! ## Deriving the stopped score identity on a finite alphabet -/

structure LawOn (A : Finset ℝ) (Q : Weights) : Prop where
  nonneg : ∀ x, 0 ≤ Q x
  off : ∀ x, x ∉ A → Q x = 0
  norm : ∑ x ∈ A, Q x = 1

/-- The needed properties of the scored input. No centering is needed here. -/
structure ScoredOn (k : Scale) (A : Finset ℝ) (P : Weights) : Prop where
  law : LawOn A P
  inside : ∀ x ∈ A, |x| ≤ k.a
  plus : P k.a = k.r / 2
  minus : P (-k.a) = k.r / 2

/-- The mean part of (1), restricted to the current finite alphabet. -/
def Unbiased (A : Finset ℝ) (R : Finset Record) : Prop :=
  ∀ Q, LawOn A Q → ∑ ω ∈ R, mass Q ω * ω.J = ∑ x ∈ A, Q x * x

variable {A : Finset ℝ}

/-- A sum supported only on the two fresh atoms. -/
theorem sum_pair_support (H : ScoredOn k A P) (f : ℝ → ℝ)
    (hf : ∀ x, x ≠ k.a → x ≠ -k.a → f x = 0) :
    ∑ x ∈ A, f x = f k.a + f (-k.a) := by
  have ha : k.a ∈ A := by
    by_contra h
    linarith [H.law.off _ h, H.plus, k.hr]
  have hb : -k.a ∈ A := by
    by_contra h
    linarith [H.law.off _ h, H.minus, k.hr]
  have hh : k.a ≠ -k.a := by linarith [k.ha]
  have hs : ({k.a, -k.a} : Finset ℝ) ⊆ A := by simp [insert_subset_iff, ha, hb]
  rw [← sum_subset hs]
  · simp [hh]
  · intro x _ hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact hf x hx.1 hx.2

theorem pair_sum (H : ScoredOn k A P) (f : ℝ → ℝ) :
    ∑ x ∈ A, P x * score k.a x * f x = k.r / 2 * f k.a - k.r / 2 * f (-k.a) := by
  rw [sum_pair_support k P H]
  · simp [score, k.ha.ne', H.plus, H.minus, sub_eq_add_neg]
  · intro x hx hy
    simp [score, hx, hy]

def perturb (t : ℝ) : Weights := fun x => P x * (1 + t * score k.a x)

theorem perturb_law (H : ScoredOn k A P) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    LawOn A (perturb k P t) where
  nonneg x := by
    apply mul_nonneg (H.law.nonneg x)
    unfold score
    split_ifs <;> linarith [ht.1, ht.2]
  off x hx := by simp [perturb, H.law.off x hx]
  norm := by
    have hz := pair_sum k P H (fun _ => 1)
    simp only [mul_one, sub_self] at hz
    calc
      _ = ∑ x ∈ A, (P x + t * (P x * score k.a x)) := by
        apply sum_congr rfl
        intro x _
        unfold perturb
        ring
      _ = 1 := by rw [sum_add_distrib, ← mul_sum, H.law.norm, hz, mul_zero, add_zero]

theorem perturb_zero : perturb k P 0 = P := by
  funext x
  simp [perturb]

theorem draw_derivative (x : ℝ) :
    HasDerivAt (fun t => perturb k P t x) (P x * score k.a x) 0 := by
  simpa [perturb] using (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (score k.a x))).const_mul (P x))

theorem likelihood_derivative (xs : List ℝ) :
    HasDerivAt (fun t => likelihood (perturb k P t) xs)
      (likelihood P xs * sumScore k.a xs) 0 := by
  induction xs with
  | nil => simpa [likelihood, sumScore] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | cons x xs ih =>
    have hd := (draw_derivative k P x).mul ih
    rw [perturb_zero] at hd
    rw [likelihood, sumScore]
    convert hd using 1
    ring

theorem sensitivity (H : ScoredOn k A P) (R : Finset Record) (hu : Unbiased A R) :
    ∑ ω ∈ R, mass P ω * ω.J * sumScore k.a ω.xs = k.a * k.r := by
  have hout : HasDerivAt (fun t => ∑ ω ∈ R, mass (perturb k P t) ω * ω.J)
      (∑ ω ∈ R, mass P ω * ω.J * sumScore k.a ω.xs) 0 := by
    refine HasDerivAt.sum (A := fun ω t => mass (perturb k P t) ω * ω.J) ?_
    intro ω _
    unfold mass
    convert ((likelihood_derivative k P ω.xs).const_mul ω.w).mul_const ω.J using 1
    ring
  have hin : HasDerivAt (fun t => ∑ x ∈ A, perturb k P t x * x)
      (∑ x ∈ A, P x * score k.a x * x) 0 := by
    exact HasDerivAt.sum (A := fun x t => perturb k P t x * x)
      (fun x _ => (draw_derivative k P x).mul_const x)
  have heq : (fun t => ∑ ω ∈ R, mass (perturb k P t) ω * ω.J) =ᶠ[nhds (0 : ℝ)]
      (fun t => ∑ x ∈ A, perturb k P t x * x) :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
      (fun _ ht => hu _ (perturb_law k P H ht))
  rw [hout.unique (hin.congr_of_eventuallyEq heq), pair_sum k P H (fun x => x)]
  ring

private theorem likelihood_zero {x : ℝ} {xs : List ℝ} (hx : x ∈ xs) (hz : P x = 0) :
    likelihood P xs = 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · simp [likelihood, hz]
    · simp [likelihood, ih hm]

private theorem score_zero {a : ℝ} {xs : List ℝ} (hx : ∀ x ∈ xs, |x| ≠ a) (ha : 0 < a) :
    sumScore a xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hn := not_or.mp ((abs_eq ha.le).not.mp (hx x (by simp)))
    rw [sumScore, ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
    simp [score, hn.1, hn.2]

/-- Equation (7). A record with a larger observation has zero scored mass. -/
theorem eq7 (H : ScoredOn k A P) (R : Finset Record) (hu : Unbiased A R) :
    ∑ ω ∈ event R k.a, mass P ω * ω.J * sumScore k.a ω.xs = k.a * k.r := by
  apply Eq.trans _ (sensitivity k P H R hu)
  apply sum_subset (fun _ h => (mem_event.mp h).1)
  intro ω hω hout
  by_cases hj : ω.J = 0
  · simp [hj]
  by_cases hmax : ∀ x ∈ ω.xs, |x| ≤ k.a
  · have hn : ∀ x ∈ ω.xs, |x| ≠ k.a := fun x hx he =>
      hout (mem_event.mpr ⟨hω, hj, ⟨x, hx, he⟩, hmax⟩)
    rw [score_zero hn k.ha, mul_zero]
  · push_neg at hmax
    obtain ⟨x, hx, hgt⟩ := hmax
    have hz := H.law.off x (fun h => hgt.not_le (H.inside x h))
    simp [mass, likelihood_zero P hx hz]

/-! ## The terminal weights are probability laws and preserve centering -/

theorem atom_size (s : Bool) :
    k.a < |k.atom s| ∧ |k.atom s| < k.next.a := by
  have he : |k.atom s| = k.h * k.a := by
    cases s <;> simp [Scale.atom, sign, abs_of_pos (mul_pos k.hh k.ha)]
  rw [he]
  constructor
  · exact lt_mul_of_one_lt_left k.ha (by linarith [k.four])
  · change k.h * k.a < k.a * (16 * k.h ^ 2)
    rw [mul_comm k.a]
    exact mul_lt_mul_of_pos_right (by nlinarith [k.four]) k.ha

/-- The likelihood comparison in (8) fails for just the positive sign.
    Take the one-draw prefix [-a] and no future updates. -/
theorem unpaired_failure (hm : 0 < P (-k.a)) (hgap : 8 * k.r < k.h) :
    k.terminal P true [] (-k.a) <
      P (-k.a) * (exp (-(8 * k.r / k.h ^ 2)) * cosh (-(1 / k.h))) := by
  have hn : -k.a ≠ k.atom true := by
    intro he
    have hg := (atom_size k true).1
    rw [← he, abs_neg, abs_of_pos k.ha] at hg
    exact lt_irrefl _ hg
  have hs : sign true * score k.a (-k.a) / k.h = -(1 / k.h) := by
    simp [sign, score, k.ha.ne', neg_div]
  have ht : 8 * k.r / k.h ^ 2 < 1 / k.h := by
    rw [div_lt_div_iff (pow_pos k.hh _) k.hh]
    nlinarith [mul_lt_mul_of_pos_right hgap k.hh]
  have hp := mul_nonneg hm.le (exp_pos (-(1 / k.h))).le
  rw [Scale.terminal, Scale.compensate, if_neg hn, add_zero, hs]
  apply lt_of_le_of_lt ((div_le_self (div_nonneg hp k.Z_pos.le)
    (le_add_of_nonneg_right k.rho_nonneg)).trans (div_le_self hp k.Z_ge))
  apply mul_lt_mul_of_pos_left _ hm
  exact (exp_lt_exp.mpr (neg_lt_neg ht)).trans_le
    (le_mul_of_one_le_right (exp_pos _).le (cosh_floor _))

theorem atom_fresh (H : ScoredOn k A P) (s : Bool) : k.atom s ∉ A :=
  fun ha => (atom_size k s).1.not_le (H.inside _ ha)

/-- Integrate an arbitrary test function against the update (4). -/
theorem compensate_sum (H : ScoredOn k A P) (s : Bool) (g : ℝ → ℝ) :
    ∑ x ∈ insert (k.atom s) A, k.compensate s P x * g x =
    (k.rho * g (k.atom s) +
      ((∑ x ∈ A, P x * g x) +
        (k.r / 2 * (exp (sign s / k.h) - 1) * g k.a +
         k.r / 2 * (exp (-(sign s / k.h)) - 1) * g (-k.a))) / k.Z) / (1 + k.rho) := by
  let u := fun x => P x * exp (sign s * score k.a x / k.h) * g x
  have hd := atom_fresh k P H s
  have hu : ∑ x ∈ A, u x - ∑ x ∈ A, P x * g x =
      k.r / 2 * (exp (sign s / k.h) - 1) * g k.a +
      k.r / 2 * (exp (-(sign s / k.h)) - 1) * g (-k.a) := by
    rw [← sum_sub_distrib, sum_pair_support k P H]
    · simp [u, score, H.plus, H.minus, k.ha.ne', neg_div]
      ring
    · intro x hx hy
      simp [u, score, hx, hy]
  rw [← hu, add_sub_cancel, sum_insert hd, add_div, sum_div, sum_div]
  congr 1
  · simp [Scale.compensate, H.law.off _ hd, div_mul_eq_mul_div]
  · apply sum_congr rfl
    intro x hx
    have hn : x ≠ k.atom s := fun he => hd (he ▸ hx)
    simp only [Scale.compensate, if_neg hn, add_zero, u]
    ring

theorem compensate_law (H : ScoredOn k A P) (s : Bool) :
    LawOn (insert (k.atom s) A) (k.compensate s P) where
  nonneg x := le_trans (mul_nonneg (H.law.nonneg x) (exp_pos _).le)
    (k.retain P s x (H.law.nonneg x))
  off x hx := by
    rw [mem_insert, not_or] at hx
    simp [Scale.compensate, hx.1, H.law.off _ hx.2]
  norm := by
    have ht := compensate_sum k P H s (fun _ => 1)
    simp only [mul_one, H.law.norm] at ht
    have hz : 1 + (k.r / 2 * (exp (sign s / k.h) - 1) +
        k.r / 2 * (exp (-(sign s / k.h)) - 1)) = k.Z := by
      cases s <;> simp [Scale.Z, sign, cosh_eq, neg_div] <;> ring
    rw [ht, hz, div_self k.Z_pos.ne', add_comm]
    exact div_self (by linarith [k.rho_nonneg])

theorem compensate_center (H : ScoredOn k A P) (s : Bool)
    (hc : ∑ x ∈ A, P x * x = 0) :
    ∑ x ∈ insert (k.atom s) A, k.compensate s P x * x = 0 := by
  rw [compensate_sum k P H s (fun x => x), hc]
  have hh := k.hh.ne'
  have hz := k.Z_pos.ne'
  refine div_eq_zero_iff.mpr (Or.inl ?_)
  cases s <;> simp [Scale.atom, sign, Scale.rho, sinh_eq, neg_div] <;> field_simp <;> ring

/-- Add a fresh symmetric pair to a base law supported strictly inside the scale. -/
theorem scored_on (H : LawOn A P) (hi : ∀ x ∈ A, |x| < k.a) :
    ScoredOn k (insert k.a (insert (-k.a) A)) (k.scored P) ∧
    ((∑ x ∈ A, P x * x = 0) →
      ∑ x ∈ insert k.a (insert (-k.a) A), k.scored P x * x = 0) := by
  have hp : k.a ∉ A := fun h => (hi _ h).ne (abs_of_pos k.ha)
  have hm : -k.a ∉ A := fun h => (hi _ h).ne (by rw [abs_neg, abs_of_pos k.ha])
  have hab : k.a ∉ insert (-k.a) A := by
    rw [mem_insert, not_or]
    exact ⟨by linarith [k.ha], hp⟩
  have hplus : k.scored P k.a = k.r / 2 := by
    simp [Scale.scored, H.off _ hp, abs_of_pos k.ha]
  have hminus : k.scored P (-k.a) = k.r / 2 := by
    simp [Scale.scored, H.off _ hm, abs_of_pos k.ha]
  have hold : ∀ x ∈ A, k.scored P x = (1 - k.r) * P x := by
    intro x hx
    simp [Scale.scored, (hi _ hx).ne]
  constructor
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, hplus, hminus⟩
    · intro x
      apply add_nonneg (mul_nonneg (by linarith [k.half] : 0 ≤ 1 - k.r) (H.nonneg x))
      split <;> linarith [k.hr]
    · intro x hx
      simp only [mem_insert, not_or] at hx
      have he : |x| ≠ k.a := (abs_eq k.ha.le).not.mpr (not_or.mpr ⟨hx.1, hx.2.1⟩)
      simp [Scale.scored, H.off _ hx.2.2, he]
    · rw [sum_insert hab, sum_insert hm, hplus, hminus, sum_congr rfl hold, ← mul_sum, H.norm]
      ring
    · intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact (abs_of_pos k.ha).le
      · rw [abs_neg, abs_of_pos k.ha]
      · exact (hi x hx).le
  · intro hc
    have hsum : ∑ x ∈ A, k.scored P x * x = (1 - k.r) * ∑ x ∈ A, P x * x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [hold x hx, mul_assoc]
    rw [sum_insert hab, sum_insert hm, hplus, hminus, hsum, hc]
    ring

/-- Every path gives a normalized finite law, centered when the scored law is. -/
theorem terminal_law (H : ScoredOn k A P) (s : Bool) (ts : List Bool) :
    ∃ B, LawOn B (k.terminal P s ts) ∧
      ((∑ x ∈ A, P x * x = 0) → ∑ x ∈ B, k.terminal P s ts x * x = 0) := by
  induction ts generalizing k A P s with
  | nil =>
    rw [Scale.terminal]
    exact ⟨_, compensate_law k P H s, compensate_center k P H s⟩
  | cons t ts ih =>
    have hi : ∀ x ∈ insert (k.atom s) A, |x| < k.next.a := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hm
      · exact (atom_size k s).2
      · exact (H.inside _ hm).trans_lt k.grows
    obtain ⟨hs, hc⟩ := scored_on k.next _ (compensate_law k P H s) hi
    obtain ⟨B, hb, hmean⟩ := ih _ _ hs t
    rw [Scale.terminal]
    exact ⟨B, hb, fun h => hmean (hc (compensate_center k P H s h))⟩

/-! ## The actual real moment bound in (6) -/

def benchmark (ε p : ℝ) := ε * (k.a / ε) ^ p

def cheapBound (ε p : ℝ) :=
  (256 * 32 : ℝ) ^ (-p) * k.h ^ (2 * p - 1) * benchmark k ε p

theorem normalized_budget {ε : ℝ} (hε : 0 < ε) (har : k.a * k.r = 32 * ε) (p : ℝ) :
    rate k ^ p * cheapBound k ε p = ε / k.h := by
  have hp : k.h ^ (2 * p - 1) = (k.h ^ 2) ^ p / k.h := by
    rw [Real.rpow_sub k.hh, Real.rpow_one]
    congr 1
    simpa using Real.rpow_natCast_mul k.hh.le 2 p
  have hbase : rate k * ((k.h ^ 2 * (k.a / ε)) / (256 * 32)) = 1 := by
    have hh := k.hh.ne'
    unfold rate
    field_simp
    linarith only [congrArg (fun v : ℝ => v * k.h ^ 2) har]
  calc
    _ = (rate k * ((k.h ^ 2 * (k.a / ε)) / (256 * 32))) ^ p * (ε / k.h) := by
      have hu := div_nonneg k.ha.le hε.le
      have hv := mul_nonneg (sq_nonneg k.h) hu
      unfold cheapBound benchmark
      rw [hp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 256 * 32),
        Real.mul_rpow (rate_pos k).le (div_nonneg hv (by norm_num)),
        Real.div_rpow hv (by norm_num), Real.mul_rpow (sq_nonneg k.h) hu]
      ring
    _ = ε / k.h := by rw [hbase, Real.one_rpow, one_mul]

/-- With Γ = 32, the surplus survives even if the nonnegative q term is dropped. -/
theorem cheap_charge {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p)
    (har : k.a * k.r = 32 * ε) (H : ScoredOn k A P)
    (R : Finset Record) (hu : Unbiased A R) (hc : cost P R p ≤ cheapBound k ε p)
    (F : Futures) :
    31 * total P (event R k.a) + 1023 * ε / k.h ≤
      64 * terminalAverage k P F (event R k.a) := by
  have hb := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (rate_pos k).le p)
  rw [normalized_budget k hε har p] at hb
  have ht := charge k P hp H.law.nonneg F R
  rw [eq7 k P H R hu, har] at ht
  have he : 32 * (32 * ε) / k.h = 1023 * ε / k.h + ε / k.h := by ring
  rw [he, ← add_assoc] at ht
  exact le_of_add_le_add_right (ht.trans (add_le_add_left hb _))

/-- The per-node claim used for counting in §2. -/
theorem low_cost_terminal_mass {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p)
    (har : k.a * k.r = 32 * ε) (H : ScoredOn k A P)
    (R : Finset Record) (hu : Unbiased A R) (hc : cost P R p ≤ cheapBound k ε p)
    (F : Futures) :
    3 * ε / k.h ≤ terminalAverage k P F (event R k.a) := by
  have ht := cheap_charge k P hε hp har H R hu hc F
  have hq : 0 ≤ total P (event R k.a) := sum_nonneg (fun ω _ => mass_nonneg H.law.nonneg ω)
  have hn := div_nonneg hε.le k.hh.le
  rw [mul_div_assoc] at ht
  rw [mul_div_assoc]
  linarith only [hq, hn, ht]

end MVTilt

#print axioms MVTilt.Scale.one_draw
#print axioms MVTilt.terminal_law
#print axioms MVTilt.event_disjoint
#print axioms MVTilt.unpaired_failure
#print axioms MVTilt.eq7
#print axioms MVTilt.eq8
#print axioms MVTilt.tangent
#print axioms MVTilt.charge
#print axioms MVTilt.normalized_budget
#print axioms MVTilt.cheap_charge
#print axioms MVTilt.low_cost_terminal_mass
