import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite-tree proof of the dimension-dependent lifetime estimate.
The newest letter is at index zero. All computations refer to the same visible prefix. -/

noncomputable section
open Real Finset
namespace Lifetime

variable {X Θ : Type} [Fintype X]

structure Law (X : Type) [Fintype X] where
  w : X → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def E (q : Law X) (f : X → ℝ) := ∑ x, q.w x * f x

theorem E_mono (q : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : E q f ≤ E q g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (q.nn x)

@[simp] theorem E_const (q : Law X) (c : ℝ) : E q (fun _ => c) = c := by
  rw [E, ← sum_mul, q.total, one_mul]

theorem E_add (q : Law X) (f g : X → ℝ) :
    E q (fun x => f x + g x) = E q f + E q g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_scale (q : Law X) (c : ℝ) (f : X → ℝ) :
    E q (fun x => c * f x) = c * E q f := by
  simp only [E, mul_sum, mul_left_comm c]

theorem E_sub (q : Law X) (f g : X → ℝ) :
    E q (fun x => f x - g x) = E q f - E q g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem exp_mean (q : Law X) (f : X → ℝ) :
    exp (E q f) ≤ E q (fun x => exp (f x)) := by
  have h := E_mono q (fun x => add_one_le_exp (f x - E q f))
  rw [E_add, E_sub, E_const, E_const, sub_self, zero_add] at h
  simp only [exp_sub, E, ← mul_div_assoc, ← sum_div] at h
  exact (one_le_div (exp_pos _)).mp h

/-- Tilt the original, uncentered variable, so the second derivative
is bounded by its original squared radius, with no loss from centering. -/
theorem hoeffding (q : Law X) (f : X → ℝ) (K : ℝ) (hb : ∀ x, f x ^ 2 ≤ K) :
    E q (fun x => exp (f x - E q f)) ≤ exp (K / 2) := by
  let S (t : ℝ) := ∑ x, q.w x * exp (t * f x)
  let D (t : ℝ) := ∑ x, q.w x * exp (t * f x) * f x
  let B (t : ℝ) := ∑ x, q.w x * exp (t * f x) * f x * f x
  have spos (t : ℝ) : 0 < S t :=
    lt_of_lt_of_le (exp_pos _) (exp_mean q (fun x => t * f x))
  have ds (t : ℝ) : HasDerivAt S (D t) t := by
    apply HasDerivAt.sum
    intro x _
    simpa only [one_mul, mul_assoc] using
      ((((hasDerivAt_id' t).mul_const (f x)).exp).const_mul (q.w x))
  have dd (t : ℝ) : HasDerivAt D (B t) t := by
    apply HasDerivAt.sum
    intro x _
    simpa only [one_mul, mul_assoc] using
      (((((hasDerivAt_id' t).mul_const (f x)).exp).const_mul (q.w x)).mul_const (f x))
  have bnd (t : ℝ) : B t ≤ S t * K := by
    dsimp only [B, S]
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    rw [mul_assoc _ (f x), ← sq]
    exact mul_le_mul_of_nonneg_left (hb x) (mul_nonneg (q.nn x) (exp_pos _).le)
  let g (t : ℝ) := E q f + t * K - D t / S t
  have dg (t : ℝ) : HasDerivAt g
      (K - (B t * S t - D t * D t) / S t ^ 2) t := by
    simpa only [g, one_mul] using
      ((((hasDerivAt_id' t).mul_const K).const_add (E q f)).sub
        ((dd t).div (ds t) (spos t).ne'))
  have gm : Monotone g := by
    apply monotone_of_deriv_nonneg (fun t => (dg t).differentiableAt)
    intro t
    rw [(dg t).deriv, sub_nonneg, div_le_iff (pow_pos (spos t) 2)]
    nlinarith [mul_le_mul_of_nonneg_right (bnd t) (spos t).le, sq_nonneg (D t)]
  have sz : S 0 = 1 := by simp [S, q.total]
  have gz : g 0 = 0 := by simp [g, sz, D, E]
  let h (t : ℝ) := t * E q f + t ^ 2 * (K / 2) - log (S t)
  have dh (t : ℝ) : HasDerivAt h (g t) t := by
    convert ((((hasDerivAt_id' t).mul_const (E q f)).add
      (((hasDerivAt_id' t).pow 2).mul_const (K / 2))).sub
        ((ds t).log (spos t).ne')) using 1
    dsimp only [g]
    norm_num
    ring
  have hm : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (dh t).continuousAt.continuousWithinAt)
      (fun t _ => (dh t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(dh t).deriv, ← gz]
    exact gm (interior_subset ht)
  have h1 := hm (Set.left_mem_Ici) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp only [h, sz, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add, log_one,
    sub_self, one_mul, one_pow, sub_nonneg] at h1
  have h2 := (log_le_iff_le_exp (spos 1)).mp h1
  rw [exp_add, mul_comm] at h2
  simp only [E, exp_sub, ← mul_div_assoc, ← sum_div]
  apply (div_le_iff (exp_pos _)).mpr
  simpa only [S, one_mul, E] using h2

abbrev Word (X : Type) (n : ℕ) := Fin n → X
def push {n : ℕ} (u : Word X n) (x : X) : Word X (n+1) :=
  Fin.cons (α := fun _ => X) x u

def split {n : ℕ} : Word X n × X ≃ Word X (n+1) where
  toFun p := push p.1 p.2
  invFun y := (Fin.tail y, y 0)
  left_inv := by intro p; simp [push]
  right_inv := by intro y; exact Fin.cons_self_tail y

theorem sum_step {n : ℕ} (f : Word X (n+1) → ℝ) :
    ∑ y, f y = ∑ u : Word X n, ∑ x, f (push u x) := by
  let g (v : Word X n × X) := f (push v.1 v.2)
  exact (Fintype.sum_equiv split g f (fun _ => rfl)).symm.trans Fintype.sum_prod_type

abbrev Kernel (X : Type) [Fintype X] := ∀ n, Word X n → Law X

def mass (q : Kernel X) : ∀ n, Word X n → ℝ
  | 0, _ => 1
  | n+1, y => mass q n (Fin.tail y) * (q n (Fin.tail y)).w (y 0)

@[simp] theorem mass_push (q : Kernel X) {n} (u : Word X n) (x : X) :
    mass q (n+1) (push u x) = mass q n u * (q n u).w x := by
  simp [mass, push]

def paths (q : Kernel X) (n : ℕ) : Law (Word X n) where
  w := mass q n
  nn := by
    induction n with
    | zero => intro; exact zero_le_one
    | succ n ih => intro y; exact mul_nonneg (ih _) ((q n _).nn _)
  total := by
    induction n with
    | zero => simp [mass]
    | succ n ih =>
      rw [sum_step]
      simp only [mass_push, ← mul_sum, Law.total, mul_one, ih]

theorem tower (q : Kernel X) (n : ℕ) (f : Word X (n+1) → ℝ) :
    E (paths q (n+1)) f =
      E (paths q n) (fun u => E (q n u) (fun x => f (push u x))) := by
  unfold E
  rw [sum_step]
  simp only [paths, mass_push, mul_sum, mul_assoc]

/-- All rows may depend arbitrarily on the visible history. The shared
support can shrink with the node. No triangle inequality is needed. -/
structure Model (Θ X : Type) [Fintype X] where
  p : Θ → Kernel X
  ref : Θ
  d : Θ → Θ → ℝ
  L : ℕ → ℝ
  diam : ∀ a b, d a b ≤ 1
  nn : ∀ a b, 0 ≤ d a b
  Ln : ∀ t, 0 ≤ L t
  support : ∀ a b t u x, (p a t u).w x = 0 ↔ (p b t u).w x = 0
  lip : ∀ a b t u x, |log ((p a t u).w x) - log ((p b t u).w x)| ≤ L t * d a b

namespace Model
variable (m : Model Θ X)

abbrev q := m.p m.ref
def z (a : Θ) (t : ℕ) (u : Word X t) (x : X) :=
  log ((m.q t u).w x) - log ((m.p a t u).w x)
def mu (a : Θ) (t : ℕ) (u : Word X t) := E (m.q t u) (m.z a t u)

theorem ratio (a : Θ) (t : ℕ) (u : Word X t) (x : X) :
    (m.q t u).w x * exp (-m.z a t u x) = (m.p a t u).w x := by
  by_cases h : (m.q t u).w x = 0
  · rw [h, zero_mul, (m.support m.ref a t u x).mp h]
  have h' := mt (m.support m.ref a t u x).mpr h
  have hp := lt_of_le_of_ne (m.q t u |>.nn x) (Ne.symm h)
  have hp' := lt_of_le_of_ne ((m.p a t u).nn x) (Ne.symm h')
  rw [z, neg_sub, exp_sub, exp_log hp, exp_log hp', mul_div_cancel₀ _ h]

theorem drift (a : Θ) (t : ℕ) (u : Word X t) :
    0 ≤ m.mu a t u ∧ m.mu a t u ≤ m.L t ^ 2 / 2 := by
  have he : E (m.q t u) (fun x => exp (-m.z a t u x)) = 1 := by
    simp only [E, ratio, Law.total]
  have hn : E (m.q t u) (fun x => -m.z a t u x) = -m.mu a t u := by
    simp only [mu, E, mul_neg, sum_neg_distrib]
  have h0 := exp_mean (m.q t u) (fun x => -m.z a t u x)
  rw [he, hn, exp_le_one_iff, neg_nonpos] at h0
  refine ⟨h0, ?_⟩
  have hb (x : X) : (-m.z a t u x) ^ 2 ≤ m.L t ^ 2 := by
    rw [neg_sq]
    apply sq_le_sq.mpr
    exact (m.lip m.ref a t u x).trans
      ((mul_le_of_le_one_right (m.Ln t) (m.diam _ _)).trans (le_abs_self _))
  have h := hoeffding (m.q t u) _ _ hb
  rw [hn] at h
  simp only [sub_neg_eq_add, exp_add, E, ← mul_assoc, ← sum_mul] at h
  unfold E at he
  rw [he, one_mul, exp_le_exp] at h
  exact h

def Z (a : Θ) : ∀ n, Word X n → ℝ
  | 0, _ => 0
  | n+1, y => Z a n (Fin.tail y) + m.z a n (Fin.tail y) (y 0)

def M (a : Θ) : ∀ n, Word X n → ℝ
  | 0, _ => 0
  | n+1, y => M a n (Fin.tail y) + (m.z a n (Fin.tail y) (y 0) - m.mu a n (Fin.tail y))

def V (n : ℕ) := ∑ t ∈ range n, m.L t ^ 2
def A (n : ℕ) := ∑ t ∈ range n, m.L t

theorem Vnn (n : ℕ) : 0 ≤ m.V n := sum_nonneg fun _ _ => sq_nonneg _
theorem Ann (n : ℕ) : 0 ≤ m.A n := sum_nonneg fun t _ => m.Ln t

theorem path_ratio (a : Θ) (n : ℕ) (y : Word X n) :
    mass (m.p a) n y = mass m.q n y * exp (-m.Z a n y) := by
  induction n with
  | zero => simp [mass, Z]
  | succ n ih =>
    simp only [mass, ih, Z, neg_add, exp_add]
    rw [← m.ratio a n]
    ring

theorem raw_upper (a : Θ) (n : ℕ) (y : Word X n) :
    m.Z a n y ≤ m.M a n y + m.V n / 2 := by
  induction n with
  | zero => simp [Z, M, V]
  | succ n ih =>
    rw [Z, M, V, sum_range_succ]
    have h := ih (Fin.tail y)
    unfold V at h
    linarith [(m.drift a n (Fin.tail y)).2]

theorem raw_lip (a b : Θ) (n : ℕ) (y : Word X n) :
    m.Z a n y ≤ m.Z b n y + m.A n * m.d b a := by
  induction n with
  | zero => simp [Z, A]
  | succ n ih =>
    rw [Z, Z, A, sum_range_succ, add_mul, z, z]
    have h := ih (Fin.tail y)
    unfold A at h
    linarith [(abs_le.mp (m.lip b a n (Fin.tail y) (y 0))).2]

@[simp] theorem ref_zero (n : ℕ) (y : Word X n) : m.M m.ref n y = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [M, ih, mu, E, z, q]

theorem local_mgf (a b : Θ) (r : ℝ) (t : ℕ) (u : Word X t) :
    E (m.q t u) (fun x => exp (r * ((m.z a t u x - m.mu a t u) -
      (m.z b t u x - m.mu b t u)))) ≤ exp (r ^ 2 * m.L t ^ 2 * m.d a b ^ 2 / 2) := by
  let f (x : X) := r * (m.z a t u x - m.z b t u x)
  have hb (x : X) : f x ^ 2 ≤ r ^ 2 * m.L t ^ 2 * m.d a b ^ 2 := by
    dsimp only [f]
    rw [mul_pow, mul_assoc, ← mul_pow (m.L t)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [z, z, sub_sub_sub_cancel_left, ← neg_sub, neg_sq]
    exact sq_le_sq.mpr ((m.lip a b t u x).trans (le_abs_self _))
  apply le_trans _ (hoeffding (m.q t u) _ _ hb)
  apply E_mono
  intro x
  dsimp only [f, mu]
  rw [E_scale, E_sub]
  apply le_of_eq
  congr 1
  ring

/-- Conditional centering is performed at the actual visible node. -/
theorem path_mgf (a b : Θ) (r : ℝ) (n : ℕ) :
    E (paths m.q n) (fun y => exp (r * (m.M a n y - m.M b n y))) ≤
      exp (r ^ 2 * m.V n * m.d a b ^ 2 / 2) := by
  induction n with
  | zero => simp [E, paths, mass, M, V]
  | succ n ih =>
    let c := r ^ 2 * m.L n ^ 2 * m.d a b ^ 2 / 2
    have hv : r ^ 2 * m.V (n+1) * m.d a b ^ 2 / 2 =
        c + r ^ 2 * m.V n * m.d a b ^ 2 / 2 := by
      simp only [V, sum_range_succ, c]
      ring
    rw [tower, hv, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (exp_pos c).le)
    rw [← E_scale]
    apply E_mono
    intro u
    let s := r * (m.M a n u - m.M b n u)

    rw [mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.local_mgf a b r n u) (exp_pos s).le)
    rw [← E_scale]
    apply E_mono
    intro x
    simp only [M, push, Fin.tail_cons, Fin.cons_zero, ← exp_add, s]
    apply le_of_eq
    congr 1
    ring

/-- A data-dependent edge can be chosen after seeing the whole path. -/
theorem selected_edge (n : ℕ) (T : Finset Θ) (parent : Θ → Θ) (a : Word X n → Θ)
    (ha : ∀ y, a y ∈ T) (R C r : ℝ) (hd : ∀ b ∈ T, m.d b (parent b) ≤ R)
    (hc : (T.card : ℝ) ≤ exp C) :
    r * E (paths m.q n) (fun y => m.M (a y) n y - m.M (parent (a y)) n y) ≤
      r ^ 2 * m.V n * R ^ 2 / 2 + C := by
  let f (b : Θ) (y : Word X n) := exp (r * (m.M b n y - m.M (parent b) n y))
  let B := r ^ 2 * m.V n * R ^ 2 / 2
  rw [← E_scale, ← exp_le_exp, exp_add]
  refine le_trans (exp_mean _ _) ?_
  calc
    _ ≤ E (paths m.q n) (fun y => ∑ b ∈ T, f b y) := by
      exact E_mono _ fun y => single_le_sum (f := fun b => f b y)
        (fun _ _ => (exp_pos _).le) (ha y)
    _ = ∑ b ∈ T, E (paths m.q n) (f b) := by
      simp only [E, mul_sum]
      exact sum_comm
    _ ≤ ∑ _b ∈ T, exp B := by
      apply sum_le_sum
      intro b hb
      refine le_trans (m.path_mgf b (parent b) r n) (exp_le_exp.mpr ?_)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left (m.nn _ _) (hd b hb) 2)
        (mul_nonneg (sq_nonneg _) (m.Vnn n))) (by norm_num)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hc (exp_pos B).le

end Model

/-- Optimize a quadratic upper bound without assuming nonzero energy. -/
theorem quadratic {x b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, t * x ≤ t ^ 2 * b + c) : x ≤ √(4 * b * c) := by
  by_cases hz : b = 0
  · by_contra! hx
    have hp : 0 < x := lt_of_le_of_lt (sqrt_nonneg _) hx
    have ht := h ((c + 1) / x)
    rw [div_mul_cancel₀ _ hp.ne', hz, mul_zero] at ht
    linarith

  have ht := h (x / (2 * b))
  have he : 2 * x ^ 2 ≤ x ^ 2 + 4 * b * c := by
    calc
      _ = 4 * b * (x / (2*b) * x) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4 * b)
      _ = _ := by field_simp; ring
  have hs : x ^ 2 ≤ 4 * b * c := by linarith
  exact le_trans (le_abs_self _) (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hs)

def rad (k : ℕ) : ℝ := (1/2 : ℝ) ^ k
theorem rad_pos (k : ℕ) : 0 < rad k := by unfold rad; positivity

/-- Level zero is the reference. The size condition is the usual
diameter-one packing estimate, rounded up to a power of two. -/
structure Nets {Θ X : Type} [Fintype X] (m : Model Θ X) (p : ℕ) where
  T : ℕ → Finset Θ
  root : ∀ a ∈ T 0, a = m.ref
  cover : ∀ k a, ∃ b ∈ T k, m.d b a ≤ rad k
  back : ∀ k a, ∃ b ∈ T k, m.d a b ≤ rad k
  size : ∀ k, (T (k+1)).card ≤ 2 ^ ((k+3) * p)

theorem entropy {c k p : ℕ} (h : c ≤ 2 ^ ((k+3) * p)) :
    (c : ℝ) ≤ exp (((k : ℝ) + 3) * p * (3/4)) := by
  have h2 : (2 : ℝ) ≤ exp (3/4) := by
    have he := pow_le_pow_left (by norm_num : (0:ℝ) ≤ 1/8 + 1)
      (add_one_le_exp (1/8)) 6
    rw [← exp_nat_mul] at he
    norm_num at he
    linarith
  calc
    _ ≤ (2 : ℝ) ^ ((k+3)*p) := by exact_mod_cast h
    _ ≤ exp (3/4) ^ ((k+3)*p) := pow_le_pow_left (by norm_num) h2 _
    _ = _ := by rw [← exp_nat_mul]; push_cast; rfl

namespace Model
variable (m : Model Θ X) {p : ℕ}

/-- The remaining geometric sum is retained in the induction invariant.
The moment parameter at level k is t / rad k. -/
theorem chain (N : Nets m p) (n : ℕ) (t : ℝ) (k : ℕ) (a : Word X n → Θ)
    (ha : ∀ y, a y ∈ N.T k) :
    t * E (paths m.q n) (fun y => m.M (a y) n y) +
      rad k * (t ^ 2 * m.V n + ((k : ℝ) + 4) * p * (3/2)) ≤
      t ^ 2 * m.V n + 6 * p := by
  induction k generalizing a with
  | zero =>
    have he (y) := N.root (a y) (ha y)
    simp only [he, ref_zero, E_const, rad, pow_zero, Nat.cast_zero]
    exact le_of_eq (by ring)
  | succ k ih =>
    choose parent hp hd using N.back k
    have h := m.selected_edge n (N.T (k+1)) parent a ha (rad k)
      (((k : ℝ)+3) * p * (3/4)) (t / rad k) (fun b _ => hd b) (entropy (N.size k))
    rw [E_sub] at h
    have he : t *
        (E (paths m.q n) (fun y => m.M (a y) n y) -
         E (paths m.q n) (fun y => m.M (parent (a y)) n y)) ≤
        rad k * (t ^ 2 * m.V n / 2 + ((k : ℝ)+3) * p * (3/4)) := by
      have h0 := (rad_pos k).ne'
      have h1 := mul_le_mul_of_nonneg_left h (rad_pos k).le
      rw [← mul_assoc, mul_div_cancel₀ _ h0] at h1
      have e : (t / rad k) ^ 2 * m.V n * rad k ^ 2 = t ^ 2 * m.V n := by
        field_simp
      rwa [e] at h1
    have hr : rad (k+1) = rad k * (1/2) := pow_succ _ _
    rw [hr, Nat.cast_succ]
    linarith only [he, ih (fun y => parent (a y)) (fun y => hp (a y))]

theorem net_mean (N : Nets m p) (n k : ℕ) (a : Word X n → Θ)
    (ha : ∀ y, a y ∈ N.T k) :
    E (paths m.q n) (fun y => m.M (a y) n y) ≤ 5 * √(p * m.V n) := by
  have h (t : ℝ) := m.chain N n t k a ha
  have H := quadratic (c := 6 * p) (m.Vnn n) (fun t =>
    le_trans (le_add_of_nonneg_right (mul_nonneg (rad_pos k).le
      (add_nonneg (mul_nonneg (sq_nonneg _) (m.Vnn n)) (by positivity)))) (h t))
  refine H.trans (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [mul_pow, sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (m.Vnn n))]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (m.Vnn n)]

theorem fine (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ k, m.A n * rad k ≤ ε := by
  have hn := m.Ann n
  obtain ⟨k,h⟩ := exists_pow_lt_of_lt_one
    (div_pos he (show 0 < m.A n + 1 by linarith)) (show (1/2:ℝ) < 1 by norm_num)
  have h' := (lt_div_iff (by linarith : 0 < m.A n + 1)).mp h
  exact ⟨k, by change rad k * (m.A n + 1) < ε at h'; nlinarith [rad_pos k]⟩

theorem worst_mean (N : Nets m p) (n : ℕ) (a : Word X n → Θ) :
    E (paths m.q n) (fun y => m.Z (a y) n y) ≤
        m.V n / 2 + 5 * √(p * m.V n) := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨k,hk⟩ := m.fine n he
  choose b hb hd using fun y => N.cover k (a y)
  have h (y : Word X n) : m.Z (a y) n y ≤
      m.M (b y) n y + (m.V n / 2 + ε) := by
    have h' := (mul_le_mul_of_nonneg_left (hd y) (m.Ann n)).trans hk
    linarith only [m.raw_lip (a y) (b y) n y, m.raw_upper (b y) n y, h']
  refine (E_mono (paths m.q n) h).trans ?_
  rw [E_add, E_const]
  linarith [m.net_mean N n k b hb]

/-- No compactness is needed once the covers are supplied. -/
def common (n : ℕ) (y : Word X n) := sInf (Set.range fun a => mass (m.p a) n y)

theorem common_le (a : Θ) (n : ℕ) (y : Word X n) :
    m.common n y ≤ mass (m.p a) n y := by
  refine csInf_le ⟨0, ?_⟩ (Set.mem_range_self a)
  rintro _ ⟨b,rfl⟩
  exact (paths (m.p b) n).nn y

theorem le_common (n : ℕ) (y : Word X n) (c : ℝ) (h : ∀ a, c ≤ mass (m.p a) n y) :
    c ≤ m.common n y := by
  refine le_csInf ⟨_, Set.mem_range_self m.ref⟩ ?_
  rintro _ ⟨a,rfl⟩
  exact h a

theorem common_mass (n : ℕ) (C : ℝ)
    (h : ∀ a : Word X n → Θ, E (paths m.q n) (fun y => m.Z (a y) n y) ≤ C) :
    exp (-C) ≤ ∑ y, m.common n y := by
  apply le_of_forall_pos_le_add
  intro ε he
  have hc : 0 < (Fintype.card (Word X n) : ℝ) + 1 := by positivity
  let δ := ε / ((Fintype.card (Word X n) : ℝ) + 1)
  have hd : 0 < δ := div_pos he hc
  have ha (y : Word X n) : ∃ a, mass (m.p a) n y ≤ m.common n y + δ := by
    by_contra! H
    exact (not_lt_of_ge (m.le_common n y _ (fun a => (H a).le))) (lt_add_of_pos_right _ hd)
  choose a ha' using ha
  have hp := exp_mean (paths m.q n) (fun y => -m.Z (a y) n y)
  have hneg : E (paths m.q n) (fun y => -m.Z (a y) n y) =
      -E (paths m.q n) (fun y => m.Z (a y) n y) := by
    simp [E, sum_neg_distrib]
  rw [hneg] at hp
  refine (exp_le_exp.mpr (neg_le_neg (h a))).trans (hp.trans ?_)
  calc
    _ = ∑ y, mass (m.p (a y)) n y := by
      exact sum_congr rfl (fun y _ => (m.path_ratio (a y) n y).symm)
    _ ≤ ∑ y, (m.common n y + δ) := sum_le_sum fun y _ => ha' y
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      have ht : ((Fintype.card (Word X n) : ℝ) + 1) * δ = ε := mul_div_cancel₀ _ hc.ne'
      linarith

theorem lifetime (N : Nets m p) (n : ℕ) :
    1 - ∑ y, m.common n y ≤ 1 - exp (-(m.V n / 2 + 5 * √(p * m.V n))) :=
  sub_le_sub_left (m.common_mass n _ (m.worst_mean N n)) 1

theorem finite_class [Fintype Θ] (n : ℕ) :
    1 - ∑ y, m.common n y ≤
      1 - exp (-(m.V n / 2 + √(2 * m.V n * log (Fintype.card Θ)))) := by
  letI : Nonempty Θ := ⟨m.ref⟩
  apply sub_le_sub_left
  apply m.common_mass
  intro a
  have h (t : ℝ) := m.selected_edge n univ (fun _ => m.ref) a (fun _ => mem_univ _)
    1 (log (Fintype.card Θ)) t (fun b _ => m.diam _ _)
    (by rw [card_univ, exp_log (Nat.cast_pos.mpr Fintype.card_pos)])
  simp only [ref_zero, sub_zero, one_pow, mul_one] at h
  have he := quadratic (x := E (paths m.q n) (fun y => m.M (a y) n y))
    (c := log (Fintype.card Θ)) (div_nonneg (m.Vnn n) (by norm_num : (0:ℝ) ≤ 2))
    (fun t => by rw [← mul_div_assoc]; exact h t)
  rw [show 4 * (m.V n / 2) = 2 * m.V n by ring] at he
  refine (E_mono (paths m.q n) (fun y => m.raw_upper (a y) n y)).trans ?_
  rw [E_add, E_const, add_comm]
  exact add_le_add_left he _

end Model
open MeasureTheory MeasureTheory.Measure Metric FiniteDimensional

section Packing
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [Nontrivial G] [MeasurableSpace G] [BorelSpace G]

/-- Compare the disjoint open half-radius balls with one enclosing ball. -/
theorem pack (v : Θ → G) (o : Θ) (hd : ∀ a, dist (v a) (v o) ≤ 1)
    (r : ℝ) (hr : 0 < r) (S : Finset Θ)
    (sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < dist (v a) (v b)) :
    (S.card : ℝ) ≤ (1 + 2 / r) ^ finrank ℝ G := by
  let μ : Measure G := addHaar
  let R := r / 2
  have hR : 0 < R := half_pos hr
  have dis : (S : Set Θ).PairwiseDisjoint (fun a => ball (v a) R) := by
    intro a ha b hb hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h1 : dist z (v a) < R := hz
    have h2 : dist z (v b) < R := hz'
    dsimp [R] at h1 h2
    linarith [dist_triangle_left (v a) (v b) z, sep a ha b hb hne]
  have sub : (⋃ a ∈ S, ball (v a) R) ⊆ ball (v o) (1 + R) := by
    intro z hz
    obtain ⟨a, _, h⟩ := Set.mem_iUnion₂.mp hz
    rw [mem_ball] at h ⊢
    linarith [dist_triangle z (v a) (v o), hd a]
  have hm := ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (μ := μ) sub)
  have hR' : 0 < 1 + R := by positivity
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_ball)] at hm
  simp only [addHaar_ball μ _ hR.le, addHaar_ball μ _ hR'.le, sum_const,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _),
    ENNReal.toReal_ofReal (pow_nonneg hR'.le _)] at hm
  have hpos : 0 < (μ (ball 0 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hratio : 1 + 2 / r = (1 + R) / R := by dsimp [R]; field_simp; ring
  rw [hratio, div_pow, le_div_iff (pow_pos hR _)]
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc]
  simpa using hm

theorem cover_exists (v : Θ → G) (o : Θ) (hd : ∀ a, dist (v a) (v o) ≤ 1)
    (k : ℕ) : ∃ S : Finset Θ, S.card ≤ 2 ^ ((k+3) * finrank ℝ G) ∧
      ∀ a, ∃ b ∈ S, dist (v b) (v a) ≤ (1/2 : ℝ) ^ (k+1) := by
  classical
  let r := (1/2 : ℝ) ^ (k+1)
  have hr : 0 < r := by dsimp [r]; positivity
  let N := 2 ^ ((k+3) * finrank ℝ G)
  have hb (S : Finset Θ) (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < dist (v a) (v b)) :
      S.card ≤ N := by
    have hu : 1 + 2 / r ≤ (2 : ℝ) ^ (k+3) := by
      have ht : (1:ℝ) ≤ 2 ^ k := one_le_pow_of_one_le (by norm_num) _
      dsimp only [r]
      rw [div_pow, one_pow, div_div_eq_mul_div, div_one, pow_succ, pow_succ, pow_succ, pow_succ]
      linarith
    have H := (pack v o hd r hr S hs).trans (pow_le_pow_left (by positivity) hu _)
    rw [← pow_mul] at H
    exact_mod_cast H
  by_contra! hf
  have grow (n : ℕ) : ∃ S : Finset Θ, S.card = n ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < dist (v a) (v b) := by
    induction n with
    | zero => exact ⟨∅, by simp⟩
    | succ n ih =>
      obtain ⟨S, hS, hs⟩ := ih
      obtain ⟨a,ha⟩ := hf S (hb S hs)
      have hn : a ∉ S := by
        intro h
        have h' := ha a h
        rw [dist_self] at h'
        exact (not_lt_of_ge hr.le) h'
      refine ⟨insert a S, by rw [card_insert_of_not_mem hn, hS], ?_⟩
      intro b hb0 c hc0 hne
      rcases mem_insert.mp hb0 with rfl | hb'
      · rcases mem_insert.mp hc0 with h | hc
        · exact (hne h.symm).elim
        · rw [dist_comm]; exact ha c hc
      · rcases mem_insert.mp hc0 with rfl | hc
        · exact ha b hb'
        · exact hs b hb' c hc hne
  obtain ⟨S,hS,hs⟩ := grow (N+1)
  have hm := hb S hs
  rw [hS] at hm
  exact Nat.not_succ_le_self N hm

end Packing

/-- Records can be a subset, or labels mapped into a normed space.
Multiple labels may have the same parameter vector. -/
def geometricNets {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [Nontrivial G] [MeasurableSpace G] [BorelSpace G]
    (m : Model Θ X) (v : Θ → G) (hd : ∀ a b, m.d a b = dist (v a) (v b)) :
    Nets m (finrank ℝ G) := by
  classical
  have h (a) : dist (v a) (v m.ref) ≤ 1 := (hd _ _).symm.le.trans (m.diam _ _)
  choose S hS hc using cover_exists v m.ref h
  let T : ℕ → Finset Θ := fun k => Nat.casesOn k {m.ref} S
  have hcover (k : ℕ) (a : Θ) : ∃ b ∈ T k, m.d b a ≤ rad k := by
    cases k with
    | zero => exact ⟨m.ref, mem_singleton_self _, by simpa [rad] using m.diam m.ref a⟩
    | succ k =>
      obtain ⟨b,hb,he⟩ := hc k a
      exact ⟨b,hb,(hd b a).le.trans he⟩
  refine ⟨T, fun a ha => mem_singleton.mp ha, hcover, ?_, hS⟩
  intro k a
  obtain ⟨b,hb,he⟩ := hcover k a
  exact ⟨b,hb,by rw [hd,dist_comm,← hd]; exact he⟩

/-- Absolute masses of histories still unread, for every horizon at once. -/
structure Flow (P : Θ → Kernel X) where
  F : ∀ n, Word X n → ℝ
  root : ∀ u, F 0 u = 1
  nn : ∀ n y, 0 ≤ F n y
  cap : ∀ a n y, F n y ≤ mass (P a) n y
  step : ∀ n u, ∑ x, F (n+1) (push u x) ≤ F n u

namespace Model
variable (m : Model Θ X) {p : ℕ}

@[simp] theorem common_root (y : Word X 0) : m.common 0 y = 1 :=
  le_antisymm (m.common_le m.ref 0 y) (m.le_common 0 y 1 (fun _ => le_rfl))

theorem common_nn (n : ℕ) (y : Word X n) : 0 ≤ m.common n y :=
  m.le_common n y 0 fun a => (paths (m.p a) n).nn y

def oracle : Flow m.p where
  F := m.common
  root := m.common_root
  nn := m.common_nn
  cap := m.common_le
  step := by
    intro n u
    apply m.le_common
    intro a
    refine (sum_le_sum (fun x _ => m.common_le a (n+1) (push u x))).trans ?_
    simp only [mass_push, ← mul_sum, Law.total, mul_one, le_refl]

theorem ratio_close (a b : Θ) (n : ℕ) (y : Word X n) {ε : ℝ}
    (he : m.A n * m.d b a ≤ ε) :
    mass (m.p b) n y ≤ exp ε * mass (m.p a) n y := by
  rw [m.path_ratio b, m.path_ratio a, mul_left_comm, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [m.raw_lip a b n y]))
    ((paths m.q n).nn y)

/-- The finite minimization at a given time can use a completely new net. -/
def small (N : Nets m p) (k n : ℕ) (y : Word X n) :=
  (N.T k).inf' (show (N.T k).Nonempty from
    let ⟨a,h,_⟩ := N.cover k m.ref; ⟨a,h⟩) (fun a => mass (m.p a) n y)

theorem small_bounds (N : Nets m p) (k n : ℕ) (y : Word X n) {ε : ℝ}
    (he : m.A n * rad k ≤ ε) :
    m.common n y ≤ m.small N k n y ∧ m.small N k n y ≤ exp ε * m.common n y := by
  constructor
  · unfold small
    apply Finset.le_inf'
    exact fun a _ => m.common_le a n y
  rw [mul_comm, ← div_le_iff (exp_pos _)]
  apply m.le_common
  intro a
  obtain ⟨b,hb,hd⟩ := N.cover k a
  rw [div_le_iff (exp_pos _), mul_comm]
  exact le_trans (inf'_le (fun c => mass (m.p c) n y) hb)
    (m.ratio_close a b n y ((mul_le_mul_of_nonneg_left hd (m.Ann n)).trans he))

end Model

def fee (s n : ℕ) : ℝ := 1 / ((s : ℝ) + n + 1) ^ 2
def bill (s n : ℕ) := ∑ i ∈ range n, fee s i

theorem fee_pos (s n : ℕ) : 0 < fee s n := by unfold fee; positivity

theorem bill_le (s n : ℕ) (hs : 0 < s) : bill s n ≤ 1 / (s : ℝ) := by
  suffices bill s n + 1 / ((s : ℝ) + n) ≤ 1 / s from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    have h (z : ℝ) (hz : 0 < z) : 1 / (z+1)^2 + 1 / (z+1) ≤ 1 / z := by
      rw [show 1 / (z+1)^2 + 1 / (z+1) = (1 + (z+1)) / (z+1)^2 by field_simp; ring]
      rw [div_le_div_iff (by positivity) hz]
      nlinarith
    rw [bill, sum_range_succ, Nat.cast_succ, ← add_assoc (s : ℝ), fee]
    unfold bill at ih
    linarith only [ih, h ((s : ℝ) + n) (by positivity)]

namespace Model
variable (m : Model Θ X) {p : ℕ}

def level (s n : ℕ) := Nat.find (m.fine (n+1) (fee_pos s n))

def lower (N : Nets m p) (s : ℕ) : ∀ n, Word X n → ℝ
  | 0, _ => 1
  | n+1, y => exp (-bill s (n+1)) * m.small N (m.level s n) (n+1) y

theorem sandwich (N : Nets m p) (s n : ℕ) (y : Word X (n+1)) :
    exp (-bill s (n+1)) * m.common (n+1) y ≤ m.lower N s (n+1) y ∧
    m.lower N s (n+1) y ≤ exp (-bill s n) * m.common (n+1) y := by
  have h := m.small_bounds N (m.level s n) (n+1) y
    (Nat.find_spec (m.fine (n+1) (fee_pos s n)))
  rw [lower]
  refine ⟨mul_le_mul_of_nonneg_left h.1 (exp_pos _).le, ?_⟩
  refine (mul_le_mul_of_nonneg_left h.2 (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add, bill, sum_range_succ, neg_add, neg_add_cancel_right, bill]

theorem floor_le (N : Nets m p) (s n : ℕ) (y : Word X n) :
    exp (-bill s n) * m.common n y ≤ m.lower N s n y := by
  cases n with
  | zero => simp [bill, lower]
  | succ n => exact (m.sandwich N s n y).1

def finiteFlow (N : Nets m p) (s : ℕ) : Flow m.p where
  F := m.lower N s
  root := fun _ => rfl
  nn := fun n y => (mul_nonneg (exp_pos _).le (m.common_nn n y)).trans (m.floor_le N s n y)
  cap := by
    intro a n y
    cases n with
    | zero => exact le_rfl
    | succ n =>
      refine (m.sandwich N s n y).2.trans (le_trans ?_ (m.common_le a (n+1) y))
      apply mul_le_of_le_one_left (m.common_nn _ _)
      rw [exp_le_one_iff, neg_nonpos]
      exact sum_nonneg (fun i _ => (fee_pos s i).le)
  step := by
    intro n u
    refine (sum_le_sum (fun x _ => (m.sandwich N s n (push u x)).2)).trans ?_
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (m.oracle.step n u) (exp_pos _).le).trans
      (m.floor_le N s n u)

end Model

namespace Flow
variable {P : Θ → Kernel X} (f : Flow P)

def risk (n : ℕ) := 1 - ∑ y, f.F n y
def ever := ⨆ n : ℕ, f.risk n

theorem increasing : Monotone f.risk := by
  apply monotone_nat_of_le_succ
  intro n
  rw [risk, risk, sum_step]
  exact sub_le_sub_left (sum_le_sum fun u _ => f.step n u) _

theorem optimal {m : Model Θ X} (f : Flow m.p) (n : ℕ) : m.oracle.risk n ≤ f.risk n :=
  sub_le_sub_left (sum_le_sum fun y _ => m.le_common n y _ fun a => f.cap a n y) _

/-- Conditional law after unmasking, also used on paths already read.
An arbitrary public row suffices if the conditioning event has mass zero. -/
theorem allocation (a : Θ) (n : ℕ) (u : Word X n) :
    ∃ post : Law X, ∀ x, mass (P a) (n+1) (push u x) =
      f.F (n+1) (push u x) +
      (f.F n u - ∑ b, f.F (n+1) (push u b)) * post.w x +
      (mass (P a) n u - f.F n u) * post.w x := by
  let R (x : X) := mass (P a) (n+1) (push u x) - f.F (n+1) (push u x)
  have hn (x) : 0 ≤ R x := sub_nonneg.mpr (f.cap a _ _)
  have hs : ∑ x, R x = mass (P a) n u - ∑ x, f.F (n+1) (push u x) := by
    simp only [R, sum_sub_distrib, mass_push, ← mul_sum, Law.total, mul_one]
  have H : ∃ post : Law X, ∀ x, R x = (∑ b, R b) * post.w x := by
    by_cases h : (∑ b, R b) = 0
    · refine ⟨P a n u, fun x => ?_⟩
      rw [h, zero_mul]
      exact le_antisymm ((single_le_sum (f := R) (fun b _ => hn b) (mem_univ x)).trans h.le) (hn x)
    · refine ⟨⟨fun x => R x / ∑ b, R b, fun x =>
        div_nonneg (hn x) (sum_nonneg fun b _ => hn b), ?_⟩, fun x => ?_⟩
      · rw [← sum_div, div_self h]
      · exact (mul_div_cancel₀ _ h).symm
  obtain ⟨post,h⟩ := H
  refine ⟨post, fun x => ?_⟩
  have he := h x
  rw [hs] at he
  dsimp only [R] at he
  linarith only [he]

end Flow

namespace Model
variable (m : Model Θ X) {p : ℕ}

theorem uniform (N : Nets m p) {W : ℝ} (h : ∀ n, m.V n ≤ W) (n : ℕ) :
    exp (-(W / 2 + 5 * √(p * W))) ≤ ∑ y, m.common n y := by
  apply m.common_mass
  intro a
  exact (m.worst_mean N n a).trans (add_le_add (div_le_div_of_nonneg_right (h n)
    (by norm_num)) (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h n) (Nat.cast_nonneg _))) (by norm_num)))

theorem oracle_ever (N : Nets m p) {W : ℝ} (h : ∀ n, m.V n ≤ W) :
    m.oracle.ever ≤ 1 - exp (-(W / 2 + 5 * √(p * W))) :=
  ciSup_le fun n => sub_le_sub_left (m.uniform N h n) _

theorem finite_ever (N : Nets m p) {W : ℝ} (h : ∀ n, m.V n ≤ W) (s : ℕ) (hs : 0 < s) :
    (m.finiteFlow N s).ever ≤ 1 - exp (-(W / 2 + 5 * √(p * W) + 1 / s)) := by
  apply ciSup_le
  intro n
  apply sub_le_sub_left
  rw [add_comm _ (1 / (s : ℝ)), neg_add, exp_add]
  refine le_trans ?_ (sum_le_sum fun y _ => m.floor_le N s n y)
  rw [← mul_sum]
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (bill_le s n hs))) (m.uniform N h n)
    (exp_pos _).le (exp_pos _).le

end Model

namespace Pair

/-! A second proof for finite differences, with no common support.
The reference at a node is the mixture of whole paths, not the product
of row-wise mixtures. Scores are the posterior mean of the hidden sign. -/

def score (a b : ℝ) := (a-b) / (a+b)
def energy (a b : ℝ) := (a+b) * score a b ^ 2
def jump (a b x y : ℝ) := (a*x+b*y) * (score (a*x) (b*y) - score a b) ^ 2

theorem recover {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b) * score a b = a-b := by
  by_cases h : a+b = 0
  · rw [h, zero_mul]; linarith
  exact mul_div_cancel₀ _ h

theorem centered {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : Law X) :
    ∑ i, (a*p.w i + b*q.w i) * (score (a*p.w i) (b*q.w i) - score a b) = 0 := by
  simp only [mul_sub, recover (mul_nonneg ha (p.nn _)) (mul_nonneg hb (q.nn _)),
    sum_sub_distrib, ← sum_mul, sum_add_distrib, ← mul_sum, p.total, q.total, mul_one]
  rw [recover ha hb, sub_self]

theorem split_energy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : Law X) :
    ∑ i, energy (a*p.w i) (b*q.w i) =
      energy a b + ∑ i, jump a b (p.w i) (q.w i) := by
  have he (i : X) : energy (a*p.w i) (b*q.w i) =
      (a*p.w i + b*q.w i) * score a b ^ 2 +
      2 * score a b * ((a*p.w i + b*q.w i) *
        (score (a*p.w i) (b*q.w i) - score a b)) + jump a b (p.w i) (q.w i) := by
    unfold energy jump
    ring
  simp only [he, sum_add_distrib, ← mul_sum, ← sum_mul, centered ha hb p q,
    p.total, q.total, mul_one, mul_zero, add_zero]
  rfl

/-- A zero-mass child contributes zero. The estimate also covers one-sided support. -/
theorem jump_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    jump a b x y ≤ (a+b) * (16/27 * energy x y) := by
  let u := a*x+b*y
  let d := score (a*x) (b*y) - score a b
  have hu : 0 ≤ u := by dsimp [u]; positivity
  by_cases hz : u = 0
  · dsimp only [jump, energy]
    rw [show a*x+b*y = 0 from hz, zero_mul]
    positivity
  have hp : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
  have h : (a+b) * (u*d) = 2*a*b*((x+y)*score x y) := by
    dsimp only [u,d]
    rw [mul_sub, recover (mul_nonneg ha hx) (mul_nonneg hb hy), recover hx hy, mul_sub,
      mul_left_comm (a+b) (a*x+b*y), recover ha hb]
    ring
  have hc : 0 < a+b := by
    by_contra! h'
    have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [u,h1,h2] at hp
  have he (w z : ℝ) (hw : 0 ≤ w) (hz' : 0 ≤ z) :
      4*w*z^2 ≤ 16/27*(w+z)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (z-2*w)) (show 0 ≤ 4*z+w by linarith)]
  have h' : 4*a*b*(a*b*(x+y)) ≤ 16/27*(a+b)^3*u := by
    dsimp only [u]
    linarith only [mul_le_mul_of_nonneg_right (he a b ha hb) (mul_nonneg ha hx),
      mul_le_mul_of_nonneg_right (he b a hb ha) (mul_nonneg hb hy)]
  apply le_of_mul_le_mul_left _ (show 0 < (a+b)^2*u by positivity)
  calc
    _ = ((a+b)*(u*d))^2 := by dsimp only [jump,u,d]; ring
    _ = (4*a*b*(a*b*(x+y))) * energy x y := by rw [h]; unfold energy; ring
    _ ≤ (16/27*(a+b)^3*u) * energy x y :=
      mul_le_mul_of_nonneg_right h' (by unfold energy; positivity)
    _ = _ := by ring

def divergence (p q : Law X) := (∑ i, energy (p.w i) (q.w i)) / 2
def tv (p q : Law X) := (∑ i, |p.w i - q.w i|) / 2

theorem tv_sq (p q : Law X) : tv p q ^ 2 ≤ divergence p q := by
  let f (i : X) := √(p.w i + q.w i)
  let g (i : X) := f i * |score (p.w i) (q.w i)|
  have hf (i : X) : f i ^ 2 = p.w i + q.w i := sq_sqrt (add_nonneg (p.nn i) (q.nn i))
  have hg (i : X) : g i ^ 2 = energy (p.w i) (q.w i) := by
    dsimp only [g,energy]
    rw [mul_pow,hf,sq_abs]
  have hfg (i : X) : f i * g i = |p.w i - q.w i| := by
    dsimp only [g]
    rw [← mul_assoc, ← sq, hf, ← recover (p.nn i) (q.nn i), abs_mul,
      abs_of_nonneg (add_nonneg (p.nn i) (q.nn i))]
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  simp only [hfg,hg,hf,sum_add_distrib,p.total,q.total] at h
  unfold tv divergence
  linarith

variable (P Q : Kernel X)

def cost (n : ℕ) := (∑ u : Word X n, ∑ x,
  jump (mass P n u) (mass Q n u) ((P n u).w x) ((Q n u).w x)) / 2

theorem moment (n : ℕ) :
    divergence (paths P n) (paths Q n) = ∑ t ∈ range n, cost P Q t := by
  induction n with
  | zero => simp [divergence, paths, mass, energy, score]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp only [divergence, paths, cost]
    rw [sum_step]
    have h (u : Word X n) : (∑ x, energy (mass P n u * (P n u).w x)
        (mass Q n u * (Q n u).w x)) = energy (mass P n u) (mass Q n u) +
          ∑ x, jump (mass P n u) (mass Q n u) ((P n u).w x) ((Q n u).w x) :=
      split_energy ((paths P n).nn u) ((paths Q n).nn u) (P n u) (Q n u)
    simp only [mass_push, h, sum_add_distrib, add_div]

theorem cost_le (n : ℕ) (c : ℝ) (h : ∀ u, 32/27 * divergence (P n u) (Q n u) ≤ c) :
    cost P Q n ≤ c := by
  have hl (u : Word X n) :
      ∑ x, jump (mass P n u) (mass Q n u) ((P n u).w x) ((Q n u).w x) ≤
        (mass P n u + mass Q n u) * c := by
    refine (sum_le_sum (fun x _ => jump_le ((paths P n).nn u) ((paths Q n).nn u)
      ((P n u).nn x) ((Q n u).nn x))).trans ?_
    rw [← mul_sum, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (add_nonneg ((paths P n).nn _) ((paths Q n).nn _))
    have he := h u
    unfold divergence at he
    linarith
  have hs := sum_le_sum (s := univ) (fun u _ => hl u)
  rw [← sum_mul, sum_add_distrib, show ∑ u, mass P n u = 1 from (paths P n).total,
    show ∑ u, mass Q n u = 1 from (paths Q n).total] at hs
  unfold cost
  linarith

theorem tv_paths (n : ℕ) (c : ℕ → ℝ)
    (h : ∀ t < n, ∀ u, 32/27 * divergence (P t u) (Q t u) ≤ c t) :
    tv (paths P n) (paths Q n) ≤ √(∑ t ∈ range n, c t) := by
  have he := tv_sq (paths P n) (paths Q n)
  rw [moment] at he
  have hc := he.trans (sum_le_sum fun t ht => cost_le P Q t _ (h t (mem_range.mp ht)))
  exact (le_abs_self _).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hc)

theorem tv_pospart (p q : Law X) :
    (∑ x, max (p.w x - q.w x) 0) = tv p q := by
  have h (x) : max (p.w x - q.w x) 0 = (|p.w x - q.w x| + (p.w x - q.w x)) / 2 := by
    rcases le_total 0 (p.w x - q.w x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp only [h, ← sum_div, sum_add_distrib, sum_sub_distrib, p.total, q.total,
    sub_self, add_zero, tv]

end Pair

namespace Table
open Pair

variable (P : ℕ → Kernel X)

def floorMass (k n : ℕ) (y : Word X n) :=
  (range (k+1)).inf' (nonempty_range_iff.mpr (Nat.succ_ne_zero k))
    (fun i => mass (P i) n y)

theorem floor_le {i k : ℕ} (hi : i ≤ k) (n : ℕ) (y : Word X n) :
    floorMass P k n y ≤ mass (P i) n y :=
  inf'_le (fun j => mass (P j) n y) (mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Arbitrarily many labels can name each row. Unused indices are allowed. -/
def flow (k : ℕ) (code : Θ → ℕ) (hc : ∀ a, code a ≤ k) : Flow (fun a => P (code a)) where
  F := floorMass P k
  root := by
    intro y
    refine le_antisymm (floor_le P (Nat.zero_le k) _ _) ?_
    unfold floorMass
    apply Finset.le_inf'
    exact fun _ _ => le_rfl
  nn := by
    intro n y
    unfold floorMass
    apply Finset.le_inf'
    exact fun i _ => (paths (P i) n).nn y
  cap := fun a => floor_le P (hc a)
  step := by
    intro n u
    unfold floorMass
    apply Finset.le_inf'
    intro i hi
    refine (sum_le_sum (fun x _ => floor_le P
      (Nat.le_of_lt_succ (mem_range.mp hi)) (n+1) (push u x))).trans ?_
    simp only [mass_push, ← mul_sum, Law.total, mul_one, le_refl]

theorem variation (f : ℕ → ℝ) (i k : ℕ) (h : i ≤ k) :
    f 0 - f i ≤ ∑ j ∈ range k, max (f j - f (j+1)) 0 := by
  have he : f 0 - f i = ∑ j ∈ range i, (f j - f (j+1)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ, ← ih (Nat.le_of_succ_le h)]
      ring
  rw [he]
  exact le_trans (sum_le_sum fun j _ => le_max_left _ (0:ℝ))
    (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => le_max_right _ _))

theorem adjacent (k n : ℕ) :
    1 - ∑ y, floorMass P k n y ≤
      ∑ i ∈ range k, tv (paths (P i) n) (paths (P (i+1)) n) := by
  rw [← (paths (P 0) n).total, ← sum_sub_distrib]
  simp only [← tv_pospart, paths]
  rw [sum_comm (s := range k)]
  apply sum_le_sum
  intro y _
  unfold floorMass
  obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' (nonempty_range_iff.mpr (Nat.succ_ne_zero k))
    (fun i => mass (P i) n y)
  rw [he]
  exact variation (fun j => mass (P j) n y) i k (Nat.le_of_lt_succ (mem_range.mp hi))

theorem uniform (k : ℕ) (code : Θ → ℕ) (hc : ∀ a, code a ≤ k)
    (v L : ℕ → ℝ) (hv : ∀ i < k, v i ≤ v (i+1)) (W : ℝ)
    (hw : ∀ n, ∑ t ∈ range n, L t ^ 2 ≤ W)
    (h : ∀ i < k, ∀ t u, 32/27 * divergence (P i t u) (P (i+1) t u) ≤
      (v (i+1) - v i)^2 * L t ^ 2) :
    (flow P k code hc).ever ≤ (v k - v 0) * √W := by
  apply ciSup_le
  intro n
  refine (adjacent P k n).trans ?_
  calc
    _ ≤ ∑ i ∈ range k, (v (i+1) - v i) * √W := by
      apply sum_le_sum
      intro i hi
      have he := mem_range.mp hi
      refine (tv_paths (P i) (P (i+1)) n _ (fun t _ u => h i he t u)).trans ?_
      rw [← mul_sum, sqrt_mul (sq_nonneg _), sqrt_sq (sub_nonneg.mpr (hv i he))]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hw n)) (sub_nonneg.mpr (hv i he))
    _ = _ := by rw [← sum_mul, sum_range_sub]

end Table

namespace Examples
open Pair

/-- A reachable prefix with posterior odds 1:2. Equal row weighting
understates the conditional increase in the second moment. -/
theorem unequal_odds :
    3 * ((energy (1/10) 0 + energy (9/10) 1) / 2) <
      jump 1 2 (1/10) 0 + jump 1 2 (9/10) 1 := by
  norm_num [energy, jump, score]


def coin (a : ℝ) (ha : |a| ≤ 1) : Law Bool where
  w := fun x => if x then (1+a)/2 else (1-a)/2
  nn := by
    intro x
    have := abs_le.mp ha
    cases x <;> simp only [Bool.false_eq_true, if_true, if_false] <;> linarith
  total := by simp [Fintype.sum_bool]; ring

/-- A sign schedule can encode one repeated hidden sign or a fresh sign per time. -/
def channel (b : ℕ → ℝ) (hb : ∀ t, |b t| ≤ 1) : Kernel Bool :=
  fun t _ => coin (b t) (hb t)

def affinity (p q : Law X) := ∑ x, √(p.w x * q.w x)

theorem affinity_step (b c : ℕ → ℝ) (hb : ∀ t, |b t| ≤ 1) (hc : ∀ t, |c t| ≤ 1)
    (n : ℕ) :
    affinity (paths (channel b hb) (n+1)) (paths (channel c hc) (n+1)) =
      affinity (paths (channel b hb) n) (paths (channel c hc) n) *
      affinity (coin (b n) (hb n)) (coin (c n) (hc n)) := by
  simp only [affinity, paths]
  rw [sum_step, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  have h : 0 ≤ mass (channel b hb) n u * mass (channel c hc) n u :=
    mul_nonneg ((paths (channel b hb) n).nn u) ((paths (channel c hc) n).nn u)
  rw [mass_push, mass_push, mul_mul_mul_comm, sqrt_mul h]
  rfl

theorem min_le_affinity (p q : Law X) :
    ∑ x, min (p.w x) (q.w x) ≤ affinity p q := by
  apply sum_le_sum
  intro x _
  have h := le_min (p.nn x) (q.nn x)
  rw [← sqrt_sq h, sq]
  exact sqrt_le_sqrt (mul_le_mul (min_le_left ..) (min_le_right ..) h (p.nn x))

theorem signs (b : ℕ → ℝ) (hb : ∀ t, |b t| ≤ 1) (n : ℕ) :
    affinity (paths (channel b hb) n)
      (paths (channel (fun t => -b t) (fun t => by rw [abs_neg]; exact hb t)) n) =
        ∏ t ∈ range n, √(1 - b t ^ 2) := by
  induction n with
  | zero => simp [affinity, paths, mass]
  | succ n ih =>
    rw [affinity_step, ih, prod_range_succ]
    congr 1
    simp only [affinity, Fintype.sum_bool, coin, Bool.false_eq_true, if_true, if_false]
    rw [show (1 + b n)/2 * ((1 + -b n)/2) = (1 - b n ^ 2)/2^2 by ring,
      show (1 - b n)/2 * ((1 - -b n)/2) = (1 - b n ^ 2)/2^2 by ring,
      sqrt_div' _ (by norm_num), sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    ring

end Examples

namespace Cube
open Pair Examples

variable (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1)

def law (i : Bool) : Law Bool :=
  coin (if i then d else -d) (by
    have : |d| ≤ 1 := by rwa [abs_of_nonneg h0]
    cases i <;> simp [abs_neg,this])

def family (a : ℕ → Bool) : Kernel Bool := fun t _ => law d h0 h1 (a t)

theorem rows (i j : Bool) :
    divergence (law d h0 h1 i) (law d h0 h1 j) ≤ d ^ 2 := by
  cases i <;> cases j <;>
    norm_num [divergence, energy, score, law, coin, Fintype.sum_bool] <;>
    ring_nf <;> simp [sq_nonneg]

theorem pair_bound (a b : ℕ → Bool) (n : ℕ) :
    tv (paths (family d h0 h1 a) n) (paths (family d h0 h1 b) n) ≤
      √((n:ℝ) * (32/27*d^2)) := by
  have he := tv_paths (family d h0 h1 a) (family d h0 h1 b) n
    (fun _ => 32/27*d^2) (fun t _ _ =>
      mul_le_mul_of_nonneg_left (rows d h0 h1 (a t) (b t)) (by norm_num))
  simpa using he

theorem same (a b : ℕ → Bool) (n : ℕ) (y : Word Bool n)
    (h : ∀ t < n, a t = b t) :
    mass (family d h0 h1 a) n y = mass (family d h0 h1 b) n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mass, mass, ih _ (fun t ht => h t (Nat.lt_succ_of_lt ht))]
    simp only [family, h n (Nat.lt_succ_self _)]

theorem attain (n : ℕ) (y : Word Bool n) :
    ∃ a, mass (family d h0 h1 a) n y = ((1-d)/2)^n := by
  induction n with
  | zero => exact ⟨fun _ => false, by simp [mass]⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (Fin.tail y)
    let b := fun t => if t = n then !(y 0) else a t
    refine ⟨b, ?_⟩
    rw [mass, same d h0 h1 b a n _ (fun t ht => if_neg (Nat.ne_of_lt ht)), ha, pow_succ]
    congr 1
    simp only [family, law, coin, b, if_true]
    cases y 0 <;> simp
    ring

def floorFlow : Flow (family d h0 h1) where
  F := fun n _ => ((1-d)/2)^n
  root := by simp
  nn := fun _ _ => pow_nonneg (div_nonneg (sub_nonneg.mpr h1) (by norm_num)) _
  cap := by
    intro a n
    induction n with
    | zero => intro _; simp [mass]
    | succ n ih =>
      intro y
      dsimp only
      rw [mass, pow_succ]
      apply mul_le_mul (ih (Fin.tail y)) _ (by linarith)
        (show 0 ≤ mass (family d h0 h1 a) n (Fin.tail y) from (paths _ _).nn _)
      simp only [family, law, coin]
      cases a n <;> cases y 0 <;> simp <;> linarith
  step := by
    intro n u
    dsimp only
    rw [Fintype.sum_bool, pow_succ]
    have hp : 0 ≤ ((1-d)/2)^n := pow_nonneg (by linarith) _
    nlinarith [mul_nonneg hp h0]

theorem floor_risk (n : ℕ) :
    (floorFlow d h0 h1).risk n = 1 - (1-d)^n := by
  simp only [Flow.risk, floorFlow, sum_const, card_univ, nsmul_eq_mul, Word,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem optimal (f : Flow (family d h0 h1)) (n : ℕ) :
    1 - (1-d)^n ≤ f.risk n := by
  rw [← floor_risk d h0 h1 n]
  apply sub_le_sub_left
  apply sum_le_sum
  intro y _
  obtain ⟨a,ha⟩ := attain d h0 h1 n y
  exact (f.cap a n y).trans ha.le

end Cube

namespace Examples
open Pair

/-- Zero denominators cannot simply be dropped in a one-sided certificate. -/
theorem lost_leaf :
    ∃ p q : Law Bool, √(∑ x, (p.w x - q.w x)^2 / q.w x) / 2 < tv p q := by
  refine ⟨coin 1 (by norm_num), coin (-1) (by norm_num), ?_⟩
  norm_num [tv, coin, Fintype.sum_bool]

def rivals (b : ℕ → ℝ) (hb : ∀ t, |b t| ≤ 1) (a : Bool) : Kernel Bool :=
  if a then channel b hb else channel (fun t => -b t) (fun t => by rw [abs_neg]; exact hb t)

/-- Works for every private unread flow, regardless of post-read work. -/
theorem forced (b : ℕ → ℝ) (hb : ∀ t, |b t| ≤ 1)
    (f : Flow (rivals b hb)) (n : ℕ) :
    1 - exp (-((∑ t ∈ range n, b t ^ 2) / 2)) ≤ f.risk n := by
  apply sub_le_sub_left
  refine (sum_le_sum (fun y _ => le_min (f.cap true n y) (f.cap false n y))).trans ?_
  refine (min_le_affinity (paths (rivals b hb true) n) (paths (rivals b hb false) n)).trans ?_
  simp only [rivals, Bool.false_eq_true, if_false, if_true, signs]
  rw [sum_div, ← sum_neg_distrib, exp_sum]
  apply prod_le_prod (fun _ _ => sqrt_nonneg _)
  intro t _
  apply sqrt_le_iff.mpr
  refine ⟨(exp_pos _).le, ?_⟩
  rw [← exp_nat_mul]
  apply le_trans _ (add_one_le_exp _)
  push_cast
  exact le_of_eq (by ring)

theorem certain (b : ℕ → ℝ) (hb : ∀ t, |b t| ≤ 1) (f : Flow (rivals b hb))
    (h : ∀ C : ℝ, ∃ n, C ≤ ∑ t ∈ range n, b t ^ 2) : f.ever = 1 := by
  have hu (n : ℕ) : f.risk n ≤ 1 := sub_le_self _ (sum_nonneg (fun y _ => f.nn n y))
  refine le_antisymm (ciSup_le hu) ?_
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,hn⟩ := h (-2 * log ε)
  have ht := (forced b hb f n).trans (le_ciSup
    (show BddAbove (Set.range f.risk) from ⟨1,by rintro _ ⟨i,rfl⟩; exact hu i⟩) n)
  have hl : exp (-((∑ t ∈ range n, b t ^ 2) / 2)) ≤ ε :=
    (le_log_iff_exp_le he).mp (by linarith)
  unfold Flow.ever
  linarith

/-- Includes the critical square-root readout and constant repeated reuse. -/
theorem harmonic (b : ℕ → ℝ) (hb : ∀ t, |b t| ≤ 1) (f : Flow (rivals b hb))
    (s c : ℝ) (hs : 0 < s) (hc : 0 < c)
    (h : ∀ t : ℕ, c / (s+t) ≤ b t ^ 2) : f.ever = 1 := by
  apply certain
  have hl (n : ℕ) : c * (log (s+n) - log s) ≤ ∑ t ∈ range n, b t ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
      have he : log (s+n+1) - log (s+n) ≤ 1 / (s+n) := by
        rw [← log_div (by positivity) (by positivity)]
        refine (log_le_sub_one_of_pos (by positivity)).trans ?_
        rw [add_div, div_self (by positivity : s + (n:ℝ) ≠ 0)]
        linarith
      have he' := mul_le_mul_of_nonneg_left he hc.le
      rw [← mul_div_assoc, mul_one] at he'
      linarith [h n]
  intro C
  obtain ⟨n,hn⟩ := exists_nat_gt (exp (C/c + log s))
  have hx : exp (C/c + log s) ≤ s+n := by linarith
  have ht := (le_log_iff_exp_le (by positivity)).mpr hx
  have he : C / c ≤ log (s+n) - log s := by linarith
  exact ⟨n, ((div_le_iff hc).mp he).trans (by rw [mul_comm]; exact hl n)⟩

end Examples

namespace Depth

/-- A potential proves the strict Hardy inequality without any limit exchange. -/
theorem potential (a x t : ℝ) (ht : 1 < t) :
    (a/t)^2 + 2*(a+x)^2/t ≤ 4*x^2 + 2*a^2/(t-1) := by
  have h : 0 < t - 1 := by linarith
  have ht' : 0 < t := by linarith
  let y := a / t
  have hy : a = t * y := (mul_div_cancel₀ _ ht'.ne').symm
  rw [hy, mul_div_cancel_left₀ _ ht'.ne']
  apply le_of_mul_le_mul_left _ (show 0 < t * (t-1) by positivity)
  rw [← sub_nonneg, ← mul_sub]
  have he : t * (t-1) * ((4*x^2 + 2*(t*y)^2/(t-1)) - (y^2 + 2*(t*y+x)^2/t)) =
      (t-1)^2*(2*x-y)^2 + (t+1)*y^2 + 2*(t-1)*(x-y)^2 := by
    field_simp
    ring
  rw [he]
  positivity

def avg (s : ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  (∑ j ∈ range i, x j) / ((s:ℝ)+i+1)
def norm2 (n : ℕ) (x : ℕ → ℝ) := √(∑ i ∈ range n, x i ^ 2)

theorem sq_norm (n : ℕ) (x : ℕ → ℝ) :
    norm2 n x ^ 2 = ∑ i ∈ range n, x i ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem hardy (s : ℕ) (hs : 0 < s) (x : ℕ → ℝ) (n : ℕ) :
    norm2 n (avg s x) ≤ 2 * norm2 n x := by
  have H (k : ℕ) : (∑ i ∈ range k, avg s x i ^ 2) +
      2 * (∑ i ∈ range k, x i)^2 / ((s:ℝ)+k) ≤ 4 * ∑ i ∈ range k, x i ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := potential (∑ i ∈ range k, x i) (x k) ((s:ℝ)+k+1) (by
        have : 0 < (s:ℝ)+k := by positivity
        linarith)
      rw [add_sub_cancel_right] at h
      rw [sum_range_succ, sum_range_succ, sum_range_succ, Nat.cast_succ, ← add_assoc (s:ℝ)]
      unfold avg at *
      linarith only [h, ih]
  apply sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by norm_num) (sqrt_nonneg _), ?_⟩
  rw [mul_pow, sq_norm]
  have ht : 0 ≤ 2 * (∑ i ∈ range n, x i)^2 / ((s:ℝ)+n) := by positivity
  linarith only [H n, ht]

theorem norm_add (n : ℕ) (x y : ℕ → ℝ) :
    norm2 n (fun i => x i + y i) ≤ norm2 n x + norm2 n y := by
  have h : ∑ i ∈ range n, x i * y i ≤ norm2 n x * norm2 n y := by
    refine (le_abs_self _).trans ?_
    rw [← sqrt_sq_eq_abs]
    refine (sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq (range n) x y)).trans ?_
    rw [sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _))]
    exact le_rfl
  apply sqrt_le_iff.mpr
  refine ⟨add_nonneg (sqrt_nonneg _) (sqrt_nonneg _), ?_⟩
  simp only [add_sq, sq_norm, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith only [h]

theorem norm_scale (n : ℕ) (x : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    norm2 n (fun i => a * x i) = a * norm2 n x := by
  simp only [norm2, mul_pow, ← mul_sum, sqrt_mul (sq_nonneg a), sqrt_sq ha]

theorem norm_le (n : ℕ) (x y : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    norm2 n x ≤ norm2 n y :=
  sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left (hx i) (h i) _)

def injection (s i : ℕ) := 1 / ((s:ℝ)+i+1)

/-- Constants and dependence profiles are real and may vary by layer. -/
structure Stack (s : ℕ) where
  e : ℕ → ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  C : ℕ → ℝ
  nn : ∀ l i, 0 ≤ e l i
  An : ∀ l, 0 ≤ A l
  Bn : ∀ l, 0 ≤ B l
  Cn : ∀ l, 0 ≤ C l
  initial : ∀ i, e 0 i = 0
  update : ∀ l i, e (l+1) i ≤ A l * e l i + B l * avg s (e l) i + C l * injection s i

namespace Stack
variable {s : ℕ} (z : Stack s)

def scale : ℕ → ℝ
  | 0 => 0
  | l+1 => (z.A l + 2 * z.B l) * scale l + z.C l

theorem layer (hs : 0 < s) (l n : ℕ) :
    norm2 n (z.e (l+1)) ≤ (z.A l + 2*z.B l) * norm2 n (z.e l) +
      z.C l * √(bill s n) := by
  have he : norm2 n (injection s) = √(bill s n) := by
    simp [norm2, injection, bill, fee, div_pow]
  refine (norm_le n _ _ (z.nn (l+1)) (z.update l)).trans ?_
  refine (norm_add n (fun i => z.A l * z.e l i + z.B l * avg s (z.e l) i)
    (fun i => z.C l * injection s i)).trans ?_
  refine (add_le_add_right (norm_add n (fun i => z.A l * z.e l i)
    (fun i => z.B l * avg s (z.e l) i)) _).trans ?_
  rw [norm_scale _ _ _ (z.An l), norm_scale _ _ _ (z.Bn l),
    norm_scale _ _ _ (z.Cn l), he]
  linarith only [mul_le_mul_of_nonneg_left (hardy s hs (z.e l) n) (z.Bn l)]

theorem profile (hs : 0 < s) (l n : ℕ) :
    norm2 n (z.e l) ≤ z.scale l * √(bill s n) := by
  induction l with
  | zero => simp [scale, norm2, z.initial]
  | succ l ih =>
    refine (z.layer hs l n).trans ?_
    rw [scale, add_mul _ (z.C l), mul_assoc (z.A l + 2 * z.B l)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ih (add_nonneg
      (z.An l) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (z.Bn l)))) _

theorem energy (hs : 0 < s) (l : ℕ) (D : ℝ) (hD : 0 ≤ D) (L : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ L i) (h : ∀ i, L i ≤ D * z.e l i) (n : ℕ) :
    ∑ i ∈ range n, L i ^ 2 ≤ (D * z.scale l)^2 * bill s n := by
  have h1 := norm_le n _ _ hn h
  rw [norm_scale _ _ _ hD] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (z.profile hs l n) hD)
  rw [← mul_assoc] at h2
  have h3 := pow_le_pow_left (show 0 ≤ norm2 n L from sqrt_nonneg _) h2 2
  have hb : 0 ≤ bill s n := sum_nonneg (fun _ _ => by unfold fee; positivity)
  rwa [sq_norm, mul_pow, sq_sqrt hb] at h3

end Stack
end Depth

namespace Model
variable (m : Model Θ X)

/-- All horizons of one fixed-depth model. The geometry and finite-flow
construction are derived here, given only the local bounds and a readout cap. -/
theorem stack_ever {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [Nontrivial G] [MeasurableSpace G] [BorelSpace G]
    (v : Θ → G) (hd : ∀ a b, m.d a b = dist (v a) (v b))
    (s : ℕ) (hs : 0 < s) (z : Depth.Stack s) (l : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ t, m.L t ≤ D * z.e l t) :
    let W := (D * z.scale l)^2 / s
    let C := W/2 + 5 * √((finrank ℝ G : ℝ) * W)
    m.oracle.ever ≤ 1 - exp (-C) ∧
      (m.finiteFlow (geometricNets m v hd) s).ever ≤ 1 - exp (-(C + 1 / s)) := by
  have hw (n : ℕ) : m.V n ≤ (D * z.scale l)^2 / s := by
    refine (z.energy hs l D hD m.L m.Ln h n).trans ?_
    simpa only [← mul_div_assoc, mul_one] using
      mul_le_mul_of_nonneg_left (bill_le s n hs) (sq_nonneg (D * z.scale l))
  exact ⟨m.oracle_ever (geometricNets m v hd) hw,
    m.finite_ever (geometricNets m v hd) hw s hs⟩

end Model

namespace Dense
variable {I H : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def Z (s : I → ℝ) := ∑ i, exp (s i)
def prob (s : I → ℝ) (i : I) := exp (s i) / Z s
def pool (s : I → ℝ) (v : I → H) := (Z s)⁻¹ • ∑ i, exp (s i) • v i

theorem Zpos (s : I → ℝ) : 0 < Z s := sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem shift (s t : I → ℝ) (D : ℝ) (h : ∀ i, s i - t i ≤ D) :
    log (Z s) - log (Z t) ≤ D := by
  rw [sub_le_iff_le_add, log_le_iff_le_exp (Zpos _), exp_add, exp_log (Zpos _)]
  unfold Z
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← exp_add, exp_le_exp]
  exact sub_le_iff_le_add.mp (h i)

theorem log_softmax (s t : I → ℝ) (D : ℝ) (h : ∀ i, |s i - t i| ≤ D) (i : I) :
    |log (prob s i) - log (prob t i)| ≤ 2 * D := by
  rw [prob, prob, log_div (exp_pos _).ne' (Zpos _).ne',
    log_div (exp_pos _).ne' (Zpos _).ne', log_exp, log_exp]
  have he := shift s t D (fun j => (abs_le.mp (h j)).2)
  have hf := shift t s D (fun j => by linarith [(abs_le.mp (h j)).1])
  have hg := abs_le.mp (h i)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem normalize (s : I → ℝ) (v : I → H) :
    Z s • pool s v = ∑ i, exp (s i) • v i := by
  rw [pool, smul_smul, mul_inv_cancel (Zpos s).ne', one_smul]

theorem pool_norm (s : I → ℝ) (v : I → H) (R : ℝ) (h : ∀ i, ‖v i‖ ≤ R) :
    ‖pool s v‖ ≤ R := by
  apply le_of_mul_le_mul_left _ (Zpos s)
  rw [← abs_of_pos (Zpos s), ← Real.norm_eq_abs, ← norm_smul, normalize, Real.norm_eq_abs,
    abs_of_pos (Zpos s), Z, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (h i) (exp_pos _).le

theorem exp_change {x y M : ℝ} (hx : x ≤ M) (hy : y ≤ M) :
    |exp x - exp y| ≤ exp M * |x-y| := by
  have h (a b : ℝ) (ha : a ≤ M) : exp a - exp b ≤ exp M * |a-b| := by
    have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add, add_sub_cancel] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ha) (abs_nonneg _))
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (a-b)) (exp_pos a).le]
  have h' := h y x hy
  rw [abs_sub_comm] at h'
  exact abs_le.mpr ⟨by linarith, h x y hx⟩

/-- Exact identity for two attention evaluations, with no derivative assumptions. -/
theorem difference (s t : I → ℝ) (v w : I → H) :
    Z s • (pool s v - pool t w) =
    ∑ i, (exp (s i) • (v i - w i) + (exp (s i) - exp (t i)) • (w i - pool t w)) := by
  have he (i : I) :
      exp (s i) • (v i - w i) + (exp (s i) - exp (t i)) • (w i - pool t w) =
      exp (s i) • v i - exp (s i) • pool t w -
      (exp (t i) • w i - exp (t i) • pool t w) := by
    simp only [sub_smul, smul_sub]
    abel
  rw [smul_sub, normalize]
  simp only [he, sum_sub_distrib, ← sum_smul]
  rw [← Z, ← Z, normalize t, sub_self, sub_zero]

/-- The denominator is the number of keys. Each individual key, value or
score difference pays the same inverse-length factor. -/
theorem head (s t : I → ℝ) (v w : I → H) (M R : ℝ)
    (hs : ∀ i, |s i| ≤ M) (ht : ∀ i, t i ≤ M) (hw : ∀ i, ‖w i‖ ≤ R) :
    ‖pool s v - pool t w‖ ≤ exp (2*M) / Fintype.card I *
      ∑ i, (‖v i - w i‖ + 2*R*|s i-t i|) := by
  have hz : (Fintype.card I : ℝ) * exp (-M) ≤ Z s := by
    have h := sum_le_sum (s := univ) (fun i _ => exp_le_exp.mpr (abs_le.mp (hs i)).1)
    simpa [Z] using h
  have hc : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ (mul_pos hc (exp_pos (-M)))
  have he : (Fintype.card I : ℝ) * exp (-M) * (exp (2*M) / Fintype.card I) = exp M := by
    rw [mul_comm _ (exp (-M)), mul_assoc, mul_div_cancel₀ _ hc.ne',
      ← exp_add, show -M+2*M = M by ring]
  rw [← mul_assoc _ (exp (2*M) / _), he]
  refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans ?_
  rw [← abs_of_pos (Zpos s), ← Real.norm_eq_abs, ← norm_smul, difference, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (abs_le.mp (hs i)).2) (norm_nonneg _)) ?_
  have H' : ‖w i - pool t w‖ ≤ 2*R := by
    linarith only [norm_sub_le (w i) (pool t w), hw i, pool_norm t w R hw]
  refine (mul_le_mul (exp_change (abs_le.mp (hs i)).2 (ht i)) H' (norm_nonneg _)
    (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Dense

namespace Flow
open Filter Topology
variable {P : Θ → Kernel X} (f : Flow P)

/-- The unread action is independent of the hidden label. None means
read now. A zero-mass node never needs to sample this law. -/
theorem decision (n : ℕ) (u : Word X n) (h : 0 < f.F n u) :
    ∃ pre : Law (Option X),
      (∀ x, f.F n u * pre.w (some x) = f.F (n+1) (push u x)) ∧
      f.F n u * pre.w none = f.F n u - ∑ x, f.F (n+1) (push u x) := by
  let w : Option X → ℝ
    | some x => f.F (n+1) (push u x)
    | none => f.F n u - ∑ x, f.F (n+1) (push u x)
  have hw (i) : 0 ≤ w i := by
    cases i with
    | none => exact sub_nonneg.mpr (f.step n u)
    | some x => exact f.nn _ _
  have tot : ∑ i, w i / f.F n u = 1 := by
    rw [← sum_div, Fintype.sum_option]
    simp only [w, sub_add_cancel, div_self h.ne']
  exact ⟨⟨fun i => w i / f.F n u, fun i => div_nonneg (hw i) h.le, tot⟩,
    fun x => mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne'⟩

theorem first_read (n : ℕ) :
    (∑ t ∈ range n, ∑ u : Word X t,
      (f.F t u - ∑ x, f.F (t+1) (push u x))) = f.risk n := by
  induction n with
  | zero => simp [risk, f.root, Word]
  | succ n ih =>
    rw [sum_range_succ, ih, risk, risk, sum_sub_distrib, sum_step (f.F (n+1))]
    ring

theorem limit : Tendsto f.risk atTop (𝓝 f.ever) := by
  apply tendsto_atTop_ciSup f.increasing
  refine ⟨1, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact sub_le_self _ (sum_nonneg fun y _ => f.nn n y)

end Flow

namespace Model
variable (m : Model Θ X) {p : ℕ}

/-- This counts one next-token row per candidate per replayed step.
It excludes net construction, arithmetic, storage, and post-read work. -/
def replayRows (N : Nets m p) (s n : ℕ) :=
  (n+1) * (N.T (m.level s n)).card

theorem replay_le (N : Nets m p) (s n k : ℕ) (h : m.A (n+1) * rad k ≤ fee s n) :
    m.replayRows N s n ≤ (n+1) * 2 ^ ((k+2) * p) := by
  classical
  have hl : m.level s n ≤ k := Nat.find_min' (m.fine (n+1) (fee_pos s n)) h
  apply Nat.mul_le_mul_left
  cases he : m.level s n with
  | zero =>
    have hu : N.T 0 ⊆ {m.ref} := fun a ha => mem_singleton.mpr (N.root a ha)
    have hc := card_le_card hu
    rw [card_singleton] at hc
    exact hc.trans (Nat.one_le_pow _ _ (by decide))
  | succ i =>
    rw [he] at hl
    exact (N.size i).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right p (Nat.add_le_add_right hl 2)))

end Model

end Lifetime

namespace Lifetime.Dense
variable {I H : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- One head followed by a Lipschitz residual map. The profile h charges
the exceptional write J once and the strict past at rate K. The U term
can include the query and self attention. The record distance d multiplies
both contributions, so no division by d is required. -/
theorem causal (s n : ℕ) (len : Fintype.card I = s+n+1)
    (a b : I → ℝ) (v w : I → H) (M R : ℝ)
    (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, b i ≤ M) (hw : ∀ i, ‖w i‖ ≤ R)
    (e : ℕ → ℝ) (h : I → ℝ) (A B U K J d out : ℝ) (hB : 0 ≤ B)
    (hitem : ∀ i, ‖v i - w i‖ + 2*R*|a i - b i| ≤ U * e n * d + h i)
    (hpast : ∑ i, h i ≤ (K * ∑ j ∈ range n, e j) * d + J * d)
    (hlocal : out ≤ A * e n * d + B * ‖pool a v - pool b w‖) :
    out ≤ ((A + B * exp (2*M) * U) * e n +
      (B * exp (2*M) * K) * Depth.avg s e n +
      (B * exp (2*M) * J) * Depth.injection s n) * d := by
  have hs := sum_le_sum (s := univ) (fun i _ => hitem i)
  have hc : ∑ i, (U * e n * d + h i) =
      (Fintype.card I : ℝ) * (U * e n * d) + ∑ i, h i := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [hc] at hs
  have he := (head a b v w M R ha hb hw).trans (mul_le_mul_of_nonneg_left
    (hs.trans (add_le_add_left hpast _)) (by positivity))
  refine hlocal.trans ((add_le_add_left (mul_le_mul_of_nonneg_left he hB) _).trans ?_)
  rw [len, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  unfold Depth.avg Depth.injection
  apply le_of_eq
  field_simp
  ring

def row (a : I → ℝ) : Law I where
  w := prob a
  nn := fun i => (div_pos (exp_pos (a i)) (Zpos a)).le
  total := by simp only [prob, ← sum_div]; exact div_self (Zpos a).ne'

variable {Θ : Type} {s : ℕ}

/-- Real logits with a pointwise last-layer readout bound give the
shared-support model used above. Temperature is included in K. -/
def fromLogits (z : Depth.Stack s) (l : ℕ) (K : ℝ) (hk : 0 ≤ K)
    (d : Θ → Θ → ℝ) (o : Θ) (hn : ∀ a b, 0 ≤ d a b) (hd : ∀ a b, d a b ≤ 1)
    (r : Θ → ∀ n, Word I n → I → ℝ)
    (h : ∀ a b n u i, |r a n u i - r b n u i| ≤ K * z.e l n * d a b) :
    Model Θ I where
  p := fun a n u => row (r a n u)
  ref := o
  d := d
  L := fun n => 2 * K * z.e l n
  diam := hd
  nn := hn
  Ln := fun n => mul_nonneg (mul_nonneg (by norm_num) hk) (z.nn l n)
  support := by
    intro a b n u i
    have hp (c : Θ) : 0 < (row (r c n u)).w i := div_pos (exp_pos _) (Zpos _)
    exact iff_of_false (hp a).ne' (hp b).ne'
  lip := by
    intro a b n u i
    exact (log_softmax _ _ _ (h a b n u) i).trans (le_of_eq (by ring))

end Lifetime.Dense

/- Kernel dependency audit. -/
#print axioms Lifetime.hoeffding
#print axioms Lifetime.Model.drift
#print axioms Lifetime.Model.path_mgf
#print axioms Lifetime.Model.worst_mean
#print axioms Lifetime.Model.common_mass
#print axioms Lifetime.Model.lifetime
#print axioms Lifetime.Model.finite_class
#print axioms Lifetime.pack
#print axioms Lifetime.cover_exists
#print axioms Lifetime.geometricNets
#print axioms Lifetime.Model.sandwich
#print axioms Lifetime.bill_le
#print axioms Lifetime.Flow.decision
#print axioms Lifetime.Flow.allocation
#print axioms Lifetime.Flow.first_read
#print axioms Lifetime.Flow.increasing
#print axioms Lifetime.Flow.limit
#print axioms Lifetime.Flow.optimal
#print axioms Lifetime.Model.oracle_ever
#print axioms Lifetime.Model.finite_ever
#print axioms Lifetime.Model.replay_le
#print axioms Lifetime.Pair.centered
#print axioms Lifetime.Pair.moment
#print axioms Lifetime.Pair.jump_le
#print axioms Lifetime.Pair.tv_paths
#print axioms Lifetime.Table.adjacent
#print axioms Lifetime.Table.uniform
#print axioms Lifetime.Examples.unequal_odds
#print axioms Lifetime.Examples.lost_leaf
#print axioms Lifetime.Examples.signs
#print axioms Lifetime.Examples.harmonic
#print axioms Lifetime.Cube.pair_bound
#print axioms Lifetime.Cube.floor_risk
#print axioms Lifetime.Cube.optimal
#print axioms Lifetime.Depth.hardy
#print axioms Lifetime.Depth.Stack.energy
#print axioms Lifetime.Model.stack_ever
#print axioms Lifetime.Dense.head
#print axioms Lifetime.Dense.causal
#print axioms Lifetime.Dense.log_softmax
#print axioms Lifetime.Dense.fromLogits
