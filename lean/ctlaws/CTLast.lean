import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Last-cut estimates over finite laws

Each pilot is a finite sequence of observations. A later pilot recomputes
the earlier statistic on its own observations. No independence across
pilots is used. Costs in the last section are expected absolute sample
means, before identifying them with walk probabilities.
-/

open Finset Real
open scoped BigOperators

noncomputable section
namespace CTLast

variable {α Ω : Type} [Fintype α] [Fintype Ω]

structure Law (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable (P : Law α)

def E (f : α → ℝ) : ℝ := ∑ x, P.mass x * f x

theorem mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : P.E f ≤ P.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

theorem congr {f g : α → ℝ} (h : ∀ x, f x = g x) : P.E f = P.E g :=
  congrArg P.E (funext h)

@[simp] theorem const (c : ℝ) : P.E (fun _ => c) = c := by
  rw [E, ← sum_mul, P.total, one_mul]

theorem add (f g : α → ℝ) :
    P.E (fun x => f x + g x) = P.E f + P.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (f g : α → ℝ) :
    P.E (fun x => f x - g x) = P.E f - P.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem scale (c : ℝ) (f : α → ℝ) :
    P.E (fun x => c * f x) = c * P.E f := by
  simp only [E, mul_sum, mul_left_comm c]

theorem sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    P.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.E (f i) := by
  simp only [E, mul_sum]
  rw [sum_comm]

theorem pos {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E f :=
  sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (h x)

theorem abs_le (f : α → ℝ) : |P.E f| ≤ P.E (fun x => |f x|) := by
  simpa only [E, abs_mul, abs_of_nonneg (P.nonneg _)] using
    (Finset.abs_sum_le_sum_abs (fun x => P.mass x * f x) univ)

open Classical in
def ind (A : Prop) : ℝ := if A then 1 else 0

@[simp] theorem yes {A : Prop} (h : A) : ind A = 1 := by simp [ind, h]
@[simp] theorem no {A : Prop} (h : ¬ A) : ind A = 0 := by simp [ind, h]
theorem ind_pos (A : Prop) : 0 ≤ ind A := by unfold ind; split <;> simp

def prob (A : α → Prop) := P.E (fun x => ind (A x))

theorem prob_pos (A : α → Prop) : 0 ≤ P.prob A := P.pos fun _ => ind_pos _

theorem prob_le_one (A : α → Prop) : P.prob A ≤ 1 := by
  refine le_trans (P.mono (g := fun _ => 1) ?_) (P.const 1).le
  intro x
  unfold ind
  split <;> simp

theorem cover {A : α → Prop} {k : ℕ} (B : ℕ → α → Prop)
    (h : ∀ x, A x → ∃ j < k, B j x) :
    P.prob A ≤ ∑ j ∈ range k, P.prob (B j) := by
  unfold prob
  rw [← P.sum (range k) (fun j x => ind (B j x))]
  apply P.mono
  intro x
  by_cases ha : A x
  · obtain ⟨j, hj, hb⟩ := h x ha
    rw [yes ha, ← yes hb]
    exact single_le_sum (f := fun i => ind (B i x)) (fun _ _ => ind_pos _) (mem_range.mpr hj)
  · rw [no ha]
    exact sum_nonneg fun _ _ => ind_pos _

end Law

/-- Each new observation has law P independently of the entire earlier prefix. -/
def IID (P : Law α) (Q : Law Ω) (T : ℕ → Ω → α) (n : ℕ) : Prop :=
  ∀ i < n, ∀ (g : Ω → ℝ) (f : α → ℝ),
    (∀ x y, (∀ k < i, T k x = T k y) → g x = g y) →
    Q.E (fun x => g x * f (T i x)) = Q.E g * P.E f

def total (T : ℕ → Ω → α) (n : ℕ) (f : α → ℝ) (x : Ω) : ℝ :=
  ∑ i ∈ range n, f (T i x)

def avg (T : ℕ → Ω → α) (n : ℕ) (f : α → ℝ) (x : Ω) : ℝ :=
  (n : ℝ)⁻¹ * total T n f x

variable {P : Law α} {Q : Law Ω} {T : ℕ → Ω → α} {n : ℕ}

theorem total_succ (f : α → ℝ) (x : Ω) :
    total T (n+1) f x = total T n f x + f (T n x) := sum_range_succ _ _

theorem total_prefix (f : α → ℝ) (x y : Ω)
    (h : ∀ k < n, T k x = T k y) : total T n f x = total T n f y :=
  sum_congr rfl fun k hk => congrArg f (h k (mem_range.mp hk))

theorem avg_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) (x : Ω) :
    avg T n f x ≤ avg T n g x :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) (by positivity)

namespace IID

theorem take (h : IID P Q T n) {m : ℕ} (hm : m ≤ n) : IID P Q T m :=
  fun i hi => h i (lt_of_lt_of_le hi hm)

theorem marginal (h : IID P Q T n) {i : ℕ} (hi : i < n) (f : α → ℝ) :
    Q.E (fun x => f (T i x)) = P.E f := by
  simpa using h i hi (fun _ => 1) f (fun _ _ _ => rfl)

theorem laplace (h : IID P Q T n) (f : α → ℝ) (c : ℝ) :
    Q.E (fun x => exp (c * total T n f x)) = (P.E (fun a => exp (c * f a))) ^ n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total_succ, mul_add, exp_add]
    rw [h n (by omega) (fun x => exp (c * total T n f x)) (fun a => exp (c * f a))
      (fun x y e => by dsimp; rw [total_prefix f x y e]), ih (h.take (by omega)), pow_succ]

end IID


/-! A single lower-tail estimate for the signed core, its square, and every
truncated tail. The second moment assumption allows either sign. -/

theorem laplace_step (f : α → ℝ) {b : ℝ} (hb : 0 < b)
    (hf : ∀ a, |f a| ≤ b) (hv : P.E (fun a => f a ^ 2) ≤ b * P.E f) :
    P.E (fun a => exp ((-1 / (4*b)) * f a)) ≤ exp (-3 * P.E f / (16*b)) := by
  let c := -1 / (4*b)
  calc
    _ ≤ P.E (fun a => 1 + c * f a + c^2 * f a^2) := by
      apply P.mono
      intro a
      have hu : |c * f a| ≤ 1 := by
        rw [abs_mul, show |c| = 1/(4*b) by
          dsimp [c]; rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 4*b)]]
        rw [div_mul_eq_mul_div, div_le_iff (by positivity : 0 < 4*b)]
        linarith [hf a]
      change exp (c * f a) ≤ _
      have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
      rw [mul_pow] at ht
      linarith
    _ ≤ 1 + c * P.E f + c^2 * (b * P.E f) := by
      rw [P.add, P.add, P.const, P.scale, P.scale]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hv (sq_nonneg c)) _
    _ = -3 * P.E f / (16*b) + 1 := by dsimp [c]; field_simp; ring
    _ ≤ _ := Real.add_one_le_exp _

theorem lower_tail (h : IID P Q T n) (hn : 0 < n)
    (f : α → ℝ) {b : ℝ} (hb : 0 < b)
    (hf : ∀ a, |f a| ≤ b) (hv : P.E (fun a => f a ^ 2) ≤ b * P.E f)
    (B : Ω → Prop) (hB : ∀ x, B x → avg T n f x ≤ P.E f / 2) :
    Q.prob B ≤ exp (-(n : ℝ) * P.E f / (16*b)) := by
  let c := -1 / (4*b)
  let d := (n : ℝ) * P.E f / (8*b)
  calc
    _ ≤ Q.E (fun x => exp d * exp (c * total T n f x)) := by
      apply Q.mono
      intro x
      by_cases hx : B x
      · rw [Law.yes hx, ← exp_add, ← exp_zero]
        apply Real.exp_le_exp_of_le
        have ht := hB x hx
        rw [avg, ← div_eq_inv_mul, div_le_iff (by positivity : (0 : ℝ) < n)] at ht
        rw [show d + c * total T n f x =
          (n * P.E f - 2 * total T n f x) / (8*b) by dsimp [d, c]; ring]
        exact div_nonneg (by linarith) (by positivity)
      · rw [Law.no hx]
        positivity
    _ = exp d * (P.E (fun a => exp (c * f a))) ^ n := by rw [Q.scale, h.laplace]
    _ ≤ exp d * exp (-3 * P.E f / (16*b)) ^ n := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left (P.pos fun _ => (exp_pos _).le)
        (laplace_step f hb hf hv) n) (exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← exp_add]; congr 1; dsimp [d]; ring

/-! A finite layer-cake argument. The weights are reciprocal decay rates.
The horizon L can be zero. -/

def envelope (r : ℝ) (L : ℕ) (z : ℝ) :=
  ∑ d ∈ range L, exp (-z / (r / 2^d))

def budget (r : ℝ) (L : ℕ) (z : ℝ) :=
  ∑ d ∈ range L, (r / 2^d) * exp (-z / (r / 2^d))

theorem exp_rectangle {a b c : ℝ} (hc : 0 < c) :
    (b-a) * exp (-b/c) ≤ c * exp (-a/c) - c * exp (-b/c) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((b-a)/c))
    (mul_pos hc (exp_pos (-b/c))).le
  rw [show exp ((b-a)/c) * (c * exp (-b/c)) = c * (exp ((b-a)/c) * exp (-b/c)) by ring, ← exp_add,
      show (b-a)/c + -b/c = -a/c by ring] at h
  have he : ((b-a)/c + 1) * (c * exp (-b/c)) = (b-a+c) * exp (-b/c) := by
    field_simp
    ring
  rw [he] at h
  linarith

theorem budget_step {r : ℝ} (hr : 0 < r) (L : ℕ) (a b : ℝ) :
    (b-a) * envelope r L b ≤ budget r L a - budget r L b := by
  unfold envelope budget
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun _ _ => exp_rectangle (by positivity)

theorem budget_pos {r : ℝ} (hr : 0 < r) (L : ℕ) (z : ℝ) : 0 ≤ budget r L z :=
  sum_nonneg fun _ _ => by positivity

theorem budget_zero {r : ℝ} (hr : 0 < r) (L : ℕ) : budget r L 0 ≤ 2*r := by
  have e : budget r L 0 = 2*r - 2*(r/2^L) := by
    simp only [budget, neg_zero, zero_div, exp_zero, mul_one]
    induction L with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [e]
  exact sub_le_self _ (by positivity)


theorem mean_of_envelope {r t : ℝ} {L : ℕ} (hr : 0 < r) (ht : 0 ≤ t)
    (Y : Ω → ℝ) (hp : ∀ z > t, Q.prob (fun x => z ≤ Y x) ≤ envelope r L z) :
    Q.E Y ≤ t + 2*r := by
  classical
  have layers (S : Finset ℝ) : ∀ a ≥ t, (∀ x, a < Y x → Y x ∈ S) →
      Q.E (fun x => max (Y x - a) 0) ≤ budget r L a := by
    induction S using Finset.induction_on_min with
    | h0 =>
      intro a _ hs
      refine le_trans ?_ (budget_pos hr L a)
      apply le_trans _ (Q.const 0).le
      apply Q.mono
      intro x
      exact max_le (sub_nonpos.mpr (le_of_not_gt fun hx => not_mem_empty _ (hs x hx))) le_rfl
    | step b S hb ih =>
      intro a ha hs
      by_cases h : a < b
      · have hnext := ih b (ha.trans h.le) (fun x hx =>
          (mem_insert.mp (hs x (h.trans hx))).resolve_left (ne_of_gt hx))
        calc
          _ ≤ Q.E (fun x => (b-a) * Law.ind (b ≤ Y x) + max (Y x - b) 0) := by
            apply Q.mono
            intro x
            by_cases hy : b ≤ Y x
            · rw [Law.yes hy, mul_one, max_eq_left (sub_nonneg.mpr (h.le.trans hy)),
                max_eq_left (sub_nonneg.mpr hy)]
              exact le_of_eq (by ring)
            · have e : Y x ≤ a := by
                by_contra! hx
                rcases mem_insert.mp (hs x hx) with he|he
                · exact hy he.ge
                · exact hy (hb _ he).le
              rw [Law.no hy, mul_zero, zero_add, max_eq_right (sub_nonpos.mpr e)]
              exact le_max_right _ _
          _ ≤ (b-a) * envelope r L b + budget r L b := by
            rw [Q.add, Q.scale]
            exact add_le_add (mul_le_mul_of_nonneg_left
              (hp b (ha.trans_lt h)) (sub_nonneg.mpr h.le)) hnext
          _ ≤ _ := by linarith [budget_step hr L a b]
      · exact ih a ha fun x hx =>
          (mem_insert.mp (hs x hx)).resolve_left (fun he => h (he ▸ hx))
  have hl := layers (univ.image Y) t le_rfl fun x _ => mem_image_of_mem Y (mem_univ x)
  have hu : budget r L t ≤ 2*r := by
    have hz := mul_nonneg ht (show 0 ≤ envelope r L t from sum_nonneg fun _ _ => (exp_pos _).le)
    linarith [budget_step hr L 0 t, budget_zero hr L]
  calc
    _ ≤ Q.E (fun x => t + max (Y x - t) 0) :=
      Q.mono fun x => by linarith [le_max_left (Y x - t) 0]
    _ ≤ _ := by rw [Q.add, Q.const]; exact add_le_add_left (hl.trans hu) _

theorem weighted_event {r t s : ℝ} {L : ℕ} (hr : 0 < r) (ht : 2*r ≤ t)
    (A : Ω → Prop) (hp : t < s → Q.prob A ≤ envelope r L s) :
    s * Q.prob A ≤ t := by
  by_cases h : t < s
  · have hs : 0 ≤ s := by linarith
    apply le_trans (mul_le_mul_of_nonneg_left (hp h) hs)
    linarith [budget_step hr L 0 s, budget_zero hr L, budget_pos hr L s]
  · exact (mul_le_mul_of_nonneg_right (le_of_not_gt h) (Q.prob_pos A)).trans
      (mul_le_of_le_one_right (by linarith) (Q.prob_le_one A))


/-! The pilot experiment. Write q = ε/C and t = 2δε. The initial
sample count is minimal among the tested counts. The final endpoint is kept separate. -/

def clip (X : α → ℝ) (b : ℝ) (a : α) := if |X a| ≤ b then X a else 0

def tail (X : α → ℝ) (A b : ℝ) (a : α) :=
  if A < |X a| ∧ |X a| ≤ b then |X a| else 0

theorem clip_bound (X : α → ℝ) {b : ℝ} (hb : 0 ≤ b) (a : α) : |clip X b a| ≤ b := by
  unfold clip
  split
  · assumption
  · rwa [abs_zero]

theorem tail_pos (X : α → ℝ) (A b : ℝ) (a : α) : 0 ≤ tail X A b a := by
  unfold tail
  split <;> simp

theorem tail_bound (X : α → ℝ) (A : ℝ) {b : ℝ} (hb : 0 ≤ b) (a : α) :
    |tail X A b a| ≤ b := by
  rw [abs_of_nonneg (tail_pos ..)]
  unfold tail
  split
  · exact ‹_ ∧ _›.2
  · assumption

theorem tail_mono (X : α → ℝ) (A : ℝ) {b c : ℝ} (h : b ≤ c) (a : α) :
    tail X A b a ≤ tail X A c a := by
  by_cases ha : A < |X a| ∧ |X a| ≤ b
  · simp [tail, ha.1, ha.2, ha.2.trans h]
  · rw [show tail X A b a = 0 by simp [tail, ha]]
    exact tail_pos ..

/-- Right-closed intervals telescope even at atoms on a boundary. -/
theorem piece (X : α → ℝ) {A b c : ℝ} (h : A ≤ b) (k : b ≤ c) (a : α) :
    |clip X c a - clip X b a| = tail X A c a - tail X A b a := by
  by_cases hb : |X a| ≤ b
  · simp [clip, tail, hb, hb.trans k]
  · have ha := h.trans_lt (lt_of_not_ge hb)
    by_cases hc : |X a| ≤ c <;> simp [clip, tail, hb, hc, ha]

structure Plan where
  A : ℝ
  q : ℝ
  t : ℝ
  L : ℕ
  n : ℕ → ℕ
  hA : 0 < A
  hq : 0 < q
  ht : 0 ≤ t
  size : ∀ j < L, 2^j * A ≤ n j * q
  first : ∀ j < L, n 0 ≤ n j

namespace Plan
variable (d : Plan)

def b (j : ℕ) := 2^j * d.A

@[simp] theorem base : d.b 0 = d.A := by simp [b]

theorem bp (i : ℕ) : 0 < d.b i := mul_pos (by positivity) d.hA

theorem ordered : Monotone d.b := fun _ _ h =>
  mul_le_mul_of_nonneg_right (pow_le_pow_right (by norm_num : (1:ℝ) ≤ 2) h) d.hA.le

theorem start (i : ℕ) : d.A ≤ d.b i := by simpa using d.ordered (Nat.zero_le i)

theorem np {j : ℕ} (hj : j < d.L) : 0 < d.n j := by
  have h := lt_of_lt_of_le (d.bp j) (d.size j hj)
  by_contra! hc
  simp [Nat.eq_zero_of_le_zero hc] at h

theorem decay {i k : ℕ} (hj : i + k < d.L) {z m : ℝ} (hz : 0 ≤ z) (hm : z ≤ m) :
    exp (-(d.n (i+k) : ℝ) * m / (16*d.b i)) ≤ exp (-z / (16*d.q / 2^k)) := by
  have hb := d.bp i
  have hq := d.hq
  have hn : 2^k * d.b i ≤ (d.n (i+k) : ℝ) * d.q := by
    convert d.size (i+k) hj using 1
    rw [b, pow_add]; ring
  have he := mul_le_mul hn hm hz (by positivity)
  apply exp_le_exp_of_le
  rw [div_div_eq_mul_div, div_le_div_iff (by positivity) (by positivity)]
  linarith

end Plan

/- Zero denotes no accepted test. An accepted j is encoded by j+1. -/
open Classical in
def last (F : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | k+1 => if F k then k+1 else last F k

theorem last_spec (F : ℕ → Prop) (k : ℕ) :
    last F k = 0 ∨ ∃ j < k, F j ∧ last F k = j+1 := by
  classical
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [last]
    split
    · exact Or.inr ⟨k, by omega, by assumption, rfl⟩
    · rcases ih with h|⟨j,hj,hf,he⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, hf, he⟩

theorem before_last {F : ℕ → Prop} {j k : ℕ} (hj : j < k) (h : F j) :
    j < last F k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [last]
    split
    · exact hj
    · have : j ≠ k := by rintro rfl; contradiction
      exact ih (by omega)

def endpoint (d : Plan) (F : ℕ → Prop) (k : ℕ) := d.b (last F k - 1)

structure Study (α Ω : Type) [Fintype α] [Fintype Ω] where
  d : Plan
  P : Law α
  Q : Law Ω
  X : α → ℝ
  T : ℕ → ℕ → Ω → α
  iid : ∀ j < d.L, IID P Q (T j) (d.n j)

namespace Study
variable (S : Study α Ω)

def Y := clip S.X S.d.A
def W (a : α) := S.Y a ^ 2 / S.d.A
def D (i : ℕ) := tail S.X S.d.A (S.d.b i)
def u (i : ℕ) := S.P.E (S.D i)
def s := max |S.P.E S.Y| (S.P.E S.W)

def test (j : ℕ) (f : α → ℝ) := avg (S.T j) (S.d.n j) f

def pass (x : Ω) (j : ℕ) : Prop :=
  |S.test j S.Y x| ≤ S.d.t/2 ∧ S.test j S.W x ≤ S.d.t/2 ∧
  S.test j (S.D j) x ≤ S.d.t/2

def anyCut (x : Ω) := last (S.pass x) S.d.L ≠ 0

/-- Index zero has empty tail, so this also gives the no-cut value. -/
def U (x : Ω) := S.u (last (S.pass x) S.d.L - 1)

@[simp] theorem u_zero : S.u 0 = 0 := by
  unfold u D
  rw [S.d.base]
  have e : tail S.X S.d.A S.d.A = fun _ => 0 := by
    funext a
    exact if_neg (fun h => (not_lt_of_ge h.2) h.1)
  rw [e, S.P.const]

theorem dom {i j : ℕ} (h : i ≤ j) (x : Ω) :
    S.test j (S.D i) x ≤ S.test j (S.D j) x :=
  avg_mono (tail_mono _ _ (S.d.ordered h)) x

theorem hit_of_last {z : ℝ} (hz : 0 < z) (x : Ω) (hx : z ≤ S.U x) :
    ∃ j < S.d.L, S.pass x j ∧ z ≤ S.u j := by
  unfold U at hx
  rcases last_spec (S.pass x) S.d.L with h|⟨j,hj,hpass,he⟩
  · simp [h] at hx
    linarith
  · exact ⟨j, hj, hpass, by simpa [he] using hx⟩


theorem bounded_second {f : α → ℝ} {b : ℝ} (h0 : ∀ a, 0 ≤ f a)
    (h1 : ∀ a, |f a| ≤ b) :
    P.E (fun a => f a ^ 2) ≤ b * P.E f := by
  rw [← P.scale]
  exact P.mono fun a => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h1 a)) (h0 a)

/-- At any later cut, recompute D_i on that later batch, retaining b_i. -/
theorem retest {i k : ℕ} {z : ℝ} (hz : S.d.t < z) (hi : z ≤ S.u i)
    (hj : i+k < S.d.L) :
    S.Q.prob (fun x => S.pass x (i+k)) ≤
      exp (-(S.d.n (i+k) : ℝ) * S.u i / (16*S.d.b i)) := by
  have hf : ∀ a, |S.D i a| ≤ S.d.b i :=
    tail_bound _ _ (S.d.bp i).le
  apply lower_tail (S.iid _ hj) (S.d.np hj) (S.D i) (S.d.bp i) hf
    (bounded_second (fun a => tail_pos _ _ _ a) hf)
  intro x hx
  have he := (S.dom (Nat.le_add_right i k) x).trans hx.2.2
  exact he.trans (div_le_div_of_nonneg_right (hz.le.trans hi) (by norm_num))

/-- Equation (5), first inequality after reindexing by the first crossing. -/
theorem first_crossing {z : ℝ} (hz : S.d.t < z) {i : ℕ} (hi : z ≤ S.u i)
    (hfirst : ∀ j < i, S.u j < z) :
    S.Q.prob (fun x => z ≤ S.U x) ≤
      ∑ k ∈ range (S.d.L-i), exp (-(S.d.n (i+k) : ℝ) * S.u i / (16*S.d.b i)) := by
  apply le_trans (S.Q.cover (k := S.d.L-i) (fun k x => S.pass x (i+k)) ?_)
  · exact sum_le_sum fun k hk => S.retest hz hi (by have := mem_range.mp hk; omega)
  intro x hx
  obtain ⟨j,hj,hpass,hjz⟩ := S.hit_of_last (S.d.ht.trans_lt hz) x hx
  have hij : i ≤ j := le_of_not_gt fun h => not_lt.mpr hjz (hfirst j h)
  exact ⟨j-i, by omega, by simpa only [Nat.add_sub_of_le hij] using hpass⟩

theorem geometric_tail {z : ℝ} (hz : S.d.t < z) {i : ℕ} (hi : z ≤ S.u i)
    (hfirst : ∀ j < i, S.u j < z) :
    S.Q.prob (fun x => z ≤ S.U x) ≤ envelope (16*S.d.q) (S.d.L-i) z := by
  apply le_trans (S.first_crossing hz hi hfirst)
  apply sum_le_sum
  intro k hk
  apply S.d.decay _ (S.d.ht.trans hz.le) hi
  have := mem_range.mp hk
  omega

/-- Equation (5), including the case of no crossing. -/
theorem tail_probability (z : ℝ) (hz : S.d.t < z) :
    S.Q.prob (fun x => z ≤ S.U x) ≤ envelope (16*S.d.q) S.d.L z := by
  classical
  by_cases h : ∃ i, i < S.d.L ∧ z ≤ S.u i
  · obtain ⟨hi, hu⟩ := Nat.find_spec h
    apply le_trans (S.geometric_tail hz hu (fun j hj =>
      lt_of_not_ge fun he => Nat.find_min h hj ⟨hj.trans hi, he⟩))
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      fun _ _ _ => (exp_pos _).le
  · have he : S.Q.prob (fun x => z ≤ S.U x) = 0 := by
      refine (S.Q.congr (g := fun _ => 0) ?_).trans (S.Q.const 0)
      intro x
      apply Law.no
      intro hx
      obtain ⟨j,hj,_,he⟩ := S.hit_of_last (S.d.ht.trans_lt hz) x hx
      exact h ⟨j,hj,he⟩
    rw [he]
    exact sum_nonneg fun _ _ => (exp_pos _).le

theorem tail_mean : S.Q.E S.U ≤ S.d.t + 32*S.d.q := by
  have h := mean_of_envelope (mul_pos (by norm_num) S.d.hq) S.d.ht S.U S.tail_probability
  linarith

theorem Y_second : S.P.E (fun a => S.Y a ^ 2) = S.d.A * S.P.E S.W := by
  rw [← S.P.scale]
  exact S.P.congr fun a => (mul_div_cancel₀ _ S.d.hA.ne').symm

theorem W_pos (a : α) : 0 ≤ S.W a := div_nonneg (sq_nonneg _) S.d.hA.le

theorem W_bound (a : α) : |S.W a| ≤ S.d.A := by
  rw [abs_of_nonneg (S.W_pos a), W, div_le_iff S.d.hA, ← sq]
  exact sq_le_sq.mpr ((clip_bound _ S.d.hA.le a).trans (le_abs_self _))

/-- Choose one fixed witness per law, before examining any batch. -/
theorem witness :
    ∃ f : α → ℝ, S.P.E f = S.s ∧ (∀ a, |f a| ≤ S.d.A) ∧
    S.P.E (fun a => f a ^ 2) ≤ S.d.A * S.P.E f ∧
    ∀ j x, S.pass x j → S.test j f x ≤ S.d.t/2 := by
  rcases le_total |S.P.E S.Y| (S.P.E S.W) with hw|hy
  · exact ⟨S.W, (max_eq_right hw).symm, S.W_bound,
      bounded_second S.W_pos S.W_bound, fun _ _ h => h.2.1⟩
  have h2 := S.Y_second.le.trans (mul_le_mul_of_nonneg_left hy S.d.hA.le)
  have hs : S.s = |S.P.E S.Y| := max_eq_left hy
  rcases le_total 0 (S.P.E S.Y) with hp|hn
  · rw [abs_of_nonneg hp] at h2 hs
    exact ⟨S.Y, hs.symm, clip_bound _ S.d.hA.le, h2,
      fun _ _ h => (le_abs_self _).trans h.1⟩
  · have he : S.P.E (fun a => - S.Y a) = |S.P.E S.Y| := by
      rw [abs_of_nonpos hn]
      simpa using S.P.scale (-1) S.Y
    refine ⟨fun a => - S.Y a, he.trans hs.symm, ?_, ?_, ?_⟩
    · intro a
      rw [abs_neg]
      exact clip_bound _ S.d.hA.le a
    · simp only [neg_sq, he]; exact h2
    · intro j x h
      have e : S.test j (fun a => -S.Y a) x = - S.test j S.Y x := by
        simp only [test, avg, total, sum_neg_distrib, mul_neg]
      rw [e]
      exact (neg_le_abs _).trans h.1

/-- Equation (4), with the finite number of terms. -/
theorem core_probability (hs : S.d.t < S.s) :
    S.Q.prob S.anyCut ≤ envelope (16*S.d.q) S.d.L S.s := by
  obtain ⟨f,hm,hf,hv,hpass⟩ := S.witness
  apply le_trans (S.Q.cover (k := S.d.L) (fun j x => S.pass x j) ?_)
  · apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    have he := S.d.decay (i := 0) (k := j) (by simpa using hj')
      (S.d.ht.trans hs.le) hm.ge
    rw [zero_add, S.d.base] at he
    apply le_trans _ he
    apply lower_tail (S.iid _ hj') (S.d.np hj') f S.d.hA hf hv
    intro x hx
    rw [hm]
    exact (hpass j x hx).trans (by linarith)
  · intro x hx
    rcases last_spec (S.pass x) S.d.L with h|⟨j,hj,hp,_⟩
    · exact (hx h).elim
    · exact ⟨j,hj,hp⟩

end Study


/-! Main tape. The sample length is fixed here. No independence between
walks or between the several averages on the same tape is required. -/

def price (Q : Law Ω) (T : ℕ → Ω → α) (n : ℕ) (f : α → ℝ) :=
  Q.E (fun x => |avg T n f x|)

theorem price_split (Q : Law Ω) (T : ℕ → Ω → α) (n : ℕ) (f g : α → ℝ) :
    price Q T n f ≤ price Q T n g + price Q T n (fun a => f a - g a) := by
  unfold price
  rw [← Q.add]
  apply Q.mono
  intro x
  have e : avg T n (fun a => f a - g a) x = avg T n f x - avg T n g x := by
    simp only [avg, total, sum_sub_distrib, mul_sub]
  rw [e, add_comm]
  exact le_trans (le_of_eq (by rw [sub_add_cancel] :
    |avg T n f x| = |avg T n f x - avg T n g x + avg T n g x|)) (abs_add _ _)

namespace IID

theorem avg_mean (h : IID P Q T n) (hn : 0 < n) (f : α → ℝ) :
    Q.E (avg T n f) = P.E f := by
  unfold avg total
  rw [Q.scale, Q.sum (range n) (fun i x => f (T i x))]
  rw [sum_congr rfl (g := fun _ => P.E f) (fun i hi => h.marginal (mem_range.mp hi) f)]
  simp [nsmul_eq_mul, ← mul_assoc, (by positivity : (n : ℝ) ≠ 0)]

theorem price_le (h : IID P Q T n) (hn : 0 < n) (f : α → ℝ) :
    price Q T n f ≤ P.E (fun a => |f a|) := by
  apply le_trans _ (h.avg_mean hn (fun a => |f a|)).le
  apply Q.mono
  intro x
  unfold avg total
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem centered_sum (h : IID P Q T n) (f : α → ℝ) (hf : P.E f = 0) :
    Q.E (fun x => total T n f x ^ 2) = n * P.E (fun a => f a ^ 2) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have cross := h n (by omega) (total T n f) f (fun x y e => total_prefix f x y e)
    rw [hf, mul_zero] at cross
    simp only [total_succ, add_sq, mul_assoc]
    rw [Q.add, Q.add, Q.scale, cross, ih (h.take (by omega)),
      h.marginal (Nat.lt_succ_self n) (fun a => f a ^ 2)]
    push_cast
    ring

theorem mean_square (h : IID P Q T n) (hn : 0 < n) (f : α → ℝ) :
    Q.E (fun x => (avg T n f x - P.E f)^2) ≤ P.E (fun a => f a^2) / n := by
  let g := fun a => f a - P.E f
  have hg : P.E g = 0 := by dsimp [g]; rw [P.sub, P.const, sub_self]
  have hv : P.E (fun a => g a^2) ≤ P.E (fun a => f a^2) := by
    have he (a : α) : g a^2 = f a^2 - (2 * P.E f) * f a + (P.E f)^2 := by
      dsimp [g]; ring
    simp only [he]
    rw [P.add, P.sub, P.scale, P.const]
    nlinarith [sq_nonneg (P.E f)]
  have hn' : (0:ℝ) < n := by positivity
  have he (x : Ω) : avg T n f x - P.E f = (n:ℝ)⁻¹ * total T n g x := by
    simp only [avg, total, g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  simp only [he, mul_pow]
  rw [Q.scale, h.centered_sum g hg]
  apply le_trans _ (div_le_div_of_nonneg_right hv hn'.le)
  exact le_of_eq (by field_simp; ring)

theorem price_error (h : IID P Q T n) (hn : 0 < n) (f : α → ℝ) :
    price Q T n f ≤ |P.E f| + √(P.E (fun a => f a^2) / n) := by
  let e := fun x => |avg T n f x - P.E f|
  have hv : Q.E (fun x => e x^2) ≤ P.E (fun a => f a^2) / n := by
    simpa only [e, sq_abs] using h.mean_square hn f
  have hsq : Q.E e ^ 2 ≤ Q.E (fun x => e x^2) := by
    have h0 := Q.pos (f := fun x => (e x - Q.E e)^2) (fun _ => sq_nonneg _)
    simp only [sub_sq] at h0
    have hm (x : Ω) : 2 * e x * Q.E e = (2 * Q.E e) * e x := by ring
    simp only [hm] at h0
    rw [Q.add, Q.sub, Q.scale, Q.const] at h0
    linarith
  have hu := Real.le_sqrt_of_sq_le (hsq.trans hv)
  calc
    _ ≤ Q.E (fun x => |P.E f| + e x) := by
      apply Q.mono
      intro x
      have ha := abs_add (P.E f) (avg T n f x - P.E f)
      rwa [add_sub_cancel] at ha
    _ ≤ _ := by rw [Q.add, Q.const]; exact add_le_add_left hu _

end IID


/-! The binomial horizon. Integrate over ℓ independent Bernoulli marks
by conditioning on the last mark. The parameter a is the second moment
of the full observation, even when the final interval is very small. -/

def binom (a : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m+1, f => (1-a) * binom a m f + a * binom a m (fun k => f (k+1))

namespace binom
variable (a : ℝ) (m : ℕ)

theorem const (c : ℝ) : binom a m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih => rw [binom, ih]; ring

theorem add (f g : ℕ → ℝ) :
    binom a m (fun k => f k + g k) = binom a m f + binom a m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [binom, ih, ih (fun k => f (k+1)) (fun k => g (k+1))]
    simp only [binom]
    ring

theorem scale (c : ℝ) (f : ℕ → ℝ) :
    binom a m (fun k => c * f k) = c * binom a m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [binom, ih, ih (fun k => f (k+1))]
    simp only [binom]
    ring

theorem mono (ha : 0 ≤ a) (hb : a ≤ 1) {f g : ℕ → ℝ} (h : ∀ k ≤ m, f k ≤ g k) :
    binom a m f ≤ binom a m g := by
  induction m generalizing f g with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    rw [binom, binom]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun k hk => h k (by omega)))
      (sub_nonneg.mpr hb)) (mul_le_mul_of_nonneg_left
      (ih (fun k hk => h (k+1) (by omega))) ha)

/-- Size bias picks one of the m+1 marks and forces it to be a success. -/
theorem bias (f : ℕ → ℝ) :
    binom a (m+1) (fun k => (k : ℝ) * f k) =
      ((m:ℝ)+1)*a * binom a m (fun k => f (k+1)) := by
  induction m generalizing f with
  | zero => simp [binom]
  | succ m ih =>
    have he (k : ℕ) : ((k+1:ℕ):ℝ) * f (k+1) = k * f (k+1) + f (k+1) := by
      push_cast; ring
    rw [binom, ih f]
    simp only [he]
    rw [add a (m+1) (fun k => k * f (k+1)) (fun k => f (k+1)),
        ih (fun k => f (k+1))]
    simp only [binom]
    push_cast
    ring

theorem nonzero : binom a m (fun k => (k:ℝ) * (k:ℝ)⁻¹) = 1 - (1-a)^m := by
  induction m with
  | zero => simp [binom]
  | succ m ih =>
    rw [binom, ih]
    have he : (fun k : ℕ => ((k+1:ℕ):ℝ) * ((k+1:ℕ):ℝ)⁻¹) = fun _ => 1 := by
      funext k
      exact mul_inv_cancel (by positivity)
    rw [he, const, pow_succ]
    ring

theorem reciprocal :
    a * binom a m (fun k => ((k:ℝ)+1)⁻¹) = (1-(1-a)^(m+1)) / ((m:ℝ)+1) := by
  have h := bias a m (fun k => (k:ℝ)⁻¹)
  rw [nonzero] at h
  push_cast at h
  rw [eq_div_iff (by positivity)]
  linarith

end binom

def horizon (m k : ℕ) := m * (k+1)

theorem horizon_bound {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    0 < horizon m k ∧ horizon m k ≤ horizon m m :=
  ⟨Nat.mul_pos hm (Nat.succ_pos _), Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)⟩

theorem horizon_error {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    √(a / horizon m k) ≤ (m : ℝ)⁻¹ / 2 + (a/2) * ((k:ℝ)+1)⁻¹ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [horizon, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have he : a / ((m:ℝ) * (k+1)) = (m:ℝ)⁻¹ * (a * ((k:ℝ)+1)⁻¹) := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [he]
  nlinarith [sq_nonneg ((m:ℝ)⁻¹ - a * ((k:ℝ)+1)⁻¹)]

theorem final_price {m : ℕ} (hm : 0 < m) (h : IID P Q T (horizon m m))
    (g : α → ℝ) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (hg : P.E (fun x => g x^2) ≤ a) :
    binom a m (fun k => price Q T (horizon m k) g) ≤ |P.E g| + (m:ℝ)⁻¹ := by
  calc
    _ ≤ binom a m (fun k => (|P.E g| + (m:ℝ)⁻¹/2) + (a/2) * ((k:ℝ)+1)⁻¹) := by
      apply binom.mono _ _ ha hb
      intro k hk
      obtain ⟨hp,hl⟩ := horizon_bound hm hk
      have he := (h.take hl).price_error hp g
      have hs := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hg
        (by positivity : 0 ≤ (horizon m k : ℝ)))
      linarith [horizon_error ha hm k]
    _ ≤ _ := by
      rw [binom.add, binom.const, binom.scale]
      have hu : a * binom a m (fun k => ((k:ℝ)+1)⁻¹) ≤ (m:ℝ)⁻¹ := by
        rw [binom.reciprocal, ← one_div]
        apply le_trans (div_le_div_of_nonneg_right
          (sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hb) (m+1))) (by positivity))
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith


/-! Fixed cut pattern. The endpoint defaults to A when no cut has been
taken, so its cumulative tail is zero. The actual prefix in that case
is the zero function, since even the core is still in the last interval. -/

variable {Γ : Type} [Fintype Γ]

def prefixPart (X : α → ℝ) (d : Plan) (F : ℕ → Prop) (k : ℕ) (a : α) :=
  if last F k = 0 then 0 else clip X (endpoint d F k) a

def residual (X : α → ℝ) (d : Plan) (F : ℕ → Prop) (k : ℕ) (a : α) :=
  X a - prefixPart X d F k a

def tailMass (P : Law α) (X : α → ℝ) (d : Plan) (F : ℕ → Prop) (k : ℕ) :=
  P.E (tail X d.A (endpoint d F k))

def coreError (P : Law α) (X : α → ℝ) (d : Plan) :=
  √(P.E (fun a => clip X d.A a ^ 2) / d.n 0)

def moment (P : Law α) (X : α → ℝ) := P.E (fun a => X a ^ 2)

theorem moment_limits (P : Law α) {X : α → ℝ} (hX : ∀ a, |X a| ≤ 1) :
    0 ≤ moment P X ∧ moment P X ≤ 1 := by
  refine ⟨P.pos (fun _ => sq_nonneg _), le_trans (P.mono (g := fun _ => 1) ?_) (P.const 1).le⟩
  intro a
  simpa using pow_le_pow_left (abs_nonneg _) (hX a) 2

theorem residual_moment (P : Law α) (X : α → ℝ) (d : Plan) (F : ℕ → Prop) (k : ℕ) :
    moment P (residual X d F k) ≤ moment P X := by
  apply P.mono
  intro a
  unfold residual prefixPart clip
  split
  · simp
  · split
    · simp [sq_nonneg]
    · simp

theorem mass_empty (P : Law α) (X : α → ℝ) (d : Plan) {F : ℕ → Prop} {k : ℕ}
    (h : last F k = 0) : tailMass P X d F k = 0 := by
  unfold tailMass endpoint
  rw [h, Nat.zero_sub, d.base]
  refine (P.congr (g := fun _ => 0) ?_).trans (P.const 0)
  exact fun _ => if_neg fun e => (not_lt_of_ge e.2) e.1

theorem endpoint_order (d : Plan) (F : ℕ → Prop) (k : ℕ) :
    d.A ≤ endpoint d F k ∧ endpoint d F k ≤ d.b k := by
  refine ⟨d.start _, d.ordered ?_⟩
  rcases last_spec F k with h|⟨j,hj,_,he⟩ <;> omega

theorem abs_piece (P : Law α) (X : α → ℝ) {A b c : ℝ} (h : A ≤ b) (k : b ≤ c) :
    P.E (fun a => |clip X c a - clip X b a|) =
      P.E (tail X A c) - P.E (tail X A b) := by
  rw [← P.sub]
  exact P.congr (piece X h k)

theorem abs_core_piece (P : Law α) (X : α → ℝ) {A b : ℝ} (h : A ≤ b) :
    P.E (fun a => |clip X b a - clip X A a|) = P.E (tail X A b) := by
  apply P.congr
  intro a
  rw [piece X (le_refl A) h, show tail X A A a = 0 from if_neg (fun e => (not_lt_of_ge e.2) e.1), sub_zero]

theorem residual_mean (P : Law α) (X : α → ℝ) (d : Plan) (F : ℕ → Prop) (k : ℕ) :
    |P.E (residual X d F k)| ≤ |P.E X| +
    Law.ind (last F k ≠ 0) * |P.E (clip X d.A)| + tailMass P X d F k := by
  by_cases h : last F k = 0
  · rw [mass_empty P X d h]
    have he : residual X d F k = X := by funext a; simp [residual, prefixPart, h]
    simp [he, h, Law.ind]
  · let g := clip X (endpoint d F k)
    let y := clip X d.A
    have hm : |P.E g - P.E y| ≤ tailMass P X d F k := by
      rw [← P.sub]
      exact (P.abs_le _).trans (abs_core_piece P X (endpoint_order d F k).1).le
    have hg := abs_add (P.E g - P.E y) (P.E y)
    rw [sub_add_cancel] at hg
    rw [Law.yes h, one_mul]
    have he : P.E (residual X d F k) = P.E X - P.E g := by
      rw [← P.sub]
      apply P.congr
      intro a
      simp only [residual, prefixPart, if_neg h, g]
    rw [he]
    change _ ≤ |P.E X| + |P.E y| + _
    linarith [abs_sub (P.E X) (P.E g)]

/- Sum the actual prices of the nonfinal intervals. Only successful
indices contribute, using their own lengths. -/
open Classical in
def early (R : Law Γ) (M : ℕ → Γ → α) (X : α → ℝ) (d : Plan) (F : ℕ → Prop) : ℕ → ℝ
  | 0 => 0
  | k+1 => early R M X d F k + if F k then
      price R M (d.n k) (fun a => clip X (d.b k) a - prefixPart X d F k a) else 0

variable {R : Law Γ} {M : ℕ → Γ → α}

theorem core_price (X : α → ℝ) (d : Plan) {j : ℕ} (hj : j < d.L)
    (h : IID P R M (d.n j)) :
    price R M (d.n j) (clip X d.A) ≤ |P.E (clip X d.A)| + coreError P X d := by
  apply le_trans (h.price_error (d.np hj) _)
  have hn := d.first j hj
  apply add_le_add_left
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left (P.pos fun _ => sq_nonneg _)
    (by exact_mod_cast d.np (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)) (by exact_mod_cast hn)


/-- All nonfinal pieces together, for any pattern F and any prefix of
the tests. No multiplicity factor for the number of accepted cuts. -/
theorem refinement (X : α → ℝ) (d : Plan) (F : ℕ → Prop)
    (hM : ∀ j < d.L, IID P R M (d.n j)) (k : ℕ) (hk : k ≤ d.L) :
    early R M X d F k ≤ Law.ind (last F k ≠ 0) *
      (|P.E (clip X d.A)| + coreError P X d) + tailMass P X d F k := by
  classical
  induction k with
  | zero =>
    rw [mass_empty P X d (show last F 0 = 0 from rfl)]
    simp [last, Law.ind, early]
  | succ k ih =>
    have hk' : k < d.L := hk
    specialize ih (Nat.le_of_lt hk')
    rw [early]
    by_cases hf : F k
    · have hl : last F (k+1) = k+1 := by simp [last, hf]
      have ht : tailMass P X d F (k+1) = P.E (tail X d.A (d.b k)) := by
        simp only [tailMass, endpoint, hl, Nat.add_sub_cancel]
      rw [if_pos hf, ht, hl, Law.yes (Nat.succ_ne_zero k), one_mul]
      rcases endpoint_order d F k with ⟨ha,hb⟩
      by_cases he : last F k = 0
      · rw [Law.no (not_not.mpr he), zero_mul, mass_empty P X d he, zero_add] at ih
        have e : (fun a => clip X (d.b k) a - prefixPart X d F k a) = clip X (d.b k) := by
          funext a; simp [prefixPart, he]
        rw [e]
        have ht' := (hM k hk').price_le (d.np hk')
          (fun a => clip X (d.b k) a - clip X d.A a)
        rw [abs_core_piece P X (d.start k)] at ht'
        exact (add_le_of_nonpos_left ih).trans
          ((price_split R M (d.n k) _ (clip X d.A)).trans
            (add_le_add (core_price X d hk' (hM k hk')) ht'))
      · rw [Law.yes he, one_mul] at ih
        have e : prefixPart X d F k = clip X (endpoint d F k) := by
          funext a; simp [prefixPart, he]
        rw [e]
        have ht' := (hM k hk').price_le (d.np hk')
          (fun a => clip X (d.b k) a - clip X (endpoint d F k) a)
        rw [abs_piece P X ha hb] at ht'
        unfold tailMass at ih
        linarith
    · have hl : last F (k+1) = last F k := by simp [last, hf]
      simpa only [if_neg hf, add_zero, tailMass, endpoint, hl] using ih

/-- Expected magnitude proxy conditional on pilots, integrating the
independent binomial horizon for the residual interval. -/
def cost (P : Law α) (R : Law Γ) (M : ℕ → Γ → α) (X : α → ℝ)
    (d : Plan) (m : ℕ) (F : ℕ → Prop) :=
  early R M X d F d.L + binom (moment P X) m
    (fun k => price R M (horizon m k) (residual X d F d.L))

/-- Equation (3). This statement needs neither successful tests nor a
distribution on cut patterns. -/
theorem fixed_pattern {X : α → ℝ} (hX : ∀ a, |X a| ≤ 1) (d : Plan)
    {m : ℕ} (hm : 0 < m) (hM : ∀ j < d.L, IID P R M (d.n j))
    (hV : IID P R M (horizon m m)) (F : ℕ → Prop) :
    cost P R M X d m F - |P.E X| ≤
      Law.ind (last F d.L ≠ 0) * (2 * |P.E (clip X d.A)| + coreError P X d)
        + 2 * tailMass P X d F d.L + (m:ℝ)⁻¹ := by
  obtain ⟨ha,hb⟩ := moment_limits P hX
  have hv := final_price hm hV _ ha hb (residual_moment P X d F d.L)
  have he := refinement X d F hM d.L le_rfl
  have hr := residual_mean P X d F d.L
  unfold cost
  linarith


namespace Study
variable (S : Study α Ω)

def coreCharge := 2 * |S.P.E S.Y| + coreError S.P S.X S.d

theorem core_estimate (hl : 0 < S.d.L) :
    S.coreCharge ≤ (9/4)*S.s + S.d.q := by
  have hs : |S.P.E S.Y| ≤ S.s := le_max_left _ _
  have hw : S.P.E S.W ≤ S.s := le_max_right _ _
  have hp := (abs_nonneg _).trans hs
  have hq := S.d.hq
  have hn : (0:ℝ) < S.d.n 0 := by exact_mod_cast S.d.np hl
  have hb : S.d.A ≤ (S.d.n 0 : ℝ) * S.d.q := by simpa using S.d.size 0 hl
  have he : coreError S.P S.X S.d ≤ S.s/4 + S.d.q := by
    unfold coreError
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    change S.P.E (fun a => S.Y a ^ 2) / _ ≤ _
    rw [S.Y_second, div_le_iff hn]
    have hm := mul_le_mul hb hw (S.P.pos S.W_pos) (by positivity)
    apply hm.trans
    have ha : S.d.q * S.s ≤ (S.s/4 + S.d.q)^2 := by
      nlinarith [sq_nonneg (S.s/4 - S.d.q)]
    linarith [mul_le_mul_of_nonneg_left ha hn.le]
  unfold coreCharge
  linarith

theorem core_mean (ht : 32*S.d.q ≤ S.d.t) :
    S.coreCharge * S.Q.prob S.anyCut ≤ (5/2)*S.d.t := by
  have h0 := S.Q.prob_pos S.anyCut
  have h1 := S.Q.prob_le_one S.anyCut
  have hq := S.d.hq
  by_cases hl : 0 < S.d.L
  · have h := weighted_event (by positivity : 0 < 16*S.d.q) (by linarith)
      S.anyCut S.core_probability
    have he := mul_le_mul_of_nonneg_right (S.core_estimate hl) h0
    linarith [mul_le_of_le_one_right hq.le h1]
  · have h : S.Q.prob S.anyCut = 0 := by
      have hz : S.d.L = 0 := Nat.eq_zero_of_not_pos hl
      simp [Law.prob, anyCut, hz, last, Law.ind]
    rw [h, mul_zero]
    have := S.d.ht
    positivity

/-- Average over the pilots, with the expected absolute sample mean
functional as the estimand. The total is uniform in the number of tests. -/
theorem mean_excess (hX : ∀ a, |S.X a| ≤ 1) {m : ℕ} (hm : 0 < m)
    (hM : ∀ j < S.d.L, IID S.P R M (S.d.n j)) (hV : IID S.P R M (horizon m m))
    (ht : 32*S.d.q ≤ S.d.t) :
    S.Q.E (fun x => cost S.P R M S.X S.d m (S.pass x)) - |S.P.E S.X| ≤
      (5/2)*S.d.t + 2*(S.d.t + 32*S.d.q) + (m:ℝ)⁻¹ := by
  calc
    _ = S.Q.E (fun x => cost S.P R M S.X S.d m (S.pass x) - |S.P.E S.X|) := by
      rw [S.Q.sub, S.Q.const]
    _ ≤ S.Q.E (fun x => S.coreCharge * Law.ind (S.anyCut x) + 2 * S.U x + (m:ℝ)⁻¹) := by
      apply S.Q.mono
      intro x
      rw [mul_comm S.coreCharge]
      exact fixed_pattern hX S.d hm hM hV (S.pass x)
    _ ≤ _ := by
      rw [S.Q.add, S.Q.add, S.Q.scale, S.Q.scale, S.Q.const]
      exact add_le_add_right (add_le_add (S.core_mean ht)
        (mul_le_mul_of_nonneg_left S.tail_mean (by norm_num))) _

theorem allowance {ε C : ℝ} (he : 0 < ε) (hc : 2048 ≤ C)
    (hq : S.d.q = ε / C) (ht : S.d.t = ε / 64)
    (hX : ∀ a, |S.X a| ≤ 1) {m : ℕ} (hm : C/ε ≤ (m:ℝ))
    (hM : ∀ j < S.d.L, IID S.P R M (S.d.n j)) (hV : IID S.P R M (horizon m m)) :
    S.Q.E (fun x => cost S.P R M S.X S.d m (S.pass x)) ≤ |S.P.E S.X| + ε := by
  have hc' : 0 < C := by linarith
  have hp : (0:ℝ) < m := lt_of_lt_of_le (div_pos hc' he) hm
  have hq' : S.d.q ≤ ε/2048 := by
    rw [hq]
    exact div_le_div_of_nonneg_left he.le (by norm_num) hc
  have hi : (m:ℝ)⁻¹ ≤ S.d.q := by
    rw [hq, ← inv_div]
    exact (inv_le_inv_of_le (div_pos hc' he) hm)
  have hh := S.mean_excess hX (by exact_mod_cast hp : 0 < m) hM hV (by linarith)
  linarith

end Study

/-- The rounded counts in §2 meet both constraints on the tested lengths.
No relation between L and A is needed for the §3 estimate. -/
def rounded (A ε C : ℝ) (L : ℕ) (hA : 0 < A) (he : 0 < ε) (hc : 0 < C) : Plan where
  A := A
  q := ε/C
  t := ε/64
  L := L
  n := fun j => ⌈C * (2^j * A) / ε⌉₊
  hA := hA
  hq := div_pos he hc
  ht := by positivity
  size := by
    intro j _
    have h := Nat.le_ceil (C * (2^j * A) / ε)
    rw [div_le_iff he] at h
    rw [← mul_div_assoc, le_div_iff hc]
    simpa only [mul_comm C] using h
  first := by
    intro j _
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ he.le
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right (by norm_num) (Nat.zero_le _)) hA.le

theorem paper_constant {p : ℝ} (hp : 1 < p) : 2048 ≤ 2^20 * (p+1) := by
  linarith


/-- The parameters of §2, with arbitrary L and arbitrary A > 0.
A pilot and a main tape each have only finitely many required prefixes. -/
theorem section_three (S : Study α Ω) {A ε p : ℝ} (hA : 0 < A)
    (he : 0 < ε) (hp : 1 < p) (L : ℕ)
    (hd : S.d = rounded A ε (2^20*(p+1)) L hA he
      (lt_of_lt_of_le (by norm_num) (paper_constant hp)))
    (hX : ∀ a, |S.X a| ≤ 1)
    (hM : ∀ j < S.d.L, IID S.P R M (S.d.n j))
    (hV : IID S.P R M (horizon ⌈2^20*(p+1)/ε⌉₊ ⌈2^20*(p+1)/ε⌉₊)) :
    S.Q.E (fun x => cost S.P R M S.X S.d ⌈2^20*(p+1)/ε⌉₊ (S.pass x)) ≤
      |S.P.E S.X| + ε :=
  S.allowance he (paper_constant hp) (by rw [hd]; rfl) (by rw [hd]; rfl)
    hX (Nat.le_ceil _) hM hV

/-! Nonvacuity of the IID hypothesis. Extend any tape by one fresh
finite coordinate. The unused infinite suffix has no distributional
requirements. -/

namespace Law

def prod (Q : Law Ω) (P : Law α) : Law (Ω × α) where
  mass z := Q.mass z.1 * P.mass z.2
  nonneg z := mul_nonneg (Q.nonneg _) (P.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, P.total, mul_one, Q.total]

theorem prod_E (Q : Law Ω) (P : Law α) (f : Ω × α → ℝ) :
    (Q.prod P).E f = Q.E (fun x => P.E (fun a => f (x,a))) := by
  unfold E
  rw [Fintype.sum_prod_type]
  simp only [prod, mul_assoc, mul_sum]

end Law

def extend (T : ℕ → Ω → α) (n i : ℕ) (z : Ω × α) :=
  if i = n then z.2 else T i z.1

theorem IID.extend_one (h : IID P Q T n) : IID P (Q.prod P) (extend T n) (n+1) := by
  intro i hi g f hg
  have past (x : Ω) (a b : α) : g (x,a) = g (x,b) := by
    apply hg
    intro k hk
    simp [extend, show k ≠ n by omega]
  have hE (x : Ω) (a : α) : P.E (fun b => g (x,b)) = g (x,a) := by
    exact (P.congr (fun b => past x b a)).trans (P.const _)
  rw [Law.prod_E, Law.prod_E]
  by_cases e : i = n
  · rw [← mul_comm (P.E f), ← Q.scale]
    apply Q.congr
    intro x
    rw [mul_comm (P.E f), ← P.scale _ f]
    apply P.congr
    intro a
    dsimp only
    rw [hE x a]
    simp [extend, e, mul_comm]
  · rw [← h i (by omega) (fun x => P.E (fun a => g (x,a))) f (by
      intro x y hxy
      apply P.congr
      intro a
      apply hg
      intro k hk
      simp [extend, show k ≠ n by omega, hxy k hk])]
    apply Q.congr
    intro x
    dsimp only
    rw [mul_comm _ (f _), ← P.scale]
    apply P.congr
    intro a
    simp [extend, e, mul_comm]

theorem finite_tape (P : Law α) (n : ℕ) :
    ∃ (β : Type) (_ : Fintype β) (B : Law β) (T : ℕ → β → α), IID P B T n := by
  induction n with
  | zero => exact ⟨α, inferInstance, P, fun _ a => a, fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    obtain ⟨β,hβ,B,T,h⟩ := ih
    exact ⟨β × α, inferInstance, B.prod P, extend T n, h.extend_one⟩


/-! Refutation of a tempting replacement. Testing only the newest
shell lets a single atom escape even when every batch is deterministic. -/

def Study.shellPass (S : Study α Ω) (x : Ω) (j : ℕ) : Prop :=
  |S.test j S.Y x| ≤ S.d.t/2 ∧ S.test j S.W x ≤ S.d.t/2 ∧
    S.test j (tail S.X (S.d.b (j-1)) (S.d.b j)) x ≤ S.d.t/2

namespace Shell

def point : Law Unit where
  mass := fun _ => 1
  nonneg := fun _ => zero_le_one
  total := by simp

def exampleLaw (C : ℝ) (hc : 2048 ≤ C) : Study Unit Unit where
  d := rounded (1/8) (1/8) C 3 (by norm_num) (by norm_num) (by linarith)
  P := point
  Q := point
  X := fun _ => 1/4
  T := fun _ _ _ => ()
  iid := by
    intro _ _ _ _ g f _
    simp [Law.E, point]

variable (C : ℝ) (hc : 2048 ≤ C)

theorem accepted (x : Unit) : (exampleLaw C hc).shellPass x 2 := by
  let S := exampleLaw C hc
  have hy : S.Y = fun _ => 0 := by
    funext _
    change (if |(1:ℝ)/4| ≤ 1/8 then (1:ℝ)/4 else 0) = 0
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
    norm_num
  have hw : S.W = fun _ => 0 := by funext a; simp [Study.W, hy]
  have hd : tail S.X (S.d.b (2-1)) (S.d.b 2) = fun _ => 0 := by
    funext a
    apply if_neg
    intro h
    have he : S.d.b (2-1) < |S.X a| := h.1
    change (2:ℝ)^1 * (1/8) < |(1:ℝ)/4| at he
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at he
    norm_num at he
  have ht : S.test 2 (fun _ => 0) x = 0 := by simp [Study.test, avg, total]
  change S.shellPass x 2
  unfold Study.shellPass
  rw [hy, hw, hd, ht, abs_zero]
  have hp := div_nonneg S.d.ht (by norm_num : (0:ℝ) ≤ 2)
  exact ⟨hp,hp,hp⟩

theorem failure :
    let S := exampleLaw C hc
    let U' := fun x => S.u (last (S.shellPass x) S.d.L - 1)
    S.Q.E U' = 1/4 ∧ S.d.t + 32*S.d.q < S.Q.E U' := by
  intro S U'
  have he : S.Q.E U' = 1/4 := by
    apply (S.Q.congr (g := fun _ => 1/4) _).trans (S.Q.const _)
    intro x
    have hl : last (S.shellPass x) 3 = 3 := by
      rw [last, if_pos (accepted C hc x)]
    change S.u (last (S.shellPass x) 3 - 1) = 1/4
    rw [hl]
    apply (S.P.congr (g := fun _ => 1/4) _).trans (S.P.const _)
    intro _
    change (if (1:ℝ)/8 < |(1:ℝ)/4| ∧ |(1:ℝ)/4| ≤ 2^2*(1/8) then |(1:ℝ)/4| else 0) = 1/4
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
    norm_num
  refine ⟨he, ?_⟩
  rw [he]
  change (1:ℝ)/8/64 + 32*((1:ℝ)/8/C) < 1/4
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num : (0:ℝ) < 2048) hc
  linarith

end Shell


#print axioms lower_tail
#print axioms mean_of_envelope
#print axioms Study.dom
#print axioms Study.retest
#print axioms Study.first_crossing
#print axioms Study.tail_probability
#print axioms Study.tail_mean
#print axioms Study.core_probability
#print axioms binom.reciprocal
#print axioms final_price
#print axioms refinement
#print axioms fixed_pattern
#print axioms Study.mean_excess
#print axioms section_three
#print axioms finite_tape
#print axioms Shell.failure

end CTLast
