import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

noncomputable section
namespace TrStock

/-! Finite-population Bellman bounds, equations (5)–(8) of the stock argument.
    All expectations below use the fair law. The price is already tilted. -/

/-- Maximum over a finite menu, including the option of stopping for zero. -/
def best {I : Type*} (s : Finset I) (f : I → ℝ) : ℝ := by
  classical
  exact (insert 0 (s.image f)).sup' (insert_nonempty _ _) id

theorem best_le_iff {I : Type*} {s : Finset I} {f : I → ℝ} {z : ℝ} :
    best s f ≤ z ↔ 0 ≤ z ∧ ∀ i ∈ s, f i ≤ z := by
  classical
  simp [best, Finset.sup'_le_iff]

theorem best_nonneg {I : Type*} (s : Finset I) (f : I → ℝ) : 0 ≤ best s f :=
  (best_le_iff.mp (le_refl (best s f))).1

/-- One unit of depletion is one completed cell, even for adaptive probes. -/
def loss (N q : ℕ) : ℝ := min 1 ((q : ℝ) / N)

theorem loss_bounds (N q : ℕ) : 0 ≤ loss N q ∧ loss N q ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), min_le_left _ _⟩

@[simp] theorem loss_zero (N : ℕ) : loss N 0 = 0 := by simp [loss]

theorem loss_saturated {N q : ℕ} (hN : 0 < N) (h : N ≤ q) : loss N q = 1 := by
  exact min_eq_left ((one_le_div (by exact_mod_cast hN : (0 : ℝ) < N)).mpr (by exact_mod_cast h))

structure Scale where
  R : ℝ
  pStar : ℝ
  pos : 0 < pStar
  le_R : pStar ≤ R

namespace Scale
variable (s : Scale)

def A : ℝ := s.R / s.pStar - 1
def a (N q : ℕ) : ℝ := s.A * ((q : ℝ) + s.A) / N
def cap (N q : ℕ) : ℝ := min 1 (s.a N q)
def t (N q : ℕ) : ℝ := loss N q + (1 - loss N q) * s.cap N (q+1)

theorem R_pos : 0 < s.R := s.pos.trans_le s.le_R
theorem A_nonneg : 0 ≤ s.A := sub_nonneg.mpr ((one_le_div s.pos).mpr s.le_R)

theorem cap_bounds (N q : ℕ) : 0 ≤ s.cap N q ∧ s.cap N q ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (mul_nonneg s.A_nonneg
    (add_nonneg (Nat.cast_nonneg _) s.A_nonneg)) (Nat.cast_nonneg _)), min_le_left _ _⟩

theorem cap_mono {q r : ℕ} (N : ℕ) (h : q ≤ r) : s.cap N q ≤ s.cap N r := by
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (by exact_mod_cast h) _) s.A_nonneg) (Nat.cast_nonneg _)

theorem cap_free {N q : ℕ} (h : s.R = s.pStar) : s.cap N q = 0 := by
  simp [cap, a, A, h, div_self s.pos.ne']

theorem t_bounds (N q : ℕ) : 0 ≤ s.t N q ∧ s.t N q ≤ 1 := by
  obtain ⟨he, he'⟩ := loss_bounds N q
  obtain ⟨hb, hb'⟩ := s.cap_bounds N (q+1)
  unfold t
  refine ⟨add_nonneg he (mul_nonneg (sub_nonneg.mpr he') hb), ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr he')]

theorem t_saturated {N q : ℕ} (hN : 0 < N) (hq : N ≤ q) : s.t N q = 1 := by
  simp [t, loss_saturated hN hq]

theorem t_le (N q : ℕ) : s.t N q ≤ (q : ℝ) / N + s.a N (q+1) := by
  apply add_le_add (min_le_right _ _)
  exact (mul_le_of_le_one_left (s.cap_bounds N (q+1)).1
    (sub_le_self _ (loss_bounds N q).1)).trans (min_le_right _ _)

/-- The exact coefficient identity. No division by A or by the current count. -/
theorem backward_identity (N q : ℕ) :
    ((q : ℝ) / N + s.a N (q+1)) * (1 - s.pStar / s.R) = s.a N q := by
  have hi : s.R / s.pStar * (s.pStar / s.R) = 1 := by
    rw [div_mul_div_comm, mul_comm s.pStar s.R, div_self (mul_ne_zero s.R_pos.ne' s.pos.ne')]
  have hf : s.R / s.pStar * (1 - s.pStar / s.R) = s.A := by
    rw [mul_sub, mul_one, hi, A]
  calc
    _ = (((q : ℝ) + s.A) / N * (s.R / s.pStar)) * (1 - s.pStar / s.R) := by
      unfold a A
      push_cast
      ring
    _ = _ := by rw [mul_assoc, hf]; unfold a; ring

theorem t_first {N q : ℕ} (hN : 0 < N) (hq : q ≤ 1) :
    s.t N q ≤ (s.R / s.pStar)^2 / N := by
  have n : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (q : ℝ) ≤ 1 := by exact_mod_cast hq
  calc
    _ ≤ _ := s.t_le N q
    _ ≤ 1 / (N : ℝ) + s.a N (1+1) := by
      apply add_le_add (div_le_div_of_nonneg_right hq' n.le)
      unfold a
      apply div_le_div_of_nonneg_right _ n.le
      apply mul_le_mul_of_nonneg_left _ s.A_nonneg
      push_cast
      linarith only [hq']
    _ = _ := by unfold a A; push_cast; ring

/-- For sufficiently large inventories, the loss and the next cap are both
    unclipped at q = 1. This isolates the slack in the square in (5). -/
theorem t_one_exact {N : ℕ} (hN : 0 < N) (hwide : (s.R / s.pStar)^2 - 1 ≤ (N : ℝ)) :
    (N : ℝ) * s.t N 1 = (s.R / s.pStar)^2 - ((s.R / s.pStar)^2 - 1) / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have he : loss N 1 = 1 / (N : ℝ) := by
    rw [loss, Nat.cast_one, min_eq_right ((div_le_one hn).mpr h1)]
  have ha : s.a N (1+1) = ((s.R / s.pStar)^2 - 1) / N := by
    unfold a A
    push_cast
    ring
  unfold t
  rw [he, cap, ha, min_eq_right ((div_le_one hn).mpr hwide), mul_add,
    mul_div_cancel₀ _ hn.ne', mul_left_comm (N : ℝ), mul_div_cancel₀ _ hn.ne']
  ring

/-- Refutation test. No smaller leading constant works for the scalar t at
    q = 1, even eventually. This says nothing about attainability by a tariff. -/
theorem square_sharp {C : ℝ} (hc : C < (s.R / s.pStar)^2) (start : ℕ) :
    ∃ N : ℕ, start < N ∧ C / (N : ℝ) < s.t N 1 := by
  let r := (s.R / s.pStar)^2
  obtain ⟨N, hn⟩ := exists_nat_gt (max (start : ℝ) (max (r-1) ((r-1)/(r-C))))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  obtain ⟨hw, hd⟩ := max_lt_iff.mp hn₂
  have hN : (0 : ℝ) < N := (Nat.cast_nonneg _).trans_lt hn₁
  have hsmall : (r-1)/(N : ℝ) < r-C := by
    rw [div_lt_iff hN, mul_comm (r-C)]
    exact (div_lt_iff (sub_pos.mpr hc)).mp hd
  refine ⟨N, by exact_mod_cast hn₁, (div_lt_iff hN).mpr ?_⟩
  rw [mul_comm, s.t_one_exact (by exact_mod_cast hN) hw.le]
  change C < r - (r-1)/(N : ℝ)
  linarith only [hsmall]

theorem linear_fails (h : s.pStar < s.R) (start : ℕ) :
    ∃ N : ℕ, start < N ∧ (s.R / s.pStar) / N < s.t N 1 := by
  have hr := (one_lt_div s.pos).mpr h
  exact s.square_sharp (by nlinarith only [hr]) start

/-- Convert the reveal bound to the indispensable fraction of the remaining gap. -/
theorem price_floor {W p g : ℝ} (hw : 0 ≤ W) (hp : s.pStar ≤ p)
    (hr : g ≤ W * s.R) : (s.pStar / s.R) * g ≤ W * p := by
  calc
    _ ≤ s.pStar / s.R * (W * s.R) :=
      mul_le_mul_of_nonneg_left hr (div_nonneg s.pos.le s.R_pos.le)
    _ = W * s.pStar := by field_simp [s.R_pos.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hw

/-- (8). The factor on the actual gain is nonnegative only after clipping. -/
theorem step {N q : ℕ} {g d actual cost future : ℝ}
    (hmix : actual ≤ (1 - loss N q) * d + loss N q * g)
    (hfuture : future ≤ s.cap N (q+1) * (g - actual)) :
    actual - cost + future ≤ (1 - s.t N q) * d + s.t N q * g - cost := by
  have hb := sub_nonneg.mpr (s.cap_bounds N (q+1)).2
  unfold t
  linarith only [hfuture, mul_le_mul_of_nonneg_left hmix hb]

/-- One action satisfies both halves of the clipped estimate, even when cost > g. -/
theorem action_bound {N q : ℕ} {g d actual cost future : ℝ}
    (hg : 0 ≤ g) (hd : d ≤ cost) (hc : s.pStar / s.R * g ≤ cost)
    (hmix : actual ≤ (1 - loss N q) * d + loss N q * g)
    (hfuture : future ≤ s.cap N (q+1) * (g - actual)) :
    actual - cost + future ≤ s.cap N q * g := by
  have ht := s.t_bounds N q
  have hf : 0 ≤ 1 - s.pStar / s.R :=
    sub_nonneg.mpr ((div_le_one s.R_pos).mpr s.le_R)
  have h := mul_le_mul_of_nonneg_left (show g - cost ≤ (1 - s.pStar / s.R) * g by
    linarith only [hc]) ht.1
  calc
    _ ≤ _ := s.step (cost := cost) hmix hfuture
    _ ≤ s.t N q * (g - cost) := by
      linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht.2)]
    _ ≤ _ := h
    _ = s.t N q * (1 - s.pStar / s.R) * g := (mul_assoc _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hg
      refine le_min ?_ ?_
      · exact (mul_le_of_le_one_right ht.1
          (sub_le_self _ (div_nonneg s.pos.le s.R_pos.le))).trans ht.2
      · exact (mul_le_mul_of_nonneg_right (s.t_le N q) hf).trans_eq
          (s.backward_identity N q)

/-- One entry in (5), used only for a positive slack and a positive residual gap. -/
def quota (g d cost : ℝ) : ℕ :=
  ⌈(s.R / s.pStar)^2 * (g - d) / (cost - d)⌉₊

theorem strict_bound {N q : ℕ} {g d actual cost future : ℝ} (hN : 0 < N)
    (hq : q ≤ 1) (hd : d < cost) (hstock : d < g → s.quota g d cost ≤ N)
    (hmix : actual ≤ (1 - loss N q) * d + loss N q * g)
    (hfuture : future ≤ s.cap N (q+1) * (g - actual)) :
    actual - cost + future ≤ 0 := by
  have h := s.step (cost := cost) hmix hfuture
  rcases lt_or_ge d g with hpos | hzero
  · have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hs := (div_le_iff (sub_pos.mpr hd)).mp (Nat.ceil_le.mp (hstock hpos))
    have hpay : (s.R / s.pStar)^2 / (N : ℝ) * (g - d) ≤ cost - d := by
      rw [div_mul_eq_mul_div, div_le_iff hn, mul_comm (cost - d)]
      exact hs
    linarith only [h, (mul_le_mul_of_nonneg_right (s.t_first hN hq)
      (sub_nonneg.mpr hpos.le)).trans hpay]
  · linarith only [h, hd, mul_nonpos_of_nonneg_of_nonpos (s.t_bounds N q).1
      (sub_nonpos.mpr hzero)]

end Scale


/-! ## Fair posterior updates and the comparison behind (6) -/

def Inside (x : ℝ) : Prop := -1 ≤ x ∧ x ≤ 1

/-- Two-point convexity on the closed sign interval. -/
def ConvexScore (φ : ℝ → ℝ) : Prop :=
  ∀ {x y a b : ℝ}, Inside x → Inside y → 0 ≤ a → 0 ≤ b → a + b = 1 →
    φ (a * x + b * y) ≤ a * φ x + b * φ y

def chord (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + x) / 2 * φ 1 + (1 - x) / 2 * φ (-1)

def gap (φ : ℝ → ℝ) (x : ℝ) : ℝ := chord φ x - φ x
def weight (c x : ℝ) : ℝ := 1 + c * x

theorem weight_nonneg {c x : ℝ} (hc : Inside c) (hx : Inside x) : 0 ≤ weight c x := by
  have h₁ := mul_nonneg (show 0 ≤ 1 + c by linarith [hc.1])
    (show 0 ≤ 1 + x by linarith [hx.1])
  have h₂ := mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hx.2)
  unfold weight
  linarith only [h₁, h₂]

theorem gap_nonneg {φ : ℝ → ℝ} (hc : ConvexScore φ) {x : ℝ} (hx : Inside x) :
    0 ≤ gap φ x := by
  have h := hc (x := 1) (y := -1) (a := (1+x)/2) (b := (1-x)/2)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by linarith [hx.1]) (by linarith [hx.2]) (by ring)
  rw [show (1+x)/2 * 1 + (1-x)/2 * (-1) = x by ring] at h
  exact sub_nonneg.mpr h

/-- Concavity in unnormalized masses. Allows both masses to be zero. -/
theorem gap_combine {φ : ℝ → ℝ} (hc : ConvexScore φ) {x y z p q r : ℝ}
    (hx : Inside x) (hy : Inside y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : p + q = r) (hz : p * x + q * y = r * z) :
    p * gap φ x + q * gap φ y ≤ r * gap φ z := by
  rcases (add_nonneg hp hq).trans_eq hr |>.eq_or_lt with h | h
  · have hp' : p = 0 := by linarith
    have hq' : q = 0 := by linarith
    simp [hp', hq', ← h]
  have he : p/r + q/r = 1 := by rw [← add_div, hr, div_self h.ne']
  have hm : p/r * x + q/r * y = z := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hz, mul_comm r, mul_div_cancel_right₀ _ h.ne']
  have hj := hc hx hy (div_nonneg hp h.le) (div_nonneg hq h.le) he
  rw [hm, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff h] at hj
  have ha : p * chord φ x + q * chord φ y = r * chord φ z := by
    unfold chord
    linarith only [congrArg (fun w => w * φ 1) hr, congrArg (fun w => w * φ (-1)) hr,
      congrArg (fun w => w * φ 1) hz, congrArg (fun w => w * φ (-1)) hz]
  unfold gap
  linarith only [ha, hj]

/-- Zero-mass replies use Lean's value of 0/0. Their contributions are zero. -/
def post (a b : ℝ) : ℝ := (a - b) / (a + b)

theorem post_law {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Inside (post a b) ∧ (a + b) * post a b = a - b := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    norm_num [Inside, post, ha', hb']
  unfold Inside post
  exact ⟨⟨(le_div_iff h).mpr (by linarith), (div_le_iff h).mpr (by linarith)⟩,
    mul_div_cancel₀ _ h.ne'⟩

/-- (4) for the two fair joint masses a and b of any pre-purchase event.
    The identity has no division by the tilted mass. -/
theorem tilt_mass (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1+c) * a + (1-c) * b = (a+b) * weight c (post a b) := by
  unfold weight
  rw [mul_add (a+b), mul_left_comm (a+b) c, (post_law ha hb).2]
  ring

/-- The residual joint masses are u - k a and v - k b. We never divide by
    the residual probability, which may vanish on an untouched table. -/
theorem gap_dominance {φ : ℝ → ℝ} (hc : ConvexScore φ) {a b u v k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hu : k * a ≤ u) (hv : k * b ≤ v) :
    k * ((a+b) * gap φ (post a b)) ≤ (u+v) * gap φ (post u v) := by
  obtain ⟨hx, ex⟩ := post_law ha hb
  obtain ⟨hy, ey⟩ := post_law (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  have ez := (post_law ((mul_nonneg hk ha).trans hu) ((mul_nonneg hk hb).trans hv)).2
  have hp := mul_nonneg hk (add_nonneg ha hb)
  have hq := add_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  have h := gap_combine hc hx hy hp hq (r := u+v) (z := post u v) (by ring)
    (by rw [mul_assoc, ex, ey, ez]; ring)
  rw [← mul_assoc]
  exact (le_add_of_nonneg_right (mul_nonneg hq (gap_nonneg hc hy))).trans h

variable {Y : Type*} [Fintype Y]

/-- Rows conditional on the hidden sign. True is the positive sign. -/
abbrev Rows (Y : Type*) := Bool → Y → ℝ

def Normal (r : Rows Y) : Prop := ∀ σ, ∑ y, r σ y = 1
def Positive (r : Rows Y) : Prop := ∀ σ y, 0 ≤ r σ y

def plus (x : ℝ) (r : Rows Y) (y : Y) := (1+x)/2 * r true y
def minus (x : ℝ) (r : Rows Y) (y : Y) := (1-x)/2 * r false y
def mass (x : ℝ) (r : Rows Y) (y : Y) := plus x r y + minus x r y
def update (x : ℝ) (r : Rows Y) (y : Y) := post (plus x r y) (minus x r y)
def expect (x : ℝ) (r : Rows Y) (f : ℝ → ℝ) := ∑ y, mass x r y * f (update x r y)
def gain (φ : ℝ → ℝ) (x : ℝ) (r : Rows Y) := expect x r φ - φ x

/-- The ideal reveal item reports the sign itself. -/
def truth : Rows Bool := fun σ y => if σ = y then 1 else 0

/-- The reveal gain equals the chord gap, even at a pole. -/
theorem reveal_gain (φ : ℝ → ℝ) (x : ℝ) : gain φ x truth = gap φ x := by
  have hp (a : ℝ) : a * φ (post a 0) = a * φ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · simp [post, div_self ha]
  have hm (a : ℝ) : a * φ (post 0 a) = a * φ (-1) := by
    by_cases ha : a = 0
    · simp [ha]
    · simp [post, neg_div, div_self ha]
  unfold gain expect gap chord
  rw [Fintype.sum_bool]
  simp [mass, update, plus, minus, truth, hp, hm]

theorem joints {x : ℝ} (hx : Inside x) {r : Rows Y} (hp : Positive r) (y : Y) :
    0 ≤ plus x r y ∧ 0 ≤ minus x r y :=
  ⟨mul_nonneg (by linarith [hx.1]) (hp true y), mul_nonneg (by linarith [hx.2]) (hp false y)⟩

theorem mass_sum {x : ℝ} {r : Rows Y} (hn : Normal r) : ∑ y, mass x r y = 1 := by
  unfold mass plus minus
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hn, hn]
  ring

theorem mean_update {x : ℝ} (hx : Inside x) {r : Rows Y} (hp : Positive r)
    (hn : Normal r) : ∑ y, mass x r y * update x r y = x := by
  calc
    _ = ∑ y, (plus x r y - minus x r y) :=
      sum_congr rfl (fun y _ => (post_law (joints hx hp y).1 (joints hx hp y).2).2)
    _ = _ := by
      unfold plus minus
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hn, hn]
      ring

theorem expected_gap (φ : ℝ → ℝ) {x : ℝ} (hx : Inside x) {r : Rows Y}
    (hp : Positive r) (hn : Normal r) :
    expect x r (gap φ) = gap φ x - gain φ x r := by
  have h : expect x r (chord φ) = chord φ x := by
    calc
      _ = ∑ y, (mass x r y * ((φ 1 + φ (-1))/2) +
          mass x r y * update x r y * ((φ 1 - φ (-1))/2)) := by
        apply sum_congr rfl
        intro y _
        unfold chord
        ring
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, mass_sum hn, mean_update hx hp hn]
        unfold chord
        ring
  unfold gain gap expect
  simp_rw [mul_sub, sum_sub_distrib]
  unfold expect at h
  rw [h]
  ring

/-- (6), by summing the perspective inequality over the common reply alphabet. -/
theorem gain_le_mix {φ : ℝ → ℝ} (hc : ConvexScore φ) {x : ℝ} (hx : Inside x)
    {r u : Rows Y} (hp : Positive r) (hn : Normal r) (hp' : Positive u) (hn' : Normal u)
    {e : ℝ} (he : e ≤ 1) (hdom : ∀ σ y, (1-e) * r σ y ≤ u σ y) :
    gain φ x u ≤ (1-e) * gain φ x r + e * gap φ x := by
  have h : (1-e) * expect x r (gap φ) ≤ expect x u (gap φ) := by
    unfold expect
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    obtain ⟨ha, hb⟩ := joints hx hp y
    apply gap_dominance hc ha hb (sub_nonneg.mpr he)
    · unfold plus
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hdom true y) (by linarith [hx.1])
    · unfold minus
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hdom false y) (by linarith [hx.2])
  rw [expected_gap φ hx hp hn, expected_gap φ hx hp' hn'] at h
  linarith only [h]


/-! ## Finite tables, complete histories and Bellman values -/

/-- An entry of (3) dominates its retained fresh mass. Here m is the original
    multiplicity, n its loss, and l the total losses from this table. -/
theorem entry_bound {m n l L N q : ℕ} (hN : 0 < N) (hl : l < L)
    (hn : n ≤ m) (hnl : n ≤ l) (hlq : l ≤ q) (hs : 0 < m → N ≤ m) :
    (1 - loss N q) * ((m : ℝ) / L) ≤ ((↑(m-n : ℕ) : ℝ) / ↑(L-l : ℕ)) := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : (0 : ℝ) < ↑(L-l : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hl
  have hden : (↑(L-l : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L l
  have hm := Nat.cast_nonneg (α := ℝ) (m-n)
  rw [← mul_div_assoc]
  refine le_trans ?_ (div_le_div_of_nonneg_left hm hd hden)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg L)
  rcases le_or_lt N q with h | h
  · rw [loss_saturated hN h, sub_self, zero_mul]
    exact hm
  rcases Nat.eq_zero_or_pos m with hz | hpos
  · rw [hz, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  have hqm : (q : ℝ) ≤ (q : ℝ) / N * m := by
    calc
      _ = (q : ℝ) / N * N := (div_mul_cancel₀ _ hn'.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hs hpos)
        (div_nonneg (Nat.cast_nonneg _) hn'.le)
  have hnq : (n : ℝ) ≤ q := by exact_mod_cast hnl.trans hlq
  rw [loss, min_eq_right ((div_le_one hn').mpr (by exact_mod_cast h.le)), Nat.cast_sub hn]
  linarith only [hnq, hqm]

/-- H stores complete histories. The menu may be empty. Child histories for
    impossible replies need not obey the update or count identities. -/
structure Model (H I Y : Type*) where
  scale : Scale
  price : I → ℝ
  φ : ℝ → ℝ
  c : ℝ
  x : H → ℝ
  root : H
  menu : H → Finset I
  next : H → I → Y → H
  reveal : I
  length : I → ℕ
  copies : I → Bool → Y → ℕ
  seen : H → I → Y → ℕ

namespace Model
open Classical
variable {H I : Type*} (M : Model H I Y)

def used (h : H) (i : I) := ∑ y, M.seen h i y
def fresh (i : I) : Rows Y := fun σ y => (M.copies i σ y : ℝ) / M.length i
def remaining (h : H) (i : I) : Rows Y :=
  fun σ y => (↑(M.copies i σ y - M.seen h i y : ℕ) : ℝ) / ↑(M.length i - M.used h i : ℕ)
def prob (h : H) (i : I) := mass (M.x h) (M.remaining h i)
def g (h : H) := gap M.φ (M.x h)
def d (h : H) (i : I) := gain M.φ (M.x h) (M.fresh i)
def actual (h : H) (i : I) := gain M.φ (M.x h) (M.remaining h i)
def bill (h : H) (i : I) := weight M.c (M.x h) * M.price i
def future (v : H → ℝ) (h : H) (i : I) := ∑ y, M.prob h i y * v (M.next h i y)
def net (v : H → ℝ) (h : H) (i : I) := M.actual h i - M.bill h i + M.future v h i

/-- Optimize the whole continuation with up to n further purchases. -/
def value : ℕ → H → ℝ
  | 0, _ => 0
  | n+1, h => best (M.menu h) (M.net (value n) h)

/-- Interface to the finite experiment. Apply (1) to the ideal reveal
    and to every offered fresh item. Count transitions are required only on positive-probability edges. -/
structure Valid : Prop where
  convex : ConvexScore M.φ
  prior : Inside M.c
  posterior : ∀ h, Inside (M.x h)
  minimum : ∀ i, M.scale.pStar ≤ M.price i
  total : ∀ i σ, ∑ y, M.copies i σ y = M.length i
  live : ∀ h i, i ∈ M.menu h → M.used h i < M.length i
  possible : ∀ h i, i ∈ M.menu h → ∀ σ y, M.seen h i y ≤ M.copies i σ y
  reveal_unused : ∀ h, M.reveal ∈ M.menu h → M.used h M.reveal = 0
  empty_root : ∀ i, M.used M.root i = 0
  update_x : ∀ h i, i ∈ M.menu h → ∀ y, 0 < M.prob h i y →
    M.x (M.next h i y) = update (M.x h) (M.remaining h i) y
  increment : ∀ h i, i ∈ M.menu h → ∀ y, 0 < M.prob h i y →
    ∀ j, M.used (M.next h i y) j = M.used h j + if j = i then 1 else 0
  reveal_fresh : ∀ h, gain M.φ (M.x h) truth ≤ weight M.c (M.x h) * M.scale.R
  fresh_bound : ∀ h i, i ∈ M.menu h → M.d h i ≤ M.bill h i

/-- The row-count requirement, with the separate exception for revelation. -/
def Stock (N : ℕ) : Prop :=
  0 < N ∧ ∀ i, i ≠ M.reveal → ∀ σ y, 0 < M.copies i σ y → N ≤ M.copies i σ y

theorem seen_le (h : H) (i : I) (y : Y) : M.seen h i y ≤ M.used h i :=
  single_le_sum (f := M.seen h i) (fun _ _ => Nat.zero_le _) (mem_univ y)

theorem untouched {h : H} {i : I} (hu : M.used h i = 0) :
    M.remaining h i = M.fresh i := by
  funext σ y
  have hy := Nat.eq_zero_of_le_zero ((M.seen_le h i y).trans_eq hu)
  simp [remaining, fresh, hy, hu]

theorem positive_fresh (i : I) : Positive (M.fresh i) :=
  fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem positive_remaining (h : H) (i : I) : Positive (M.remaining h i) :=
  fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

variable {M} {h : H} {i : I} {N : ℕ}

theorem normal_fresh (v : M.Valid) (hi : i ∈ M.menu h) : Normal (M.fresh i) := by
  intro σ
  have hl : (0 : ℝ) < M.length i := by
    exact_mod_cast (Nat.zero_le _).trans_lt (v.live h i hi)
  unfold fresh
  rw [← sum_div, ← Nat.cast_sum, v.total, div_self hl.ne']

theorem normal_remaining (v : M.Valid) (hi : i ∈ M.menu h) : Normal (M.remaining h i) := by
  intro σ
  have hl : (0 : ℝ) < ↑(M.length i - M.used h i : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt (v.live h i hi)
  have hsum : ∑ y, (M.copies i σ y - M.seen h i y) = M.length i - M.used h i := by
    apply Nat.eq_sub_of_add_eq
    unfold used
    rw [← sum_add_distrib]
    simp_rw [Nat.sub_add_cancel (v.possible h i hi σ _)]
    exact v.total i σ
  unfold remaining
  rw [← sum_div, ← Nat.cast_sum, hsum, div_self hl.ne']

theorem prob_nonneg (v : M.Valid) (h : H) (i : I) (y : Y) : 0 ≤ M.prob h i y := by
  obtain ⟨ha, hb⟩ := joints (v.posterior h) (M.positive_remaining h i) y
  exact add_nonneg ha hb

theorem prob_sum (v : M.Valid) (hi : i ∈ M.menu h) : ∑ y, M.prob h i y = 1 :=
  mass_sum (normal_remaining v hi)

/-- Re-express the net payoff in terms of the child scores and values,
    using the same reply for both. -/
theorem net_eq (v : M.Valid) (hi : i ∈ M.menu h) (f : H → ℝ) :
    M.net f h i = (∑ y, M.prob h i y * (M.φ (M.x (M.next h i y)) + f (M.next h i y))) -
      M.φ (M.x h) - M.bill h i := by
  have he : expect (M.x h) (M.remaining h i) M.φ =
      ∑ y, M.prob h i y * M.φ (M.x (M.next h i y)) := by
    apply sum_congr rfl
    intro y _
    change M.prob h i y * _ = M.prob h i y * _
    rcases (prob_nonneg v h i y).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    · rw [v.update_x h i hi y hp]
  unfold net actual gain future
  simp_rw [mul_add, sum_add_distrib]
  rw [he]
  ring

theorem future_gap (v : M.Valid) (hi : i ∈ M.menu h) :
    M.future M.g h i = M.g h - M.actual h i := by
  refine Eq.trans ?_ (expected_gap M.φ (v.posterior h) (M.positive_remaining h i)
    (normal_remaining v hi))
  unfold future expect
  apply sum_congr rfl
  intro y _
  change M.prob h i y * gap M.φ (M.x (M.next h i y)) = M.prob h i y * _
  rcases (prob_nonneg v h i y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · rw [v.update_x h i hi y hp]

theorem gap_ge_zero (v : M.Valid) (h : H) : 0 ≤ M.g h := gap_nonneg v.convex (v.posterior h)

theorem Valid.reveal_bound (v : M.Valid) (h : H) :
    M.g h ≤ weight M.c (M.x h) * M.scale.R := by
  simpa only [reveal_gain, g] using v.reveal_fresh h

theorem bill_floor (v : M.Valid) (h : H) (i : I) : M.scale.pStar / M.scale.R * M.g h ≤ M.bill h i :=
  M.scale.price_floor (weight_nonneg v.prior (v.posterior h)) (v.minimum i) (v.reveal_bound h)

variable [Fintype I]

def q (M : Model H I Y) (h : H) : ℕ := univ.sup (M.used h)

theorem used_le_q (M : Model H I Y) (h : H) (i : I) : M.used h i ≤ M.q h :=
  le_sup (f := M.used h) (mem_univ i)


theorem zero_count_fresh (hq : M.q h = 0) (i : I) : M.actual h i = M.d h i := by
  have hu := Nat.eq_zero_of_le_zero ((M.used_le_q h i).trans_eq hq)
  unfold actual d
  rw [M.untouched hu]

theorem q_next (v : M.Valid) (hi : i ∈ M.menu h) {y : Y} (hy : 0 < M.prob h i y) :
    M.q (M.next h i y) ≤ M.q h + 1 := by
  apply Finset.sup_le_iff.mpr
  intro j _
  rw [v.increment h i hi y hy j]
  exact Nat.add_le_add (M.used_le_q h j) (by split <;> simp)

theorem row_bound (v : M.Valid) (hs : M.Stock N) (hi : i ∈ M.menu h) (σ : Bool) (y : Y) :
    (1 - loss N (M.q h)) * M.fresh i σ y ≤ M.remaining h i σ y := by
  by_cases hr : i = M.reveal
  · subst i
    rw [M.untouched (v.reveal_unused h hi)]
    exact mul_le_of_le_one_left (M.positive_fresh _ σ y) (sub_le_self _ (loss_bounds _ _).1)
  exact entry_bound hs.1 (v.live h i hi) (v.possible h i hi σ y)
    (M.seen_le h i y) (M.used_le_q h i) (hs.2 i hr σ y)

theorem actual_bound (v : M.Valid) (hs : M.Stock N) (hi : i ∈ M.menu h) :
    M.actual h i ≤ (1 - loss N (M.q h)) * M.d h i + loss N (M.q h) * M.g h :=
  gain_le_mix v.convex (v.posterior h) (M.positive_fresh i) (normal_fresh v hi)
    (M.positive_remaining h i) (normal_remaining v hi) (loss_bounds _ _).2 (row_bound v hs hi)


/-! ## Backward induction and exhaustion -/

theorem future_le (v : M.Valid) {f k : H → ℝ}
    (hle : ∀ y, 0 < M.prob h i y → f (M.next h i y) ≤ k (M.next h i y)) :
    M.future f h i ≤ M.future k h i := by
  apply sum_le_sum
  intro y _
  rcases (prob_nonneg v h i y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hle y hp) hp.le

theorem future_bound (v : M.Valid) (hi : i ∈ M.menu h) {f : H → ℝ}
    (hf : ∀ z, f z ≤ M.scale.cap N (M.q z) * M.g z) :
    M.future f h i ≤ M.scale.cap N (M.q h + 1) * (M.g h - M.actual h i) := by
  rw [← future_gap v hi]
  unfold future
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [mul_left_comm (M.scale.cap _ _)]
  rcases (prob_nonneg v h i y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left ((hf _).trans
      (mul_le_mul_of_nonneg_right (M.scale.cap_mono N (q_next v hi hp))
        (gap_ge_zero v _))) hp.le

theorem value_nonneg (M : Model H I Y) (n : ℕ) (h : H) : 0 ≤ M.value n h := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [value]; exact best_nonneg _ _

/-- Uniform in the number of purchases still permitted. Neither the no-repeat
    hypothesis nor any first-strict quota is needed for (7). -/
theorem value_bound (v : M.Valid) (hs : M.Stock N) (n : ℕ) :
    ∀ h, M.value n h ≤ M.scale.cap N (M.q h) * M.g h := by
  induction n with
  | zero =>
    intro h
    exact mul_nonneg (M.scale.cap_bounds N _).1 (gap_ge_zero v h)
  | succ n ih =>
    intro h
    rw [value, best_le_iff]
    refine ⟨mul_nonneg (M.scale.cap_bounds N _).1 (gap_ge_zero v h), ?_⟩
    intro i hi
    exact M.scale.action_bound (gap_ge_zero v h) (v.fresh_bound h i hi) (bill_floor v h i)
      (actual_bound v hs hi) (future_bound v hi ih)

/-- Count every unused cell, including cells that might never become available. -/
def fuel (M : Model H I Y) (h : H) : ℕ := ∑ i, (M.length i - M.used h i)

theorem fuel_pos (v : M.Valid) (hi : i ∈ M.menu h) : 0 < M.fuel h :=
  (Nat.sub_pos_of_lt (v.live h i hi)).trans_le
    (single_le_sum (f := fun j => M.length j - M.used h j) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem fuel_drop (v : M.Valid) (hi : i ∈ M.menu h) {y : Y} (hy : 0 < M.prob h i y) :
    M.fuel (M.next h i y) + 1 = M.fuel h := by
  have hone : (1 : ℕ) = ∑ j : I, if j = i then 1 else 0 := by simp
  unfold fuel
  rw [hone, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [v.increment h i hi y hy j]
  by_cases hj : j = i
  · subst j
    simp only [ite_true, eq_self_iff_true]
    have hl := v.live h i hi
    omega
  · simp [hj]

/-- Full finite-stock optimum. The following Bellman equality shows that
    using this horizon never removes a legal positive-probability action. -/
def V (M : Model H I Y) (h : H) : ℝ := M.value (M.fuel h) h

theorem bellman (v : M.Valid) (h : H) :
    M.V h = best (M.menu h) (M.net M.V h) := by
  rw [V]
  cases hn : M.fuel h with
  | zero =>
    have hempty : M.menu h = ∅ := eq_empty_of_forall_not_mem fun _ hi =>
      (fuel_pos v hi).ne' hn
    rw [value, hempty]
    exact le_antisymm (best_nonneg _ _) (best_le_iff.mpr ⟨le_rfl, by simp⟩)
  | succ n =>
    rw [value]
    have he : ∀ i ∈ M.menu h, M.net (M.value n) h i = M.net M.V h i := by
      intro i hi
      unfold net future
      congr 1
      apply sum_congr rfl
      intro y _
      rcases (prob_nonneg v h i y).eq_or_lt with hz | hp
      · rw [← hz, zero_mul, zero_mul]
      · have hf := Nat.succ.inj ((fuel_drop v hi hp).trans hn)
        rw [V, hf]
    apply le_antisymm
    · refine best_le_iff.mpr ⟨best_nonneg _ _, fun i hi => ?_⟩
      rw [he i hi]
      exact (best_le_iff.mp (le_refl _)).2 i hi
    · refine best_le_iff.mpr ⟨best_nonneg _ _, fun i hi => ?_⟩
      rw [← he i hi]
      exact (best_le_iff.mp (le_refl _)).2 i hi

/-- (7) for the full optimum at any history, strict or tight. -/
theorem bellman_bound (v : M.Valid) (hs : M.Stock N) (h : H) :
    M.V h ≤ M.scale.cap N (M.q h) * M.g h := value_bound v hs (M.fuel h) h

/-- (8) includes the optimal continuation for each separate reply. -/
theorem bellman_step (v : M.Valid) (hs : M.Stock N) (hi : i ∈ M.menu h) :
    M.net M.V h i ≤ (1 - M.scale.t N (M.q h)) * M.d h i +
      M.scale.t N (M.q h) * M.g h - M.bill h i :=
  M.scale.step (actual_bound v hs hi) (future_bound v hi (bellman_bound v hs))

theorem stock_one (M : Model H I Y) : M.Stock 1 :=
  ⟨Nat.zero_lt_one, fun _ _ _ _ hp => hp⟩

theorem basic_bounds (v : M.Valid) (h : H) : 0 ≤ M.V h ∧ M.V h ≤ M.g h := by
  refine ⟨M.value_nonneg _ _, (bellman_bound v M.stock_one h).trans ?_⟩
  exact mul_le_of_le_one_left (gap_ge_zero v h) (M.scale.cap_bounds _ _).2

theorem equal_prices (v : M.Valid) (he : M.scale.R = M.scale.pStar)
    (h : H) : M.V h = 0 := by
  have hu := bellman_bound v M.stock_one h
  rw [M.scale.cap_free he, zero_mul] at hu
  exact le_antisymm hu (M.value_nonneg _ _)

theorem null_weight (v : M.Valid) (hw : weight M.c (M.x h) = 0) :
    M.V h = 0 := by
  have hg := v.reveal_bound h
  rw [hw, zero_mul] at hg
  exact le_antisymm ((basic_bounds v h).2.trans hg) (basic_bounds v h).1


/-! ## Tight prefixes and the explicit inventory -/

/-- The chosen action must be tight before its reply is observed. -/
inductive Tight (M : Model H I Y) : H → Prop
  | root : Tight M M.root
  | extend {h i y} : Tight M h → i ∈ M.menu h → M.d h i = M.bill h i →
      0 < M.prob h i y → Tight M (M.next h i y)

def NoRepeat (M : Model H I Y) : Prop :=
  ∀ h, M.Tight h → ∀ i ∈ M.menu h, M.d h i = M.bill h i → M.used h i = 0

theorem root_count (v : M.Valid) : M.q M.root = 0 := by
  exact Nat.eq_zero_of_le_zero (Finset.sup_le_iff.mpr fun i _ => (v.empty_root i).le)

/-- The bound is on the history just before a strict choice. The choice
    itself is allowed to repeat. -/
theorem tight_count (v : M.Valid) (nr : M.NoRepeat) (ht : M.Tight h) : M.q h ≤ 1 := by
  induction ht with
  | root => rw [root_count v]; exact Nat.zero_le _
  | @extend h i y ht hi he hy ih =>
    apply Finset.sup_le_iff.mpr
    intro j _
    rw [v.increment h i hi y hy j]
    by_cases hj : j = i
    · subst j
      simp [nr h ht i hi he]
    · simpa [hj] using (M.used_le_q h j).trans ih

/-- This condition is quantified over tight prefixes only. -/
def Covers (M : Model H I Y) (N : ℕ) : Prop :=
  ∀ h, M.Tight h → ∀ i ∈ M.menu h, M.d h i < M.bill h i → M.d h i < M.g h →
    M.scale.quota (M.g h) (M.d h i) (M.bill h i) ≤ N

/-- The first strict action pays for its entire optimal continuation. -/
theorem first_strict (v : M.Valid) (nr : M.NoRepeat) (hs : M.Stock N) (hc : M.Covers N)
    (ht : M.Tight h) (hi : i ∈ M.menu h) (hd : M.d h i < M.bill h i) :
    M.net M.V h i ≤ 0 :=
  M.scale.strict_bound hs.1 (tight_count v nr ht) hd (hc h ht i hi hd)
    (actual_bound v hs hi) (future_bound v hi (bellman_bound v hs))

theorem tight_zero (v : M.Valid) (nr : M.NoRepeat) (hs : M.Stock N) (hc : M.Covers N)
    (ht : M.Tight h) : M.V h = 0 := by
  suffices ∀ n, ∀ z, M.fuel z = n → M.Tight z → M.V z = 0 from this _ h rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz tz
    refine le_antisymm ?_ (M.value_nonneg _ _)
    rw [bellman v z, best_le_iff]
    refine ⟨le_rfl, ?_⟩
    intro j hj
    rcases (v.fresh_bound z j hj).lt_or_eq with hd | he
    · exact first_strict v nr hs hc tz hj hd
    have ha : M.actual z j = M.bill z j := by
      unfold actual
      rw [M.untouched (nr z tz j hj he)]
      exact he
    have hf : M.future M.V z j ≤ M.future (fun _ => 0) z j := by
      apply future_le v
      intro y hy
      have hlt : M.fuel (M.next z j y) < n := (fuel_drop v hj hy).trans hz |>.le
      exact (ih _ hlt _ rfl (.extend tz hj he hy)).le
    unfold net
    rw [ha, sub_self, zero_add]
    simpa [future] using hf

/-- (5), computed as nested finite maxima. A missing candidate contributes
    zero. The outer maximum enforces at least one copy in every case. -/
def required [Fintype H] (M : Model H I Y) : ℕ :=
  max 1 (univ.sup fun h => (M.menu h).sup fun i =>
    if M.Tight h ∧ M.d h i < M.bill h i ∧ M.d h i < M.g h then
      M.scale.quota (M.g h) (M.d h i) (M.bill h i) else 0)

theorem required_le_iff [Fintype H] : M.required ≤ N ↔ 0 < N ∧ M.Covers N := by
  unfold required Covers
  rw [max_le_iff, Finset.sup_le_iff]
  constructor
  · rintro ⟨hp, hu⟩
    refine ⟨hp, fun z tz j hj hd hg => ?_⟩
    have hq := Finset.sup_le_iff.mp (hu z (mem_univ z)) j hj
    rwa [if_pos ⟨tz, hd, hg⟩] at hq
  · rintro ⟨hp, hc⟩
    refine ⟨hp, fun z _ => Finset.sup_le_iff.mpr ?_⟩
    intro j hj
    split
    · next hx => exact hc z hx.1 j hj hx.2.1 hx.2.2
    · exact Nat.zero_le _

theorem root_zero [Fintype H] (v : M.Valid) (nr : M.NoRepeat)
    (stock : ∀ i, i ≠ M.reveal → ∀ σ y, 0 < M.copies i σ y → M.required ≤ M.copies i σ y) :
    M.V M.root = 0 := by
  obtain ⟨hp, hc⟩ := required_le_iff.mp (le_refl M.required)
  exact tight_zero v nr ⟨hp, stock⟩ hc .root

end Model
end TrStock

#print axioms TrStock.Scale.price_floor
#print axioms TrStock.Scale.backward_identity
#print axioms TrStock.Scale.strict_bound
#print axioms TrStock.Scale.square_sharp
#print axioms TrStock.Scale.linear_fails
#print axioms TrStock.tilt_mass
#print axioms TrStock.reveal_gain
#print axioms TrStock.entry_bound
#print axioms TrStock.Model.net_eq
#print axioms TrStock.Model.future_gap
#print axioms TrStock.Model.actual_bound
#print axioms TrStock.Model.bellman
#print axioms TrStock.Model.bellman_bound
#print axioms TrStock.Model.bellman_step
#print axioms TrStock.Model.equal_prices
#print axioms TrStock.Model.null_weight
#print axioms TrStock.Model.required_le_iff
#print axioms TrStock.Model.first_strict
#print axioms TrStock.Model.tight_zero
#print axioms TrStock.Model.root_zero
