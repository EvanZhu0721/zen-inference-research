import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A local lower bound for the time of a private decision

All expectations are finite sums over padded histories. Time i is the instant
*before* draw i (zero-based). The event i < M is a request for that draw.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace SAPre

variable {Ω H : Type*} [Fintype Ω]

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ w, 0 ≤ p w
  mass : ∑ w, p w = 1

/-- A statistic is constant on each history cell. -/
def Known (h : Ω → H) (f : Ω → ℝ) : Prop :=
  ∀ w w', h w = h w' → f w = f w'

namespace Law

variable (P : Law Ω)

def E (f : Ω → ℝ) : ℝ := ∑ w, P.p w * f w

lemma congr {f g : Ω → ℝ} (h : ∀ w, f w = g w) : P.E f = P.E g :=
  congrArg P.E (funext h)

lemma mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : P.E f ≤ P.E g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (P.pos w)

lemma nonneg {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ P.E f :=
  sum_nonneg fun w _ => mul_nonneg (P.pos w) (h w)

@[simp] lemma const (c : ℝ) : P.E (fun _ => c) = c := by
  rw [E, ← sum_mul, P.mass, one_mul]

lemma add (f g : Ω → ℝ) : P.E (fun w => f w + g w) = P.E f + P.E g := by
  simp only [E, mul_add, sum_add_distrib]

lemma sub (f g : Ω → ℝ) : P.E (fun w => f w - g w) = P.E f - P.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

lemma scale (c : ℝ) (f : Ω → ℝ) : P.E (fun w => c * f w) = c * P.E f := by
  rw [E, E, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Cauchy–Schwarz for an arbitrary nonnegative mask, including zero mass. -/
theorem masked_square (s f : Ω → ℝ) (hs : ∀ w, 0 ≤ s w) :
    P.E (fun w => s w * f w) ^ 2 ≤ P.E s * P.E (fun w => s w * f w ^ 2) := by
  let a := P.E s
  let b := P.E (fun w => s w * f w)
  let c := P.E (fun w => s w * f w ^ 2)
  rcases (P.nonneg hs).eq_or_lt with ha | ha
  · have hz := (sum_eq_zero_iff_of_nonneg
        (s := univ) (fun w _ => mul_nonneg (P.pos w) (hs w))).mp ha.symm
    have hb : b = 0 := by
      apply sum_eq_zero
      intro w hw
      rw [← mul_assoc, hz w hw, zero_mul]
    change b ^ 2 ≤ a * c
    rw [hb, show a = 0 from ha.symm]
    norm_num
  · have h : 0 ≤ a * (a * c - b ^ 2) := by
      calc
        0 ≤ P.E (fun w => s w * (a * f w - b) ^ 2) :=
          P.nonneg fun w => mul_nonneg (hs w) (sq_nonneg _)
        _ = P.E (fun w => a ^ 2 * (s w * f w ^ 2) - (2 * a * b) * (s w * f w)
                        + b ^ 2 * s w) := P.congr fun w => by ring
        _ = _ := by
          rw [P.add, P.sub, P.scale, P.scale, P.scale]
          change a ^ 2 * c - 2 * a * b * b + b ^ 2 * a = _
          ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h ha)

variable [Fintype H] [DecidableEq H]

/-- Cellwise unnormalised conditional moment, valid on null cells as well. -/
def Centered (h : Ω → H) (z : Ω → ℝ) : Prop :=
  ∀ k, ∑ w ∈ univ.filter (fun w => h w = k), P.p w * z w = 0

theorem test {h : Ω → H} {z f : Ω → ℝ} (hz : P.Centered h z)
    (hf : Known h f) : P.E (fun w => f w * z w) = 0 := by
  rw [E, ← sum_fiberwise univ h]
  apply sum_eq_zero
  intro k _
  by_cases he : (univ.filter (fun w => h w = k)).Nonempty
  · obtain ⟨u, hu⟩ := he
    rw [← mul_zero (f u), ← hz k, mul_sum]
    apply sum_congr rfl
    intro w hw
    rw [hf w u ((mem_filter.mp hw).2.trans (mem_filter.mp hu).2.symm), mul_left_comm]
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty]

end Law

variable [DecidableEq H] {n i : ℕ} {m v : ℝ}

/-- The public observations are padded to horizon n, including on stopped paths.
The tape may be in hist 0. A value of M greater than n can be a censoring code. -/
structure Process (Ω H : Type*) [Fintype Ω] [DecidableEq H] (n : ℕ) (m v : ℝ) where
  P : Law Ω
  hist : ℕ → Ω → H
  X : ℕ → Ω → ℝ
  M : Ω → ℕ
  recall : ∀ i, i < n → ∀ w w', hist (i+1) w = hist (i+1) w' →
    hist i w = hist i w' ∧ X i w = X i w'
  request : ∀ i, i < n → ∀ w w', hist i w = hist i w' → (i < M w ↔ i < M w')
  first : ∀ i, i < n → P.Centered (hist i) (fun w => X i w - m)
  second : ∀ i, i < n → P.Centered (hist i) (fun w => (X i w - m) ^ 2 - v)

namespace Process

variable (T : Process Ω H n m v) (b : ℝ)

/-- b is the tilt slope. The next likelihood increment is b times z. -/
def z (i : ℕ) (w : Ω) := T.X i w - m

def alive (i : ℕ) (w : Ω) : ℝ := if i < T.M w then 1 else 0

def tail (i : ℕ) := T.P.E (T.alive i)

def cost (i : ℕ) := T.P.E (fun w => (min (T.M w) i : ℕ))

def L : ℕ → Ω → ℝ
  | 0, _ => 1
  | i+1, w => L i w * (1 + b * T.z i w)

def W : ℕ → Ω → ℝ
  | 0, _ => 1
  | i+1, w => W i w * (1 + T.alive i w * b * T.z i w)

def u (i : ℕ) := T.P.E (fun w => (T.W b i w - 1) ^ 2)

lemma alive_nonneg (i : ℕ) (w : Ω) : 0 ≤ T.alive i w := by
  unfold alive
  split <;> norm_num

lemma tail_nonneg (i : ℕ) : 0 ≤ T.tail i := T.P.nonneg (T.alive_nonneg i)

lemma cost_nonneg (i : ℕ) : 0 ≤ T.cost i :=
  T.P.nonneg fun _ => Nat.cast_nonneg _

lemma cost_step (i : ℕ) : T.cost (i+1) = T.cost i + T.tail i := by
  rw [cost, cost, tail, ← T.P.add]
  apply T.P.congr
  intro w
  unfold alive
  split
  · next h => rw [min_eq_right (show i+1 ≤ T.M w from h), min_eq_right (Nat.le_of_lt h), Nat.cast_succ]
  · next h =>
      have h' := Nat.le_of_not_lt h
      rw [min_eq_left (h'.trans (Nat.le_succ i)), min_eq_left h', add_zero]

lemma tail_cost (i : ℕ) : (i : ℝ) * T.tail i ≤ T.cost i := by
  rw [tail, cost, ← T.P.scale]
  apply T.P.mono
  intro w
  unfold alive
  split
  · next h => rw [min_eq_right (Nat.le_of_lt h), mul_one]
  · rw [mul_zero]
    exact Nat.cast_nonneg _

lemma alive_known (hi : i < n) : Known (T.hist i) (T.alive i) := by
  intro w w' e
  simp only [alive, T.request i hi w w' e]

lemma L_known (hi : i ≤ n) : Known (T.hist i) (T.L b i) := by
  induction i with
  | zero => intro w w' _; rfl
  | succ i ih =>
    intro w w' e
    obtain ⟨eh, ex⟩ := T.recall i hi w w' e
    simp only [L, z, ih (Nat.le_of_lt hi) w w' eh, ex]

lemma W_known (hi : i ≤ n) : Known (T.hist i) (T.W b i) := by
  induction i with
  | zero => intro w w' _; rfl
  | succ i ih =>
    intro w w' e
    obtain ⟨eh, ex⟩ := T.recall i hi w w' e
    simp only [W, z, ih (Nat.le_of_lt hi) w w' eh, T.alive_known hi w w' eh, ex]

lemma agree (w : Ω) (hi : i ≤ T.M w) : T.W b i w = T.L b i w := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [W, L, ih (Nat.le_of_lt hi), alive, if_pos (show i < T.M w from hi), one_mul]

variable [Fintype H]

/-- Integrate a quadratic using only two conditional moments. The constant
term need not be predictable. -/
lemma quadratic (hi : i < n) (g : Ω → ℝ) {f k : Ω → ℝ}
    (hf : Known (T.hist i) f) (hk : Known (T.hist i) k) :
    T.P.E (fun w => g w + f w * T.z i w + k w * T.z i w ^ 2) =
      T.P.E g + v * T.P.E k := by
  have h1 : T.P.E (fun w => f w * T.z i w) = 0 := T.P.test (T.first i hi) hf
  have h2 : T.P.E (fun w => k w * T.z i w ^ 2) = v * T.P.E k := by
    rw [← T.P.scale, ← sub_eq_zero, ← T.P.sub]
    refine Eq.trans (T.P.congr ?_) (T.P.test (T.second i hi) hk)
    intro w
    unfold z
    ring
  rw [T.P.add, T.P.add, h1, h2, add_zero]

/-- Exact stopped second-moment identity. In particular no independence of
the eventual decision and the source is assumed. -/
theorem stopped_step (hi : i < n) :
    T.u b (i+1) = T.u b i + (b ^ 2 * v) *
      T.P.E (fun w => T.alive i w * T.W b i w ^ 2) := by
  let f := fun w => 2 * (T.W b i w - 1) * T.W b i w * T.alive i w * b
  let k := fun w => b ^ 2 * (T.alive i w * T.W b i w ^ 2)
  have hf : Known (T.hist i) f := by
    intro w w' e
    simp only [f, T.W_known b hi.le w w' e, T.alive_known hi w w' e]
  have hk : Known (T.hist i) k := by
    intro w w' e
    simp only [k, T.W_known b hi.le w w' e, T.alive_known hi w w' e]
  calc
    _ = T.P.E (fun w => (T.W b i w - 1) ^ 2 + f w * T.z i w + k w * T.z i w ^ 2) := by
      apply T.P.congr
      intro w
      rw [W]
      simp only [f, k, alive]
      split <;> ring
    _ = _ := by
      rw [T.quadratic hi _ hf hk]
      dsimp only [k, u]
      rw [T.P.scale]
      ring

end Process

/-- A polynomial majorant sharp enough at 1/4 for the early event. -/
theorem growth {r : ℝ} (hr : 0 ≤ r) (h : (n : ℝ) * r ≤ 1) :
    (1 + r) ^ n ≤ 1 + n * r + (n * r) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have h' : (n : ℝ) * r ≤ 1 := by linarith
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih h') (by linarith : 0 ≤ 1 + r)).trans ?_
    have hlo := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr
    have hx := mul_nonneg hr (add_nonneg (mul_nonneg hlo (sub_nonneg.mpr h')) hr)
    linarith only [hx]

/-- Discrete iteration against the actual cost increments on the base law. -/
theorem iterate_cost (u c t : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hu : u 0 = 0) (hc : ∀ i, 0 ≤ c i) (ht : ∀ i, 0 ≤ t i)
    (hcost : ∀ i, c (i+1) = c i + t i)
    (step : ∀ i, i < n → u (i+1) ≤ (1+r) * u i + r * t i) :
    u n ≤ r * (1+r)^n * c n := by
  have h1 : 1 ≤ 1 + r := by linarith
  have h0 : 0 ≤ 1 + r := by linarith
  induction n with
  | zero =>
    rw [hu, pow_zero, mul_one]
    exact mul_nonneg hr (hc 0)
  | succ n ih =>
    have hrec := ih fun i hi => step i (Nat.lt_succ_of_lt hi)
    have ht' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_le_pow_of_one_le h1 (n+1)) hr) (ht n)
    rw [mul_one] at ht'
    refine (step n (Nat.lt_succ_self n)).trans ?_
    rw [hcost, mul_add]
    refine add_le_add ?_ ht'
    refine (mul_le_mul_of_nonneg_left hrec h0).trans_eq ?_
    rw [pow_succ]
    ring

namespace Process

variable (T : Process Ω H n m v) (b : ℝ)

def Q (f : Ω → ℝ) := T.P.E (fun w => T.L b n w * f w)

def R (f : Ω → ℝ) :=
  T.P.E (fun w => T.L b n w ^ 2 * f w) / (1 + b ^ 2 * v) ^ n

lemma alive_energy (i : ℕ) :
    T.P.E (fun w => T.alive i w * T.W b i w ^ 2) ≤ 2 * (T.u b i + T.tail i) := by
  rw [u, tail, ← T.P.add, ← T.P.scale]
  apply T.P.mono
  intro w
  unfold alive
  split
  · linarith only [sq_nonneg (T.W b i w - 2)]
  · linarith only [sq_nonneg (T.W b i w - 1)]

lemma survival_square :
    T.Q b (T.alive n) ^ 2 ≤ T.tail n * (2 * (T.u b n + T.tail n)) := by
  have he : T.Q b (T.alive n) = T.P.E (fun w => T.alive n w * T.W b n w) := by
    apply T.P.congr
    intro w
    unfold alive
    split
    · next h => rw [T.agree b w h.le, mul_one, one_mul]
    · rw [mul_zero, zero_mul]
  rw [he]
  exact (T.P.masked_square (T.alive n) (T.W b n) (T.alive_nonneg n)).trans
    (mul_le_mul_of_nonneg_left (T.alive_energy b n) (T.tail_nonneg n))

variable [Fintype H]

theorem stopped_bound {a : ℝ} (ha : b ^ 2 * v = a) (ha0 : 0 ≤ a)
    (hn : (n : ℝ) * a ≤ 1/4) : T.u b n ≤ 4 * a * T.cost n := by
  have h0 : T.u b 0 = 0 := by simp [u, W]
  have step : ∀ i, i < n → T.u b (i+1) ≤ (1+2*a) * T.u b i + 2*a * T.tail i := by
    intro i hi
    rw [T.stopped_step b hi, ha]
    linarith only [mul_le_mul_of_nonneg_left (T.alive_energy b i) ha0]
  have h2 : 0 ≤ 2*a := by linarith
  have hpow : (1+2*a)^n ≤ 2 := by
    have hn' : (n : ℝ) * (2*a) ≤ 1/2 := by linarith
    have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h2
    refine (growth h2 (by linarith : (n : ℝ) * (2*a) ≤ 1)).trans ?_
    nlinarith only [hn', hx]
  refine (iterate_cost (T.u b) T.cost T.tail h2 h0 T.cost_nonneg T.tail_nonneg
    T.cost_step step).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hpow h2])
    (T.cost_nonneg n)

/-- Local comparison before introducing any purchase or output requirements. -/
theorem local_comparison {a : ℝ} (ha : b ^ 2 * v = a) (ha0 : 0 ≤ a)
    (hlo : 1 ≤ 8 * a * n) (hhi : (n : ℝ) * a ≤ 1/4) :
    T.Q b (T.alive n) ^ 2 ≤ 24 * a * (T.tail n * T.cost n) := by
  have ht : T.tail n ≤ 8 * a * T.cost n := by
    have hl := mul_le_mul_of_nonneg_right hlo (T.tail_nonneg n)
    have hu := mul_le_mul_of_nonneg_left (T.tail_cost n) (by linarith : 0 ≤ 8*a)
    linarith only [hl, hu]
  refine (T.survival_square b).trans ?_
  have htot : 2 * (T.u b n + T.tail n) ≤ 24 * a * T.cost n := by
    linarith only [ht, T.stopped_bound b ha ha0 hhi]
  linarith only [mul_le_mul_of_nonneg_left htot (T.tail_nonneg n)]

end Process

namespace Process

variable (T : Process Ω H n m v) (b : ℝ)

/-- Nonnegativity of the full density follows from the original support bound. -/
lemma L_nonneg (hX : ∀ j, j < n → ∀ w, |T.X j w| ≤ 1)
    (hm : m ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/8) (hi : i ≤ n) (w : Ω) :
    0 ≤ T.L b i w := by
  induction i with
  | zero => rw [L]; exact zero_le_one
  | succ i ih =>
    rw [L]
    apply mul_nonneg (ih (Nat.le_of_lt hi))
    have hz : -2 ≤ T.z i w := by
      unfold z
      linarith only [hm, (abs_le.mp (hX i hi w)).1]
    linarith only [mul_le_mul_of_nonneg_left hz hb, hb']

lemma X_known (hi : i+1 ≤ n) : Known (T.hist (i+1)) (T.X 0) := by
  induction i with
  | zero =>
    intro w w' e
    exact (T.recall 0 hi w w' e).2
  | succ i ih =>
    intro w w' e
    exact ih (Nat.le_of_lt hi) w w' (T.recall (i+1) hi w w' e).1

variable [Fintype H]

/-- The two full densities propagate any statistic already visible at i. -/
lemma tilt_step (hi : i < n) {f : Ω → ℝ} (hf : Known (T.hist i) f) :
    T.P.E (fun w => T.L b (i+1) w * f w) = T.P.E (fun w => T.L b i w * f w) ∧
    T.P.E (fun w => T.L b (i+1) w ^ 2 * f w) =
      (1 + b ^ 2 * v) * T.P.E (fun w => T.L b i w ^ 2 * f w) := by
  have hl := T.L_known b hi.le
  constructor
  · let g := fun w => T.L b i w * f w
    let k := fun w => b * g w
    have hk : Known (T.hist i) k := by
      intro w w' e
      simp only [k, g, hl w w' e, hf w w' e]
    calc
      _ = T.P.E (fun w => g w + k w * T.z i w) := by
        apply T.P.congr
        intro w
        dsimp only [g, k]
        rw [L]
        ring
      _ = _ := by rw [T.P.add, show T.P.E (fun w => k w * T.z i w) = 0 from
                          T.P.test (T.first i hi) hk, add_zero]
  · let g := fun w => T.L b i w ^ 2 * f w
    have hg (c : ℝ) : Known (T.hist i) (fun w => c * g w) := by
      intro w w' e
      simp only [g, hl w w' e, hf w w' e]
    calc
      _ = T.P.E (fun w => g w + 2*b * g w * T.z i w + b^2 * g w * T.z i w ^ 2) := by
        apply T.P.congr
        intro w
        dsimp only [g]
        rw [L]
        ring
      _ = _ := by
        rw [T.quadratic hi _ (hg (2*b)) (hg (b^2)), T.P.scale]
        change T.P.E g + v * (b^2 * T.P.E g) = (1 + b^2 * v) * T.P.E g
        ring

lemma tilt_masses (hi : i ≤ n) :
    T.P.E (T.L b i) = 1 ∧ T.P.E (fun w => T.L b i w ^ 2) = (1+b^2*v)^i := by
  induction i with
  | zero => simp [L, show T.L b 0 = (fun _ => 1) from rfl]
  | succ i ih =>
    have hs := T.tilt_step b hi (f := fun _ => 1) (fun _ _ _ => rfl)
    simp only [mul_one] at hs
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_lt hi)
    rw [hs.1, hs.2, h1, h2, pow_succ, mul_comm]
    exact ⟨rfl, rfl⟩

theorem normalized (hv : 0 ≤ v) :
    T.Q b (fun _ => 1) = 1 ∧ T.R b (fun _ => 1) = 1 := by
  have hpos : 0 < 1+b^2*v := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg b) hv)
  obtain ⟨h1, h2⟩ := T.tilt_masses b (le_refl n)
  simp only [Q, R, mul_one, h1, h2, div_self (pow_pos hpos n).ne', and_self]

/-- The first draw after tilting. The cubic remainder in the second tilt
is controlled by the support, with no assumption on its third moment. -/
lemma first_tilts (hn : 0 < n) (hX : ∀ w, |T.X 0 w| ≤ 1) :
    T.P.E (fun w => T.L b 1 w * T.X 0 w) = m+b*v ∧
    |T.P.E (fun w => T.L b 1 w ^ 2 * T.X 0 w) - (m+2*b*v)| ≤ b^2*v := by
  have hc (c : ℝ) : Known (T.hist 0) (fun _ => c) := fun _ _ _ => rfl
  have quad (d e : ℝ) :
      T.P.E (fun w => m + d * T.z 0 w + e * T.z 0 w ^ 2) = m + v * e := by
    rw [T.quadratic hn _ (hc d) (hc e), T.P.const, T.P.const]
  constructor
  · calc
      _ = T.P.E (fun w => m + (1+b*m) * T.z 0 w + b * T.z 0 w ^ 2) := by
        apply T.P.congr
        intro w
        simp only [L, z]
        ring
      _ = _ := by rw [quad, mul_comm v]
  · let g := fun w => b^2 * T.z 0 w ^ 2
    have hg : T.P.E g = b^2*v := by
      have hz : T.P.E (fun w => T.z 0 w ^ 2) = v := by
        have h2 := T.P.test (T.second 0 hn) (hc 1)
        simp only [one_mul, T.P.sub, T.P.const, sub_eq_zero] at h2
        exact h2
      dsimp only [g]
      rw [T.P.scale, hz]
    have herr : T.P.E (fun w => T.L b 1 w ^ 2 * T.X 0 w) - (m+2*b*v) =
        T.P.E (fun w => g w * T.X 0 w) := by
      have he : T.P.E (fun w => T.L b 1 w ^ 2 * T.X 0 w) =
          T.P.E (fun w => m + (1+2*b*m)*T.z 0 w + (2*b)*T.z 0 w ^ 2 + g w*T.X 0 w) := by
        apply T.P.congr
        intro w
        simp only [L, z, g]
        ring
      rw [he, T.P.add, quad]
      ring
    rw [herr, ← hg, abs_le]
    have h0 (w : Ω) : 0 ≤ g w := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    constructor
    · rw [← neg_one_mul, ← T.P.scale]
      apply T.P.mono
      intro w
      rw [mul_comm (-1 : ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hX w)).1 (h0 w)
    · apply T.P.mono
      intro w
      exact mul_le_of_le_one_right (h0 w) (abs_le.mp (hX w)).2

end Process

namespace Process

variable (T : Process Ω H n m v) (b : ℝ)

/-- The expectation of draw zero under the actual padded path weights. -/
theorem tilted_X [Fintype H] (hn : 0 < n) (hv : 0 ≤ v) (hX : ∀ w, |T.X 0 w| ≤ 1) :
    T.Q b (T.X 0) = m+b*v ∧ |T.R b (T.X 0)| ≤ |m+2*b*v| + b^2*v := by
  let C := |m+2*b*v| + b^2*v
  have h0 := mul_nonneg (sq_nonneg b) hv
  have hp : 0 < 1+b^2*v := add_pos_of_pos_of_nonneg zero_lt_one h0
  have haux (j : ℕ) (hj : j+1 ≤ n) :
      T.P.E (fun w => T.L b (j+1) w * T.X 0 w) = m+b*v ∧
      |T.P.E (fun w => T.L b (j+1) w ^ 2 * T.X 0 w)| ≤ C * (1+b^2*v)^(j+1) := by
    induction j with
    | zero =>
      obtain ⟨h1,h2⟩ := T.first_tilts b hn hX
      refine ⟨h1, ?_⟩
      rw [pow_one]
      have hC : 0 ≤ C := add_nonneg (abs_nonneg _) h0
      refine le_trans ?_ (le_mul_of_one_le_right hC (by linarith : 1 ≤ 1+b^2*v))
      let y := T.P.E (fun w => T.L b 1 w ^ 2 * T.X 0 w)
      calc
        |y| = |(y - (m+2*b*v)) + (m+2*b*v)| := by rw [sub_add_cancel]
        _ ≤ |y - (m+2*b*v)| + |m+2*b*v| := abs_add _ _
        _ ≤ C := by rw [add_comm]; exact add_le_add_left h2 _
    | succ j ih =>
      have hj' : j+1 ≤ n := Nat.le_of_lt hj
      obtain ⟨h1,h2⟩ := ih hj'
      obtain ⟨e1,e2⟩ := T.tilt_step b hj (T.X_known hj')
      refine ⟨e1.trans h1, ?_⟩
      rw [e2, abs_mul, abs_of_pos hp, pow_succ _ (j+1)]
      linarith only [mul_le_mul_of_nonneg_left h2 hp.le]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨h1,h2⟩ := haux j (le_refl _)
  refine ⟨h1, ?_⟩
  rw [R, abs_div, abs_of_pos (pow_pos hp _)]
  exact (div_le_iff (pow_pos hp _)).mpr h2

/-- Purchase by time n, recorded on the padded history. A late path is
unclassified with respect to any eventual purchase. -/
def early (buy : Ω → Bool) (w : Ω) : ℝ :=
  if T.M w ≤ n ∧ buy w = true then 1 else 0

lemma early_nonneg (buy : Ω → Bool) (w : Ω) : 0 ≤ T.early buy w := by
  unfold early
  split <;> norm_num

/-- The endpoint signs can be conditional averages over future continuations.
On an early refusal they coincide. Only the two exact Q means are needed. -/
structure Endpoints (α : ℝ) (buy : Ω → Bool) (plus minus : Ω → ℝ) : Prop where
  plus_range : ∀ w, |plus w| ≤ 1
  minus_range : ∀ w, |minus w| ≤ 1
  agree : ∀ w, T.M w ≤ n → buy w = false → plus w = minus w
  plus_mean : T.Q b plus = α * T.Q b (T.X 0)
  minus_mean : T.Q b minus = -α * T.Q b (T.X 0)

variable {α ε : ℝ} {buy : Ω → Bool} {plus minus : Ω → ℝ}

/-- Coupling at the two hidden endpoints, without defining purchase on S. -/
theorem endpoint_gap (hL : ∀ w, 0 ≤ T.L b n w)
    (he : T.Endpoints b α buy plus minus) :
    α * T.Q b (T.X 0) ≤ T.Q b (T.early buy) + T.Q b (T.alive n) := by
  have hpt (w : Ω) : plus w - minus w ≤ 2 * (T.early buy w + T.alive n w) := by
    have hu : plus w - minus w ≤ 2 := by
      linarith only [(abs_le.mp (he.plus_range w)).2, (abs_le.mp (he.minus_range w)).1]
    by_cases hw : T.M w ≤ n
    · cases hb : buy w with
      | false =>
        rw [he.agree w hw hb]
        simp [early, alive, hb, Nat.not_lt.mpr hw]
      | true => simpa [early, alive, hw, hb, Nat.not_lt.mpr hw] using hu
    · simpa [early, alive, hw, Nat.lt_of_not_le hw] using hu
  have h : T.Q b plus - T.Q b minus ≤
      2 * (T.Q b (T.early buy) + T.Q b (T.alive n)) := by
    unfold Q
    rw [← T.P.sub, ← T.P.add, ← T.P.scale]
    apply T.P.mono
    intro w
    rw [← mul_sub, ← mul_add, mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hpt w) (hL w)
  rw [he.plus_mean, he.minus_mean] at h
  linarith only [h]

/-- Padded Cauchy–Schwarz for early purchase. -/
lemma early_square (hv : 0 ≤ v) (buy : Ω → Bool) :
    T.Q b (T.early buy) ^ 2 ≤
      T.P.E (T.early buy) * ((1+b^2*v)^n * T.R b (T.early buy)) := by
  have hp : 0 < 1+b^2*v := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg b) hv)
  rw [R, mul_div_cancel₀ _ (pow_pos hp n).ne', Q]
  simpa only [mul_comm] using
    T.P.masked_square (T.early buy) (T.L b n) (T.early_nonneg buy)

end Process

variable {α ε a : ℝ}

/-- At the quarter-energy horizon 4/3 would be too crude for the factor 22. -/
lemma quarter_growth (ha : 0 ≤ a) (hn : (n : ℝ)*a ≤ 1/4) :
    (1+a)^n ≤ 21/16 := by
  have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
  refine (growth ha (by linarith : (n : ℝ)*a ≤ 1)).trans ?_
  nlinarith only [hn, hx]

namespace Process

variable (T : Process Ω H n m v) (b : ℝ) {buy : Ω → Bool} {plus minus : Ω → ℝ}

theorem early_bound {x : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v)
    (hn : (n : ℝ) * (b^2*v) ≤ 1/4)
    (hP : T.P.E (T.early buy) ≤ 5*x) (hR : T.R b (T.early buy) ≤ 73*x) :
    T.Q b (T.early buy) ≤ 22*x := by
  have ha := mul_nonneg (sq_nonneg b) hv
  have hp := T.P.nonneg (T.early_nonneg buy)
  have hk := pow_nonneg (add_nonneg zero_le_one ha) n
  have hu : T.Q b (T.early buy) ^ 2 ≤ (22*x) ^ 2 := by
    calc
      _ ≤ _ := T.early_square b hv buy
      _ ≤ T.P.E (T.early buy) * ((1+b^2*v)^n * (73*x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hk) hp
      _ ≤ T.P.E (T.early buy) * ((21/16) * (73*x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (quarter_growth ha hn)
          (by linarith)) hp
      _ ≤ 5*x * ((21/16) * (73*x)) := mul_le_mul_of_nonneg_right hP (by linarith)
      _ ≤ _ := by linarith only [sq_nonneg x]
  nlinarith only [hu, hx]

variable [Fintype H]

/-- Lower bound under the first tilt, derived from the endpoints and the
upper purchase budgets under the other two path laws. -/
theorem tilted_survival (hα : 0 ≤ α) (hε : 0 < ε) (hm : 0 ≤ m) (hm' : m ≤ 4*ε)
    (hm1 : m ≤ 1) (hv : 0 ≤ v) (hb : 0 ≤ b) (hb' : b ≤ 1/8)
    (hbv : b*v = 32*ε) (hn : 0 < n) (hhi : (n : ℝ)*(b^2*v) ≤ 1/4)
    (hX : ∀ j, j < n → ∀ w, |T.X j w| ≤ 1)
    (he : T.Endpoints b α buy plus minus)
    (hP : T.P.E (T.early buy) ≤ α * (m+ε))
    (hR : T.R b (T.early buy) ≤ α * (|T.R b (T.X 0)| + ε)) :
    10 * α * ε ≤ T.Q b (T.alive n) := by
  obtain ⟨eqQ,hRX⟩ := T.tilted_X b hn hv (hX 0 hn)
  have henergy : b^2*v ≤ 4*ε := by
    rw [sq, mul_assoc, hbv]
    linarith only [mul_le_mul_of_nonneg_right hb' hε.le]
  have hr : |T.R b (T.X 0)| ≤ 72*ε := by
    rw [abs_of_nonneg (by linarith only [hm, hbv, hε] : 0 ≤ m+2*b*v)] at hRX
    linarith only [hRX, hm', hbv, henergy]
  have h5 : T.P.E (T.early buy) ≤ 5*(α*ε) := by
    linarith only [hP, mul_le_mul_of_nonneg_left hm' hα]
  have h73 : T.R b (T.early buy) ≤ 73*(α*ε) := by
    linarith only [hR, mul_le_mul_of_nonneg_left hr hα]
  have hF := T.early_bound b (mul_nonneg hα hε.le) hv hhi h5 h73
  have hgap := T.endpoint_gap b (T.L_nonneg b hX hm1 hb hb' (le_refl n)) he
  rw [eqQ, hbv] at hgap
  linarith only [hgap, hF, mul_nonneg hα hm]

/-- Convert any survival certificate with the indicated scale into the
base-law product. This step involves no other path law or cost budget. -/
theorem product_of_survival (hα : 0 ≤ α) (hε : 0 < ε) (hv : 0 < v)
    (hbv : b*v = 32*ε) (hlo : 1 ≤ 8*(b^2*v)*n) (hhi : (n : ℝ)*(b^2*v) ≤ 1/4)
    (hS : 10*α*ε ≤ T.Q b (T.alive n)) :
    α^2*v/256 ≤ T.tail n * T.cost n := by
  have ha := mul_nonneg (sq_nonneg b) hv.le
  have hsq := T.local_comparison b rfl ha hlo hhi
  have hl := pow_le_pow_left (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) hα) hε.le) hS 2
  have h := mul_le_mul_of_nonneg_right (hl.trans hsq) hv.le
  have he : b^2*v*v = 1024*ε^2 := by
    calc
      _ = (b*v)^2 := by ring
      _ = _ := by rw [hbv]; ring
  have h' : 100*α^2*ε^2*v ≤ 24*(1024*ε^2)*(T.tail n * T.cost n) := by
    rw [← he]
    linarith only [h]
  apply le_of_mul_le_mul_of_pos_left _ (pow_pos hε 2)
  have hp := mul_nonneg (sq_nonneg α) (mul_nonneg (sq_nonneg ε) hv.le)
  linarith only [h', hp]

end Process

/-- Write the floor using its two defining inequalities to avoid relying on
a particular floor implementation. -/
theorem horizon (ha : 0 < a) (ha' : a ≤ 1/64)
    (hn : (n : ℝ) ≤ 1/(4*a)) (hn' : 1/(4*a) < (n : ℝ)+1) :
    0 < n ∧ 1 ≤ 8*a*n ∧ (n : ℝ)*a ≤ 1/4 := by
  have h4 : 0 < 4*a := by linarith
  have h1 := (le_div_iff h4).mp hn
  have h2 := (div_lt_iff h4).mp hn'
  have hl : 1 ≤ 8*a*n := by linarith only [ha', h2]
  refine ⟨?_, hl, by linarith only [h1]⟩
  by_contra he
  have hzero := Nat.eq_zero_of_not_pos he
  rw [hzero, Nat.cast_zero, mul_zero] at hl
  exact not_le_of_gt zero_lt_one hl

def slope (ε v : ℝ) := 32*ε/v

/-- The real-valued cutoff before flooring, expressed in source parameters. -/
def cutoff (ε v : ℝ) := 1 / (4 * (slope ε v ^ 2 * v))

lemma energy_eq (ε : ℝ) (hv : 0 < v) :
    slope ε v ^ 2 * v = 1024 * ε^2 / v := by
  have he : slope ε v * v = 32 * ε := div_mul_cancel₀ _ hv.ne'
  apply (eq_div_iff hv.ne').mpr
  calc
    _ = (slope ε v * v)^2 := by ring
    _ = _ := by rw [he]; ring

/-- The support of an ordinary single-draw source implies the parameter
bound used to ensure that the horizon contains at least one draw. -/
lemma variance_le_one (P : Law Ω) (X : Ω → ℝ) (hX : ∀ w, |X w| ≤ 1)
    (hmean : P.E X = m) (hvar : P.E (fun w => (X w - m)^2) = v) : v ≤ 1 := by
  have hsq : P.E (fun w => X w ^ 2) ≤ P.E (fun _ => 1) := by
    apply P.mono
    intro w
    obtain ⟨hl, hu⟩ := abs_le.mp (hX w)
    nlinarith
  have he : v = P.E (fun w => X w ^ 2 - (2*m) * X w + m^2) := by
    rw [← hvar]
    exact P.congr fun _ => by ring
  rw [P.add, P.sub, P.scale, P.const, hmean] at he
  rw [P.const] at hsq
  linarith only [he, hsq, sq_nonneg m]

/-- (A). No expected cost bound, even on P. The conclusion concerns only
the mass of late decisions and the truncated observation count under P. -/
theorem decision_product [Fintype H] (T : Process Ω H n m v)
    {buy : Ω → Bool} {plus minus : Ω → ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) (hm : 0 ≤ m) (hm' : m ≤ 4*ε)
    (hv : 256*ε ≤ v) (hv1 : v ≤ 1)
    (hn : (n : ℝ) ≤ cutoff ε v) (hn' : cutoff ε v < (n : ℝ)+1)
    (hX : ∀ j, j < n → ∀ w, |T.X j w| ≤ 1)
    (he : T.Endpoints (slope ε v) α buy plus minus)
    (hP : T.P.E (T.early buy) ≤ α * (m+ε))
    (hR : T.R (slope ε v) (T.early buy) ≤ α * (|T.R (slope ε v) (T.X 0)| + ε)) :
    α^2*v/256 ≤ T.tail n * T.cost n := by
  let b := slope ε v
  have hv0 : 0 < v := by linarith only [hε, hv]
  have hbv : b*v = 32*ε := div_mul_cancel₀ _ hv0.ne'
  have hb : 0 < b := div_pos (by linarith : 0 < 32*ε) hv0
  have hb' : b ≤ 1/8 := (div_le_iff hv0).mpr (by linarith only [hv])
  have ha := mul_pos (pow_pos hb 2) hv0
  have ha' : b^2*v ≤ 1/64 := by
    rw [sq, mul_assoc, hbv]
    linarith only [mul_le_mul_of_nonneg_right hb' hε.le, hv, hv1]
  obtain ⟨hn0, hlo, hhi⟩ := horizon ha ha' hn hn'
  have hm1 : m ≤ 1 := by linarith only [hm', hv, hv1]
  have hs := T.tilted_survival b hα hε hm hm' hm1 hv0.le hb.le hb' hbv hn0 hhi hX he hP hR
  exact T.product_of_survival b hα hε hv0 hbv hlo hhi hs

namespace Peek

/- A stress test of predictability. Let the algorithm see the first sign
before deciding whether to pay for it. Even the relaxed upper recursion
fails at i = 0. The cell moments themselves are exactly right. -/
def base : Law Bool where
  p w := if w then 1/5 else 4/5
  pos w := by cases w <;> norm_num
  mass := by norm_num [Fintype.univ_bool]

def X (w : Bool) : ℝ := if w then 1 else -1/4

def seen (_ : Bool) := ()

def read (w : Bool) : ℝ := if w then 1 else 0

theorem peek_breaks_step (b : ℝ) (hb : 0 < b) :
    base.Centered seen X ∧
    base.Centered seen (fun w => X w ^ 2 - 1/4) ∧
    (∀ w, |X w| ≤ 1) ∧ ¬ Known seen read ∧
    2 * (b^2 * (1/4)) * base.E read <
      base.E (fun w => ((1 + read w * b * X w) - 1)^2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    cases k
    norm_num [Law.Centered, base, X, seen, Fintype.univ_bool]
  · intro k
    cases k
    norm_num [Law.Centered, base, X, seen, Fintype.univ_bool]
  · intro w
    apply abs_le.mpr
    cases w <;> norm_num [X]
  · intro h
    have h' := h true false rfl
    norm_num [read] at h'
  · norm_num [Law.E, base, read, X, Fintype.univ_bool]
    linarith only [pow_pos hb 2]

end Peek

#print axioms SAPre.Process.stopped_step
#print axioms SAPre.Process.local_comparison
#print axioms SAPre.Process.normalized
#print axioms SAPre.Process.tilted_X
#print axioms SAPre.Process.endpoint_gap
#print axioms SAPre.Process.tilted_survival
#print axioms SAPre.Process.product_of_survival
#print axioms SAPre.energy_eq
#print axioms SAPre.variance_le_one
#print axioms SAPre.decision_product
#print axioms SAPre.Peek.peek_breaks_step

end SAPre
