import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace UACost

open scoped Classical

/-!
# Two arrivals, §4

All expectations are real, discrete and untruncated. The pilot is integrated out
at each wait time. The width-indexed walk enters only through its local moments.
-/

/-- An upper bound accompanied by convergence. In particular a divergent series
cannot witness a zero cost via the default value of a real infinite sum. -/
def Budget {ι : Type*} (π f : ι → ℝ) (b : ℝ) : Prop :=
  ∃ s, HasSum (fun i => π i * f i) s ∧ s ≤ b

section Sums
variable {ι : Type*} {π f g : ι → ℝ} {a b : ℝ}

theorem Budget.of_le (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) (hg : Budget π g b) : Budget π f b := by
  obtain ⟨_, hs, hb⟩ := hg
  have h := fun i => mul_le_mul_of_nonneg_left (hfg i) (hπ i)
  have ht := (Summable.of_nonneg_of_le (fun i => mul_nonneg (hπ i) (hf i))
    h hs.summable).hasSum
  exact ⟨_, ht, (hasSum_le h ht hs).trans hb⟩

theorem Budget.add (ha : Budget π f a) (hb : Budget π g b) :
    Budget π (fun i => f i + g i) (a + b) := by
  obtain ⟨x, hx, hxa⟩ := ha
  obtain ⟨y, hy, hyb⟩ := hb
  exact ⟨x+y, by simpa only [mul_add] using hx.add hy, add_le_add hxa hyb⟩

theorem Budget.scale (ha : Budget π f a) {c : ℝ} (hc : 0 ≤ c) :
    Budget π (fun i => c * f i) (c * a) := by
  obtain ⟨x, hx, hxa⟩ := ha
  refine ⟨c*x, ?_, mul_le_mul_of_nonneg_left hxa hc⟩
  simpa only [mul_left_comm c] using hx.mul_left c

theorem Budget.mono (ha : Budget π f a) (hab : a ≤ b) : Budget π f b := by
  obtain ⟨x, hx, hxa⟩ := ha
  exact ⟨x, hx, hxa.trans hab⟩

theorem constant_budget (h : HasSum π 1) (a : ℝ) : Budget π (fun _ => a) a :=
  ⟨a, by simpa using h.mul_right a, le_rfl⟩

/-- Countable Jensen bound proved using the tangent at the budget.
Only the first moment of the nonnegative argument is needed. -/
theorem log_budget (hπ : ∀ i, 0 ≤ π i) (hn : HasSum π 1)
    (hf : ∀ i, 0 ≤ f i) (hb : 0 ≤ b) (h : Budget π f b) :
    Budget π (fun i => Real.log (1 + f i)) (Real.log (1 + b)) := by
  have hb' : 0 < 1+b := by linarith
  have hmajor := (constant_budget hn (Real.log (1+b) - b / (1+b))).add
    (h.scale (show 0 ≤ (1+b)⁻¹ by positivity))
  refine Budget.of_le hπ (fun i => Real.log_nonneg (by linarith [hf i])) ?_
    (hmajor.mono (by rw [div_eq_inv_mul]; linarith))
  intro i
  have hi : 0 < 1+f i := by linarith [hf i]
  have ht := Real.log_le_sub_one_of_pos (div_pos hi hb')
  rw [Real.log_div hi.ne' hb'.ne', div_eq_inv_mul] at ht
  rw [div_eq_inv_mul]
  linarith [inv_mul_cancel hb'.ne']

end Sums

/-- A general waiting law, independent of the construction of its pilot.
The reciprocal bound is deliberately one-sided. -/
structure Wait {ι : Type*} (π T : ι → ℝ) (p : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ π i
  total : HasSum π 1
  pos : ∀ i, 0 < T i
  time : HasSum (fun i => π i * T i) (2 / p)
  reciprocal : Budget π (fun i => 1 / T i) p

/-- The index counts failures before the second success. -/
def mass (p : ℝ) (n : ℕ) := ((n : ℝ) + 1) * p^2 * (1-p)^n
def duration (n : ℕ) : ℝ := n + 2

theorem two_arrivals {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Wait (mass p) duration p ∧ HasSum (fun n => mass p n / (duration n - 1)) p := by
  have hr : 0 ≤ 1-p := by linarith
  have hr' : 1-p < 1 := by linarith
  have hnorm : ‖1-p‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  have h0 := hasSum_geometric_of_lt_one hr hr'
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hn : HasSum (mass p) 1 := by
    convert (h1.add h0).mul_left (p^2) using 1
    · funext n
      simp only [mass]
      ring
    · rw [sub_sub_cancel]
      field_simp
      ring
  have hi : HasSum (fun n => mass p n / (duration n - 1)) p := by
    convert h0.mul_left (p^2) using 1
    · funext n
      simp only [duration, mass, show (n : ℝ) + 2 - 1 = n + 1 by ring]
      field_simp
      ring
    · rw [sub_sub_cancel]
      field_simp
      ring
  have hm (n : ℕ) : 0 ≤ mass p n := by unfold mass; positivity
  have ht (n : ℕ) : 0 < duration n := by unfold duration; positivity
  refine ⟨⟨hm, hn, ht, ?_, ?_⟩, hi⟩
  · let f := fun n => mass p n * duration n
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
    have hs : Summable f := by
      convert ((h2.add (h1.summable.mul_left 3)).add
        (h0.summable.mul_left 2)).mul_left (p^2) using 1
      funext n
      simp only [f, mass, duration]
      ring
    -- f(n+1) - 2 mass(n+1) = (1-p) f(n), with zero boundary term.
    have shift : HasSum (fun n => f n - 2 * mass p n) ((1-p) * ∑' n, f n) := by
      have hh : HasSum (fun n => f (n+1) - 2 * mass p (n+1)) ((1-p) * ∑' n, f n) := by
        convert hs.hasSum.mul_left (1-p) using 1
        funext n
        simp only [f, mass, duration, Nat.cast_add, Nat.cast_one, pow_succ]
        ring
      have h := (hasSum_nat_add_iff (f := fun n => f n - 2 * mass p n) 1).mp hh
      have hz : f 0 - 2 * mass p 0 = 0 := by simp [f, duration, mul_comm]
      simpa only [sum_range_one, hz, add_zero] using h
    have eqn := HasSum.unique (hs.hasSum.sub (hn.mul_left 2)) shift
    have val : (∑' n, f n) = 2 / p := (eq_div_iff hp.ne').mpr (by linarith)
    exact val ▸ hs.hasSum
  · refine Budget.of_le hm (fun n => by have := ht n; positivity) (g := fun n =>
        1 / (duration n - 1)) ?_ ⟨p, by simpa only [← mul_div_assoc, mul_one] using hi, le_rfl⟩
    intro n
    exact one_div_le_one_div_of_le (by unfold duration; linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith)

/-! ## Integer widths and their costs -/

def H (z : ℝ) := ⌈32 * Real.log (1 + 1/z)⌉₊
def M (z : ℝ) := ⌈1 / (2*z)⌉₊
def scaleZ (ε t : ℝ) := ε * t / 16

section Widths
variable {z : ℝ}

theorem H_pos (hz : 0 < z) : 0 < H z :=
  Nat.ceil_pos.mpr (mul_pos (by norm_num)
    (Real.log_pos (lt_add_of_pos_right _ (by positivity))))

theorem M_pos (hz : 0 < z) : 0 < M z := Nat.ceil_pos.mpr (by positivity)

theorem H_le (hz : 0 < z) : (H z : ℝ) ≤ 1 + 32 * Real.log (1+1/z) := by
  have hl := Real.log_pos (lt_add_of_pos_right (1 : ℝ) (show 0 < 1/z by positivity))
  rw [add_comm]
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem M_le (hz : 0 < z) : (M z : ℝ) ≤ 1 + 1/(2*z) := by
  rw [add_comm]
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem M_error (hz : 0 < z) : 1 / (M z : ℝ) ≤ 2*z := by
  have ht : 0 < (M z : ℝ) := by exact_mod_cast M_pos hz
  rw [div_le_iff ht, mul_comm]
  exact (div_le_iff (by positivity : 0 < 2*z)).mp (Nat.le_ceil _)

/-- One factor covers both a pilot tail and the walk's strong-drift error. -/
theorem H_decay (hz : 0 < z) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 31/32) :
    r ^ H z ≤ z := by
  have h0 : 0 < 1 + 1/z := by positivity
  calc
    _ ≤ Real.exp (-1/32) ^ H z := pow_le_pow_left hr
        (hr'.trans (by linarith [Real.add_one_le_exp (-1/32)])) _
    _ ≤ Real.exp (-Real.log (1+1/z)) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        have hh : 32 * Real.log (1+1/z) ≤ (H z : ℝ) := Nat.le_ceil _
        linarith
    _ ≤ z := by
        rw [Real.exp_neg, Real.exp_log h0, ← one_div, div_le_iff h0, mul_add,
          mul_div_cancel₀ _ hz.ne']
        linarith

variable {ι : Type*} {π T : ι → ℝ} {ε p : ℝ}

theorem Wait.z_pos (w : Wait π T p) (he : 0 < ε) (i : ι) : 0 < scaleZ ε (T i) :=
  div_pos (mul_pos he (w.pos i)) (by norm_num)

theorem Wait.widths (w : Wait π T p) (hp : 0 < p) (he : 0 < ε) :
    Budget π (fun i => (H (scaleZ ε (T i)) : ℝ)) (1 + 32 * Real.log (1 + 16*p/ε)) ∧
    Budget π (fun i => (M (scaleZ ε (T i)) : ℝ)) (1 + 8*p/ε) := by
  have hr : Budget π (fun i => 1 / scaleZ ε (T i)) (16*p/ε) := by
    convert w.reciprocal.scale (show 0 ≤ 16/ε by positivity) using 1
    · funext i
      unfold scaleZ
      ring
    · ring
  have hl := log_budget w.nonneg w.total
    (fun i => by have := w.z_pos he i; positivity) (by positivity) hr
  constructor
  · exact Budget.of_le w.nonneg (fun _ => Nat.cast_nonneg _) (fun i => H_le (w.z_pos he i))
      ((constant_budget w.total 1).add (hl.scale (by norm_num : (0 : ℝ) ≤ 32)))
  · have hm := (constant_budget w.total 1).add (hr.scale (by norm_num : (0 : ℝ) ≤ 1/2))
    refine Budget.of_le w.nonneg (fun _ => Nat.cast_nonneg _) ?_ (hm.mono (by apply le_of_eq; ring))
    intro i
    exact (M_le (w.z_pos he i)).trans (by apply le_of_eq; ring)
end Widths

/-! ## Binomial pilot

For a tail with 4k ≥ jn, tilt its weight by (7/6)^(4k-jn).
The other tail uses n-k. This proves just the decisions §4 needs.
-/

def bin (a b : ℝ) (n k : ℕ) : ℝ :=
  a^k * b^(n-k) * n.choose k

def prob (a b : ℝ) (n : ℕ) (E : ℕ → Prop) : ℝ :=
  ∑ k ∈ range (n+1), if E k then bin a b n k else 0

section PilotTail
variable {a b : ℝ} {n : ℕ} {E F : ℕ → Prop}

theorem bin_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (n k : ℕ) : 0 ≤ bin a b n k := by
  unfold bin
  positivity

theorem prob_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) (E : ℕ → Prop) :
    0 ≤ prob a b n E := by
  apply sum_nonneg
  intro k _
  split
  · exact bin_nonneg ha hb _ _
  · exact le_rfl

theorem prob_compl (hab : a+b = 1) (n : ℕ) (E : ℕ → Prop) :
    1 - prob a b n E = prob a b n (fun k => ¬ E k) := by
  rw [sub_eq_iff_eq_add, prob, prob, ← sum_add_distrib]
  calc
    1 = (a+b)^n := by rw [hab, one_pow]
    _ = _ := by
      rw [add_pow]
      apply sum_congr rfl
      intro k _
      by_cases h : E k <;> simp [h, bin]

theorem prob_union (ha : 0 ≤ a) (hb : 0 ≤ b) {G : ℕ → Prop}
    (h : ∀ k, k ≤ n → G k → E k ∨ F k) :
    prob a b n G ≤ prob a b n E + prob a b n F := by
  unfold prob
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have hu := h k (Nat.le_of_lt_succ (mem_range.mp hk))
  have hn := bin_nonneg ha hb n k
  by_cases hg : G k
  · rcases hu hg with he | hf
    · simp only [if_pos hg, if_pos he]
      split <;> linarith
    · simp only [if_pos hg, if_pos hf]
      split <;> linarith
  · rw [if_neg hg]
    split <;> split <;> linarith

/-- Chernoff's argument as a comparison of two finite binomial sums. -/
theorem tilted (ha : 0 ≤ a) (hb : 0 ≤ b) {u v c : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < c)
    (hr : a*u + b*v ≤ 31/32 * c)
    (he : ∀ k, k ≤ n → E k → c^n ≤ u^k * v^(n-k)) :
    prob a b n E ≤ (31/32 : ℝ)^n := by
  apply le_of_mul_le_mul_right _ (pow_pos hc n)
  calc
    _ ≤ (a*u + b*v)^n := by
      rw [prob, sum_mul, add_pow]
      apply sum_le_sum
      intro k hk
      split
      next h =>
        calc
          _ ≤ bin a b n k * (u^k * v^(n-k)) :=
            mul_le_mul_of_nonneg_left (he k (Nat.le_of_lt_succ (mem_range.mp hk)) h)
              (bin_nonneg ha hb _ _)
          _ = _ := by simp only [bin, mul_pow]; ring
      next => rw [zero_mul]; positivity
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left (by positivity) hr n

theorem positive_tail (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ)
    (hr : a * (7/6)^4 + b ≤ 31/32 * (7/6)^j)
    (he : ∀ k, k ≤ n → E k → j*n ≤ 4*k) :
    prob a b n E ≤ (31/32 : ℝ)^n := by
  refine tilted ha hb (u := (7/6)^4) (v := 1) (c := (7/6)^j)
    (by norm_num) zero_le_one (by positivity) (by simpa using hr) ?_
  intro k hk h
  rw [one_pow, mul_one, ← pow_mul, ← pow_mul]
  exact pow_le_pow_right (by norm_num) (he k hk h)

theorem negative_tail (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ)
    (hr : a + b * (7/6)^4 ≤ 31/32 * (7/6)^j)
    (he : ∀ k, k ≤ n → E k → j*n ≤ 4*(n-k)) :
    prob a b n E ≤ (31/32 : ℝ)^n := by
  refine tilted ha hb (u := 1) (v := (7/6)^4) (c := (7/6)^j)
    zero_le_one (by norm_num) (by positivity) (by simpa using hr) ?_
  intro k hk h
  rw [one_pow, one_mul, ← pow_mul, ← pow_mul]
  exact pow_le_pow_right (by norm_num) (he k hk h)
end PilotTail

def plus (δ : ℝ) := (1+δ)/2
def minus (δ : ℝ) := (1-δ)/2
def D (n k : ℕ) : ℝ := (2*k - (n : ℝ)) / n
def middle (n k : ℕ) := |D n k| < 1/2

/-- Probability that the classifier picks M, including when the two widths agree. -/
def qM (δ z : ℝ) := prob (plus δ) (minus δ) (H z) (middle (H z))

section Pilot
variable {δ z : ℝ}

theorem signs (hd : |δ| ≤ 1) :
    0 ≤ plus δ ∧ 0 ≤ minus δ ∧ plus δ + minus δ = 1 := by
  unfold plus minus
  rcases abs_le.mp hd with ⟨_, _⟩
  exact ⟨by linarith, by linarith, by ring⟩

theorem qM_range (hd : |δ| ≤ 1) (z : ℝ) : 0 ≤ qM δ z ∧ qM δ z ≤ 1 := by
  obtain ⟨ha,hb,hab⟩ := signs hd
  refine ⟨prob_nonneg ha hb _ _, sub_nonneg.mp ?_⟩
  rw [qM, prob_compl hab]
  exact prob_nonneg ha hb _ _

theorem middle_iff {n k : ℕ} (hn : 0 < n) :
    middle n k ↔ n < 4*k ∧ 4*k < 3*n := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [middle, D, abs_lt, lt_div_iff h, div_lt_iff h]
  have eqv : - (1/2 : ℝ) * n < 2*k - (n : ℝ) ∧ 2*k - (n : ℝ) < 1/2 * n ↔
      (n : ℝ) < 4*k ∧ 4*(k : ℝ) < 3*n := by
    constructor <;> intro hh <;> constructor <;> linarith
  rw [eqv]
  norm_cast

/-- Only at small drift can classifying into H spoil the error estimate. -/
theorem false_H (hz : 0 < z) (hd : |δ| < 1/4) : 1 - qM δ z ≤ 2*z := by
  obtain ⟨ha,hb,hab⟩ := signs (show |δ| ≤ 1 by linarith)
  have hh := H_pos hz
  have hl := abs_lt.mp hd
  have hp : plus δ * (7/6)^4 + minus δ ≤ 31/32 * (7/6)^3 := by
    unfold plus minus
    linarith
  have hm : plus δ + minus δ * (7/6)^4 ≤ 31/32 * (7/6)^3 := by
    unfold plus minus
    linarith
  have hdcy := H_decay hz (by norm_num : (0 : ℝ) ≤ 31/32) le_rfl
  rw [qM, prob_compl hab]
  refine le_trans (prob_union ha hb (E := fun k => 3 * H z ≤ 4*k)
    (F := fun k => 3 * H z ≤ 4*(H z-k)) ?_) ?_
  · intro k hk h
    rw [middle_iff hh] at h
    omega
  · rw [two_mul]
    exact add_le_add ((positive_tail ha hb 3 hp (fun _ _ h => h)).trans hdcy)
      ((negative_tail ha hb 3 hm (fun _ _ h => h)).trans hdcy)

/-- With strong drift a single tail suffices for the expensive M branch. -/
theorem false_M (hz : 0 < z) (hd : |δ| ≤ 1) (hs : 3/4 < |δ|) :
    qM δ z ≤ z := by
  obtain ⟨ha,hb,_⟩ := signs hd
  refine le_trans ?_ (H_decay hz (by norm_num : (0 : ℝ) ≤ 31/32) le_rfl)
  unfold qM
  rcases le_abs.mp hs.le with h | h
  · apply negative_tail ha hb 1
    · unfold plus minus
      linarith
    · intro k hk he
      rw [middle_iff (H_pos hz)] at he
      omega
  · apply positive_tail ha hb 1
    · unfold plus minus
      linarith
    · intro k _ he
      rw [middle_iff (H_pos hz)] at he
      omega
end Pilot

/-! ## Conditional walk interface and adaptive decisions -/

/-- Conditional probabilities of +1 and -1; the remaining mass is zero output.
The sign count excludes the saved sign and the pilot. -/
structure Outcome where
  up : ℝ
  down : ℝ
  signs : ℝ
  up_nn : 0 ≤ up
  down_nn : 0 ≤ down
  total : up + down ≤ 1
  signs_nn : 0 ≤ signs

def Outcome.mean (o : Outcome) := o.up - o.down
def Outcome.size (o : Outcome) := o.up + o.down

/-- Local inputs from §3, equation (6) and its large-drift refinement.
No law is required at width zero. -/
structure Interval (δ : ℝ) (W : ℕ → Outcome) : Prop where
  unbiased : ∀ l, 0 < l → (W l).mean = δ
  flat : ∀ l, 0 < l → (W l).size - |δ| ≤ 1 / (l : ℝ)
  drift : 1/4 ≤ |δ| → ∀ l, 0 < l → (W l).size - |δ| ≤ (3/5 : ℝ)^l
  work : ∀ l, 0 < l → (W l).signs ≤ l

/-- Average over pilot decisions, conditional on the wait. -/
def adaptive (δ z : ℝ) (f : ℕ → ℝ) :=
  (1 - qM δ z) * f (H z) + qM δ z * f (M z)

def surcharge (δ z : ℝ) := qM δ z * (M z : ℝ)

section Branch
variable {δ z : ℝ} {W : ℕ → Outcome}

theorem adaptive_nonneg (hd : |δ| ≤ 1) (z : ℝ) {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) :
    0 ≤ adaptive δ z f :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (qM_range hd z).2) (hf _))
    (mul_nonneg (qM_range hd z).1 (hf _))

theorem Interval.mean (I : Interval δ W) (hz : 0 < z) :
    adaptive δ z (fun l => (W l).mean) = δ := by
  rw [adaptive, I.unbiased _ (H_pos hz), I.unbiased _ (M_pos hz)]
  ring

theorem Interval.error (I : Interval δ W) (hd : |δ| ≤ 1) (hz : 0 < z) :
    adaptive δ z (fun l => (W l).size) ≤ |δ| + 4*z := by
  obtain ⟨hq,hq'⟩ := qM_range hd z
  have hr := sub_nonneg.mpr hq'
  have hm := (I.flat _ (M_pos hz)).trans (M_error hz)
  have hh : (1 - qM δ z) * ((W (H z)).size - |δ|) ≤ 2*z := by
    rcases lt_or_ge |δ| (1/4) with h | h
    · have h1 : (W (H z)).size - |δ| ≤ 1 := by
        unfold Outcome.size
        linarith [(W (H z)).total, abs_nonneg δ]
      exact (mul_le_of_le_one_right hr h1).trans (false_H hz h)
    · have h1 := (I.drift h _ (H_pos hz)).trans
        (H_decay hz (by norm_num) (by norm_num))
      exact (mul_le_mul_of_nonneg_left h1 hr).trans (by nlinarith)
  unfold adaptive
  linarith [mul_le_mul_of_nonneg_left hm hq, mul_le_mul_of_nonneg_right hq' hz.le]

theorem Interval.work_bound (I : Interval δ W) (hd : |δ| ≤ 1) (hz : 0 < z) :
    adaptive δ z (fun l => (W l).signs) ≤ (H z : ℝ) + surcharge δ z := by
  obtain ⟨hq,hq'⟩ := qM_range hd z
  refine add_le_add ((mul_le_mul_of_nonneg_left (I.work _ (H_pos hz))
    (sub_nonneg.mpr hq')).trans ?_) (mul_le_mul_of_nonneg_left (I.work _ (M_pos hz)) hq)
  exact mul_le_of_le_one_left (by positivity) (by linarith)

/-- The high-drift tail pays for the reciprocal term pointwise.
The unit rounding cost is charged using q ≤ 1. -/
theorem rare_surcharge (hd : |δ| ≤ 1) (hs : 3/4 < |δ|) (hz : 0 < z) :
    surcharge δ z ≤ 3/2 := by
  obtain ⟨hq,hq'⟩ := qM_range hd z
  calc
    _ ≤ qM δ z * (1 + 1/(2*z)) := mul_le_mul_of_nonneg_left (M_le hz) hq
    _ ≤ 1 + z * (1/(2*z)) := by
      rw [mul_add, mul_one]
      exact add_le_add hq' (mul_le_mul_of_nonneg_right (false_M hz hd hs) (by positivity))
    _ = 3/2 := by field_simp; ring

end Branch

/-! ## Global accounting -/

/-- Size of the mark probability in the moderate-drift regime. -/
theorem moderate {p μ δ w : ℝ} (hp : 0 < p) (hμ : p*δ = μ)
    (hw : p ≤ |μ| + w) (hs : |δ| ≤ 3/4) : p ≤ 4*w := by
  rw [← hμ, abs_mul, abs_of_pos hp] at hw
  linarith [mul_le_mul_of_nonneg_left hs hp.le]

def rate (μ w ε : ℝ) := 1 + Real.log (1 + |μ|/ε) + w/ε

theorem log_shift {p μ w ε : ℝ} (hp : 0 < p) (he : 0 < ε)
    (hw : p ≤ |μ| + w) (hw0 : 0 ≤ w) :
    Real.log (1 + 16*p/ε) ≤ 3 + Real.log (1 + |μ|/ε) + w/ε := by
  have hx : 0 ≤ |μ|/ε := by positivity
  have hy : 0 ≤ w/ε := by positivity
  have h16 : Real.log 16 ≤ 3 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16)
      (show (16 : ℝ) ≤ (9/8)^24 by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9/8)]
  have h : 1 + 16*p/ε ≤ 16 * (1 + |μ|/ε) * (1 + w/ε) := by
    have ht := div_le_div_of_nonneg_right hw he.le
    rw [add_div] at ht
    rw [mul_div_assoc]
    linarith [mul_nonneg hx hy]
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+w/ε by positivity)]

section Accounting
variable {ι : Type*} {π T : ι → ℝ} {p μ δ w ε : ℝ} {W : ℕ → Outcome}

theorem Wait.surcharge_budget (A : Wait π T p) (hp : 0 < p) (he : 0 < ε)
    (hd : |δ| ≤ 1) (hμ : p*δ = μ) (hw : p ≤ |μ| + w) :
    Budget π (fun i => surcharge δ (scaleZ ε (T i))) (3/2 + 32*w/ε) := by
  have hn : ∀ i, 0 ≤ surcharge δ (scaleZ ε (T i)) :=
    fun i => mul_nonneg (qM_range hd _).1 (Nat.cast_nonneg _)
  rcases le_or_gt |δ| (3/4) with hs | hs
  · have hm := (A.widths hp he).2
    have h := div_le_div_of_nonneg_right
      (show 8*p ≤ 32*w by linarith [moderate hp hμ hw hs]) he.le
    exact Budget.of_le A.nonneg hn
      (fun i => mul_le_of_le_one_left (Nat.cast_nonneg _) (qM_range hd _).2)
      (hm.mono (by linarith))
  · have hw0 : 0 ≤ w := by
      rw [← hμ, abs_mul, abs_of_pos hp] at hw
      linarith [mul_le_of_le_one_right hp.le hd]
    exact Budget.of_le A.nonneg hn (fun i => rare_surcharge hd hs (A.z_pos he i))
      ((constant_budget A.total (3/2)).mono (le_add_of_nonneg_right (by positivity)))

/-- Mean number of nonzero marks on activation at a given scale:
one saved sign, two discarded signs, the pilot, then fresh walk signs. -/
def needed (δ z : ℝ) (W : ℕ → Outcome) :=
  3 + (H z : ℝ) + adaptive δ z (fun l => (W l).signs)

theorem Wait.sign_budget (A : Wait π T p) (I : Interval δ W)
    (hp : 0 < p) (he : 0 < ε) (hd : |δ| ≤ 1) (hμ : p*δ = μ) (hw : p ≤ |μ| + w) :
    Budget π (fun i => needed δ (scaleZ ε (T i)) W) (200 * rate μ w ε) := by
  have hh := (A.widths hp he).1
  have hm := A.surcharge_budget hp he hd hμ hw
  have h := ((constant_budget A.total 3).add hh).add (hh.add hm)
  have hw0 : 0 ≤ w := by
    rw [← hμ, abs_mul, abs_of_pos hp] at hw
    linarith [mul_le_of_le_one_right hp.le hd]
  refine Budget.of_le A.nonneg ?_ ?_ (h.mono ?_)
  · intro i
    exact add_nonneg (by positivity) (adaptive_nonneg hd _ (fun l => (W l).signs_nn))
  · intro i
    exact add_le_add le_rfl (I.work_bound hd (A.z_pos he i))
  · have hl := log_shift hp he hw hw0
    have hn := Real.log_nonneg (le_add_of_nonneg_right
      (by positivity : 0 ≤ |μ|/ε))
    unfold rate
    rw [mul_div_assoc 32 w]
    linarith [show 0 ≤ w/ε by positivity]

/-- Section 4, evaluated on the active wait law. The zero mark contributes
zero to the output moments. The initial mark itself is always charged. -/
theorem reduction (A : Wait π T p) (I : Interval δ W)
    (hp : 0 < p) (he : 0 < ε) (hd : |δ| ≤ 1) (hμ : p*δ = μ) (hw : p ≤ |μ| + w) :
    HasSum (fun i => π i * (p * adaptive δ (scaleZ ε (T i)) (fun l => (W l).mean))) μ ∧
    Budget π (fun i => p * adaptive δ (scaleZ ε (T i)) (fun l => (W l).size)) (|μ|+ε/2) ∧
    Budget π (fun i => 1 + p * (T i + ((H (scaleZ ε (T i)) : ℝ) +
      adaptive δ (scaleZ ε (T i)) (fun l => (W l).signs)) / p)) (200 * rate μ w ε) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [I.mean (A.z_pos he _), hμ, one_mul] using A.total.mul_right (p*δ)
  · have ht : Budget π T (2/p) := ⟨_, A.time, le_rfl⟩
    have h := ((constant_budget A.total |δ|).add
      (ht.scale (show 0 ≤ ε/4 by positivity))).scale hp.le
    refine Budget.of_le A.nonneg (fun _ => mul_nonneg hp.le
      (adaptive_nonneg hd _ (fun l => add_nonneg (W l).up_nn (W l).down_nn))) ?_ (h.mono ?_)
    · intro i
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact (I.error hd (A.z_pos he i)).trans (by unfold scaleZ; apply le_of_eq; ring)
    · rw [← hμ, abs_mul, abs_of_pos hp]
      apply le_of_eq
      field_simp
      ring
  · obtain ⟨s, hs, hb⟩ := A.sign_budget I hp he hd hμ hw
    refine ⟨s, ?_, hb⟩
    -- Replace the two signs by their activated waiting cost p E[T] = 2.
    have h := (hs.add (A.time.mul_left p)).sub (A.total.mul_right 2)
    rw [mul_div_cancel₀ _ hp.ne', one_mul, add_sub_cancel_right] at h
    convert h using 1
    funext i
    simp only [needed, mul_add p, mul_div_cancel₀ _ hp.ne']
    ring
end Accounting

/-! ## Charging a random prefix

On a discrete space of completed runs, the next cost need only have the
specified mean on request. It may depend on the mark returned. Nonnegativity
lets us deduce integrability in either direction, without a deterministic cap.
-/

section Prefix
variable {Ω : Type*} {π : Ω → ℝ} {N : Ω → ℕ} {c : Ω → ℕ → ℝ} {r m : ℝ}

private theorem sum_rows {X Y : Type*} {g : X × Y → ℝ} {s : X → ℝ}
    (hg : 0 ≤ g) (hs : ∀ i, HasSum (fun j => g (i,j)) (s i))
    (h : HasSum s m) : HasSum g m := by
  have eq : (fun i => ∑' j, g (i,j)) = s := funext fun i => (hs i).tsum_eq
  have sm := (summable_prod_of_nonneg hg).mpr
    ⟨fun i => (hs i).summable, by rw [eq]; exact h.summable⟩
  exact (HasSum.unique (sm.hasSum.prod_fiberwise hs) h) ▸ sm.hasSum

private theorem exchange {A B : Type*} {f : A × B → ℝ}
    {u : A → ℝ} {v : B → ℝ} (hf : 0 ≤ f)
    (hu : ∀ i, HasSum (fun j => f (i,j)) (u i))
    (hv : ∀ j, HasSum (fun i => f (i,j)) (v j)) :
    HasSum u m ↔ HasSum v m := by
  constructor
  · intro h
    have h' : HasSum (fun ij : B × A => f ij.swap) m :=
      (Equiv.prodComm B A).hasSum_iff.mpr (sum_rows hf hu h)
    exact h'.prod_fiberwise hv
  · intro h
    have h' := sum_rows (g := fun ji : B × A => f ji.swap) (fun ji => hf ji.swap) hv h
    have h'' : HasSum f m := (Equiv.prodComm B A).hasSum_iff.mp h'
    exact h''.prod_fiberwise hu

def prefixSum (N : Ω → ℕ) (c : Ω → ℕ → ℝ) (ω : Ω) :=
  ∑ j ∈ range (N ω), c ω j

def request (π : Ω → ℝ) (N : Ω → ℕ) (j : ℕ) :=
  ∑' ω, π ω * (if j < N ω then (1 : ℝ) else 0)

/-- Local first-moment factorization at each request index. -/
def Fresh (π : Ω → ℝ) (N : Ω → ℕ) (c : Ω → ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ j, HasSum (fun ω => π ω * (if j < N ω then c ω j else 0)) (r * request π N j)

theorem prefix_exchange (hπ : ∀ ω, 0 ≤ π ω) (hc : ∀ ω j, 0 ≤ c ω j)
    (h : Fresh π N c r) :
    HasSum (fun ω => π ω * prefixSum N c ω) m ↔
      HasSum (fun j => r * request π N j) m := by
  let f : Ω × ℕ → ℝ := fun x => π x.1 * (if x.2 < N x.1 then c x.1 x.2 else 0)
  refine exchange (f := f) ?_ ?_ h
  · intro x
    exact mul_nonneg (hπ _) (ite_nonneg (hc _ _) le_rfl)
  · intro ω
    have hs := hasSum_sum_of_ne_finset_zero (f := fun j => f (ω,j)) (s := range (N ω))
      (by intro j hj; simp [f, show ¬ j < N ω from mt mem_range.mpr hj])
    convert hs using 1
    rw [prefixSum, mul_sum]
    apply sum_congr rfl
    intro j hj
    simp [f, mem_range.mp hj]

theorem request_identity (hπ : ∀ ω, 0 ≤ π ω) (hn : HasSum π 1) :
    HasSum (fun ω => π ω * (N ω : ℝ)) m ↔ HasSum (request π N) m := by
  have h : Fresh π N (fun _ _ => 1) 1 := by
    intro j
    rw [one_mul]
    exact (Summable.of_nonneg_of_le (fun ω => mul_nonneg (hπ ω)
      (ite_nonneg zero_le_one le_rfl)) (fun ω => mul_le_of_le_one_right (hπ ω)
        (by split <;> norm_num)) hn.summable).hasSum
  simpa [prefixSum] using prefix_exchange (m := m) hπ (fun _ _ => zero_le_one) h

/-- Forward use, e.g. to convert marks to raw draws. -/
theorem charge_prefix (hπ : ∀ ω, 0 ≤ π ω) (hn : HasSum π 1)
    (hc : ∀ ω j, 0 ≤ c ω j) (h : Fresh π N c r)
    (hm : HasSum (fun ω => π ω * (N ω : ℝ)) m) :
    HasSum (fun ω => π ω * prefixSum N c ω) (r*m) :=
  (prefix_exchange hπ hc h).mpr (((request_identity hπ hn).mp hm).mul_left r)

/-- Reverse use: count successes as the per-mark charge. For any adaptive
number of signs, the mean number of marks is the mean sign count divided by p. -/
theorem count_for_signs (hπ : ∀ ω, 0 ≤ π ω) (hn : HasSum π 1)
    (hc : ∀ ω j, 0 ≤ c ω j) (h : Fresh π N c r) (hr : 0 < r)
    (hm : HasSum (fun ω => π ω * prefixSum N c ω) m) :
    HasSum (fun ω => π ω * (N ω : ℝ)) (m/r) := by
  apply (request_identity hπ hn).mpr
  apply (hasSum_mul_left_iff hr.ne').mp
  rw [mul_div_cancel₀ _ hr.ne']
  exact (prefix_exchange hπ hc h).mp hm

end Prefix

/-! ## From conditional moments to discrete runs -/

/-- The tag and the pilot decision may be arbitrary on an initial zero.
All indices for requests start at zero. -/
structure Runs (Ω ι : Type*) where
  weight : Ω → ℝ
  nn : ∀ ω, 0 ≤ weight ω
  total : HasSum weight 1
  N : Ω → ℕ
  first : ∀ ω, 0 < N ω
  hit : Ω → ℕ → Bool
  draws : Ω → ℕ → ℝ
  draws_nn : ∀ ω j, 0 ≤ draws ω j
  tag : Ω → ι
  useM : Ω → Bool
  further : Ω → ℕ
  J : Ω → ℝ
  stop : ∀ ω, hit ω 0 = false → N ω = 1 ∧ J ω = 0

section Runs
variable {Ω ι : Type*} {π q : ι → ℝ} {p r s : ℝ} {R : Runs Ω ι}

def Runs.indicator (R : Runs Ω ι) (ω : Ω) (j : ℕ) : ℝ :=
  if R.hit ω j then 1 else 0

theorem Runs.indicator_nn (R : Runs Ω ι) (ω : Ω) (j : ℕ) : 0 ≤ R.indicator ω j :=
  ite_nonneg zero_le_one le_rfl

def Runs.cell (R : Runs Ω ι) (i : ι) (b : Bool) (ω : Ω) :=
  if R.hit ω 0 ∧ i = R.tag ω ∧ R.useM ω = b then R.weight ω else 0

/-- Unnormalized cell moments. No division by a possibly zero cell mass. -/
def Projects (R : Runs Ω ι) (π q : ι → ℝ) (p : ℝ) (f : Ω → ℝ)
    (g : ι → Bool → ℝ) : Prop :=
  ∀ i b, HasSum (fun ω => R.cell i b ω * f ω)
    (π i * p * (if b then q i else 1 - q i) * g i b)

variable {f f' : Ω → ℝ} {g g' : ι → Bool → ℝ}

theorem Projects.add (h : Projects R π q p f g) (h' : Projects R π q p f' g') :
    Projects R π q p (fun ω => f ω + f' ω) (fun i b => g i b + g' i b) := by
  intro i b
  simpa only [mul_add] using (h i b).add (h' i b)

/-- Integrate nonnegative cell moments, including all runs stopped at zero. -/
theorem Projects.collapse (h : Projects R π q p f g) (hf : ∀ ω, 0 ≤ f ω)
    (hoff : ∀ ω, R.hit ω 0 = false → f ω = 0)
    (hs : HasSum (fun i => π i * (p * ((1-q i)*g i false + q i*g i true))) s) :
    HasSum (fun ω => R.weight ω * f ω) s := by
  let F : ι × Ω → ℝ := fun x =>
    if x.1 = R.tag x.2 then R.weight x.2 * f x.2 else 0
  refine (exchange (f := F) ?_ ?_ ?_).mp hs
  · intro x
    exact ite_nonneg (mul_nonneg (R.nn _) (hf _)) le_rfl
  · intro i
    convert (h i false).add (h i true) using 1
    · funext ω
      cases hh : R.hit ω 0
      · simp [F, Runs.cell, hh, hoff ω hh]
      · cases hb : R.useM ω <;> simp [F, Runs.cell, hh, hb, ite_mul]
    · simp only [Bool.false_eq_true, if_false, if_true]
      ring
  · intro ω
    exact hasSum_ite_eq (R.tag ω) (R.weight ω * f ω)

/-- The same integration for signed output. Absolute convergence is a
conclusion of the majorant argument for the size column. -/
theorem Projects.signed (h : Projects R π q p f g)
    (ha : Projects R π q p (fun ω => |f ω|) g')
    (hoff : ∀ ω, R.hit ω 0 = false → f ω = 0)
    (hs : HasSum (fun i => π i * (p * ((1-q i)*g i false + q i*g i true))) s)
    (ht : HasSum (fun i => π i * (p * ((1-q i)*g' i false + q i*g' i true))) r) :
    HasSum (fun ω => R.weight ω * f ω) s := by
  have hab := ha.collapse (fun _ => abs_nonneg _) (by intro ω h0; simp [hoff ω h0]) ht
  have hplus := (h.add ha).collapse
    (fun ω => by linarith [neg_le_abs (f ω)]) (by intro ω h0; simp [hoff ω h0])
    (s := s+r) (by
      convert hs.add ht using 1
      funext i
      ring)
  simpa only [mul_add, add_sub_cancel_right] using hplus.sub hab

end Runs

section Verification
variable {Ω ι : Type*} {R : Runs Ω ι} {π T : ι → ℝ}
  {p μ δ ε w r : ℝ} {W : ℕ → Outcome}

def decision (δ ε : ℝ) (T : ι → ℝ) (i : ι) := qM δ (scaleZ ε (T i))
def width (ε : ℝ) (T : ι → ℝ) (i : ι) (b : Bool) :=
  if b then M (scaleZ ε (T i)) else H (scaleZ ε (T i))

/-- Local laws needed from an implementation. The time tag has conditional
mass π; conditional on that tag the fresh pilot has branch probability qM.
The other columns describe the conditional walk in the selected cell. -/
structure Cells (R : Runs Ω ι) (π T : ι → ℝ) (p δ ε : ℝ) (W : ℕ → Outcome) : Prop where
  law : Projects R π (decision δ ε T) p (fun _ => 1) (fun _ _ => 1)
  mean : Projects R π (decision δ ε T) p R.J (fun i b => (W (width ε T i b)).mean)
  size : Projects R π (decision δ ε T) p (fun ω => |R.J ω|)
    (fun i b => (W (width ε T i b)).size)
  walk : Projects R π (decision δ ε T) p (fun ω => (R.further ω : ℝ))
    (fun i b => (W (width ε T i b)).signs)
  count : ∀ ω, R.hit ω 0 = true →
    prefixSum R.N R.indicator ω =
      3 + (H (scaleZ ε (T (R.tag ω))) : ℝ) + R.further ω

theorem Cells.hits (C : Cells R π T p δ ε W) :
    Projects R π (decision δ ε T) p (prefixSum R.N R.indicator)
      (fun i b => 3 + (H (scaleZ ε (T i)) : ℝ) + (W (width ε T i b)).signs) := by
  intro i b
  have h := ((C.law i b).mul_right (3 + (H (scaleZ ε (T i)) : ℝ))).add (C.walk i b)
  convert h using 1
  · funext ω
    by_cases hh : R.hit ω 0 = true ∧ i = R.tag ω ∧ R.useM ω = b
    · rw [C.count ω hh.1, hh.2.1]
      ring
    · simp [Runs.cell, hh]
  · ring

/-- Activation cancellation by counting *all* nonzero marks. This route
does not require an extra independence assumption on the walk length. -/
theorem Cells.marks (C : Cells R π T p δ ε W)
    (fresh : Fresh R.weight R.N R.indicator p) (hp : 0 < p)
    {b : ℝ} (h : Budget π (fun i => needed δ (scaleZ ε (T i)) W) b) :
    Budget R.weight (fun ω => (R.N ω : ℝ)) b := by
  obtain ⟨m, hm, hb⟩ := h
  have hc := C.hits.collapse
    (fun ω => sum_nonneg (fun j _ => R.indicator_nn ω j))
    (by
      intro ω h0
      rw [prefixSum, (R.stop ω h0).1, sum_range_one]
      simp [Runs.indicator, h0])
    (s := p*m) (by
      convert hm.mul_left p using 1
      funext i
      simp only [needed, adaptive, width, decision, Bool.false_eq_true, if_false, if_true]
      ring)
  have hN := count_for_signs R.nn R.total R.indicator_nn fresh hp hc
  rw [mul_div_cancel_left₀ _ hp.ne'] at hN
  exact ⟨m, hN, hb⟩

theorem Runs.raw (R : Runs Ω ι) (cost : Fresh R.weight R.N R.draws r) (hr : r ≤ 2)
    {b : ℝ} (h : Budget R.weight (fun ω => (R.N ω : ℝ)) b) :
    Budget R.weight (prefixSum R.N R.draws) (2*b) := by
  obtain ⟨m, hm, hb⟩ := h
  have hm0 : 0 ≤ m := hasSum_le
    (fun ω => mul_nonneg (R.nn ω) (Nat.cast_nonneg _)) hasSum_zero hm
  exact ⟨_, charge_prefix R.nn R.total R.draws_nn cost hm,
    mul_le_mul hr hb hm0 (by norm_num)⟩

/-- The four statements concern actual path expectations. -/
def Guarantee (R : Runs Ω ι) (μ w ε : ℝ) : Prop :=
  HasSum (fun ω => R.weight ω * R.J ω) μ ∧
  Budget R.weight (fun ω => |R.J ω|) (|μ| + ε/2) ∧
  Budget R.weight (fun ω => (R.N ω : ℝ)) (200 * rate μ w ε) ∧
  Budget R.weight (prefixSum R.N R.draws) (400 * rate μ w ε)

theorem discrete (A : Wait π T p) (I : Interval δ W) (C : Cells R π T p δ ε W)
    (fresh : Fresh R.weight R.N R.indicator p) (cost : Fresh R.weight R.N R.draws r)
    (hr : r ≤ 2) (hp : 0 < p) (he : 0 < ε) (hd : |δ| ≤ 1)
    (hμ : p*δ = μ) (hw : p ≤ |μ| + w) : Guarantee R μ w ε := by
  obtain ⟨hm, ⟨x,hx,hb⟩, _⟩ := reduction A I hp he hd hμ hw
  have hs := A.sign_budget I hp he hd hμ hw
  have hN := C.marks fresh hp hs
  have hoff : ∀ ω, R.hit ω 0 = false → R.J ω = 0 := fun ω h0 => (R.stop ω h0).2
  refine ⟨C.mean.signed C.size hoff hm hx, ⟨x, ?_, hb⟩, hN, ?_⟩
  · exact C.size.collapse (fun _ => abs_nonneg _) (by intro ω h0; simp [hoff ω h0]) hx
  · exact (R.raw cost hr hN).mono (by linarith)

end Verification

section Endpoints
variable {Ω ι : Type*} {R : Runs Ω ι} {r μ w p ε : ℝ}

/-- A zero hit rate forces immediate exit on every positive-mass run. -/
theorem initial_zero (fresh : Fresh R.weight R.N R.indicator 0) :
    HasSum (fun ω => R.weight ω * R.J ω) 0 ∧
    HasSum (fun ω => R.weight ω * |R.J ω|) 0 ∧
    HasSum (fun ω => R.weight ω * (R.N ω : ℝ)) 1 := by
  have h := fresh 0
  simp only [if_pos (R.first _), zero_mul] at h
  have halt (ω : Ω) : R.weight ω = 0 ∨ R.N ω = 1 ∧ R.J ω = 0 := by
    cases hh : R.hit ω 0
    · exact Or.inr (R.stop ω hh)
    · have he := le_hasSum h ω (fun i _ => mul_nonneg (R.nn i) (R.indicator_nn _ _))
      simp only [Runs.indicator, hh, if_true, mul_one] at he
      exact Or.inl (le_antisymm he (R.nn ω))
  refine ⟨?_, ?_, ?_⟩
  · convert (hasSum_zero (β := Ω) (α := ℝ)) using 1
    funext ω
    rcases halt ω with hz | hz <;> simp [hz]
  · convert (hasSum_zero (β := Ω) (α := ℝ)) using 1
    funext ω
    rcases halt ω with hz | hz <;> simp [hz]
  · convert R.total using 1
    funext ω
    rcases halt ω with hz | hz <;> simp [hz]

/-- Section 4 for the actual two-arrival mass function, including p = 0
and p = 1. The active-only hypotheses are never used on the zero face. -/
theorem two_arrival_runs {R : Runs Ω ℕ} {W : ℕ → Outcome}
    (he : 0 < ε) (hp : |μ| ≤ p) (hp1 : p ≤ 1) (hw : p ≤ |μ| + w)
    (fresh : Fresh R.weight R.N R.indicator p) (cost : Fresh R.weight R.N R.draws r)
    (hr : r ≤ 2) (walk : 0 < p → Interval (μ/p) W)
    (cells : 0 < p → Cells R (mass p) duration p (μ/p) ε W) :
    Guarantee R μ w ε := by
  rcases (le_trans (abs_nonneg μ) hp).eq_or_lt with h0 | hpos
  · subst p
    have hμ := abs_nonpos_iff.mp hp
    subst μ
    have hw0 : 0 ≤ w := by simpa using hw
    obtain ⟨hm, ha, hn⟩ := initial_zero fresh
    have hN : Budget R.weight (fun ω => (R.N ω : ℝ)) 1 := ⟨1, hn, le_rfl⟩
    have hrate : 1 ≤ rate 0 w ε := by
      simpa [rate] using (show 0 ≤ w/ε by positivity)
    exact ⟨hm, ⟨0, ha, by positivity⟩, hN.mono (by linarith),
      (R.raw cost hr hN).mono (by linarith)⟩
  · have hd : |μ/p| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_iff hpos, one_mul]
      exact hp
    exact discrete (two_arrivals hpos hp1).1 (walk hpos) (cells hpos)
      fresh cost hr hpos he hd (mul_div_cancel₀ _ hpos.ne') hw

end Endpoints

/-! ## A stress test for the moment hypotheses

T takes values 2 and 4n-2 with equal probability; p = ε = 1/n.
The short waits alone defeat any proposed constant, even at zero drift.
-/

private theorem short_wait {f : Bool → ℝ} {c : ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : c < 1/2 * f true) : ¬ Budget (fun _ => 1/2) f c := by
  rintro ⟨s,hs,hb⟩
  exact (not_lt_of_ge ((le_hasSum hs true
    (fun i _ => mul_nonneg (by norm_num) (hf i))).trans hb)) h

/-- Normalization and the correct mean wait, even with integer T ≥ 2,
give no uniform bound on the pilot or on the *selected* M contribution. -/
theorem mean_alone_fails (C : ℝ) :
    ∃ (p : ℝ) (T : Bool → ℕ), 0 < p ∧ p < 1/8 ∧ (∀ i, 2 ≤ T i) ∧
      HasSum (fun _ : Bool => (1/2 : ℝ)) 1 ∧
      HasSum (fun i => (1/2 : ℝ) * T i) (2/p) ∧
      ¬ Budget (fun _ => 1/2) (fun i => 1 / (T i : ℝ)) p ∧
      ¬ Budget (fun _ => 1/2) (fun i => (H (scaleZ p (T i)) : ℝ)) (C * rate 0 p p) ∧
      ¬ Budget (fun _ => 1/2) (fun i => surcharge 0 (scaleZ p (T i))) (C * rate 0 p p) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 8 (max (2*C) (Real.exp (C/8))))
  rcases max_lt_iff.mp hn with ⟨hn8,h⟩
  rcases max_lt_iff.mp h with ⟨hnc,hne⟩
  have hn' : 8 < n := by exact_mod_cast hn8
  have hn0 : 0 < (n : ℝ) := by linarith
  let p : ℝ := 1/n
  let T (i : Bool) : ℕ := if i then 2 else 4*n-2
  have hp : 0 < p := by dsimp only [p]; positivity
  have hp8 : p < 1/8 := (div_lt_iff hn0).mpr (by linarith)
  have hr : rate 0 p p = 2 := by simp [rate, hp.ne']; norm_num
  have h2 : (T true : ℝ) = 2 := by simp [T]
  let z := scaleZ p (T true)
  have hz : z = p/8 := by dsimp only [z, scaleZ]; rw [h2]; ring
  have hz0 : 0 < z := by rw [hz]; positivity
  refine ⟨p, T, hp, hp8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i <;> simp only [T, Bool.false_eq_true, if_false, if_true] <;> omega
  · simpa [Fintype.sum_bool] using hasSum_fintype (fun _ : Bool => (1/2 : ℝ))
  · convert hasSum_fintype (fun i => (1/2 : ℝ) * T i) using 1
    rw [Fintype.sum_bool]
    simp only [T, Bool.false_eq_true, if_false, if_true, p, Nat.cast_sub (show 2 ≤ 4*n by omega)]
    push_cast
    simp only [div_eq_mul_inv, one_mul, inv_inv]
    ring
  · apply short_wait (fun _ => by positivity)
    rw [h2]
    linarith
  · apply short_wait (fun _ => Nat.cast_nonneg _)
    rw [hr]
    have hc : 32 * Real.log (1+1/z) ≤ (H z : ℝ) := Nat.le_ceil _
    change C * 2 < 1/2 * (H z : ℝ)
    have hlt : Real.exp (C/8) < 1 + 1/z := by
      rw [hz, show 1 / (p/8) = 8*n by dsimp only [p]; field_simp; ring]
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at hlog
    linarith
  · apply short_wait (fun i => mul_nonneg (qM_range (by norm_num : |(0 : ℝ)| ≤ 1) _).1
      (Nat.cast_nonneg _))
    rw [hr]
    have hq : 1/2 ≤ qM 0 z := by
      linarith [false_H hz0 (by norm_num : |(0 : ℝ)| < 1/4)]
    have hm : 4*(n : ℝ) ≤ (M z : ℝ) := by
      have eq : 1 / (2*z) = 4*n := by rw [hz]; dsimp only [p]; field_simp; ring
      rw [← eq]
      exact Nat.le_ceil _
    change C * 2 < 1/2 * (qM 0 z * (M z : ℝ))
    linarith [mul_le_mul hq hm (by positivity) ((by norm_num : (0 : ℝ) ≤ 1/2).trans hq)]

end UACost

#print axioms UACost.two_arrivals
#print axioms UACost.Wait.widths
#print axioms UACost.false_H
#print axioms UACost.false_M
#print axioms UACost.Interval.error
#print axioms UACost.rare_surcharge
#print axioms UACost.reduction
#print axioms UACost.charge_prefix
#print axioms UACost.count_for_signs
#print axioms UACost.discrete
#print axioms UACost.two_arrival_runs
#print axioms UACost.mean_alone_fails
