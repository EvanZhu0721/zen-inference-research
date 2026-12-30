import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two groups and one output

Finite, real-valued version of mxneg §2. A law can have zero atoms.
All four sign rows are conditional laws. Their prior weights are 1/4 each.
The terminal output is a function of the full transcript. Local transcripts
may be finer than the full transcript and need not share an alphabet.
-/

noncomputable section
open Finset Real

namespace FxMix

variable {X T Y S : Type*} [Fintype X] [Fintype T] [Fintype Y] [Fintype S]

structure Law (T : Type*) [Fintype T] where
  mass : T → ℝ
  nonneg : ∀ t, 0 ≤ mass t
  total : ∑ t, mass t = 1

instance : CoeFun (Law T) (fun _ => T → ℝ) := ⟨Law.mass⟩

/-- Push a possibly signed mass through a deterministic observation. -/
def collect [DecidableEq Y] (out : T → Y) (f : T → ℝ) (y : Y) : ℝ :=
  ∑ t ∈ univ.filter (fun t => out t = y), f t

theorem collect_abs_le [DecidableEq Y] (out : T → Y) (f : T → ℝ) :
    ∑ y, |collect out f y| ≤ ∑ t, |f t| := by
  rw [← sum_fiberwise univ out (fun t => |f t|)]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

namespace Law

theorem mass_ext {p q : Law T} (h : ∀ t, p t = q t) : p = q := by
  cases p
  cases q
  congr 1
  exact funext h

def mean (p : Law T) (f : T → ℝ) : ℝ := ∑ t, p t * f t

theorem mean_nonneg (p : Law T) {f : T → ℝ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ p.mean f :=
  sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (hf i)

theorem mean_le (p : Law T) {f : T → ℝ} {c : ℝ} (hf : ∀ t, f t ≤ c) :
    p.mean f ≤ c := by
  calc
    _ ≤ ∑ t, p t * c := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hf t) (p.nonneg t)
    _ = c := by rw [← sum_mul, p.total, one_mul]

theorem mean_add (p : Law T) (f g : T → ℝ) :
    p.mean (fun t => f t + g t) = p.mean f + p.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

def mid (p q : Law T) : Law T where
  mass t := (p t + q t) / 2
  nonneg t := div_nonneg (add_nonneg (p.nonneg t) (q.nonneg t)) (by norm_num)
  total := by rw [← sum_div, sum_add_distrib, p.total, q.total]; norm_num

theorem mid_apply (p q : Law T) (t : T) : p.mid q t = (p t + q t) / 2 := rfl

theorem mean_mid (p q : Law T) (f : T → ℝ) :
    (p.mid q).mean f = (p.mean f + q.mean f) / 2 := by
  simp only [mean, mid_apply, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]

def map [DecidableEq Y] (p : Law T) (out : T → Y) : Law Y where
  mass := collect out p
  nonneg _ := sum_nonneg fun t _ => p.nonneg t
  total := sum_fiberwise univ out p.mass |>.trans p.total

theorem mean_map [DecidableEq Y] (p : Law T) (out : T → Y) (f : Y → ℝ) :
    (p.map out).mean f = p.mean (f ∘ out) := by
  unfold mean
  rw [← sum_fiberwise univ out (fun t => p t * (f ∘ out) t)]
  refine sum_congr rfl fun y _ => ?_
  change collect out p y * f y = _
  rw [collect, sum_mul]
  exact sum_congr rfl fun t ht => by rw [Function.comp_apply, (mem_filter.mp ht).2]

/-- Average a conditional transcript law over the physical input. -/
def mix (μ : Law X) (run : X → Law T) : Law T where
  mass t := ∑ x, μ x * run x t
  nonneg t := sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ((run x).nonneg t)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, Law.total, mul_one]

theorem mean_mix (μ : Law X) (run : X → Law T) (f : T → ℝ) :
    (μ.mix run).mean f = μ.mean (fun x => (run x).mean f) := by
  change ∑ t, (∑ x, μ x * run x t) * f t = _
  simp only [mean, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem collect_mix [DecidableEq Y] (μ : Law X) (run : X → Law T) (out : T → Y) (y : Y) :
    collect out (μ.mix run) y = ∑ x, μ x * collect out (run x) y := by
  unfold collect
  change ∑ _t ∈ _, (∑ x, μ x * run x _t) = _
  rw [sum_comm]
  simp only [mul_sum]

/-- Standard finite total variation and squared Hellinger distance. -/
def tv (p q : Law T) : ℝ := (∑ t, |p t - q t|) / 2

theorem tv_nonneg (p q : Law T) : 0 ≤ p.tv q :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

def h2 (p q : Law T) : ℝ := 1 - ∑ t, √(p t * q t)

/-- The affinity increases under a merge, by Cauchy–Schwarz on each fiber. -/
theorem h2_map [DecidableEq Y] (p q : Law T) (out : T → Y) :
    (p.map out).h2 (q.map out) ≤ p.h2 q := by
  apply sub_le_sub_left
  rw [← sum_fiberwise univ out (fun t => √(p t * q t))]
  refine sum_le_sum fun y _ => ?_
  rw [Real.sqrt_mul ((p.map out).nonneg y)]
  simp only [Real.sqrt_mul (p.nonneg _)]
  exact Real.sum_sqrt_mul_sqrt_le _ p.nonneg q.nonneg

end Law

/-- Under a fair prior on the two rows, this is the conditional mean
of the sign. At a null transcript the extension is zero. -/
def bias (p q : Law T) (t : T) : ℝ := (p t - q t) / (p t + q t)

theorem bias_null (p q : Law T) (t : T) (h : p t + q t = 0) : bias p q t = 0 := by
  simp [bias, h]

theorem mid_mul_bias (p q : Law T) (t : T) :
    p.mid q t * bias p q t = (p t - q t) / 2 := by
  rw [Law.mid_apply, div_mul_eq_mul_div]
  rcases (add_nonneg (p.nonneg t) (q.nonneg t)).eq_or_lt with h | h
  · have hp : p t = 0 := by linarith [p.nonneg t, q.nonneg t]
    have hq : q t = 0 := by linarith
    rw [hp, hq, zero_add, zero_mul, sub_self]
  · rw [bias, mul_div_cancel₀ _ h.ne']

/-- The two definitions of v in §1 agree, including at common zero atoms. -/
theorem mean_abs_bias (p q : Law T) :
    (p.mid q).mean (fun t => |bias p q t|) = p.tv q := by
  rw [Law.tv, sum_div]
  refine sum_congr rfl fun t _ => ?_
  change p.mid q t * |bias p q t| = _
  rw [← abs_of_nonneg ((p.mid q).nonneg t), ← abs_mul, mid_mul_bias, abs_div]
  norm_num

theorem mid_mul_bias_sq (p q : Law T) (t : T) :
    p.mid q t * bias p q t ^ 2 = (p t - q t) ^ 2 / (p t + q t) / 2 := by
  rw [sq, ← mul_assoc, mid_mul_bias, bias, div_mul_eq_mul_div, ← mul_div_assoc, sq]

/-- The support-restricted formula in the display following (5). -/
theorem bias_second_moment (p q : Law T) :
    (p.mid q).mean (fun t => bias p q t ^ 2) =
      (1 / 2 : ℝ) * ∑ t ∈ univ.filter (fun t => 0 < p t + q t),
        (p t - q t) ^ 2 / (p t + q t) := by
  simp only [Law.mean, mid_mul_bias_sq, ← sum_div]
  rw [sum_filter_of_ne, one_div, inv_mul_eq_div]
  intro t _ hn
  exact lt_of_le_of_ne (add_nonneg (p.nonneg t) (q.nonneg t))
    (fun h => hn (by rw [← h, div_zero]))

/-- Clearing a positive denominator leaves the square
`(x + y - 2 * √(x * y)) ^ 2`. No continuity argument is needed at zero. -/
theorem triangular_atom {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 / (x + y) / 2 ≤ x + y - 2 * √(x * y) := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have ex : x = 0 := by linarith
    have ey : y = 0 := by linarith
    simp [ex, ey]
  · rw [div_le_iff (by norm_num : (0 : ℝ) < 2), div_le_iff h]
    nlinarith only [sq_nonneg (x + y - 2 * √(x * y)), Real.sq_sqrt (mul_nonneg hx hy)]

theorem bias_h2 (p q : Law T) :
    (p.mid q).mean (fun t => bias p q t ^ 2) ≤ 2 * p.h2 q := by
  calc
    _ ≤ ∑ t, (p t + q t - 2 * √(p t * q t)) := by
      refine sum_le_sum fun t _ => ?_
      rw [mid_mul_bias_sq]
      exact triangular_atom (p.nonneg t) (q.nonneg t)
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, p.total, q.total, ← mul_sum, Law.h2]
      ring

/-- One application of (5) to a simulated local tree. The observer `forget`
merges local transcripts to full transcripts. The cost counts the local
probes of the full transcript, also on the richer probability space. -/
structure Local [DecidableEq T] (S : Type*) [Fintype S] (p q : Law T)
    (n : T → ℝ) (κ a : ℝ) where
  centre : Law S
  change : Law S
  forget : S → T
  centre_map : centre.map forget = p
  change_map : change.map forget = q
  price : κ * a * centre.h2 change ≤ centre.mean (n ∘ forget)

/-- Division-free form, valid even for a zero price. -/
theorem Local.fair_cost [DecidableEq T] {p q : Law T} {n : T → ℝ} {κ a : ℝ}
    (L : Local S p q n κ a) (hk : 0 ≤ κ) (ha : 0 ≤ a) (hn : ∀ t, 0 ≤ n t) :
    κ * a * (p.mid q).mean (fun t => bias p q t ^ 2) ≤ 4 * (p.mid q).mean n := by
  have hmerge := L.centre.h2_map L.change L.forget
  rw [L.centre_map, L.change_map] at hmerge
  have hc := L.price
  rw [← Law.mean_map, L.centre_map] at hc
  have h := mul_le_mul_of_nonneg_left
    ((bias_h2 p q).trans (mul_le_mul_of_nonneg_left hmerge (by norm_num : (0 : ℝ) ≤ 2)))
    (mul_nonneg hk ha)
  rw [Law.mean_mid p q n]
  linarith only [h, hc, q.mean_nonneg hn]

/-- The two biases must be integrated against the very same law. -/
theorem weighted_cs (p : Law T) (u v : T → ℝ) :
    p.mean (fun t => |u t * v t|) ≤
      √(p.mean fun t => u t ^ 2) * √(p.mean fun t => v t ^ 2) := by
  have h := Real.sum_sqrt_mul_sqrt_le univ
    (fun t => mul_nonneg (p.nonneg t) (sq_nonneg (u t)))
    (fun t => mul_nonneg (p.nonneg t) (sq_nonneg (v t)))
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun t _ => ?_
  change p t * |u t * v t| = _
  rw [Real.sqrt_mul (p.nonneg t), Real.sqrt_mul (p.nonneg t),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul]
  conv_lhs => lhs; rw [← Real.mul_self_sqrt (p.nonneg t)]
  ring

theorem priced_amgm {κ a d s r c e : ℝ} (hk : 0 ≤ κ) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hA : κ * a * s ≤ 4 * c) (hD : κ * d * r ≤ 4 * e) :
    κ / 2 * √(a * d) * (√s * √r) ≤ c + e := by
  have hu := mul_nonneg (mul_nonneg hk ha) hs
  have hv := mul_nonneg (mul_nonneg hk hd) hr
  have h : 2 * (√(κ * a * s) * √(κ * d * r)) ≤ κ * a * s + κ * d * r := by
    nlinarith only [sq_nonneg (√(κ * a * s) - √(κ * d * r)),
      Real.sq_sqrt hu, Real.sq_sqrt hv]
  have heq : √(κ * a * s) * √(κ * d * r) = κ * √(a * d) * (√s * √r) := by
    rw [Real.sqrt_mul (mul_nonneg hk ha), Real.sqrt_mul (mul_nonneg hk hd),
      Real.sqrt_mul hk, Real.sqrt_mul hk, Real.sqrt_mul ha]
    conv_rhs => lhs; lhs; rw [← Real.mul_self_sqrt hk]
    ring
  rw [heq] at h
  linarith only [h, hA, hD]

/-- The four laws conditional on the sign pair. `pm` changes D, `mp` changes A. -/
structure Corners (T : Type*) [Fintype T] where
  pp : Law T
  pm : Law T
  mp : Law T
  mm : Law T

namespace Corners

variable (E : Corners T)

def plusA : Law T := E.pp.mid E.pm
def minusA : Law T := E.mp.mid E.mm
def plusD : Law T := E.pp.mid E.mp
def minusD : Law T := E.pm.mid E.mm
def fair : Law T := E.plusA.mid E.minusA

theorem fair_apply (t : T) :
    E.fair t = (E.pp t + E.pm t + E.mp t + E.mm t) / 4 := by
  simp only [fair, plusA, minusA, Law.mid_apply]
  ring

theorem fair_D : E.fair = E.plusD.mid E.minusD := by
  apply Law.mass_ext
  intro t
  simp only [fair, plusD, minusD, plusA, minusA, Law.mid_apply]
  ring

def zA : T → ℝ := bias E.plusA E.minusA
def zD : T → ℝ := bias E.plusD E.minusD

/-- The signed mass E[UV 1{T=t}] under the independent fair signs. -/
def cross (t : T) : ℝ := (E.pp t - E.pm t - E.mp t + E.mm t) / 4

/-- Only supported full transcripts are subject to the rectangle premise. -/
def Rectangle : Prop :=
  ∀ t, 0 < E.fair t → E.pp t * E.mm t = E.pm t * E.mp t

theorem cross_eq (h : E.Rectangle) (t : T) :
    E.cross t = E.fair t * (E.zA t * E.zD t) := by
  rcases (E.fair.nonneg t).eq_or_lt with ht | ht
  · rw [← ht, zero_mul, cross]
    rw [fair_apply] at ht
    linarith only [ht, E.pp.nonneg t, E.pm.nonneg t, E.mp.nonneg t, E.mm.nonneg t]
  · apply mul_left_cancel₀ ht.ne'
    have hA : E.fair t * E.zA t = (E.plusA t - E.minusA t) / 2 := mid_mul_bias _ _ _
    have hD : E.fair t * E.zD t = (E.plusD t - E.minusD t) / 2 := by
      rw [fair_D]
      exact mid_mul_bias _ _ _
    calc
      E.fair t * E.cross t = (E.fair t * E.zA t) * (E.fair t * E.zD t) := by
        rw [hA, hD, fair_apply, cross]
        simp only [plusA, minusA, plusD, minusD, Law.mid_apply]
        linarith only [h t ht]
      _ = _ := by ring

def signal : ℝ := E.fair.mean fun t => |E.zA t * E.zD t|

theorem signal_eq (h : E.Rectangle) : E.signal = ∑ t, |E.cross t| := by
  refine sum_congr rfl fun t _ => ?_
  rw [E.cross_eq h, abs_mul, abs_of_nonneg (E.fair.nonneg t)]

variable [DecidableEq Y] {out : T → Y} {P Q : Law Y} {ρ : ℝ}

/-- The four output marginals. No posterior factorization at Y is required. -/
structure Rows (E : Corners T) (out : T → Y) (P Q : Law Y) (ρ : ℝ) : Prop where
  lower : 0 ≤ ρ
  upper : ρ ≤ 1
  centre : ∀ y, collect out E.pp y = P y
  changeD : ∀ y, collect out E.pm y = Q y
  changeA : ∀ y, collect out E.mp y = Q y
  both : ∀ y, collect out E.mm y = ρ * P y + (1 - ρ) * Q y

/-- Equation (3), with the signed expectation summed over the output fiber. -/
theorem eq3 (rows : E.Rows out P Q ρ) (y : Y) :
    collect out E.cross y = (1 + ρ) / 4 * (P y - Q y) := by
  unfold collect cross
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  change (collect out E.pp y - collect out E.pm y - collect out E.mp y +
    collect out E.mm y) / 4 = _
  rw [rows.centre, rows.changeD, rows.changeA, rows.both]
  ring

theorem output_signal (rows : E.Rows out P Q ρ) :
    ∑ y, |collect out E.cross y| = (1 + ρ) / 2 * P.tv Q := by
  have hn : 0 ≤ (1 + ρ) / 4 := div_nonneg (add_nonneg zero_le_one rows.lower) (by norm_num)
  simp only [E.eq3 rows, abs_mul, abs_of_nonneg hn, ← mul_sum, Law.tv]
  ring

/-- First inequality of (4), valid for every output function. -/
theorem aggregate (rect : E.Rectangle) (g : T → Y) :
    ∑ y, |collect g E.cross y| ≤ E.signal := by
  rw [E.signal_eq rect]
  exact collect_abs_le g E.cross

theorem eq4_strong (rect : E.Rectangle) (rows : E.Rows out P Q ρ) :
    (1 + ρ) / 2 * P.tv Q ≤ E.signal := by
  rw [← E.output_signal rows]
  exact E.aggregate rect out

theorem eq4 (rect : E.Rectangle) (rows : E.Rows out P Q ρ) :
    P.tv Q / 2 ≤ ∑ y, |collect out E.cross y| ∧
      ∑ y, |collect out E.cross y| ≤ E.signal := by
  refine ⟨?_, E.aggregate rect out⟩
  rw [E.output_signal rows]
  linarith only [mul_nonneg rows.lower (P.tv_nonneg Q)]

variable {R : Type*} [Fintype R] [DecidableEq T]
    {nA nD : T → ℝ} {κ a d C : ℝ}

/-- The middle step in (6). Charge just the first moments of the counts. -/
theorem signal_cost (hk : 0 ≤ κ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hnA : ∀ t, 0 ≤ nA t) (hnD : ∀ t, 0 ≤ nD t)
    (A : Local S E.plusA E.minusA nA κ a) (D : Local R E.plusD E.minusD nD κ d) :
    κ / 2 * √(a * d) * E.signal ≤ E.fair.mean (fun t => nA t + nD t) := by
  have hA : κ * a * E.fair.mean (fun t => E.zA t ^ 2) ≤ 4 * E.fair.mean nA :=
    A.fair_cost hk ha hnA
  have hD : κ * d * E.fair.mean (fun t => E.zD t ^ 2) ≤ 4 * E.fair.mean nD := by
    rw [fair_D]
    exact D.fair_cost hk hd hnD
  rw [Law.mean_add]
  refine (mul_le_mul_of_nonneg_left (weighted_cs E.fair E.zA E.zD)
    (mul_nonneg (div_nonneg hk (by norm_num)) (Real.sqrt_nonneg _))).trans ?_
  exact priced_amgm hk ha hd (E.fair.mean_nonneg fun _ => sq_nonneg _)
    (E.fair.mean_nonneg fun _ => sq_nonneg _) hA hD

/-- Keep the double-change contribution, including when its label is random. -/
theorem eq6_strong (rect : E.Rectangle) (rows : E.Rows out P Q ρ)
    (hk : 0 ≤ κ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hnA : ∀ t, 0 ≤ nA t) (hnD : ∀ t, 0 ≤ nD t)
    (A : Local S E.plusA E.minusA nA κ a) (D : Local R E.plusD E.minusD nD κ d) :
    κ / 4 * (1 + ρ) * P.tv Q * √(a * d) ≤ E.fair.mean (fun t => nA t + nD t) := by
  calc
    _ = κ / 2 * √(a * d) * ((1 + ρ) / 2 * P.tv Q) := by ring
    _ ≤ κ / 2 * √(a * d) * E.signal := mul_le_mul_of_nonneg_left
      (E.eq4_strong rect rows) (mul_nonneg (div_nonneg hk (by norm_num)) (Real.sqrt_nonneg _))
    _ ≤ _ := E.signal_cost hk ha hd hnA hnD A D

/-- Equation (6) from the transcript hypotheses and a bound on the fair cost. -/
theorem eq6 (rect : E.Rectangle) (rows : E.Rows out P Q ρ)
    (hk : 0 ≤ κ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hnA : ∀ t, 0 ≤ nA t) (hnD : ∀ t, 0 ≤ nD t)
    (A : Local S E.plusA E.minusA nA κ a) (D : Local R E.plusD E.minusD nD κ d)
    (budget : E.fair.mean (fun t => nA t + nD t) ≤ C) :
    κ / 4 * P.tv Q * √(a * d) ≤ C := by
  have h := mul_nonneg (mul_nonneg (div_nonneg hk (by norm_num : (0 : ℝ) ≤ 4))
    (P.tv_nonneg Q)) (Real.sqrt_nonneg (a * d))
  refine le_trans ?_ ((E.eq6_strong rect rows hk ha hd hnA hnD A D).trans budget)
  linarith only [mul_nonneg h rows.lower]

end Corners

/-! ## From pointwise correctness to the cost bound -/

namespace Law

/-- Probability that the final label is the centre label. -/
def share (μ : Law X) (g : X → Bool) : ℝ :=
  μ.mean fun x => if g x then 1 else 0

theorem share_bounds (μ : Law X) (g : X → Bool) : 0 ≤ μ.share g ∧ μ.share g ≤ 1 := by
  constructor
  · exact μ.mean_nonneg fun x => by split <;> norm_num
  · exact μ.mean_le fun x => by split <;> norm_num

theorem share_constant (μ : Law X) {g : X → Bool} (b : Bool)
    (h : ∀ x, 0 < μ x → g x = b) : μ.share g = if b then 1 else 0 := by
  calc
    _ = ∑ x, μ x * (if b then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun x _ => ?_
      rcases (μ.nonneg x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul, zero_mul]
      · simp only [h x hx]
    _ = _ := by rw [← sum_mul, μ.total, one_mul]

/-- Pointwise exactness gives *one* mixture coefficient for all outputs. -/
theorem mixed_output [DecidableEq Y] (μ : Law X) (run : X → Law T) (out : T → Y)
    (g : X → Bool) (P Q : Law Y)
    (correct : ∀ x y, collect out (run x) y = if g x then P y else Q y) (y : Y) :
    collect out (μ.mix run) y = μ.share g * P y + (1 - μ.share g) * Q y := by
  rw [collect_mix]
  let f := fun x => μ x * (if g x then (1 : ℝ) else 0)
  calc
    _ = ∑ x, (f x * P y + (μ x - f x) * Q y) := by
      refine sum_congr rfl fun x _ => ?_
      rw [correct]
      dsimp only [f]
      cases g x <;> simp
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, μ.total]
      rfl

end Law

namespace Corners

variable (I : Corners X) (run : X → Law T)

/-- Apply the same randomized algorithm to all four input distributions. -/
def through : Corners T :=
  ⟨I.pp.mix run, I.pm.mix run, I.mp.mix run, I.mm.mix run⟩

/-- The three required labels hold on support. The fourth corner is free. -/
structure Labels (I : Corners X) (g : X → Bool) : Prop where
  centre : ∀ x, 0 < I.pp x → g x = true
  changeD : ∀ x, 0 < I.pm x → g x = false
  changeA : ∀ x, 0 < I.mp x → g x = false

variable [DecidableEq Y] {out : T → Y} {P Q : Law Y} {g : X → Bool}

theorem rows_of_correct (labels : I.Labels g)
    (correct : ∀ x y, collect out (run x) y = if g x then P y else Q y) :
    (I.through run).Rows out P Q (I.mm.share g) := by
  have mix := fun μ => Law.mixed_output μ run out g P Q correct
  refine ⟨(I.mm.share_bounds g).1, (I.mm.share_bounds g).2, ?_, ?_, ?_, mix I.mm⟩
  · intro y
    simpa [I.pp.share_constant true labels.centre] using mix I.pp y
  · intro y
    simpa [I.pm.share_constant false labels.changeD] using mix I.pm y
  · intro y
    simpa [I.mp.share_constant false labels.changeA] using mix I.mp y

/-- Convert a worst-input bound to a bound for the fair experiment. -/
theorem fair_budget {nA nD n : T → ℝ} {C : ℝ} (count : ∀ t, nA t + nD t ≤ n t)
    (worst : ∀ x, (run x).mean n ≤ C) :
    (I.through run).fair.mean (fun t => nA t + nD t) ≤ C := by
  have h (μ : Law X) : (μ.mix run).mean n ≤ C := by
    rw [Law.mean_mix]
    exact μ.mean_le worst
  calc
    _ ≤ (I.through run).fair.mean n :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (count t)
        ((I.through run).fair.nonneg t)
    _ ≤ C := by
      simp only [fair, plusA, minusA, through, Law.mean_mid]
      linarith only [h I.pp, h I.pm, h I.mp, h I.mm]

/-- Finite end-to-end version. No output-row or averaged-cost premise.
The two local applications of (5) can use different transcript spaces. -/
theorem end_to_end {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂] [DecidableEq T]
    {nA nD n : T → ℝ} {κ a d C : ℝ}
    (labels : I.Labels g)
    (correct : ∀ x y, collect out (run x) y = if g x then P y else Q y)
    (rect : (I.through run).Rectangle)
    (hk : 0 ≤ κ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hnA : ∀ t, 0 ≤ nA t) (hnD : ∀ t, 0 ≤ nD t)
    (A : Local S₁ (I.through run).plusA (I.through run).minusA nA κ a)
    (D : Local S₂ (I.through run).plusD (I.through run).minusD nD κ d)
    (count : ∀ t, nA t + nD t ≤ n t) (worst : ∀ x, (run x).mean n ≤ C) :
    κ / 4 * (1 + I.mm.share g) * P.tv Q * √(a * d) ≤ C ∧
      κ / 4 * P.tv Q * √(a * d) ≤ C := by
  have rows := I.rows_of_correct run labels correct
  have budget := I.fair_budget run count worst
  exact ⟨((I.through run).eq6_strong rect rows hk ha hd hnA hnD A D).trans budget,
    (I.through run).eq6 rect rows hk ha hd hnA hnD A D budget⟩

end Corners

/-! ## Why the product cannot be taken after revealing just the output -/

namespace Corners

variable [DecidableEq Y]

def observed (E : Corners T) (out : T → Y) : Corners Y :=
  ⟨E.pp.map out, E.pm.map out, E.mp.map out, E.mm.map out⟩

/-- When both changes restore the label, every output has zero individual
biases. The mixed signed mass can still distinguish P and Q. -/
theorem output_cancellation (E : Corners T) {out : T → Y} {P Q : Law Y}
    (rows : E.Rows out P Q 1) (y : Y) :
    (E.observed out).zA y = 0 ∧ (E.observed out).zD y = 0 ∧
      collect out E.cross y = (P y - Q y) / 2 := by
  have hm (p : Law T) : p.map out y = collect out p y := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [zA, bias, plusA, minusA, Law.mid_apply, observed, hm,
      rows.centre, rows.changeD, rows.changeA, rows.both, add_comm]
  · simp [zD, bias, plusD, minusD, Law.mid_apply, observed, hm,
      rows.centre, rows.changeD, rows.changeA, rows.both, add_comm]
  · rw [E.eq3 rows]
    ring

end Corners

namespace Witness

def point [DecidableEq T] (u : T) : Law T where
  mass t := if t = u then 1 else 0
  nonneg t := by by_cases h : t = u <;> simp [h]
  total := by simp

theorem collect_point [DecidableEq T] [DecidableEq Y] (out : T → Y) (u : T) (y : Y) :
    collect out (point u) y = point (out u) y := by
  simp [collect, point, eq_comm]

/-- Read both signs, then return their equality bit. -/
def signs : Corners (Bool × Bool) :=
  ⟨point (true, true), point (true, false), point (false, true), point (false, false)⟩

def same (t : Bool × Bool) : Bool := t.1 == t.2

theorem signs_rows : signs.Rows same (point true) (point false) 1 := by
  constructor <;> simp [signs, collect_point, same]

theorem signs_rectangle : signs.Rectangle := by
  rintro ⟨u, v⟩ _
  cases u <;> cases v <;> norm_num [signs, point]

/-- An explicit supported output where multiplying the two coarsened biases
would give zero instead of the nonzero mixed signal. -/
theorem failed_coarsening :
    signs.Rectangle ∧ ¬ (signs.observed same).Rectangle ∧
    (signs.observed same).zA true = 0 ∧ (signs.observed same).zD true = 0 ∧
    collect same signs.cross true = 1 / 2 := by
  obtain ⟨hA, hD, hm⟩ := signs.output_cancellation signs_rows true
  refine ⟨signs_rectangle, ?_, hA, hD, ?_⟩
  · intro h
    have he : (signs.observed same).fair true = 1 / 2 := by
      rw [Corners.fair_apply]
      norm_num [Corners.observed, signs, Law.map, collect_point, same, point, collect]
    have hc := h true (by rw [he]; norm_num)
    norm_num [Corners.observed, signs, Law.map, collect_point, same, point, collect] at hc
  · simpa [point] using hm

end Witness

/-! ## A concrete simulation for independent physical inputs

Sample the other input as private randomness. Keep its value together with T
in the local transcript. Forgetting it is precisely the second projection.
-/

variable {Z : Type*} [Fintype Z]

namespace Law

def joint (μ : Law X) (run : X → Law T) : Law (X × T) where
  mass xt := μ xt.1 * run xt.1 xt.2
  nonneg xt := mul_nonneg (μ.nonneg xt.1) ((run xt.1).nonneg xt.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Law.total, mul_one]

def independent (μ : Law X) (ν : Law Z) := μ.joint fun _ => ν

theorem forget_joint [DecidableEq T] (μ : Law X) (run : X → Law T) :
    (μ.joint run).map Prod.snd = μ.mix run := by
  apply mass_ext
  intro t
  change collect Prod.snd (μ.joint run) t = ∑ x, μ x * run x t
  rw [collect, sum_filter, Fintype.sum_prod_type]
  simp [joint]

theorem mix_mid (μ ν : Law X) (run : X → Law T) :
    (μ.mid ν).mix run = (μ.mix run).mid (ν.mix run) := by
  apply mass_ext
  intro t
  simp only [mix, mid_apply, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]

theorem independent_mix (μ : Law X) (ν : Law Z) (run : X × Z → Law T) :
    (μ.independent ν).mix run = μ.mix (fun x => ν.mix (fun z => run (x, z))) := by
  apply mass_ext
  intro t
  simp only [mix, independent, joint, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem independent_mix_swap (μ : Law X) (ν : Law Z) (run : X × Z → Law T) :
    (μ.independent ν).mix run = ν.mix (fun z => μ.mix (fun x => run (x, z))) := by
  apply mass_ext
  intro t
  simp only [mix, independent, joint, Fintype.sum_prod_type, mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

end Law

namespace Product

variable (ap am : Law X) (dp dm : Law Z) (run : X × Z → Law T)

def inputs : Corners (X × Z) :=
  ⟨ap.independent dp, ap.independent dm, am.independent dp, am.independent dm⟩

def simA (μ : Law X) : Law (Z × T) :=
  (dp.mid dm).joint fun z => μ.mix fun x => run (x, z)

def simD (ν : Law Z) : Law (X × T) :=
  (ap.mid am).joint fun x => ν.mix fun z => run (x, z)

theorem forget_A [DecidableEq T] (μ : Law X) :
    (simA dp dm run μ).map Prod.snd =
      ((μ.independent dp).mix run).mid ((μ.independent dm).mix run) := by
  rw [simA, Law.forget_joint, Law.mix_mid, Law.independent_mix_swap, Law.independent_mix_swap]

theorem forget_D [DecidableEq T] (ν : Law Z) :
    (simD ap am run ν).map Prod.snd =
      ((ap.independent ν).mix run).mid ((am.independent ν).mix run) := by
  rw [simD, Law.forget_joint, Law.mix_mid, Law.independent_mix, Law.independent_mix]

/-- A sufficient condition for the posterior rectangle premise.
The row factors need no normalization, and they may vanish. -/
theorem rectangle_of_factors
    (factor : ∀ t, ∃ f : X → ℝ, ∃ g : Z → ℝ, ∀ x z, run (x, z) t = f x * g z) :
    ((inputs ap am dp dm).through run).Rectangle := by
  intro t _
  obtain ⟨f, g, ht⟩ := factor t
  have row (μ : Law X) (ν : Law Z) :
      (μ.independent ν).mix run t = μ.mean f * ν.mean g := by
    rw [Law.independent_mix]
    simp only [Law.mix, Law.mean, ht]
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    ring
  simp only [Corners.through, inputs, row]
  ring

/-- The two price hypotheses here are (5) on explicit simulated transcript laws.
No assumption on their pushforwards is needed. -/
theorem bound [DecidableEq T] [DecidableEq Y] {out : T → Y} {P Q : Law Y}
    {g : X × Z → Bool} {nA nD n : T → ℝ} {κ a d C : ℝ}
    (labels : (inputs ap am dp dm).Labels g)
    (correct : ∀ x y, collect out (run x) y = if g x then P y else Q y)
    (rect : ((inputs ap am dp dm).through run).Rectangle)
    (hk : 0 ≤ κ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hnA : ∀ t, 0 ≤ nA t) (hnD : ∀ t, 0 ≤ nD t)
    (priceA : κ * a * (simA dp dm run ap).h2 (simA dp dm run am) ≤
      (simA dp dm run ap).mean (nA ∘ Prod.snd))
    (priceD : κ * d * (simD ap am run dp).h2 (simD ap am run dm) ≤
      (simD ap am run dp).mean (nD ∘ Prod.snd))
    (count : ∀ t, nA t + nD t ≤ n t) (worst : ∀ x, (run x).mean n ≤ C) :
    κ / 4 * (1 + (am.independent dm).share g) * P.tv Q * √(a * d) ≤ C ∧
      κ / 4 * P.tv Q * √(a * d) ≤ C := by
  exact (inputs ap am dp dm).end_to_end run labels correct rect hk ha hd hnA hnD
    ⟨simA dp dm run ap, simA dp dm run am, Prod.snd,
      forget_A dp dm run ap, forget_A dp dm run am, priceA⟩
    ⟨simD ap am run dp, simD ap am run dm, Prod.snd,
      forget_D ap am run dp, forget_D ap am run dm, priceD⟩ count worst

end Product

end FxMix

#print axioms FxMix.mean_abs_bias
#print axioms FxMix.bias_second_moment
#print axioms FxMix.bias_h2
#print axioms FxMix.Law.h2_map
#print axioms FxMix.Local.fair_cost
#print axioms FxMix.weighted_cs
#print axioms FxMix.priced_amgm
#print axioms FxMix.Corners.cross_eq
#print axioms FxMix.Corners.rows_of_correct
#print axioms FxMix.Corners.eq3
#print axioms FxMix.Corners.eq4
#print axioms FxMix.Corners.eq6_strong
#print axioms FxMix.Corners.eq6
#print axioms FxMix.Corners.end_to_end
#print axioms FxMix.Product.rectangle_of_factors
#print axioms FxMix.Product.bound
#print axioms FxMix.Witness.failed_coarsening
