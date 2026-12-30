import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The single-probe lower bound

See “A sharp theorem for a single probe” in monograph/derivations/many-scales.md.
Start at 'single_probe_length' for the tree formulation, or 'length_of_affine'
for the implication from (7). Each scale uses one common law on words. The
proof constructs a product law on tapes, computes its risk, and fixes one tape.
-/

noncomputable section

open Finset

namespace MSProbe

/-- A finite law may assign zero mass to some outcomes. -/
structure Law (X : Type*) [Fintype X] where
  p : X → ℝ
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

namespace Law

variable {X A : Type*} [Fintype X] [Fintype A] (ν : Law X)

def avg (f : X → ℝ) : ℝ := ∑ x, ν.p x * f x

@[simp] theorem const (a : ℝ) : ν.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, ν.total, one_mul]

theorem add (f g : X → ℝ) :
    ν.avg (fun x => f x + g x) = ν.avg f + ν.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : X → ℝ) :
    ν.avg (fun x => f x - g x) = ν.avg f - ν.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem scale (a : ℝ) (f : X → ℝ) :
    ν.avg (fun x => a * f x) = a * ν.avg f := by
  simp only [avg, mul_sum, mul_left_comm a]

theorem commute (q : Law A) (f : X → A → ℝ) :
    ν.avg (fun x => q.avg (f x)) = q.avg (fun i => ν.avg fun x => f x i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : ν.avg f ≤ ν.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (ν.nonneg x)

theorem on_support {f g : X → ℝ} (h : ∀ x, 0 < ν.p x → f x = g x) :
    ν.avg f = ν.avg g := by
  apply sum_congr rfl
  intro x _
  rcases (ν.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · rw [h x hx]

theorem exists_le (f : X → ℝ) : ∃ x, f x ≤ ν.avg f := by
  by_contra! h
  have hp : ∃ x, 0 < ν.p x := by
    by_contra! hz
    have : ∑ x, ν.p x ≤ 0 := sum_nonpos fun x _ => hz x
    linarith [ν.total]
  obtain ⟨x, hx⟩ := hp
  have : ν.avg (fun _ => ν.avg f) < ν.avg f :=
    sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (h y).le (ν.nonneg y))
      ⟨x, mem_univ _, mul_lt_mul_of_pos_left (h x) hx⟩
  rw [const] at this
  exact (lt_irrefl _) this

private def splitTape (m : ℕ) : (Fin (m + 1) → X) ≃ X × (Fin m → X) where
  toFun t := (t 0, Fin.tail t)
  invFun v := Fin.cons v.1 v.2
  left_inv t := Fin.cons_self_tail t
  right_inv v := by simp

private theorem prod_step (m : ℕ) (f : (Fin (m + 1) → X) → ℝ) :
    (∑ t, (∏ j, ν.p (t j)) * f t) =
      ∑ t : Fin m → X, (∏ j, ν.p (t j)) * ν.avg (fun i => f (Fin.cons i t)) := by
  rw [← Equiv.sum_comp (splitTape m).symm, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro t _
  rw [avg, mul_sum]
  apply sum_congr rfl
  intro i _
  change (∏ j : Fin (m + 1), ν.p ((Fin.cons i t : Fin (m + 1) → X) j)) * f (Fin.cons i t) = _
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The tape coordinates are sampled independently with replacement. -/
def iid (m : ℕ) : Law (Fin m → X) where
  p t := ∏ j, ν.p (t j)
  nonneg t := prod_nonneg fun j _ => ν.nonneg (t j)
  total := by
    induction m with
    | zero => simp
    | succ m ih => simpa only [mul_one, const, ih] using ν.prod_step m (fun _ => 1)

theorem iid_sum (f : X → ℝ) (m : ℕ) :
    (ν.iid m).avg (fun t => ∑ j, f (t j)) = m * ν.avg f := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (ν.iid m).avg (fun t => ν.avg
          (fun i => ∑ j, f ((Fin.cons i t : Fin (m + 1) → X) j))) :=
        ν.prod_step m (fun t => ∑ j, f (t j))
      _ = (ν.iid m).avg (fun t => ν.avg f + ∑ j, f (t j)) := by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add, const]
      _ = _ := by rw [add, const, ih, Nat.cast_succ]; ring

theorem shifted_sq (f : X → ℝ) (a : ℝ) :
    ν.avg (fun i => (f i - ν.avg f + a)^2) =
      ν.avg (fun i => (f i)^2) - (ν.avg f)^2 + a^2 := by
  have h : (fun i => (f i - ν.avg f + a)^2) =
      (fun i => (f i)^2 + (2 * (a - ν.avg f)) * f i + (a - ν.avg f)^2) := by
    funext i
    ring
  rw [h, add, add, scale, const]
  ring

/-- Exact second moment of a centered sum, including the empty tape. -/
theorem iid_centered (f : X → ℝ) (m : ℕ) :
    (ν.iid m).avg (fun t => (∑ j, (f (t j) - ν.avg f))^2) =
      m * (ν.avg (fun i => (f i)^2) - (ν.avg f)^2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let v := ν.avg (fun i => (f i)^2) - (ν.avg f)^2
    calc
      _ = (ν.iid m).avg (fun t => ν.avg
            (fun i => (∑ j, (f ((Fin.cons i t : Fin (m + 1) → X) j) - ν.avg f))^2)) :=
        ν.prod_step m (fun t => (∑ j, (f (t j) - ν.avg f))^2)
      _ = (ν.iid m).avg (fun t => v + (∑ j, (f (t j) - ν.avg f))^2) := by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, shifted_sq, v]
      _ = _ := by rw [add, const, ih, Nat.cast_succ]; ring

variable (q : Law A)

theorem abs_avg (f : A → ℝ) : |q.avg f| ≤ q.avg (fun t => |f t|) := by
  rw [avg, avg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun t _ => by rw [abs_mul, abs_of_nonneg (q.nonneg t)]

theorem avg_sum {I : Type*} [Fintype I] (f : A → I → ℝ) :
    q.avg (fun t => ∑ i, f t i) = ∑ i, q.avg (fun t => f t i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem scale_right (f : A → ℝ) (a : ℝ) :
    q.avg (fun t => f t * a) = q.avg f * a := by
  simp only [avg, sum_mul, mul_assoc]

end Law

variable {X I : Type*} [Fintype X] [Fintype I]

/-- Bits are encoded as real indicators. Addresses can be recoded separately. -/
structure Bits (I X : Type*) where
  z : I → X → ℝ
  bit : ∀ i x, z i x = 0 ∨ z i x = 1

variable (ν : Law X) (B : Bits I X) (b : I → ℝ)

def freq (i : I) := ν.avg (B.z i)

theorem freq_nonneg (i : I) : 0 ≤ freq ν B i := by
  rw [freq, ← ν.const 0]
  apply Law.mono
  intro x
  rcases B.bit i x with h | h <;> simp [h]

theorem freq_pos {i : I} {x : X} (hx : 0 < ν.p x) (hz : B.z i x ≠ 0) :
    0 < freq ν B i := by
  have h : B.z i x = 1 := (B.bit i x).resolve_left hz
  calc
    0 < ν.p x * B.z i x := by rwa [h, mul_one]
    _ ≤ freq ν B i := by
      apply single_le_sum _ (mem_univ x)
      intro y _
      apply mul_nonneg (ν.nonneg _)
      rcases B.bit i y with hy | hy <;> simp [hy]

def dot (x : X) : ℝ := ∑ i, b i * B.z i x

namespace Importance

def weight (i : I) : ℝ := |b i| * Real.sqrt (freq ν B i)
def mass : ℝ := ∑ i, weight ν B b i

theorem weight_nonneg (i : I) : 0 ≤ weight ν B b i :=
  mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem mass_nonneg : 0 ≤ mass ν B b :=
  sum_nonneg fun i _ => weight_nonneg ν B b i

/-- The dummy outcome makes a zero total weight a legitimate no-read draw. -/
def draw : Law (Option I) where
  p a := match a with
    | none => if mass ν B b = 0 then 1 else 0
    | some i => weight ν B b i / mass ν B b
  nonneg a := by
    cases a with
    | none => split <;> norm_num
    | some i => exact div_nonneg (weight_nonneg _ _ _ _) (mass_nonneg _ _ _)
  total := by
    rw [Fintype.sum_option]
    change (if mass ν B b = 0 then 1 else 0) + ∑ i, weight ν B b i / mass ν B b = 1
    rw [← sum_div]
    change (if mass ν B b = 0 then 1 else 0) + mass ν B b / mass ν B b = 1
    by_cases h : mass ν B b = 0 <;> simp [h]

def value (a : Option I) (x : X) : ℝ :=
  match a with
  | none => 0
  | some i => b i * B.z i x / (draw ν B b).p (some i)

theorem zero_mass (h : mass ν B b = 0) (i : Option I) (x : X) :
    value ν B b i x = 0 := by
  cases i <;> simp [value, draw, h]

theorem unbiased {x : X} (hx : 0 < ν.p x) :
    (draw ν B b).avg (fun a => value ν B b a x) = dot B b x := by
  rw [Law.avg, Fintype.sum_option]
  simp only [value, mul_zero, zero_add, dot]
  apply sum_congr rfl
  intro i _
  by_cases hb : b i = 0
  · simp [hb]
  by_cases hz : B.z i x = 0
  · simp [hz]
  have hw : 0 < weight ν B b i :=
    mul_pos (abs_pos.mpr hb) (Real.sqrt_pos.2 (freq_pos ν B hx hz))
  have hm : 0 < mass ν B b :=
    hw.trans_le (single_le_sum (fun j _ => weight_nonneg ν B b j) (mem_univ i))
  have hp : 0 < (draw ν B b).p (some i) := div_pos hw hm
  exact mul_div_cancel₀ _ hp.ne'

theorem second_at (i : I) :
    (draw ν B b).p (some i) * ν.avg (fun x => (value ν B b (some i) x)^2) =
      mass ν B b * weight ν B b i := by
  let p := (draw ν B b).p (some i)
  have heq : (fun x => (value ν B b (some i) x)^2) =
      (fun x => ((b i)^2 / p^2) * B.z i x) := by
    funext x
    change (b i * B.z i x / p)^2 = _
    rcases B.bit i x with h | h <;> simp [h, div_pow]
  have hw : (weight ν B b i)^2 = (b i)^2 * freq ν B i := by
    rw [weight, mul_pow, sq_abs, Real.sq_sqrt (freq_nonneg _ _ _)]
  rw [heq, Law.scale]
  change p * (b i ^ 2 / p ^ 2 * freq ν B i) = _
  rw [div_mul_eq_mul_div, ← hw]
  change weight ν B b i / mass ν B b *
    (weight ν B b i ^ 2 / (weight ν B b i / mass ν B b) ^ 2) = _
  by_cases h : weight ν B b i = 0
  · simp [h]
  have hm : 0 < mass ν B b :=
    (lt_of_le_of_ne (weight_nonneg ν B b i) (Ne.symm h)).trans_le
      (single_le_sum (fun j _ => weight_nonneg ν B b j) (mem_univ i))
  field_simp [h, hm.ne']
  ring

/-- Average over the word after averaging over one randomized address. -/
theorem second :
    ν.avg (fun x => (draw ν B b).avg (fun a => (value ν B b a x)^2)) =
      (mass ν B b)^2 := by
  rw [ν.commute (draw ν B b) (fun x a => (value ν B b a x)^2)]
  rw [Law.avg, Fintype.sum_option]
  have hz : ν.avg (fun x => (value ν B b none x)^2) = 0 := by simp [value]
  simp only [hz, mul_zero, zero_add, second_at]
  rw [← mul_sum, sq]
  rfl

end Importance

/-- Inclusive endpoints as in (8). -/
def band (d : I → ℝ) (lam θ : ℝ) : Finset I :=
  univ.filter fun i => lam * θ ≤ d i ∧ d i ≤ θ / lam

@[simp] theorem in_band {d : I → ℝ} {lam θ : ℝ} {i : I} :
    i ∈ band d lam θ ↔ lam * θ ≤ d i ∧ d i ≤ θ / lam := by
  simp [band]

section Split

variable [DecidableEq I]

def residual (s : Finset I) (i : I) : ℝ := if i ∈ s then 0 else b i

def known (c : ℝ) (s : Finset I) (x : X) : ℝ :=
  c + ∑ i ∈ s, b i * B.z i x

theorem decompose (c : ℝ) (s : Finset I) (x : X) :
    known B b c s x + dot B (residual b s) x = c + dot B b x := by
  rw [known, dot, dot, add_assoc, ← univ_inter s, ← sum_ite_mem, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [residual, h]

private theorem high_cost {lam θ d : ℝ} (hl : 0 < lam) (ht : 0 < θ)
    (hd : 0 ≤ d) (hh : θ / lam ≤ d) :
    Real.sqrt d ≤ Real.sqrt (lam * θ) / θ * d := by
  have he : θ ≤ d * lam := (div_le_iff hl).mp hh
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hl.le ht.le), div_mul_eq_mul_div]
  rw [le_div_iff (pow_pos ht 2)]
  calc
    _ = d * θ * θ := by ring
    _ ≤ d * θ * (d * lam) := mul_le_mul_of_nonneg_left he (mul_nonneg hd ht.le)
    _ = _ := by ring

open Importance

/-- Two budgets control opposite tails. No assumption on signs or independence. -/
theorem off_band_bound {lam θ : ℝ} (hl : 0 < lam) (ht : 0 < θ) :
    mass ν B (residual b (band (freq ν B) lam θ)) ≤
      Real.sqrt (lam * θ) * (∑ i, |b i|) +
      (Real.sqrt (lam * θ) / θ) * (∑ i, |b i| * freq ν B i) := by
  rw [mass, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hd := freq_nonneg ν B i
  rw [weight, residual]
  by_cases hi : i ∈ band (freq ν B) lam θ
  · rw [if_pos hi, abs_zero, zero_mul]
    positivity
  rw [if_neg hi]
  by_cases h : lam * θ ≤ freq ν B i
  · have hh := le_of_not_ge (fun h' => hi (in_band.mpr ⟨h, h'⟩))
    apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_left_comm (Real.sqrt (lam * θ) / θ)]
    exact mul_le_mul_of_nonneg_left (high_cost hl ht hd hh) (abs_nonneg _)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm (Real.sqrt _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_ge h)) (abs_nonneg _)

theorem off_band_sq {lam θ : ℝ} (hl : 0 < lam) (ht : 0 < θ)
    (h₁ : ∑ i, |b i| ≤ 2) (h₂ : ∑ i, |b i| * freq ν B i ≤ θ) :
    mass ν B (residual b (band (freq ν B) lam θ)) ^ 2 ≤ 9 * lam * θ := by
  have h : mass ν B (residual b (band (freq ν B) lam θ)) ≤ 3 * Real.sqrt (lam * θ) :=
    calc
      _ ≤ _ := off_band_bound ν B b hl ht
      _ ≤ Real.sqrt (lam * θ) * 2 + Real.sqrt (lam * θ) / θ * θ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left h₂ (by positivity))
      _ = _ := by rw [div_mul_cancel₀ _ ht.ne']; ring
  calc
    _ ≤ (3 * Real.sqrt (lam * θ))^2 := pow_le_pow_left (mass_nonneg _ _ _) h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hl.le ht.le)]; ring

end Split

/-- Nonadaptive access to a fixed set of addresses. -/
def Uses (s : Finset I) (f : X → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, B.z i x = B.z i y) → f x = f y

def SignValued (Y : X → ℝ) : Prop := ∀ x, Y x = 1 ∨ Y x = -1

def classify (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1
def loss (pred y : ℝ) : ℝ := if pred = y then 0 else 1

theorem loss_le_sq (r y : ℝ) (hy : y = 1 ∨ y = -1) :
    loss (classify r) y ≤ (r - y)^2 := by
  rcases hy with rfl | rfl <;> by_cases h : 0 ≤ r <;>
    norm_num [classify, loss, h] <;>
    first | exact sq_nonneg _ | linarith [le_abs_self (r + 1), neg_le_abs (r - 1)]

/-- Only the consequence of the hard-law condition for fixed read sets is needed. -/
def Hard (Y : X → ℝ) (w : ℕ) : Prop :=
  ∀ (s : Finset I) (f : X → ℝ), s.card < w → Uses B s f → SignValued f →
    9 / 20 ≤ ν.avg (fun x => loss (f x) (Y x))

namespace Importance

variable (base Y : X → ℝ) (a : ℝ) {m : ℕ}

/-- A signed score, before taking its sign. The known contribution is exact. -/
def score (t : Fin m → Option I) (x : X) : ℝ :=
  (base x + (∑ j, value ν B b (t j) x) / m) / a

theorem score_unbiased (ha : 0 < a) (hm : 0 < m)
    (hrep : ∀ x, base x + dot B b x = a * Y x) {x : X} (hx : 0 < ν.p x) :
    ((draw ν B b).iid m).avg (fun t => score ν B b base a t x) = Y x := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  simp only [score, div_eq_mul_inv, Law.scale_right, Law.add, Law.const]
  rw [Law.iid_sum (draw ν B b) (fun i => value ν B b i x), unbiased ν B b hx,
    show ↑m * dot B b x * (m : ℝ)⁻¹ = dot B b x by field_simp [hm'.ne'], hrep]
  field_simp [ha.ne']

private theorem center (ha : 0 < a) (hm : 0 < m)
    (hrep : ∀ x, base x + dot B b x = a * Y x)
    (x : X) (hx : 0 < ν.p x) (t : Fin m → Option I) :
    (score ν B b base a t x - Y x)^2 =
      (1 / ((m : ℝ) * a)^2) *
      (∑ j, (value ν B b (t j) x -
        (draw ν B b).avg (fun i => value ν B b i x)))^2 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [unbiased ν B b hx, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, score, show dot B b x = a * Y x - base x by linarith [hrep x]]
  field_simp [hm'.ne', ha.ne']
  ring

/-- Conditional unbiasedness is only needed where the word has positive mass.
The subtracted term is the exact squared mean of the omitted contribution. -/
theorem mse_exact (ha : 0 < a) (hm : 0 < m)
    (hrep : ∀ x, base x + dot B b x = a * Y x) :
    ((draw ν B b).iid m).avg (fun t =>
      ν.avg (fun x => (score ν B b base a t x - Y x)^2)) =
    ((mass ν B b)^2 - ν.avg (fun x => (dot B b x)^2)) / (m * a^2) := by
  let q := draw ν B b
  let sq := fun x => q.avg (fun i => (value ν B b i x)^2)
  rw [Law.commute _ _ (fun t x => (score ν B b base a t x - Y x)^2)]
  calc
    _ = ν.avg (fun x => (1 / ((m : ℝ) * a)^2) * (m * (sq x - (dot B b x)^2))) := by
      apply ν.on_support
      intro x hx
      simp only [center ν B b base Y a ha hm hrep x hx]
      rw [Law.scale, Law.iid_centered (draw ν B b) (fun i => value ν B b i x),
        unbiased ν B b hx]
    _ = _ := by
      rw [Law.scale, Law.scale, Law.sub, show ν.avg sq = (mass ν B b)^2 from second _ _ _]
      have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
      field_simp [hm'.ne', ha.ne']
      ring

theorem mse_le (ha : 0 < a) (hm : 0 < m)
    (hrep : ∀ x, base x + dot B b x = a * Y x) :
    ((draw ν B b).iid m).avg (fun t =>
      ν.avg (fun x => (score ν B b base a t x - Y x)^2)) ≤ (mass ν B b)^2 / (m * a^2) := by
  rw [mse_exact ν B b base Y a ha hm hrep]
  have h0 : 0 ≤ ν.avg (fun x => (dot B b x)^2) := by
    rw [← ν.const 0]
    exact ν.mono fun x => sq_nonneg _
  exact div_le_div_of_nonneg_right (sub_le_self _ h0) (by positivity)

variable [DecidableEq I]

/-- All actual addresses on the tape, without the no-read symbol. -/
def touched (t : Fin m → Option I) : Finset I :=
  univ.filter fun i => ∃ j, t j = some i

theorem touched_card (t : Fin m → Option I) : (touched t).card ≤ m := by
  calc
    _ ≤ (univ.image t).card := by
      apply card_le_card_of_injOn some
      · intro i hi
        obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
        exact mem_image.mpr ⟨j, mem_univ _, hj⟩
      · exact fun _ _ _ _ h => Option.some.inj h
    _ ≤ (univ : Finset (Fin m)).card := card_image_le
    _ = m := by simp

theorem score_uses {s : Finset I} (h : Uses B s base) (t : Fin m → Option I) :
    Uses B (s ∪ touched t) (fun x => classify (score ν B b base a t x)) := by
  intro x y hxy
  have hbase := h x y (fun i hi => hxy i (mem_union_left _ hi))
  have hd : ∀ j, value ν B b (t j) x = value ν B b (t j) y := by
    intro j
    cases e : t j with
    | none => rfl
    | some i =>
      have hi : i ∈ touched t := mem_filter.mpr ⟨mem_univ _, j, e⟩
      simp only [value, hxy i (mem_union_right _ hi)]
  simp only [score, hbase, hd]

/-- Fixing one tape derandomizes the predictor under the common word law. -/
theorem predictor {s : Finset I} (hbase : Uses B s base) (hy : SignValued Y)
    (ha : 0 < a) (hm : 0 < m) (hrep : ∀ x, base x + dot B b x = a * Y x) :
    ∃ (r : Finset I) (f : X → ℝ), r.card ≤ s.card + m ∧ Uses B r f ∧
      SignValued f ∧ ν.avg (fun x => loss (f x) (Y x)) ≤ (mass ν B b)^2 / (m * a^2) := by
  obtain ⟨t, ht⟩ := ((draw ν B b).iid m).exists_le (fun t =>
    ν.avg (fun x => (score ν B b base a t x - Y x)^2))
  refine ⟨s ∪ touched t, fun x => classify (score ν B b base a t x),
    (card_union_le _ _).trans (Nat.add_le_add_left (touched_card t) _),
    score_uses ν B b base a hbase t, ?_, ?_⟩
  · intro x
    simp only [classify]
    split <;> simp
  · exact (ν.mono (fun x => loss_le_sq _ _ (hy x))).trans
      (ht.trans (mse_le ν B b base Y a ha hm hrep))

end Importance

/-- The three statements in (7), with the signal amplitude kept general. -/
structure Affine (Y : X → ℝ) (a θ : ℝ) where
  c : ℝ
  β : I → ℝ
  exact_mean : ∀ x, c + dot B β x = a * Y x
  l1 : ∑ i, |β i| ≤ 2
  budget : ∑ i, |β i| * freq ν B i ≤ θ

variable {Y : X → ℝ} {w : ℕ} {a θ u κ lam : ℝ}

open Importance

/-- The averaged square error in the single-probe proof before taking signs. -/
theorem band_mse [DecidableEq I] (A : Affine ν B Y a θ)
    (ha : 0 < a) (ht : 0 < θ) (hl : 0 < lam) {m : ℕ} (hm : 0 < m) :
    let s := band (freq ν B) lam θ
    let r := residual A.β s
    ((draw ν B r).iid m).avg (fun t =>
      ν.avg (fun x => (score ν B r (known B A.β A.c s) a t x - Y x)^2)) ≤
      9 * lam * θ / (m * a^2) := by
  intro s r
  exact (mse_le ν B r (known B A.β A.c s) Y a ha hm (fun x =>
    (decompose B A.β A.c s x).trans (A.exact_mean x))).trans
    (div_le_div_of_nonneg_right (off_band_sq ν B A.β hl ht A.l1 A.budget) (by positivity))

/-- The estimator tradeoff for arbitrary band width and number of draws. -/
theorem band_predictor (A : Affine ν B Y a θ) (hy : SignValued Y)
    (ha : 0 < a) (ht : 0 < θ) (hl : 0 < lam) {m : ℕ} (hm : 0 < m) :
    ∃ (r : Finset I) (f : X → ℝ), r.card ≤ (band (freq ν B) lam θ).card + m ∧
      Uses B r f ∧ SignValued f ∧
      ν.avg (fun x => loss (f x) (Y x)) ≤ 9 * lam * θ / (m * a^2) := by
  classical
  let s := band (freq ν B) lam θ
  have hbase : Uses B s (known B A.β A.c s) := by
    intro x y he
    unfold known
    exact congrArg (A.c + ·) (sum_congr rfl fun i hi => by rw [he i hi])
  have hrep : ∀ x, known B A.β A.c s x + dot B (residual A.β s) x = a * Y x :=
    fun x => (decompose B A.β A.c s x).trans (A.exact_mean x)
  obtain ⟨r, f, hc, hr, hf, he⟩ :=
    predictor ν B _ _ _ _ hbase hy ha hm hrep
  exact ⟨r, f, hc, hr, hf, he.trans (div_le_div_of_nonneg_right
    (off_band_sq ν B A.β hl ht A.l1 A.budget) (by positivity))⟩

def level (κ : ℝ) (w : ℕ) (u : ℝ) : ℝ := κ / ((w : ℝ) * u^2)

theorem level_pos (hk : 0 < κ) (hw : 0 < w) (hu : 0 < u) :
    0 < level κ w u := by unfold level; positivity

/-- The factor three is needed for odd budgets, including w = 3. -/
theorem half_bound (hw : 2 ≤ w) (hk : 0 < κ) (hu : 0 < u) (hl : 0 < lam) :
    9 * lam * level κ w u / ((↑(w / 2 : ℕ) : ℝ) * (level κ w u * u)^2) ≤
      27 * lam / κ := by
  let m := w / 2
  have hm : 0 < m := by omega
  have hmw : w ≤ 3 * m := by omega
  have hw' : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hc : (w : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hmw
  change 9 * lam * level κ w u / (m * (level κ w u * u)^2) ≤ _
  calc
    _ = (9 * lam * (w : ℝ)) / (m * κ) := by
      unfold level
      field_simp [hk.ne', hw'.ne', hu.ne', hm'.ne']
      ring
    _ ≤ (9 * lam * (3 * m)) / (m * κ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
    _ = _ := by field_simp [hk.ne', hm'.ne']; ring

/-- Every scale consumes at least half the price in band addresses. -/
theorem band_size (hw : 2 ≤ w) (hk : 0 < κ) (hu : 0 < u)
    (hy : SignValued Y) (hard : Hard ν B Y w)
    (A : Affine ν B Y (level κ w u * u) (level κ w u)) :
    w ≤ 2 * (band (freq ν B) (κ / 128) (level κ w u)).card := by
  by_contra! hsmall
  have ht := level_pos hk (show 0 < w by omega) hu
  have hl : 0 < κ / 128 := by positivity
  obtain ⟨r, f, hc, hr, hf, he⟩ :=
    band_predictor ν B A hy (mul_pos ht hu) ht hl (show 0 < w / 2 by omega)
  have hcap : r.card < w := by omega
  have hbad := (hard r f hcap hr hf).trans (he.trans (half_bound hw hk hu hl))
  rw [show 27 * (κ / 128) / κ = 27 / 128 by field_simp [hk.ne']; ring] at hbad
  norm_num at hbad

section Counting

variable {L : ℕ} {T : Fin L → ℝ}

/-- Adjacent levels grow by at least four. -/
theorem level_step {U : Fin L → ℝ} (hw : 0 < w) (hk : 0 < κ) (hu : ∀ i, 0 < U i)
    (hu₂ : ∀ i j : Fin L, i.val + 1 = j.val → U j ≤ U i / 2)
    (i j : Fin L) (hij : i.val + 1 = j.val) :
    4 * level κ w (U i) ≤ level κ w (U j) := by
  have hi := hu i
  have hj := hu j
  have h := pow_le_pow_left hj.le (hu₂ i j hij) 2
  have h' : 4 * U j ^ 2 ≤ U i ^ 2 := by linarith
  unfold level
  rw [← mul_div_assoc, div_le_div_iff (by positivity) (by positivity)]
  calc
    _ = (κ * w) * (4 * U j ^ 2) := by ring
    _ ≤ (κ * w) * U i ^ 2 := mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring

private theorem log_spacing (ht : ∀ i, 0 < T i)
    (hstep : ∀ i j : Fin L, i.val + 1 = j.val → 4 * T i ≤ T j) :
    Monotone (fun i => Real.logb 2 (T i) - 2 * (i.val : ℝ)) := by
  cases L with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hi := ht i.castSucc
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (mul_pos (by norm_num) hi) (hstep i.castSucc i.succ rfl)
    rw [Real.logb_mul (by norm_num) hi.ne', show (4 : ℝ) = 2^2 by norm_num,
      Real.logb_pow (by norm_num), Real.logb_self_eq_one (by norm_num)] at h
    simp only [show i.castSucc.val = i.val from rfl, Fin.val_succ, Nat.cast_succ]
    norm_num at h
    linarith

/-- A fixed address is allowed at both endpoints of each band. -/
theorem overlap (d : ℝ) (hl : 0 < lam) (hl₁ : lam ≤ 1)
    (ht : ∀ i, 0 < T i)
    (hstep : ∀ i j : Fin L, i.val + 1 = j.val → 4 * T i ≤ T j) :
    ((univ.filter fun j => lam * T j ≤ d ∧ d ≤ T j / lam).card : ℝ) ≤
      1 + Real.logb 2 (1 / lam) := by
  let s : Finset (Fin L) := univ.filter fun j => lam * T j ≤ d ∧ d ≤ T j / lam
  change (s.card : ℝ) ≤ _
  have h2 : (1 : ℝ) < 2 := by norm_num
  rcases s.eq_empty_or_nonempty with hs | hs
  · have h := Real.logb_nonneg h2 ((le_div_iff hl).mpr (by simpa using hl₁) :
        (1 : ℝ) ≤ 1 / lam)
    rw [hs, card_empty, Nat.cast_zero]
    linarith
  let i := s.min' hs
  let j := s.max' hs
  have hi : i ∈ s := s.min'_mem hs
  have hj : j ∈ s := s.max'_mem hs
  have hij : i ≤ j := s.min'_le j hj
  have hcard : s.card ≤ j.val + 1 - i.val := by
    rw [← Nat.card_Icc]
    apply card_le_card_of_injOn Fin.val
    · exact fun k hk => mem_Icc.mpr ⟨s.min'_le k hk, s.le_max' k hk⟩
    · exact fun _ _ _ _ h => Fin.ext h
  have hcount : (s.card : ℝ) + i.val ≤ (j.val : ℝ) + 1 := by
    have hnat : s.card + i.val ≤ j.val + 1 := by omega
    exact_mod_cast hnat
  have hband : lam * T j ≤ T i / lam :=
    (mem_filter.mp hj).2.1.trans (mem_filter.mp hi).2.2
  have hspan : T j ≤ T i * (1 / lam)^2 := by
    rw [← mul_le_mul_iff_of_pos_left hl]
    convert hband using 1
    field_simp [hl.ne']
    ring
  have hu := Real.logb_le_logb_of_le h2 (ht j) hspan
  rw [Real.logb_mul (ht i).ne' (by positivity), Real.logb_pow (by positivity)] at hu
  norm_num only [Nat.cast_ofNat] at hu
  have hlow := log_spacing ht hstep hij
  dsimp only at hlow
  linarith

/-- Double count the incidences of addresses and scales. -/
theorem count_bands (d : I → ℝ) (hl : 0 < lam) (hl₁ : lam ≤ 1)
    (ht : ∀ i, 0 < T i)
    (hstep : ∀ i j : Fin L, i.val + 1 = j.val → 4 * T i ≤ T j)
    (hsize : ∀ j, w ≤ 2 * (band d lam (T j)).card) :
    (w : ℝ) * L / (2 * (1 + Real.logb 2 (1 / lam))) ≤ Fintype.card I := by
  let hit := fun (j : Fin L) (i : I) =>
    if lam * T j ≤ d i ∧ d i ≤ T j / lam then (1 : ℝ) else 0
  have hrow (j : Fin L) : (w : ℝ) / 2 ≤ ∑ i, hit j i := by
    have h : (w : ℝ) ≤ 2 * ((band d lam (T j)).card : ℝ) := by exact_mod_cast hsize j
    dsimp only [hit]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    unfold band at h
    linarith
  have hcol (i : I) : ∑ j, hit j i ≤ 1 + Real.logb 2 (1 / lam) := by
    dsimp only [hit]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact overlap (d i) hl hl₁ ht hstep
  have hpos := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    ((le_div_iff hl).mpr (by simpa using hl₁) : (1 : ℝ) ≤ 1 / lam)
  apply (div_le_iff (by positivity)).mpr
  have h : (L : ℝ) * (w / 2 : ℝ) ≤ (Fintype.card I : ℝ) * (1 + Real.logb 2 (1 / lam)) :=
    calc
      _ = ∑ _ : Fin L, (w : ℝ) / 2 := by simp
      _ ≤ ∑ j, ∑ i, hit j i := sum_le_sum fun j _ => hrow j
      _ = ∑ i, ∑ j, hit j i := sum_comm
      _ ≤ ∑ _ : I, (1 + Real.logb 2 (1 / lam)) := sum_le_sum fun i _ => hcol i
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- Equation (6) for a family satisfying (7) under one common hard law. -/
theorem length_of_affine {U : Fin L → ℝ} (hw : 2 ≤ w) (hk : 0 < κ) (hk₁ : κ ≤ 1)
    (hy : SignValued Y) (hard : Hard ν B Y w)
    (hu : ∀ i, 0 < U i)
    (hu₂ : ∀ i j : Fin L, i.val + 1 = j.val → U j ≤ U i / 2)
    (A : ∀ i, Affine ν B Y (level κ w (U i) * U i) (level κ w (U i))) :
    (w : ℝ) * L / (2 * (1 + Real.logb 2 (128 / κ))) ≤ Fintype.card I := by
  have hw₀ : 0 < w := by omega
  have hl : 0 < κ / 128 := by positivity
  have hl₁ : κ / 128 ≤ 1 := by linarith
  have h := count_bands (freq ν B) hl hl₁ (fun i => level_pos hk hw₀ (hu i))
    (level_step hw₀ hk hu hu₂) (fun i => band_size ν B hw hk (hu i) hy hard (A i))
  rwa [show 1 / (κ / 128) = 128 / κ by rw [one_div, inv_div]] at h

end Counting

/-! ## Obtaining (7) from a randomized one-probe algorithm -/

/-- Each tape selects an address before any bit is known. At 'none' the
zero-branch output is used. Bounded real answers include the ternary case. -/
structure Probe (I A : Type*) [Fintype A] where
  tape : Law A
  addr : A → Option I
  v₀ : A → ℝ
  v₁ : A → ℝ
  bound₀ : ∀ t, |v₀ t| ≤ 1
  bound₁ : ∀ t, |v₁ t| ≤ 1

namespace Probe

variable {A : Type*} [Fintype A] (P : Probe I A)

def answer (t : A) (x : X) : ℝ :=
  match P.addr t with
  | none => P.v₀ t
  | some i => if B.z i x = 1 then P.v₁ t else P.v₀ t

variable [DecidableEq I]

def slope (t : A) (i : I) := if P.addr t = some i then P.v₁ t - P.v₀ t else 0

theorem affine_tape (t : A) (x : X) :
    P.v₀ t + dot B (P.slope t) x = P.answer B t x := by
  cases h : P.addr t with
  | none => simp [dot, slope, answer, h]
  | some i =>
    rw [dot, sum_eq_single i]
    · rcases B.bit i x with hx | hx <;> simp [slope, answer, h, hx]
    · intro j _ hj
      simp [slope, h, Ne.symm hj]
    · simp

theorem slope_l1 (t : A) : ∑ i, |P.slope t i| ≤ 2 := by
  cases h : P.addr t with
  | none => simp [slope, h]
  | some i =>
    rw [sum_eq_single i]
    · rw [slope, if_pos h]
      exact (abs_sub _ _).trans (by linarith [P.bound₀ t, P.bound₁ t])
    · intro j _ hj
      simp [slope, h, Ne.symm hj]
    · simp

/-- The less likely branch pays for both terms in the triangle inequality. -/
theorem slope_cost (hminor : ∀ i, freq ν B i ≤ 1 - freq ν B i) (t : A) :
    ∑ i, |P.slope t i| * freq ν B i ≤ ν.avg (fun x => |P.answer B t x|) := by
  cases h : P.addr t with
  | none => simp [slope, answer, h]
  | some i =>
    have he : (fun x => |P.answer B t x|) =
        fun x => |P.v₁ t| * B.z i x + |P.v₀ t| * (1 - B.z i x) := by
      funext x
      rcases B.bit i x with hx | hx <;> simp [answer, h, hx]
    rw [sum_eq_single i]
    · rw [slope, if_pos h, he, Law.add, Law.scale, Law.scale, Law.sub, Law.const]
      calc
        _ ≤ (|P.v₁ t| + |P.v₀ t|) * freq ν B i :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (freq_nonneg _ _ _)
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hminor i) (abs_nonneg _))
    · intro j _ hj
      simp [slope, h, Ne.symm hj]
    · simp

/-- Averaging the tape-wise representation gives both budgets in (7). -/
def toAffine (hminor : ∀ i, freq ν B i ≤ 1 - freq ν B i)
    (hmean : ∀ x, P.tape.avg (fun t => P.answer B t x) = a * Y x)
    (hmark : ∀ x, P.tape.avg (fun t => |P.answer B t x|) ≤ θ) :
    Affine ν B Y a θ where
  c := P.tape.avg P.v₀
  β i := P.tape.avg fun t => P.slope t i
  exact_mean x := by
    rw [← hmean x]
    simp only [← P.affine_tape B, Law.add, dot, Law.avg_sum, Law.scale_right]
  l1 := by
    calc
      _ ≤ ∑ i, P.tape.avg (fun t => |P.slope t i|) :=
        sum_le_sum fun i _ => P.tape.abs_avg (fun t => P.slope t i)
      _ = P.tape.avg (fun t => ∑ i, |P.slope t i|) := (P.tape.avg_sum _).symm
      _ ≤ P.tape.avg (fun _ => 2) := P.tape.mono P.slope_l1
      _ = _ := P.tape.const _
  budget := by
    calc
      _ ≤ ∑ i, P.tape.avg (fun t => |P.slope t i|) * freq ν B i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (P.tape.abs_avg _)
          (freq_nonneg ν B i)
      _ = P.tape.avg (fun t => ∑ i, |P.slope t i| * freq ν B i) := by
        simp only [Law.avg_sum, Law.scale_right]
      _ ≤ P.tape.avg (fun t => ν.avg (fun x => |P.answer B t x|)) :=
        P.tape.mono (P.slope_cost ν B hminor)
      _ = ν.avg (fun x => P.tape.avg (fun t => |P.answer B t x|)) :=
        P.tape.commute ν (fun t x => |P.answer B t x|)
      _ ≤ ν.avg (fun _ => θ) := ν.mono hmark
      _ = _ := ν.const θ

end Probe

/-- A common hard law and one randomized probe per scale imply (6). -/
theorem length_one_probe {L : ℕ} {U : Fin L → ℝ}
    {A : Fin L → Type*} [∀ i, Fintype (A i)] (P : ∀ i, Probe I (A i))
    (hw : 2 ≤ w) (hk : 0 < κ) (hk₁ : κ ≤ 1)
    (hy : SignValued Y) (hard : Hard ν B Y w)
    (hminor : ∀ i, freq ν B i ≤ 1 - freq ν B i)
    (hu : ∀ i, 0 < U i)
    (hu₂ : ∀ i j : Fin L, i.val + 1 = j.val → U j ≤ U i / 2)
    (hmean : ∀ i x, (P i).tape.avg (fun t => (P i).answer B t x) =
      κ / ((w : ℝ) * U i) * Y x)
    (hmark : ∀ i x, (P i).tape.avg (fun t => |(P i).answer B t x|) ≤
      κ / ((w : ℝ) * U i ^ 2)) :
    (w : ℝ) * L / (2 * (1 + Real.logb 2 (128 / κ))) ≤ Fintype.card I := by
  classical
  apply length_of_affine ν B hw hk hk₁ hy hard hu hu₂
  intro i
  apply (P i).toAffine ν B hminor _ (hmark i)
  intro x
  rw [hmean]
  have hw' : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  unfold level
  field_simp [hw'.ne', (hu i).ne']
  ring

/-! ## The common word law, derived from a worst-case lower bound -/

/-- Finite minimax in the direction needed here. A linear separator of the
open lower box and the convex hull of loss vectors has nonnegative coordinates.
Normalization produces a single law that works for every vector in the family. -/
theorem finite_hard_law (S : Set (X → ℝ)) (hs : S.Nonempty) {c : ℝ} (hc : 0 < c)
    (worst : ∀ (A : Type) [Fintype A] (q : Law A) (v : A → X → ℝ),
      (∀ i, v i ∈ S) → ∃ x, c ≤ q.avg (fun i => v i x)) :
    ∃ μ : Law X, ∀ v ∈ S, c ≤ μ.avg v := by
  classical
  let D := {v : X → ℝ | ∀ x, v x < c}
  have hd : Convex ℝ D := by
    intro f hf g hg a b ha hb hab x
    exact (convex_Iio c) (hf x) (hg x) ha hb hab
  have ho : IsOpen D := by
    have he : D = ⋂ x, {v : X → ℝ | v x < c} := by ext; simp [D]
    rw [he]
    exact isOpen_iInter_of_finite fun x => isOpen_lt (continuous_apply x) continuous_const
  have hdis : Disjoint D (convexHull ℝ S) := by
    apply Set.disjoint_left.mpr
    intro f hf hf'
    obtain ⟨A, inst, p, v, hp, hsum, hv, rfl⟩ :=
      mem_convexHull_iff_exists_fintype.mp hf'
    obtain ⟨x, hx⟩ := worst A ⟨p, hp, hsum⟩ v hv
    have hfx := hf x
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul] at hfx
    exact (not_lt_of_ge hx) hfx
  obtain ⟨F, u, hD, hS⟩ := geometric_hahn_banach_open hd ho (convex_convexHull ℝ S) hdis
  have hu : 0 < u := by simpa using hD 0 (fun _ => hc)
  let e := fun i x : X => if i = x then (1 : ℝ) else 0
  let p := fun i => F (e i)
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    by_contra! h
    have hn : u / p i < 0 := div_neg_of_pos_of_neg hu h
    have hm : (u / p i) • e i ∈ D := by
      intro x
      by_cases hix : i = x
      · simpa [e, hix] using hn.trans hc
      · simpa [e, hix] using hc
    have hlt := hD _ hm
    rw [map_smul, smul_eq_mul, show F (e i) = p i from rfl, div_mul_cancel₀ _ h.ne] at hlt
    exact (lt_irrefl _) hlt
  have hF (v : X → ℝ) : F v = ∑ i, p i * v i := by
    have he : v = ∑ i, v i • e i := by
      funext x
      simp [sum_apply, e]
    calc
      _ = F (∑ i, v i • e i) := congrArg F he
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, p, mul_comm]
  let Z := ∑ i, p i
  have hZ : 0 < Z := by
    by_contra! h
    have hz (i : X) : p i = 0 :=
      le_antisymm ((single_le_sum (fun j _ => hp j) (mem_univ i)).trans h) (hp i)
    obtain ⟨v, hv⟩ := hs
    have hv' := hS v (subset_convexHull ℝ S hv)
    rw [hF] at hv'
    simp only [hz, zero_mul, sum_const_zero] at hv'
    exact hu.not_le hv'
  have hcu : c * Z ≤ u := by
    by_contra! h
    have hr : u / Z < c := (div_lt_iff hZ).mpr h
    have hh := hD (fun _ => u / Z) (fun _ => hr)
    rw [hF, ← sum_mul] at hh
    change Z * (u / Z) < u at hh
    rw [mul_div_cancel₀ _ hZ.ne'] at hh
    exact (lt_irrefl _) hh
  let μ : Law X := {
    p := fun i => p i / Z
    nonneg := fun i => div_nonneg (hp i) hZ.le
    total := by rw [← sum_div]; exact div_self hZ.ne' }
  refine ⟨μ, fun v hv => ?_⟩
  have hv' := hcu.trans (hS v (subset_convexHull ℝ S hv))
  rw [hF] at hv'
  change c ≤ ∑ i, (p i / Z) * v i
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact (le_div_iff hZ).mpr hv'

/-- Any finite lottery of deterministic nonadaptive sign predictors of
cap below w fails on some word. A lower bound on randomized decision-tree
price implies this statement by restricting to these read patterns. -/
def PriceLower (Y : X → ℝ) (w : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] (q : Law A) (s : A → Finset I) (f : A → X → ℝ),
    (∀ t, (s t).card < w ∧ Uses B (s t) (f t) ∧ SignValued (f t)) →
    ∃ x, 9 / 20 < q.avg (fun t => loss (f t x) (Y x))

theorem common_law (hw : 0 < w) (price : PriceLower B Y w) :
    ∃ μ : Law X, Hard μ B Y w := by
  let S := {v : X → ℝ | ∃ (s : Finset I) (f : X → ℝ),
    s.card < w ∧ Uses B s f ∧ SignValued f ∧ (fun x => loss (f x) (Y x)) = v}
  have hs : S.Nonempty := by
    refine ⟨fun x => loss 1 (Y x), ∅, fun _ => 1, ?_, ?_, ?_, rfl⟩
    · simpa using hw
    · exact fun _ _ _ => rfl
    · exact fun _ => Or.inl rfl
  have h : ∃ μ : Law X, ∀ v ∈ S, 9 / 20 ≤ μ.avg v := by
    apply finite_hard_law S hs (by norm_num)
    intro A inst q v hv
    change ∀ i, ∃ (s : Finset I) (f : X → ℝ),
      s.card < w ∧ Uses B s f ∧ SignValued f ∧ (fun x => loss (f x) (Y x)) = v i at hv
    choose s f hf using hv
    obtain ⟨x, hx⟩ := price A q s f (fun t =>
      ⟨(hf t).1, (hf t).2.1, (hf t).2.2.1⟩)
    have he (i : A) : v i x = loss (f i x) (Y x) := congrFun (hf i).2.2.2.symm x
    refine ⟨x, ?_⟩
    simp only [he]
    exact hx.le
  obtain ⟨μ, hμ⟩ := h
  exact ⟨μ, fun s f hc hu hf => hμ _ ⟨s, f, hc, hu, hf, rfl⟩⟩

/-! ## Realizing fixed read sets as decision trees -/

inductive Tree (I : Type*) where
  | leaf (positive : Bool)
  | ask (i : I) (zero one : Tree I)

namespace Tree

def depth : Tree I → ℕ
  | leaf _ => 0
  | ask _ l r => 1 + max l.depth r.depth

def run (x : X) : Tree I → ℝ
  | leaf p => if p then 1 else -1
  | ask i l r => if B.z i x = 1 then run x r else run x l

/-- Extend a predictor on a promise to a tree. Empty branches get arbitrary
leaves, so even paths outside the promise respect the depth bound. -/
theorem realize (s : Finset I) (f : X → ℝ) (hf : SignValued f)
    (D : X → Prop)
    (hd : ∀ x y, D x → D y → (∀ i ∈ s, B.z i x = B.z i y) → f x = f y) :
    ∃ t : Tree I, t.depth ≤ s.card ∧ ∀ x, D x → t.run B x = f x := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty =>
    by_cases h : ∃ x, D x
    · obtain ⟨x, hx⟩ := h
      have he (y : X) (hy : D y) := hd x y hx hy (by simp)
      rcases hf x with hp | hp
      · exact ⟨leaf true, le_rfl, fun y hy => hp.symm.trans (he y hy)⟩
      · exact ⟨leaf false, le_rfl, fun y hy => hp.symm.trans (he y hy)⟩
    · exact ⟨leaf true, le_rfl, fun x hx => False.elim (h ⟨x, hx⟩)⟩
  | @insert i s hi ih =>
    have branch (v : ℝ) :
        ∃ t : Tree I, t.depth ≤ s.card ∧ ∀ x, D x ∧ B.z i x = v → t.run B x = f x := by
      apply ih (fun x => D x ∧ B.z i x = v)
      intro x y hx hy hxy
      apply hd x y hx.1 hy.1
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact hx.2.trans hy.2.symm
      · exact hxy j h
    obtain ⟨l, hl, el⟩ := branch 0
    obtain ⟨r, hr, er⟩ := branch 1
    refine ⟨ask i l r, ?_, ?_⟩
    · rw [depth, card_insert_of_not_mem hi, Nat.add_comm]
      exact Nat.add_le_add_right (max_le hl hr) _
    · intro x hx
      rcases B.bit i x with hz | hz
      · simpa [run, hz] using el x ⟨hx, hz⟩
      · simpa [run, hz] using er x ⟨hx, hz⟩

end Tree

/-- A finite lottery of binary decision trees of depth below w cannot
achieve error at most 9/20 simultaneously on all words. -/
def TreeLower (Y : X → ℝ) (w : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] (q : Law A) (t : A → Tree I),
    (∀ j, (t j).depth < w) →
    ∃ x, 9 / 20 < q.avg (fun j => loss ((t j).run B x) (Y x))

theorem nonadaptive_lower (h : TreeLower B Y w) : PriceLower B Y w := by
  intro A inst q s f hf
  have hr (i : A) : ∃ t : Tree I, t.depth < w ∧ ∀ x, t.run B x = f i x := by
    obtain ⟨t, ht, he⟩ := Tree.realize B (s i) (f i) (hf i).2.2 (fun _ => True)
      (fun x y _ _ => (hf i).2.1 x y)
    exact ⟨t, ht.trans_lt (hf i).1, fun x => he x trivial⟩
  choose t ht he using hr
  obtain ⟨x, hx⟩ := h A q t ht
  exact ⟨x, by simpa only [he] using hx⟩

/-! ## Recoding bits and exchanging the two branches of each affected probe -/

def minority : Bits I X where
  z i x := if freq ν B i ≤ 1 - freq ν B i then B.z i x else 1 - B.z i x
  bit i x := by
    dsimp only
    rcases B.bit i x with hx | hx <;> split <;> simp [hx]

theorem minority_freq (i : I) :
    freq ν (minority ν B) i ≤ 1 - freq ν (minority ν B) i := by
  by_cases h : freq ν B i ≤ 1 - freq ν B i
  · have he : (minority ν B).z i = B.z i := by funext x; simp [minority, h]
    simpa only [freq, he] using h
  · have he : (minority ν B).z i = fun x => 1 - B.z i x := by
      funext x
      simp [minority, h]
    have he' : freq ν (minority ν B) i = 1 - freq ν B i := by
      rw [freq, he, Law.sub, Law.const]
      rfl
    rw [he']
    linarith

theorem minority_hard (h : Hard ν B Y w) : Hard ν (minority ν B) Y w := by
  intro s f hc hu hf
  apply h s f hc _ hf
  intro x y hxy
  apply hu x y
  intro i hi
  simp only [minority, hxy i hi]

namespace Probe

variable {A : Type*} [Fintype A] (P : Probe I A)

private def keep (t : A) : Prop :=
  match P.addr t with
  | none => True
  | some i => freq ν B i ≤ 1 - freq ν B i

open Classical in
def recode : Probe I A where
  tape := P.tape
  addr := P.addr
  v₀ t := if P.keep ν B t then P.v₀ t else P.v₁ t
  v₁ t := if P.keep ν B t then P.v₁ t else P.v₀ t
  bound₀ t := by dsimp only; split; exact P.bound₀ t; exact P.bound₁ t
  bound₁ t := by dsimp only; split; exact P.bound₁ t; exact P.bound₀ t

theorem recode_answer (t : A) (x : X) :
    (P.recode ν B).answer (minority ν B) t x = P.answer B t x := by
  cases h : P.addr t with
  | none => simp [recode, answer, keep, h]
  | some i =>
    by_cases hk : freq ν B i ≤ 1 - freq ν B i
    · simp [recode, answer, keep, minority, h, hk]
    · rcases B.bit i x with hz | hz <;> simp [recode, answer, keep, minority, h, hk, hz]

end Probe

/-- Equation (6) from the worst-input price condition and the original bits.
No hard law, recoding, coefficients or moment estimates are inputs here. -/
theorem single_probe_length {L : ℕ} {U : Fin L → ℝ}
    {A : Fin L → Type*} [∀ i, Fintype (A i)] (P : ∀ i, Probe I (A i))
    (hw : 2 ≤ w) (hk : 0 < κ) (hk₁ : κ ≤ 1)
    (hy : SignValued Y) (price : TreeLower B Y w)
    (hu : ∀ i, 0 < U i)
    (hu₂ : ∀ i j : Fin L, i.val + 1 = j.val → U j ≤ U i / 2)
    (hmean : ∀ i x, (P i).tape.avg (fun t => (P i).answer B t x) =
      κ / ((w : ℝ) * U i) * Y x)
    (hmark : ∀ i x, (P i).tape.avg (fun t => |(P i).answer B t x|) ≤
      κ / ((w : ℝ) * U i ^ 2)) :
    (w : ℝ) * L / (2 * (1 + Real.logb 2 (128 / κ))) ≤ Fintype.card I := by
  obtain ⟨μ, hh⟩ := common_law B (show 0 < w by omega) (nonadaptive_lower B price)
  apply length_one_probe μ (minority μ B) (fun i => (P i).recode μ B)
    hw hk hk₁ hy (minority_hard μ B hh) (minority_freq μ B) hu hu₂
  · intro i x
    simp only [Probe.recode_answer]
    exact hmean i x
  · intro i x
    simp only [Probe.recode_answer]
    exact hmark i x

/-- The support qualification on unbiasedness cannot be dropped from (7).
At the null word the score is -1 on every tape, while the true sign is +1.
This example concerns the estimator alone, without the price assumption. -/
theorem support_necessary :
    ∃ (μ : Law Bool) (C : Bits Unit Bool) (y : Bool → ℝ)
      (A : Affine μ C y (1/2) (1/2)),
      let s := band (freq μ C) (1/128) (1/2)
      let r := residual A.β s
      SignValued y ∧ μ.p true = 0 ∧ y true = 1 ∧ mass μ C r = 0 ∧
        ∀ t : Fin 1 → Option Unit, score μ C r (known C A.β A.c s) (1/2) t true = -1 := by
  let μ : Law Bool := {
    p := fun x => if x then 0 else 1
    nonneg := by intro x; cases x <;> simp
    total := by simp [Fintype.sum_bool] }
  let C : Bits Unit Bool := {
    z := fun _ x => if x then 1 else 0
    bit := by intro i x; cases x <;> simp }
  let y : Bool → ℝ := fun x => if x then 1 else -1
  have hf (i : Unit) : freq μ C i = 0 := by
    simp [freq, Law.avg, Fintype.sum_bool, μ, C]
  let A : Affine μ C y (1/2) (1/2) := {
    c := -(1/2)
    β := fun _ => 1
    exact_mean := by intro x; cases x <;> norm_num [dot, C, y]
    l1 := by norm_num
    budget := by norm_num [hf] }
  refine ⟨μ, C, y, A, ?_⟩
  intro s r
  have hs : s = ∅ := by
    ext i
    norm_num [s, hf]
  have hr : mass μ C r = 0 := by simp [mass, weight, hf]
  refine ⟨?_, rfl, rfl, hr, ?_⟩
  · intro x
    cases x <;> simp [y]
  · intro t
    simp only [score, zero_mass μ C r hr, known, hs]
    norm_num [A]

#print axioms MSProbe.support_necessary
#print axioms MSProbe.Importance.unbiased
#print axioms MSProbe.Importance.score_unbiased
#print axioms MSProbe.band_mse
#print axioms MSProbe.Importance.second
#print axioms MSProbe.Importance.mse_exact
#print axioms MSProbe.off_band_sq
#print axioms MSProbe.band_predictor
#print axioms MSProbe.band_size
#print axioms MSProbe.overlap
#print axioms MSProbe.length_of_affine
#print axioms MSProbe.Probe.toAffine
#print axioms MSProbe.length_one_probe
#print axioms MSProbe.finite_hard_law
#print axioms MSProbe.common_law
#print axioms MSProbe.nonadaptive_lower
#print axioms MSProbe.single_probe_length

end MSProbe
