import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Positive shifts for a finite menu

The two states are Booleans. Posterior coordinates are oriented towards a fixed
state s, so the likelihood multipliers are 1+x for s and 1-x for its complement.
All sums are finite. Zero predictive mass is allowed.
-/
noncomputable section
open Finset
namespace PositiveShift

structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  nn : ∀ y, 0 ≤ mass y
  total : ∑ y, mass y = 1

variable {A I T Y : Type} [Fintype A] [Fintype T] [Fintype Y]

namespace Law
def avg (p : Law A) (f : A → ℝ) : ℝ := ∑ y, p.mass y * f y

theorem mono (p : Law A) {f g : A → ℝ} (h : ∀ y, f y ≤ g y) : p.avg f ≤ p.avg g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i)

theorem avg_nn (p : Law A) {f : A → ℝ} (h : ∀ y, 0 ≤ f y) : 0 ≤ p.avg f :=
  sum_nonneg fun i _ => mul_nonneg (p.nn i) (h i)

theorem congr (p : Law A) {f g : A → ℝ} (h : ∀ y, f y = g y) : p.avg f = p.avg g :=
  congrArg p.avg (funext h)

@[simp] theorem const (p : Law A) (c : ℝ) : p.avg (fun _ => c) = c := by
  simp only [avg, ← sum_mul, p.total, one_mul]

theorem add (p : Law A) (f g : A → ℝ) :
    p.avg (fun y => f y + g y) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (p : Law A) (f g : A → ℝ) :
    p.avg (fun y => f y - g y) = p.avg f - p.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem scale (p : Law A) (c : ℝ) (f : A → ℝ) :
    p.avg (fun y => c * f y) = c * p.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def mix (p : Law A) (q : A → Law T) : Law T where
  mass t := p.avg fun y => (q y).mass t
  nn t := sum_nonneg fun i _ => mul_nonneg (p.nn i) ((q i).nn t)
  total := by
    unfold avg
    rw [sum_comm]
    simp only [← mul_sum, Law.total, mul_one]

theorem mix_avg (p : Law A) (q : A → Law T) (f : T → ℝ) :
    (p.mix q).avg f = p.avg fun y => (q y).avg f := by
  simp only [mix, avg, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

def point (t : T) : Law T := by
  classical
  exact ⟨fun u => if u = t then 1 else 0, fun u => by dsimp; split <;> simp, by simp⟩

@[simp] theorem point_avg (t : T) (f : T → ℝ) : (point t).avg f = f t := by
  classical
  simp [point, avg]

def tv (p q : Law A) := ∑ y, |p.mass y - q.mass y| / 2

theorem tv_comm (p q : Law A) : p.tv q = q.tv p :=
  sum_congr rfl fun i _ => by rw [abs_sub_comm]

theorem tv_mix_le (p q : Law A) (k : A → Law T) :
    (p.mix k).tv (q.mix k) ≤ p.tv q := by
  calc
    _ ≤ ∑ t, ∑ i, |p.mass i - q.mass i| / 2 * (k i).mass t := by
      apply sum_le_sum
      intro t _
      simp only [mix, avg, ← sum_sub_distrib, ← sub_mul]
      refine le_trans (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)) ?_
      rw [sum_div]
      exact le_of_eq (sum_congr rfl fun i _ => by
        rw [abs_mul, abs_of_nonneg ((k i).nn t)]; ring)
    _ = _ := by rw [sum_comm]; simp only [← mul_sum, total, mul_one, tv]
end Law

structure Item (A : Type) [Fintype A] where
  fair : Law A
  z : A → ℝ
  unit : ∀ y, |z y| ≤ 1
  centered : fair.avg z = 0

namespace Item
def bias (i : Item A) (s : Bool) (y : A) := if s then i.z y else -i.z y

@[simp] theorem flip (i : Item A) (s : Bool) (y : A) :
    i.bias (!s) y = -i.bias s y := by cases s <;> simp [bias]

@[simp] theorem magnitude (i : Item A) (s : Bool) (y : A) :
    |i.bias s y| = |i.z y| := by cases s <;> simp [bias]

theorem mean_zero (i : Item A) (s : Bool) : i.fair.avg (i.bias s) = 0 := by
  cases s
  · simpa [bias, Law.avg] using congrArg Neg.neg i.centered
  · exact i.centered

def variation (i : Item A) := i.fair.avg fun y => |i.z y|

def tilt (i : Item A) (s : Bool) (x : ℝ) (hx : |x| ≤ 1) : Law A where
  mass y := i.fair.mass y * (1 + x * i.bias s y)
  nn y := by
    have hz : |x * i.bias s y| ≤ 1 := by
      rw [abs_mul, magnitude]
      simpa using mul_le_mul hx (i.unit y) (abs_nonneg _) zero_le_one
    exact mul_nonneg (i.fair.nn y) (by linarith [(abs_le.mp hz).1])
  total := by
    change i.fair.avg (fun y => 1 + x * i.bias s y) = 1
    rw [Law.add, Law.const, Law.scale, mean_zero, mul_zero, add_zero]

def row (i : Item A) (s : Bool) := i.tilt s 1 (by norm_num)

theorem variation_eq (i : Item A) (s : Bool) :
    (i.row s).tv (i.row (!s)) = i.variation := by
  apply sum_congr rfl
  intro y _
  simp only [row, tilt, flip, one_mul]
  rw [show i.fair.mass y * (1 + i.bias s y) - i.fair.mass y * (1 + -i.bias s y) =
    2 * i.fair.mass y * i.bias s y by ring, abs_mul, magnitude,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (i.fair.nn y))]
  ring
end Item

abbrev Mean := {x : ℝ // |x| ≤ 1}
def origin : Mean := ⟨0, by norm_num⟩

/-- The predictive multiplier dominates the absolute signed numerator. -/
theorem predictive {x z : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |x + z| ≤ 1 + x*z := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1+x) (by linarith : 0 ≤ 1+z)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx₂) (sub_nonneg.mpr hz₂)]

def update (x z : Mean) : Mean :=
  ⟨(x.val + z.val) / (1 + x.val*z.val), by
    have h := predictive x.property z.property
    rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with he | hp
    · simp [← he]
    · rw [abs_div, abs_of_pos hp, div_le_iff hp, one_mul]
      exact h⟩

theorem update_mul (x z : Mean) :
    (1 + x.val*z.val) * (update x z).val = x.val + z.val := by
  have h := predictive x.property z.property
  rcases eq_or_lt_of_le ((abs_nonneg _).trans h) with he | hp
  · rw [← he, zero_mul]
    exact (abs_eq_zero.mp (le_antisymm (h.trans he.ge) (abs_nonneg _))).symm
  · exact mul_div_cancel₀ _ hp.ne'

theorem update_abs (x z : Mean) :
    (1 + x.val*z.val) * |(update x z).val| = |x.val + z.val| := by
  have hn := (abs_nonneg _).trans (predictive x.property z.property)
  rw [← abs_of_nonneg hn, ← abs_mul, update_mul]

/-- The cancellation term x*z has mean zero even for an asymmetric item. -/
theorem one_step {x z : ℝ} (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |x + z| ≤ |x| + x*z + (1 - |x|)*|z| := by
  have h := mul_le_mul_of_nonneg_left (le_abs_self z) (sub_nonneg.mpr hx)
  have k := mul_le_mul_of_nonneg_left (neg_le_abs z) (sub_nonneg.mpr hx)
  have l := mul_nonneg (sub_nonneg.mpr (abs_le.mp hz).2) (sub_nonneg.mpr (le_abs_self x))
  have r := mul_nonneg (by linarith [(abs_le.mp hz).1] : 0 ≤ 1+z)
    (sub_nonneg.mpr (neg_le_abs x))
  rw [abs_le]
  constructor <;> nlinarith

/-- On a possible edge two successive posterior magnitudes cover the fresh one. -/
theorem edge (x z : Mean) (h : 0 < 1 + x.val*z.val) :
    |z.val| ≤ |x.val| + |(update x z).val| := by
  apply le_of_mul_le_mul_left _ h
  rw [mul_add, update_abs]
  have hx := abs_nonneg x.val
  have hz := z.property
  have ht := abs_add (x.val + z.val) (-x.val)
  rw [add_neg_cancel_comm, abs_neg] at ht
  rcases le_total (x.val * z.val) 0 with hn | hp
  · rcases le_total |z.val| |x.val| with hzx | hzx
    · nlinarith [mul_le_mul_of_nonneg_left hzx h.le, abs_nonneg (x.val + z.val)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hzx)]
  · have h1 : x.val*z.val ≤ |x.val| := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_of_le_one_right hx hz
    have h2 := mul_le_of_le_one_right hp hz
    have h3 := mul_nonneg hp hx
    have he : |x.val + z.val| = |x.val| + |z.val| := by
      apply le_antisymm (abs_add _ _)
      have heq : (|x.val| + |z.val|)^2 = |x.val + z.val|^2 := by
        rw [add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul, abs_of_nonneg hp, sq_abs, add_sq, mul_assoc]
      nlinarith [abs_nonneg (x.val + z.val)]
    linarith

namespace Item
def reply (i : Item A) (s : Bool) (y : A) : Mean :=
  ⟨i.bias s y, by rw [magnitude]; exact i.unit y⟩
def step (i : Item A) (s : Bool) (x : Mean) := i.tilt s x.val x.property
def after (i : Item A) (s : Bool) (x : Mean) (y : A) := update x (i.reply s y)

theorem plus (i : Item A) (s : Bool) (x : Mean) (f : A → ℝ) :
    (i.step s x).avg (fun y => (1 + (i.after s x y).val) * f y) =
      (1 + x.val) * (i.row s).avg f := by
  unfold Law.avg
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  have h : (1 + x.val * i.bias s y) * (i.after s x y).val =
      x.val + i.bias s y := update_mul x (i.reply s y)
  simp only [step, row, tilt, one_mul]
  linear_combination i.fair.mass y * f y * h

theorem minus (i : Item A) (s : Bool) (x : Mean) (f : A → ℝ) :
    (i.step s x).avg (fun y => (1 - (i.after s x y).val) * f y) =
      (1 - x.val) * (i.row (!s)).avg f := by
  unfold Law.avg
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  have h : (1 + x.val * i.bias s y) * (i.after s x y).val =
      x.val + i.bias s y := update_mul x (i.reply s y)
  simp only [step, row, tilt, flip, one_mul]
  linear_combination -i.fair.mass y * f y * h

theorem gain (i : Item A) (s : Bool) (x : Mean) :
    (i.step s x).avg (fun y => |(i.after s x y).val|) ≤
      |x.val| + (1 - |x.val|)*i.variation := by
  calc
    _ = i.fair.avg (fun y => |x.val + i.bias s y|) := by
      apply sum_congr rfl
      intro y _
      simp only [step, tilt, mul_assoc]
      exact congrArg (i.fair.mass y * ·) (update_abs x (i.reply s y))
    _ ≤ i.fair.avg (fun y => |x.val| + x.val * i.bias s y + (1 - |x.val|)*|i.z y|) := by
      apply Law.mono
      intro y
      simpa only [reply, magnitude] using one_step x.property (i.reply s y).property
    _ = _ := by
      rw [Law.add, Law.add, Law.const, Law.scale, mean_zero, Law.scale, mul_zero, add_zero]
      rfl
end Item

/-- Coins are independent of the state, and the next purchase may depend on
every earlier answer. The stop label may identify many different leaves. -/
inductive Policy (I A T : Type) where
  | stop (label : T)
  | coin {n : ℕ} (c : Law (Fin n)) (next : Fin n → Policy I A T)
  | buy (i : I) (next : A → Policy I A T)

namespace Policy
variable (M : I → Item A)

def cost (s : Bool) (p : I → ℝ) : Policy I A T → ℝ
  | .stop _ => 0
  | .coin c k => c.avg fun y => cost s p (k y)
  | .buy i k => p i + ((M i).row s).avg fun y => cost s p (k y)

/-- Expected number of purchases after the first. The flag records whether
a purchase has already been made on the way to the current subtree. -/
def extra (s : Bool) (used : Bool) : Policy I A T → ℝ
  | .stop _ => 0
  | .coin c k => c.avg fun y => extra s used (k y)
  | .buy i k => (if used then 1 else 0) + ((M i).row s).avg fun y => extra s true (k y)

def recordLaw (s : Bool) : Policy I A T → Law T
  | .stop t => Law.point t
  | .coin c k => c.mix fun y => recordLaw s (k y)
  | .buy i k => ((M i).row s).mix fun y => recordLaw s (k y)

/-- Expectation of a function of the label and the complete leaf posterior. -/
def leaf (s : Bool) (x : Mean) (f : T → ℝ → ℝ) : Policy I A T → ℝ
  | .stop t => f t x.val
  | .coin c k => c.avg fun y => leaf s x f (k y)
  | .buy i k => ((M i).step s x).avg fun y => leaf s ((M i).after s x y) f (k y)

/-- Fair expected sum of |pre-purchase mean| times item variation. -/
def pre (s : Bool) (x : Mean) : Policy I A T → ℝ
  | .stop _ => 0
  | .coin c k => c.avg fun y => pre s x (k y)
  | .buy i k => |x.val| * (M i).variation +
      ((M i).step s x).avg fun y => pre s ((M i).after s x y) (k y)

def full (s : Bool) (x : Mean) (t : Policy I A T) :=
  t.leaf M s x (fun _ u => |u|)

theorem leaf_plus (s : Bool) (x : Mean) (f : T → ℝ) (t : Policy I A T) :
    t.leaf M s x (fun u v => (1+v)*f u) = (1+x.val) * (t.recordLaw M s).avg f := by
  induction t generalizing x with
  | stop => simp [leaf, recordLaw]
  | coin c k ih => simp only [leaf, recordLaw, ih, Law.mix_avg, Law.scale]
  | buy i k ih =>
    simp only [leaf, recordLaw, ih, Law.mix_avg]
    exact (M i).plus s x _

theorem leaf_minus (s : Bool) (x : Mean) (f : T → ℝ) (t : Policy I A T) :
    t.leaf M s x (fun u v => (1-v)*f u) = (1-x.val) * (t.recordLaw M (!s)).avg f := by
  induction t generalizing x with
  | stop => simp [leaf, recordLaw]
  | coin c k ih => simp only [leaf, recordLaw, ih, Law.mix_avg, Law.scale]
  | buy i k ih =>
    simp only [leaf, recordLaw, ih, Law.mix_avg]
    exact (M i).minus s x _

theorem leaf_sub (s : Bool) (x : Mean) (f g : T → ℝ → ℝ) (t : Policy I A T) :
    t.leaf M s x (fun u v => f u v - g u v) = t.leaf M s x f - t.leaf M s x g := by
  induction t generalizing x with
  | stop => rfl
  | coin c k ih | buy i k ih => simp only [leaf, ih, Law.sub]

theorem leaf_scale (s : Bool) (x : Mean) (a : ℝ) (f : T → ℝ → ℝ) (t : Policy I A T) :
    t.leaf M s x (fun u v => a * f u v) = a * t.leaf M s x f := by
  induction t generalizing x with
  | stop => rfl
  | coin c k ih | buy i k ih => simp only [leaf, ih, Law.scale]

theorem leaf_sum (s : Bool) (x : Mean) (f : Y → T → ℝ → ℝ) (t : Policy I A T) :
    t.leaf M s x (fun u v => ∑ y, f y u v) = ∑ y, t.leaf M s x (f y) := by
  induction t generalizing x with
  | stop => rfl
  | coin c k ih | buy i k ih =>
    simp only [leaf, ih, Law.avg, mul_sum]
    rw [sum_comm]

theorem leaf_nonneg (s : Bool) (x : Mean) {f : T → ℝ → ℝ}
    (hf : ∀ u v, 0 ≤ f u v) (t : Policy I A T) : 0 ≤ t.leaf M s x f := by
  induction t generalizing x with
  | stop => exact hf _ _
  | coin c k ih => rw [leaf]; exact c.avg_nn fun y => ih y x
  | buy i k ih =>
    rw [leaf]
    exact Law.avg_nn _ fun y => ih y _

/-- A switch of orientation changes posterior signs but preserves absolute loss. -/
theorem full_flip (s : Bool) (x y : Mean) (h : y.val = -x.val) (t : Policy I A T) :
    t.full M (!s) y = t.full M s x := by
  induction t generalizing x y with
  | stop => simp only [full, leaf, h, abs_neg]
  | coin c k ih => exact c.congr fun j => ih j x y h
  | buy i k ih =>
    unfold full
    rw [leaf, leaf]
    apply sum_congr rfl
    intro j _
    apply congrArg₂ (· * ·)
    · simp [Item.step, Item.tilt, h]
    · apply ih j
      simp only [Item.after, update, Item.reply, Item.flip, h, neg_mul_neg]
      ring

theorem extra_nonneg (s b : Bool) (t : Policy I A T) : 0 ≤ t.extra M s b := by
  induction t generalizing b with
  | stop => exact le_rfl
  | coin c k ih => rw [extra]; exact c.avg_nn fun y => ih y b
  | buy i k ih =>
    rw [extra]
    exact add_nonneg (by split <;> norm_num)
      (sum_nonneg fun y _ => mul_nonneg (((M i).row s).nn y) (ih y true))

theorem cost_shift (s : Bool) (p v : I → ℝ) (e : ℝ) (t : Policy I A T) :
    t.cost M s (fun i => p i + e*v i) = t.cost M s p + e*t.cost M s v := by
  induction t with
  | stop => simp [cost]
  | coin c k ih => simp only [cost, ih, Law.add, Law.scale]
  | buy i k ih => simp only [cost, ih, Law.add, Law.scale]; ring
end Policy

namespace Policy
variable (M : I → Item A)

/-- A leaf integral restricted to one reported record. -/
def slice (s : Bool) (t : Policy I A T) (u : T) (f : ℝ → ℝ) : ℝ := by
  classical
  exact t.leaf M s origin (fun a v => if a = u then f v else 0)

theorem slice_sum (s : Bool) (t : Policy I A T) (f : ℝ → ℝ) :
    ∑ u, t.slice M s u f = t.leaf M s origin (fun _ v => f v) := by
  classical
  unfold slice
  rw [← leaf_sum M s origin (fun u a v => if a = u then f v else 0)]
  simp

theorem slice_signed (s : Bool) (t : Policy I A T) (u : T) :
    (t.recordLaw M s).mass u - (t.recordLaw M (!s)).mass u =
    2 * t.slice M s u id := by
  classical
  let f : T → ℝ := fun a => if a = u then 1 else 0
  have h : ∀ p : Law T, p.avg f = p.mass u := fun p => by simp [Law.avg, f]
  rw [← h, ← h (t.recordLaw M (!s))]
  have hp := t.leaf_plus M s origin f
  have hn := t.leaf_minus M s origin f
  simp only [origin, add_zero, sub_zero, one_mul] at hp hn
  rw [← hp, ← hn, ← leaf_sub, slice, ← leaf_scale]
  apply congrArg (fun g => t.leaf M s origin g)
  funext a v
  by_cases ha : a = u <;> simp [f, ha]; ring

theorem slice_abs (s : Bool) (t : Policy I A T) (u : T) :
    |t.slice M s u id| ≤ t.slice M s u abs := by
  classical
  unfold slice
  rw [abs_le, neg_le]
  constructor
  · rw [← neg_one_mul, ← leaf_scale, ← sub_nonneg, ← leaf_sub]
    apply leaf_nonneg
    intro a v
    by_cases h : a = u <;> simp [h]; linarith [neg_le_abs v]
  · rw [← sub_nonneg, ← leaf_sub]
    apply leaf_nonneg
    intro a v
    by_cases h : a = u <;> simp [h, sub_nonneg, le_abs_self]

def loss (t : Policy I A T) :=
  t.full M true origin - (t.recordLaw M true).tv (t.recordLaw M false)

theorem loss_eq (s : Bool) (t : Policy I A T) :
    t.loss M = t.full M s origin - (t.recordLaw M s).tv (t.recordLaw M (!s)) := by
  cases s
  · unfold loss
    rw [Law.tv_comm]
    exact congrArg (· - _) (t.full_flip M false origin origin (by simp [origin]))
  · rfl

theorem loss_sum (s : Bool) (t : Policy I A T) :
    t.loss M = ∑ u, (t.slice M s u abs - |t.slice M s u id|) := by
  rw [loss_eq M s, sum_sub_distrib, slice_sum, Law.tv]
  unfold full
  congr 1
  apply sum_congr rfl
  intro u _
  rw [slice_signed, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem loss_nn (t : Policy I A T) : 0 ≤ t.loss M := by
  rw [loss_sum M true]
  exact sum_nonneg fun i _ => sub_nonneg.mpr (t.slice_abs M true i)

theorem deliver (s : Bool) (t : Policy I A T) (k : T → Law Y) :
    ((t.recordLaw M true).mix k).tv ((t.recordLaw M false).mix k) + t.loss M ≤
      t.full M s origin := by
  have h := Law.tv_mix_le (t.recordLaw M true) (t.recordLaw M false) k
  have he : t.full M s origin = t.full M true origin := by
    cases s
    · exact t.full_flip M true origin origin (by simp [origin])
    · rfl
  unfold loss
  linarith
end Policy

/-- All constants are uniform over the menu. Null names may be padded with
any bounded nonzero posterior since their contribution is zero. -/
structure Bounds (M : I → Item A) (p : I → ℝ) (a d m U : ℝ) : Prop where
  ha : 0 < a
  hd : 0 < d
  hm : 0 < m
  hu : m ≤ U
  names : ∀ i y, d ≤ |(M i).z y|
  variation : ∀ i, a ≤ (M i).variation
  low : ∀ i, m * (M i).variation ≤ p i
  high : ∀ i, p i ≤ U * (M i).variation

def V (M : I → Item A) (i : I) := (M i).variation

variable {M : I → Item A} {p : I → ℝ} {a d m U e : ℝ}

/-- A pointwise dual form of the two W sums in (19). The final 2*x*p term
becomes the difference of the two complete unshifted bills. -/
theorem tariff (H : Bounds M p a d m U) (i : I) (x : ℝ) :
    (m+U)*((1-|x|)*V M i) + 2*m*(|x| * V M i) + 2*x*p i ≤
      (m+U)*((1+x)*V M i) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    unfold V
    linarith only [mul_le_mul_of_nonneg_left (H.high i) h]
  · rw [abs_of_nonpos h]
    unfold V
    linarith only [mul_le_mul_of_nonpos_left (H.low i) h]

namespace Policy
theorem signed_gain (H : Bounds M p a d m U) (s : Bool) (x : Mean) (t : Policy I A T) :
    (m+U)*(t.full M s x - |x.val|) + 2*m*t.pre M s x +
      ((1+x.val)*t.cost M s p - (1-x.val)*t.cost M (!s) p) ≤
    (m+U)*((1+x.val)*t.cost M s (V M)) := by
  induction t generalizing x with
  | stop => simp [cost, full, leaf, pre]
  | coin c k ih =>
    have h := c.mono fun j => ih j x
    simp only [Law.add, Law.sub, Law.scale, Law.const] at h
    simpa only [full, leaf, pre, cost] using h
  | buy i k ih =>
    have h := ((M i).step s x).mono fun j => ih j ((M i).after s x j)
    simp only [Law.add, Law.sub, Law.scale, Item.plus, Item.minus] at h
    have g := mul_le_mul_of_nonneg_left ((M i).gain s x)
      (show 0 ≤ m+U by linarith [H.hm, H.hu])
    have b := tariff H i x.val
    unfold full at *
    rw [leaf, pre, cost, cost, cost]
    change _ + 2*m*(|x.val| * V M i + _) + _ ≤ _
    change (m+U)*_ ≤ (m+U)*(|x.val| + (1 - |x.val|)*V M i) at g
    linarith only [h, g, b]

/-- The reserve at a child is bounded by the parent's posterior magnitude.
At a null edge the tilted mass annihilates the entire term. -/
theorem reserve (H : Bounds M p a d m U) (i : I) (s : Bool) (x : Mean) :
    ((M i).step s x).avg (fun j => max 0 (d - |((M i).after s x j).val|)) ≤ |x.val| := by
  calc
    _ ≤ ((M i).step s x).avg (fun _ => |x.val|) := by
      apply sum_le_sum
      intro j _
      rcases eq_or_lt_of_le (((M i).step s x).nn j) with hz | hp
      · rw [← hz, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ hp.le
      apply max_le (abs_nonneg _)
      have h : 0 < 1 + x.val * ((M i).reply s j).val := by
        exact pos_of_mul_pos_right hp ((M i).fair.nn j)
      have ht := edge x ((M i).reply s j) h
      change |(M i).bias s j| ≤ |x.val| + |((M i).after s x j).val| at ht
      rw [Item.magnitude] at ht
      linarith [H.names i j]
    _ = _ := Law.const _ _

/-- Both state counts are kept. Their fair average is R at the root.
The flag prevents charging the first purchase even at a delayed start. -/
theorem path_count (H : Bounds M p a d m U) (s b : Bool) (x : Mean) (t : Policy I A T) :
    a*d*((1+x.val)*t.extra M s b + (1-x.val)*t.extra M (!s) b) ≤
    4*t.pre M s x + (if b then 2*a*max 0 (d - |x.val|) else 0) := by
  induction t generalizing x b with
  | stop =>
    simp only [extra, pre, mul_zero, add_zero, zero_add]
    split
    · exact mul_nonneg (mul_nonneg (by norm_num) H.ha.le) (le_max_left _ _)
    · exact le_rfl
  | coin c k ih =>
    have h := c.mono fun j => ih j b x
    simp only [Law.add, Law.scale, Law.const] at h
    simpa only [extra, pre] using h
  | buy i k ih =>
    have h := ((M i).step s x).mono fun j => ih j true ((M i).after s x j)
    simp only [if_true, Law.add, Law.scale, Item.plus, Item.minus] at h
    have hr := mul_le_mul_of_nonneg_left (reserve H i s x)
      (show 0 ≤ 2*a by linarith [H.ha])
    have hv := mul_le_mul_of_nonneg_left (H.variation i) (abs_nonneg x.val)
    have hb := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (d - |x.val|)) H.ha.le
    have hn := mul_nonneg H.ha.le (abs_nonneg x.val)
    rw [extra, extra, pre]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      linarith only [hr, hv, h, hb, hn]
end Policy

def shift (M : I → Item A) (p : I → ℝ) (e : ℝ) (i : I) := p i + e * V M i

def omega (a d m U e : ℝ) := e * min (a/2) (m*a*d / (2*(m+U)))

theorem omega_pos (H : Bounds M p a d m U) (he : 0 < e) : 0 < omega a d m U e := by
  have h : 0 < 2*(m+U) := by linarith [H.hm, H.hu]
  exact mul_pos he (lt_min (half_pos H.ha) (div_pos (mul_pos (mul_pos H.hm H.ha) H.hd) h))

theorem omega_cap (H : Bounds M p a d m U) (he : 0 < e) (i : I) :
    omega a d m U e ≤ shift M p e i / 2 := by
  have hv : a ≤ V M i := H.variation i
  have hp : 0 ≤ p i := (mul_nonneg H.hm.le (H.ha.le.trans (H.variation i))).trans (H.low i)
  have h := mul_le_mul_of_nonneg_left (min_le_left (a/2) (m*a*d / (2*(m+U)))) he.le
  unfold omega shift
  linarith only [hp, h, mul_le_mul_of_nonneg_left hv he.le]

/-- No state is selected inside the tree. -/
def Maximizes (M : I → Item A) (p : I → ℝ) (t : Policy I A T) (s : Bool) :=
  t.cost M (!s) p ≤ t.cost M s p

theorem choose_state (M : I → Item A) (p : I → ℝ) (t : Policy I A T) :
    ∃ s, Maximizes M p t s := by
  rcases le_total (t.cost M false p) (t.cost M true p) with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

namespace Policy
def bill (M : I → Item A) (q : I → ℝ) (w : ℝ) (s : Bool) (t : Policy I A T) :=
  t.cost M s q - w * t.extra M s false

def output (M : I → Item A) (k : T → Law Y) (t : Policy I A T) (s : Bool) :=
  (t.recordLaw M s).mix k

theorem selected_gap (H : Bounds M p a d m U) (t : Policy I A T) {s : Bool}
    (hs : Maximizes M p t s) :
    m*a*d / (2*(m+U)) * t.extra M s false ≤ t.cost M s (V M) - t.full M s origin := by
  have ht := t.path_count H s false origin
  have hg := t.signed_gain H s origin
  simp only [show origin.val = 0 from rfl, abs_zero, sub_zero, add_zero, one_mul,
    Bool.false_eq_true, if_false] at ht hg
  have hn := mul_nonneg (mul_pos H.ha H.hd).le (t.extra_nonneg M (!s) false)
  rw [div_mul_eq_mul_div, div_le_iff (by linarith [H.hm, H.hu] : 0 < 2*(m+U))]
  unfold Maximizes at hs
  linarith only [mul_le_mul_of_nonneg_left ht H.hm.le, mul_nonneg H.hm.le hn, hg, hs]

theorem shifted_bill (H : Bounds M p a d m U) (he : 0 < e) (t : Policy I A T)
    {s : Bool} (hs : Maximizes M p t s) :
    t.cost M s p + e*t.full M s origin ≤ t.bill M (shift M p e) (omega a d m U e) s := by
  have hc := mul_le_mul_of_nonneg_right (min_le_right (a/2) (m*a*d / (2*(m+U))))
    (t.extra_nonneg M s false)
  have hg := mul_le_mul_of_nonneg_left (hc.trans (t.selected_gap H hs)) he.le
  unfold bill shift omega
  rw [cost_shift]
  linarith only [hg]
end Policy

abbrev Price := ∀ (B : Type), [Fintype B] → (Bool → Law B) → ℝ

def charges (P : Price) (M : I → Item A) (i : I) := P A (M i).row
def tv (ρ : Bool → Law Y) := (ρ true).tv (ρ false)

/-- Equation (4), quantified over menus, trees and stochastic readouts. -/
def Closed (P : Price) : Prop :=
  ∀ {I A T Y : Type} [Fintype A] [Fintype T] [Fintype Y]
    (M : I → Item A) (t : Policy I A T) (k : T → Law Y),
    P Y (t.output M k) ≤ max (t.cost M true (charges P M)) (t.cost M false (charges P M))

/-- Equation (18) holds for every maximizer of the original expected bill. -/
theorem fresh_at {P : Price} (cl : Closed P) (H : Bounds M (charges P M) a d m U)
    (he : 0 < e) (t : Policy I A T) (k : T → Law Y) {s : Bool}
    (hs : Maximizes M (charges P M) t s) :
    P Y (t.output M k) + e*tv (t.output M k) + e*t.loss M ≤
      t.bill M (shift M (charges P M) e) (omega a d m U e) s := by
  have hc : P Y (t.output M k) ≤ t.cost M s (charges P M) := by
    apply (cl M t k).trans
    cases s
    · exact max_le hs le_rfl
    · exact max_le le_rfl hs
  have hv : tv (t.output M k) + t.loss M ≤ t.full M s origin := t.deliver M s k
  linarith only [hc, mul_le_mul_of_nonneg_left hv he.le, t.shifted_bill H he hs]

theorem fresh {P : Price} (cl : Closed P) (H : Bounds M (charges P M) a d m U)
    (he : 0 < e) (t : Policy I A T) (k : T → Law Y) :
    0 < omega a d m U e ∧ (∀ i, omega a d m U e ≤ shift M (charges P M) e i / 2) ∧
    ∃ s, Maximizes M (charges P M) t s ∧
      P Y (t.output M k) + e*tv (t.output M k) + e*t.loss M ≤
        t.bill M (shift M (charges P M) e) (omega a d m U e) s := by
  obtain ⟨s, hs⟩ := choose_state M (charges P M) t
  exact ⟨omega_pos H he, omega_cap H he, s, hs, fresh_at cl H he t k hs⟩

#print axioms PositiveShift.fresh

/-! ## Finite tables

A real-valued opening index r starts at 1 and increments by 1 after a purchase.
The proofs need only the distinction between 1 and the interval [2,∞). -/
namespace Tables

structure Scale where
  L : ℝ
  μ : ℝ
  size : 0 < L
  entry : 0 < μ

variable (D : Scale)

def theta (r : ℝ) := if r = 1 then 0 else min 1 (4*r/(D.L*D.μ))
def factor (r : ℝ) := 1 + (r-2)*theta D r/4
def Stage (r : ℝ) := r = 1 ∨ 2 ≤ r

variable {r : ℝ}

theorem Stage.one : Stage 1 := Or.inl rfl
theorem Stage.next (h : Stage r) : Stage (r+1) := Or.inr (by rcases h with h|h <;> linarith)

theorem theta_bounds (h : Stage r) : 0 ≤ theta D r ∧ theta D r ≤ 1 := by
  unfold theta
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_min zero_le_one (div_nonneg (by rcases h with h|h <;> linarith)
      (mul_pos D.size D.entry).le), min_le_left _ _⟩

theorem factor_ge (h : Stage r) : 1 ≤ factor D r := by
  rcases h with h|h
  · simp [factor, h, theta]
  · have ht := (theta_bounds D (Or.inr h)).1
    unfold factor
    linarith only [mul_nonneg (sub_nonneg.mpr h) ht]

/-- The inverse survival bound can be propagated one edge at a time. -/
theorem factor_step (h : Stage r) :
    (1-theta D r/2)*factor D (r+1) ≤ factor D r := by
  rcases h with he|hr
  · subst r
    norm_num [factor, theta]
  have hn : (r-1)*theta D (r+1) ≤ r*theta D r := by
    unfold theta
    rw [if_neg (by linarith : r+1 ≠ 1), if_neg (by linarith : r ≠ 1)]
    rcases le_total 1 (4*r/(D.L*D.μ)) with hu|hu
    · rw [min_eq_left hu, mul_one]
      linarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (4*(r+1)/(D.L*D.μ)))
        (show 0 ≤ r-1 by linarith)]
    · rw [min_eq_right hu]
      apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (show 0 ≤ r-1 by linarith))
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) (mul_pos D.size D.entry).le
  have ht := (theta_bounds D (Or.inr hr)).1
  have hf := factor_ge D (Stage.next (Or.inr hr))
  have hu := mul_le_mul_of_nonneg_left hf ht
  unfold factor at *
  linarith only [hu, hn]

/-- The same definition is used for every compatible sign. Counts may be
real, so the integer without-replacement law is included. -/
def Compatible (r : ℝ) (ξ R : Law A) : Prop :=
  (∀ y, 0 < ξ.mass y → D.μ ≤ ξ.mass y) ∧
  (if r = 1 then R = ξ else
    ∃ (l : ℝ) (n : A → ℝ), 0 ≤ l ∧ l < D.L ∧ l < r ∧
      (∑ y, n y) = l ∧ (∀ y, 0 ≤ n y) ∧
      (∀ y, n y ≤ D.L * ξ.mass y) ∧
      ∀ y, R.mass y = (D.L * ξ.mass y - n y)/(D.L-l))

variable {D} {ξ R : Law A}

theorem row_lower (h : Stage r) (hc : Compatible D r ξ R) (ht : theta D r < 1) (y : A) :
    (1-theta D r/4)*ξ.mass y ≤ R.mass y := by
  obtain ⟨hμ, hc⟩ := hc
  rcases h with he|hr
  · subst r
    simp only [if_true] at hc
    simp [hc, theta]
  have hn : r ≠ 1 := by linarith
  rw [if_neg hn] at hc
  obtain ⟨l,n,hl,hL,hlt,hs,hp,hc,hrow⟩ := hc
  rw [hrow]
  have hle := sub_nonneg.mpr (hc y)
  rcases eq_or_lt_of_le (ξ.nn y) with hz|hz
  · rw [← hz, mul_zero]
    rw [← hz] at hle
    exact div_nonneg hle (sub_pos.mpr hL).le
  have hy : n y ≤ r := by
    apply le_trans _ hlt.le
    rw [← hs]
    exact single_le_sum (fun j _ => hp j) (mem_univ y)
  have hθ : theta D r * (D.L*D.μ) = 4*r := by
    unfold theta at ht ⊢
    rw [if_neg hn] at ht ⊢
    rw [min_eq_right (by exact (lt_of_not_ge fun h => (not_le.mpr ht) (le_min le_rfl h)).le :
      4*r/(D.L*D.μ) ≤ 1)]
    exact div_mul_cancel₀ _ (mul_pos D.size D.entry).ne'
  have hy' := mul_le_mul_of_nonneg_left (hμ y hz)
    (mul_nonneg (theta_bounds D (Or.inr hr)).1 D.size.le)
  calc
    _ ≤ (D.L*ξ.mass y - n y)/D.L := by
      rw [le_div_iff D.size]
      linarith only [hy', hθ, hy]
    _ ≤ _ := div_le_div_of_nonneg_left hle (sub_pos.mpr hL) (by linarith)

theorem survival (h : Stage r) (hc : Compatible D r ξ R) (y : A) :
    (1-theta D r)*ξ.mass y ≤ (1-theta D r/2)*R.mass y := by
  obtain ⟨h0,h1⟩ := theta_bounds D h
  rcases eq_or_lt_of_le h1 with ht|ht
  · rw [ht, sub_self, zero_mul]
    exact mul_nonneg (by norm_num) (R.nn _)
  have hk := mul_le_mul_of_nonneg_left (row_lower h hc ht y)
    (show 0 ≤ 1-theta D r/2 by linarith)
  have hu : 1-theta D r ≤ (1-theta D r/2)*(1-theta D r/4) := by nlinarith
  linarith only [hk, mul_le_mul_of_nonneg_right hu (ξ.nn y)]

theorem edge_weight (h : Stage r) (hc : Compatible D r ξ R) (y : A) :
    (1-theta D r)*ξ.mass y * factor D (r+1) ≤ factor D r * R.mass y := by
  have hk := mul_le_mul_of_nonneg_right (survival h hc y)
    (zero_le_one.trans (factor_ge D h.next))
  linarith only [hk, mul_le_mul_of_nonneg_right (factor_step D h) (R.nn y)]



/-- Outside compatible histories the simulator may choose an arbitrary law.
The condition in this definition lets the policy be total there as well. -/
def residual (t : ℝ) (p q : Law A) : Law A :=
  if h : 0 < t ∧ ∀ y, (1-t)*p.mass y ≤ q.mass y then
    { mass := fun y => (q.mass y - (1-t)*p.mass y)/t
      nn := fun y => div_nonneg (sub_nonneg.mpr (h.2 y)) h.1.le
      total := by
        rw [← sum_div, sum_sub_distrib, ← mul_sum, p.total, q.total,
          show (1-(1-t)*1) = t by ring, div_self h.1.ne'] }
  else p

theorem decompose (h : Stage r) (hc : Compatible D r ξ R) (y : A) :
    theta D r * (residual (theta D r) ξ R).mass y + (1-theta D r)*ξ.mass y = R.mass y := by
  rcases h with he|hr
  · subst r
    have he : R = ξ := by simpa using hc.2
    simp [he, theta]
  have hp : 0 < theta D r := by
    rw [theta, if_neg (by linarith : r ≠ 1)]
    exact lt_min zero_lt_one (div_pos (by linarith) (mul_pos D.size D.entry))
  have hb : ∀ j, (1-theta D r)*ξ.mass j ≤ R.mass j := by
    intro j
    exact (survival (Or.inr hr) hc j).trans (mul_le_of_le_one_left (R.nn j) (by linarith))
  unfold residual
  rw [dif_pos ⟨hp,hb⟩]
  exact (by rw [mul_div_cancel₀ _ hp.ne', sub_add_cancel] :
    theta D r * ((R.mass y - (1-theta D r)*ξ.mass y)/theta D r) +
      (1-theta D r)*ξ.mass y = R.mass y)

def chance (D : Scale) (h : Stage r) : Law Bool where
  mass b := if b then theta D r else 1-theta D r
  nn b := by
    dsimp only
    split
    · exact (theta_bounds D h).1
    · exact sub_nonneg.mpr (theta_bounds D h).2
  total := by simp [Fintype.sum_bool]

theorem chance_avg (D : Scale) (h : Stage r) (f : Bool → ℝ) :
    (chance D h).avg f = theta D r * f true + (1-theta D r) * f false := by
  simp [Law.avg, chance, Fintype.sum_bool]

/-- Encode any finite lottery in the Fin-indexed policy language. -/
def coded (p : Law A) : Law (Fin (Fintype.card A)) where
  mass i := p.mass ((Fintype.equivFin A).symm i)
  nn _ := p.nn _
  total := (Fintype.sum_equiv (Fintype.equivFin A).symm _ p.mass (fun _ => rfl)).trans p.total

theorem coded_avg (p : Law A) (f : A → ℝ) :
    (coded p).avg (fun j => f ((Fintype.equivFin A).symm j)) = p.avg f :=
  Fintype.sum_equiv (Fintype.equivFin A).symm _ _ fun _ => rfl

def draw (p : Law A) (k : A → Policy I Y T) :=
  Policy.coin (coded p) fun j => k ((Fintype.equivFin A).symm j)

theorem draw_mass (p : Law A) (k : A → Policy I Y T) (M : I → Item Y) (s : Bool) (u : T) :
    ((draw p k).recordLaw M s).mass u = p.avg fun j => ((k j).recordLaw M s).mass u := by
  rw [draw, Policy.recordLaw]
  exact coded_avg p (fun j => ((k j).recordLaw M s).mass u)

theorem draw_cost (p : Law A) (k : A → Policy I Y T) (M : I → Item Y) (s : Bool) (q : I → ℝ) :
    (draw p k).cost M s q = p.avg fun j => (k j).cost M s q := by
  rw [draw, Policy.cost]
  exact coded_avg p (fun j => (k j).cost M s q)

theorem draw_extra (p : Law A) (k : A → Policy I Y T) (M : I → Item Y) (s b : Bool) :
    (draw p k).extra M s b = p.avg fun j => (k j).extra M s b := by
  rw [draw, Policy.extra]
  exact coded_avg p (fun j => (k j).extra M s b)

structure Revelation (M : I → Item A) where
  index : I
  decode : A → Bool
  correct : ∀ s y, 0 < ((M index).row s).mass y → decode y = s

theorem decode_avg (R : Revelation M) (s : Bool) (f : Bool → ℝ) :
    ((M R.index).row s).avg (fun y => f (R.decode y)) = f s := by
  calc
    _ = ((M R.index).row s).avg (fun _ => f s) := by
      apply sum_congr rfl
      intro y _
      rcases eq_or_lt_of_le (((M R.index).row s).nn y) with he|hp
      · rw [← he, zero_mul, zero_mul]
      · simp only [R.correct s y hp]
    _ = _ := Law.const _ _

/-- The reader may see complete names in this private representation. Every
request after a special revelation is still present in this tree. -/
inductive Plan (I A T : Type) [Fintype A] where
  | stop (label : T)
  | coin {n : ℕ} (c : Law (Fin n)) (next : Fin n → Plan I A T)
  | request (i : I) (rows : Bool → Law A) (next : A → Plan I A T)

namespace Plan

def valid (D : Scale) (M : I → Item A) (s : Bool) (r : ℝ) : Plan I A T → Prop
  | .stop _ => True
  | .coin _ k => ∀ j, valid D M s r (k j)
  | .request i rows k => Compatible D r ((M i).row s) (rows s) ∧
      ∀ j, 0 < (rows s).mass j → valid D M s (r+1) (k j)

def law (s : Bool) : Plan I A T → Law T
  | .stop t => Law.point t
  | .coin c k => c.mix fun y => law s (k y)
  | .request _ rows k => (rows s).mix fun y => law s (k y)

def free (s : Bool) : Plan I A T → Policy I A T
  | .stop t => .stop t
  | .coin c k => .coin c fun y => free s (k y)
  | .request _ rows k => draw (rows s) fun y => free s (k y)

theorem free_mass (t : Plan I A T) (M : I → Item A) (s b : Bool) (u : T) :
    ((t.free s).recordLaw M b).mass u = (t.law s).mass u := by
  induction t with
  | stop => rfl
  | coin c k ih => simp only [free, Policy.recordLaw, law, Law.mix, ih]
  | request _ rows k ih => simp only [free, draw_mass, law, Law.mix, ih]

theorem free_cost (t : Plan I A T) (M : I → Item A) (s b : Bool) (q : I → ℝ) :
    (t.free s).cost M b q = 0 := by
  induction t with
  | stop => rfl
  | coin c k ih => simp only [free, Policy.cost, ih, Law.const]
  | request _ rows k ih => simp only [free, draw_cost, ih, Law.const]

theorem free_extra (t : Plan I A T) (M : I → Item A) (s b a : Bool) :
    (t.free s).extra M b a = 0 := by
  induction t with
  | stop => rfl
  | coin c k ih => simp only [free, Policy.extra, ih, Law.const]
  | request _ rows k ih => simp only [free, draw_extra, ih, Law.const]

/-- Only the ordinary branch recurses in the paying simulator. The special
branch decodes the state and draws the residual reply with private coins. -/
def sim (D : Scale) (R : Revelation M) (r : ℝ) (h : Stage r) : Plan I A T → Policy I A T
  | .stop t => .stop t
  | .coin c k => .coin c fun y => sim D R r h (k y)
  | .request i rows k => draw (chance D h) fun flag =>
      if flag then
        .buy R.index fun z =>
          let s := R.decode z
          draw (residual (theta D r) ((M i).row s) (rows s)) fun y => (k y).free s
      else .buy i fun y => sim D R (r+1) h.next (k y)

theorem average_split (h : Stage r) (hc : Compatible D r ξ R) {f g : A → ℝ}
    (hg : ∀ y, 0 < R.mass y → f y = g y) :
    theta D r * (residual (theta D r) ξ R).avg g + (1-theta D r)*ξ.avg f = R.avg g := by
  unfold Law.avg
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have h0 := decompose h hc y
  rcases eq_or_lt_of_le (R.nn y) with he|hp
  · have h1 := survival h hc y
    rw [← he, mul_zero] at h1
    have h2 := le_antisymm h1 (mul_nonneg (sub_nonneg.mpr (theta_bounds D h).2) (ξ.nn y))
    rw [h2, add_zero, ← he] at h0
    rw [← mul_assoc, ← mul_assoc (1-theta D r), h2, h0, ← he]
    ring
  · rw [hg y hp, ← mul_assoc, ← mul_assoc (1-theta D r), ← add_mul, h0]

theorem sim_mass (R : Revelation M) (h : Stage r) (s : Bool) (t : Plan I A T)
    (hv : t.valid D M s r) (u : T) :
    ((t.sim D R r h).recordLaw M s).mass u = (t.law s).mass u := by
  induction t generalizing r with
  | stop => rfl
  | coin c k ih =>
    rw [sim, Policy.recordLaw, law]
    exact c.congr fun j => ih j h (hv j)
  | request i rows k ih =>
    rw [valid] at hv
    rw [sim, draw_mass, chance_avg]
    simp only [if_true, Bool.false_eq_true, if_false, Policy.recordLaw, Law.mix,
      draw_mass, free_mass, law]
    rw [decode_avg R s (fun b => (coded (residual (theta D r) ((M i).row b) (rows b))).avg
      (fun y => ((k ((Fintype.equivFin A).symm y)).law b).mass u)),
      coded_avg _ (fun y => ((k y).law s).mass u)]
    exact average_split h hv.1 fun y hy => ih y h.next (hv.2 y hy)

theorem sim_law (R : Revelation M) (h : Stage r) (s : Bool) (t : Plan I A T)
    (hv : t.valid D M s r) : (t.sim D R r h).recordLaw M s = t.law s := by
  have he := funext (t.sim_mass R h s hv)
  exact (show ∀ p q : Law T, p.mass = q.mass → p = q by
    intro p q heq
    cases p
    cases q
    simp_all only [Law.mk.injEq]) _ _ he
end Plan

/-- q₀ and B can be any uniform positive lower and upper charges.
The discount is capped itemwise by (18). -/
structure Rates (q : I → ℝ) (w q₀ B : ℝ) : Prop where
  pos : 0 < q₀
  low : ∀ i, q₀ ≤ q i
  high : ∀ i, q i ≤ B
  cap : ∀ i, w ≤ q i / 2

def constant (D : Scale) (q₀ B : ℝ) := 4*B*(2+8*B/q₀)/D.μ
def used (r : ℝ) := decide (r ≠ 1)
def fee (r q w : ℝ) := q - w * (if used r then 1 else 0)

variable {q : I → ℝ} {w q₀ B : ℝ}

theorem constant_nn (D : Scale) (hq : Rates q w q₀ B) (i : I) :
    0 ≤ constant D q₀ B := by
  have ht := hq.pos.le.trans ((hq.low i).trans (hq.high i))
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht)
    (add_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) ht) hq.pos.le))) D.entry.le

theorem fee_lo (D : Scale) (hq : Rates q w q₀ B) (i : I) (r : ℝ) :
    0 ≤ fee r (q i) (w-constant D q₀ B/D.L) := by
  have hc := div_nonneg (constant_nn D hq i) D.size.le
  unfold fee
  split <;> linarith [hq.cap i, hq.low i, hq.pos]

/-- All excess at this opening is paid either by the survival factor or by C/L. -/
theorem opening (D : Scale) (h : Stage r) (hq : Rates q w q₀ B) (i j : I) :
    theta D r * fee r (q j) w + (1-theta D r)*fee r (q i) w ≤
      factor D r * fee r (q i) (w-constant D q₀ B/D.L) := by
  rcases h with he|hr
  · subst r
    simp [theta, fee, factor, used]
  have hn : r ≠ 1 := by linarith
  have ht := (theta_bounds D (Or.inr hr)).1
  have hh := hq.pos.le.trans ((hq.low i).trans (hq.high i))
  have hc := div_nonneg (constant_nn D hq i) D.size.le
  have hf : 0 ≤ q i - w := by linarith [hq.cap i, hq.pos, hq.low i]
  have hg := mul_le_mul_of_nonneg_left
    (show q j - q i ≤ B by linarith [hq.high j, hq.low i, hq.pos]) ht
  simp only [fee, used, decide_eq_true hn, if_true, mul_one]
  rcases le_total r (2+8*B/q₀) with hearly|hlate
  · have hθ : theta D r ≤ 4*r/(D.L*D.μ) := by
      rw [theta, if_neg hn]; exact min_le_right _ _
    have he : 4*r/(D.L*D.μ)*B ≤ constant D q₀ B/D.L := by
      unfold constant
      rw [div_mul_eq_mul_div, div_div, mul_comm D.μ D.L]
      exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hearly hh])
        (mul_pos D.size D.entry).le
    have h₁ := (mul_le_mul_of_nonneg_right hθ hh).trans he
    have h₂ := mul_le_mul_of_nonneg_right (factor_ge D (Or.inr hr))
      (show 0 ≤ q i - (w-constant D q₀ B/D.L) by linarith)
    linarith only [hg, h₁, h₂]
  · have h₁ : 8*B ≤ (r-2)*q₀ := by
      rw [← div_le_iff hq.pos]; linarith
    have h₂ := mul_le_mul_of_nonneg_left
      (show q₀ ≤ 2*(q i-w) by linarith [hq.low i, hq.cap i]) (sub_nonneg.mpr hr)
    have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) ht
    have h₄ := mul_nonneg (zero_le_one.trans (factor_ge D (Or.inr hr))) hc
    unfold factor at *
    linarith only [h₃, h₄, hg]

theorem continuation (h : Stage r) (hc : Compatible D r ξ R) {f g : A → ℝ}
    (hn : ∀ y, 0 ≤ g y)
    (hi : ∀ y, 0 < R.mass y → f y ≤ factor D (r+1) * g y) :
    (1-theta D r)*ξ.avg f ≤ factor D r * R.avg g := by
  unfold Law.avg
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro y _
  have hw := edge_weight h hc y
  have hx := mul_nonneg (sub_nonneg.mpr (theta_bounds D h).2) (ξ.nn y)
  rcases eq_or_lt_of_le (R.nn y) with he|hp
  · have he' : (1-theta D r)*ξ.mass y = 0 := by
      apply le_antisymm _ hx
      rw [← he, mul_zero] at hw
      linarith only [hw, mul_le_mul_of_nonneg_left (factor_ge D h.next) hx]
    rw [← mul_assoc, he', ← he]
    simp
  · linarith only [mul_le_mul_of_nonneg_left (hi y hp) hx,
      mul_le_mul_of_nonneg_right hw (hn y)]

namespace Plan

/-- The reader pays for every request, even after the simulator stops paying. -/
def requested (q : I → ℝ) (w : ℝ) (s : Bool) (r : ℝ) : Plan I A T → ℝ
  | .stop _ => 0
  | .coin c k => c.avg fun y => requested q w s r (k y)
  | .request i rows k => fee r (q i) w + (rows s).avg fun y => requested q w s (r+1) (k y)

theorem requested_nn (D : Scale) (hq : Rates q w q₀ B) (s : Bool) (r : ℝ)
    (t : Plan I A T) : 0 ≤ t.requested q (w-constant D q₀ B/D.L) s r := by
  induction t generalizing r with
  | stop => exact le_rfl
  | coin c k ih => rw [requested]; exact c.avg_nn fun y => ih y r
  | request i rows k ih =>
    rw [requested]
    exact add_nonneg (fee_lo D hq i r) ((rows s).avg_nn fun y => ih y _)

def active (D : Scale) (R : Revelation M) (q : I → ℝ) (w : ℝ) (s : Bool)
    (r : ℝ) (h : Stage r) (t : Plan I A T) :=
  (t.sim D R r h).cost M s q - w * (t.sim D R r h).extra M s (used r)

theorem active_request (D : Scale) (R : Revelation M) (q : I → ℝ) (w : ℝ) (s : Bool)
    (h : Stage r) (i : I) (rows : Bool → Law A) (k : A → Plan I A T) :
    (request i rows k).active D R q w s r h =
      theta D r * fee r (q R.index) w + (1-theta D r)*fee r (q i) w +
      (1-theta D r)*((M i).row s).avg (fun y => (k y).active D R q w s (r+1) h.next) := by
  have hu : used (r+1) = true := by
    unfold used
    exact decide_eq_true (by rcases h with h|h <;> linarith)
  unfold active
  rw [sim, draw_cost, draw_extra, chance_avg, chance_avg]
  simp only [if_true, Bool.false_eq_true, if_false, Policy.cost, Policy.extra, draw_cost,
    draw_extra, free_cost, free_extra, Law.const, fee, hu, Law.sub, Law.scale]
  ring

/-- A backward induction with the reciprocal of the survival bound. -/
theorem active_le (R : Revelation M) (hq : Rates q w q₀ B) (s : Bool)
    (h : Stage r) (t : Plan I A T) (hv : t.valid D M s r) :
    t.active D R q w s r h ≤
      factor D r * t.requested q (w-constant D q₀ B/D.L) s r := by
  induction t generalizing r with
  | stop => simp [active, sim, Policy.cost, Policy.extra, requested]
  | coin c k ih =>
    have hu := c.mono fun j => ih j h (hv j)
    simpa only [active, sim, Policy.cost, Policy.extra, requested, Law.sub, Law.scale] using hu
  | request i rows k ih =>
    rw [valid] at hv
    rw [active_request, requested, mul_add]
    exact add_le_add (opening D h hq i R.index)
      (continuation h hv.1 (fun j => (k j).requested_nn D hq s _)
        (fun j hj => ih j h.next (hv.2 j hj)))

/-- Equation (21), separately under each sign. -/
theorem simulation (R : Revelation M) (hq : Rates q w q₀ B) (s : Bool)
    (t : Plan I A T) (hv : t.valid D M s 1) :
    ((t.sim D R 1 Stage.one).recordLaw M s = t.law s) ∧
    (t.sim D R 1 Stage.one).bill M q w s ≤ t.requested q (w-constant D q₀ B/D.L) s 1 := by
  refine ⟨t.sim_law R Stage.one s hv, ?_⟩
  have hu := t.active_le R hq s Stage.one hv
  rw [show factor D 1 = 1 by simp [factor, theta], one_mul] at hu
  simpa only [active, Policy.bill, show used 1 = false by simp [used]] using hu

theorem requested_mono {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) (q : I → ℝ) (s : Bool)
    (r : ℝ) (t : Plan I A T) :
    t.requested q w₂ s r ≤ t.requested q w₁ s r := by
  induction t generalizing r with
  | stop => exact le_rfl
  | coin c k ih => rw [requested, requested]; exact c.mono fun j => ih j _
  | request i rows k ih =>
    rw [requested, requested]
    exact add_le_add (by unfold fee; split <;> linarith) ((rows s).mono fun j => ih j _)
end Plan

#print axioms PositiveShift.Tables.Plan.simulation

theorem shifted_rates {E : ℝ} (H : Bounds M p a d m U) (he : 0 < e) (he' : e ≤ E) :
    Rates (shift M p e) (omega a d m U e) (m*a) (U+E) := by
  refine ⟨mul_pos H.hm H.ha, ?_, ?_, omega_cap H he⟩
  · intro i
    have hv := H.variation i
    unfold shift V
    linarith only [mul_le_mul_of_nonneg_left hv H.hm.le, H.low i,
      mul_nonneg he.le (H.ha.le.trans hv)]
  · intro i
    have hv : (M i).variation ≤ 1 := by
      exact ((M i).fair.mono (M i).unit).trans (Law.const _ _).le
    have hn := H.ha.le.trans (H.variation i)
    unfold shift V
    linarith only [H.high i, mul_le_of_le_one_right (H.hm.le.trans H.hu) hv,
      mul_le_mul he' hv hn (he.le.trans he')]

/-- Either the sign or its opposite may be charged to a disagreement. -/
def direction (b : Bool) : ℝ := if b then 1 else -1

def miss (b : Bool) (u t : T) (v : ℝ) : ℝ := by
  classical
  exact if t = u then |v| - direction b * v else 0

theorem miss_nn (b : Bool) (u t : T) (v : ℝ) : 0 ≤ miss b u t v := by
  classical
  by_cases h : t = u
  · cases b <;> simp [miss, h, direction, sub_nonneg, le_abs_self]
    linarith [neg_le_abs v]
  · simp [miss, h]

theorem miss_slice (t : Policy I A T) (b : Bool) (u : T) :
    t.leaf M true origin (miss b u) =
    t.slice M true u abs - direction b * t.slice M true u id := by
  classical
  unfold Policy.slice
  rw [← Policy.leaf_scale, ← Policy.leaf_sub]
  apply congrArg (fun f => t.leaf M true origin f)
  funext a v
  by_cases h : a = u <;> simp [miss, h]

theorem draw_leaf (p : Law A) (k : A → Policy I Y T) (M : I → Item Y) (s : Bool)
    (x : Mean) (f : T → ℝ → ℝ) :
    (draw p k).leaf M s x f = p.avg fun y => (k y).leaf M s x f := by
  rw [draw, Policy.leaf]
  exact coded_avg p (fun y => (k y).leaf M s x f)

namespace Plan

/-- A sufficient condition on the reader alone. Freeze the reader's coins
before the first opening. In any contributing branch a name of each
posterior sign can end immediately at this same record. -/
def partialRecord (M : I → Item A) (u : T) : Plan I A T → Prop
  | .stop t => t ≠ u
  | .coin _ k => ∀ j, partialRecord M u (k j)
  | .request i rows k =>
    ∀ s, 0 < ((request i rows k).law s).mass u →
      ∀ b, ∃ y, direction b * (M i).z y < 0 ∧ k y = .stop u

theorem first_leaf (R : Revelation M) (D : Scale) (i : I) (rows : Bool → Law A)
    (k : A → Plan I A T) (f : T → ℝ → ℝ) :
    ((request i rows k).sim D R 1 Stage.one).leaf M true origin f =
      (M i).fair.avg (fun y =>
        ((k y).sim D R (1+1) Stage.one.next).leaf M true ((M i).reply true y) f) := by
  rw [sim, draw_leaf, chance_avg]
  simp only [theta, if_true, zero_mul, sub_zero, one_mul, Bool.false_eq_true, if_false,
    zero_add, Policy.leaf]
  apply sum_congr rfl
  intro y _
  have hu : (M i).after true origin y = (M i).reply true y := by
    apply Subtype.ext
    simp [Item.after, update, origin]
  simp only [Item.step, Item.tilt, hu]
  simp [origin]

theorem partial_miss (H : Bounds M p a d m U) {δ : ℝ} (hp : 0 < δ)
    (hh : ∀ i y, δ ≤ (M i).fair.mass y) (D : Scale) (R : Revelation M)
    (s b : Bool) (u : T) (t : Plan I A T) (hu : t.partialRecord M u) :
    2*d*δ*(t.law s).mass u ≤ (t.sim D R 1 Stage.one).leaf M true origin (miss b u) := by
  classical
  have hz := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) H.hd) hp
  induction t with
  | stop t =>
    rw [partialRecord] at hu
    simp [law, Law.point, sim, Policy.leaf, miss, hu, Ne.symm hu]
  | coin c k ih =>
    rw [law, sim, Policy.leaf]
    change 2*d*δ*c.avg (fun y => ((k y).law s).mass u) ≤ _
    rw [← Law.scale]
    exact c.mono fun j => ih j (hu j)
  | request i rows k _ =>
    let Q := (request i rows k).law s
    rcases eq_or_lt_of_le (Q.nn u) with he|hq
    · change 2*d*δ*Q.mass u ≤ _
      rw [← he, mul_zero]
      exact Policy.leaf_nonneg M true origin (miss_nn b u) _
    obtain ⟨y, hy, hk⟩ := hu s hq b
    have h1 : Q.mass u ≤ 1 := by
      rw [← Q.total]
      exact single_le_sum (fun j _ => Q.nn j) (mem_univ u)
    have h2 : 2*d ≤ miss b u u ((M i).reply true y).val := by
      have hd := H.names i y
      cases b
      · simp [direction] at hy
        simp [miss, Item.reply, Item.bias, direction, abs_of_pos hy] at hd ⊢
        linarith
      · simp [direction] at hy
        simp [miss, Item.reply, Item.bias, direction, abs_of_neg hy] at hd ⊢
        linarith
    rw [first_leaf]
    let F := fun j => ((k j).sim D R (1+1) Stage.one.next).leaf M true
      ((M i).reply true j) (miss b u)
    have hf (j : A) : 0 ≤ F j := Policy.leaf_nonneg M true _ (miss_nn b u) _
    have he : F y = miss b u u ((M i).reply true y).val := by
      simp only [F, hk, sim, Policy.leaf]
    calc
      _ ≤ 2*d*δ := mul_le_of_le_one_right hz.le h1
      _ ≤ (M i).fair.mass y * F y := by
        rw [he, mul_comm (2*d)]
        exact mul_le_mul (hh i y) h2 (by linarith [H.hd]) ((M i).fair.nn _)
      _ ≤ _ := single_le_sum (f := fun j => (M i).fair.mass j * F j)
        (fun j _ => mul_nonneg ((M i).fair.nn j) (hf j)) (mem_univ y)

def prob (s : Bool) (J : T → Bool) (t : Plan I A T) :=
  (t.law s).avg fun u => if J u then 1 else 0

/-- A uniform loss, actually per sign, without a conditional division. -/
theorem partial_loss (H : Bounds M p a d m U) {δ : ℝ} (hp : 0 < δ)
    (hh : ∀ i y, δ ≤ (M i).fair.mass y) (D : Scale) (R : Revelation M)
    (s : Bool) (J : T → Bool) (t : Plan I A T) (hj : ∀ u, J u → t.partialRecord M u) :
    2*d*δ*t.prob s J ≤ (t.sim D R 1 Stage.one).loss M := by
  rw [Policy.loss_sum M true, prob, Law.avg, mul_sum]
  apply sum_le_sum
  intro u _
  by_cases h : J u
  · simp only [h, if_true, mul_one]
    have hk (b : Bool) := t.partial_miss H hp hh D R s b u (hj u h)
    simp only [miss_slice] at hk
    rcases le_total 0 ((t.sim D R 1 Stage.one).slice M true u id) with he|he
    · rw [abs_of_nonneg he]
      simpa [direction] using hk true
    · rw [abs_of_nonpos he]
      simpa [direction] using hk false
  · simp only [h, if_false, mul_zero]
    exact sub_nonneg.mpr (Policy.slice_abs M true _ _)

def output (k : T → Law Y) (t : Plan I A T) (s : Bool) := (t.law s).mix k

/-- The maximizer here is that of the fresh simulation, before any discount.
There is no requirement to maximize the table bill at the same state. -/
theorem linear {P : Price} (cl : Closed P) (H : Bounds M (charges P M) a d m U)
    (he : 0 < e) (R : Revelation M)
    (hq : Rates (shift M (charges P M) e) (omega a d m U e) q₀ B)
    (t : Plan I A T) (hv : ∀ s, t.valid D M s 1) (k : T → Law Y) :
    ∃ s, Maximizes M (charges P M) (t.sim D R 1 Stage.one) s ∧
      P Y (t.output k) + e*tv (t.output k) + e*(t.sim D R 1 Stage.one).loss M ≤
        t.requested (shift M (charges P M) e) (omega a d m U e - constant D q₀ B/D.L) s 1 := by
  obtain ⟨s,hs⟩ := choose_state M (charges P M) (t.sim D R 1 Stage.one)
  have ho : (t.sim D R 1 Stage.one).output M k = t.output k := by
    funext b
    rw [Policy.output, t.sim_law R Stage.one b (hv b)]
    rfl
  have hb := fresh_at cl H he (t.sim D R 1 Stage.one) k hs
  rw [ho] at hb
  exact ⟨s,hs,hb.trans (t.simulation R hq s (hv s)).2⟩

/-- Equation (22) with loss coefficient 2*e*d*δ under the explicit
two-completion condition. The comparison counts actual table openings. -/
theorem absorbed {P : Price} (cl : Closed P) (H : Bounds M (charges P M) a d m U)
    (he : 0 < e) (R : Revelation M)
    (hq : Rates (shift M (charges P M) e) (omega a d m U e) q₀ B)
    (hL : 2 * constant D q₀ B / omega a d m U e ≤ D.L)
    {δ : ℝ} (hp : 0 < δ) (hh : ∀ i y, δ ≤ (M i).fair.mass y)
    (t : Plan I A T) (hv : ∀ s, t.valid D M s 1) (k : T → Law Y)
    (J : T → Bool) (hj : ∀ u, J u → t.partialRecord M u) :
    ∃ s, P Y (t.output k) + e*tv (t.output k) ≤
      t.requested (shift M (charges P M) e) (omega a d m U e / 2) s 1 -
      (2*e*d*δ)*t.prob s J := by
  obtain ⟨s,_,hb⟩ := t.linear cl H he R hq hv k
  have hc : constant D q₀ B / D.L ≤ omega a d m U e / 2 := by
    rw [div_le_iff D.size]
    linarith only [(div_le_iff (omega_pos H he)).mp hL]
  have hw : omega a d m U e / 2 ≤ omega a d m U e - constant D q₀ B / D.L := by
    linarith only [hc]
  have ht := hb.trans (t.requested_mono hw _ s 1)
  have hg := mul_le_mul_of_nonneg_left (t.partial_loss H hp hh D R s J hj) he.le
  exact ⟨s, by linarith only [ht, hg]⟩
end Plan
end Tables

#print axioms PositiveShift.Tables.Plan.linear
#print axioms PositiveShift.Tables.Plan.absorbed

/-! ## Failure at a neutral name

Variation is a closed price. A flagged erasure followed by revelation only
on erasure leaves no room to discount the second purchase. -/

theorem tv_gain (M : I → Item A) (s : Bool) (x : Mean) (t : Policy I A T) :
    t.full M s x - |x.val| ≤ (1+x.val)*t.cost M s (V M) := by
  induction t generalizing x with
  | stop => simp [Policy.full, Policy.leaf, Policy.cost]
  | coin c k ih =>
    have h := c.mono fun j => ih j x
    simpa only [Policy.full, Policy.leaf, Policy.cost, Law.sub, Law.const, Law.scale] using h
  | buy i k ih =>
    have h := ((M i).step s x).mono fun j => ih j ((M i).after s x j)
    simp only [Law.sub, Item.plus] at h
    have hv : 0 ≤ (M i).variation := Law.avg_nn _ fun _ => abs_nonneg _
    have hk := mul_le_mul_of_nonneg_right (neg_le_abs x.val) hv
    unfold Policy.full at *
    rw [Policy.leaf, Policy.cost]
    change _ ≤ (1+x.val)*((M i).variation + _)
    linarith only [h, hk, (M i).gain s x]

def variationPrice : Price := fun _ _ ρ => tv ρ

theorem charge_variation (M : I → Item A) : charges variationPrice M = V M := by
  funext i
  exact (M i).variation_eq true

theorem variation_closed : Closed variationPrice := by
  intro I A T Y _ _ _ M t k
  rw [charge_variation]
  apply le_trans _ (le_max_left _ _)
  have h := tv_gain M true origin t
  simp only [show origin.val = 0 from rfl, abs_zero, sub_zero, add_zero, one_mul] at h
  have hv : variationPrice Y (t.output M k) + t.loss M ≤ t.full M true origin :=
    t.deliver M true k
  linarith only [hv, h, t.loss_nn M]

namespace Erasure

/-- First coordinate is the success flag. The second reports the sign on
success and an independent fair bit otherwise. Item true always succeeds. -/
def menu (reveal : Bool) : Item (Bool × Bool) where
  fair := {
    mass := fun _ => 1/4
    nn := fun _ => by norm_num
    total := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool] }
  z y := if reveal || y.1 then (if y.2 then 1 else -1) else 0
  unit := by
    rintro ⟨b,c⟩
    cases reveal <;> cases b <;> cases c <;> norm_num
  centered := by cases reveal <;> norm_num [Law.avg, Fintype.sum_prod_type, Fintype.sum_bool]

def policy : Policy Bool (Bool × Bool) Bool :=
  .buy false fun y =>
    if y.1 then .stop y.2 else .buy true fun z => .stop z.2

theorem rate (i : Bool) : V menu i = if i then 1 else 1/2 := by
  cases i <;> norm_num [V, Item.variation, menu, Law.avg, Fintype.sum_prod_type, Fintype.sum_bool]

theorem rows (s u : Bool) :
    (policy.recordLaw menu s).mass u = if u = s then 1 else 0 := by
  cases s <;> cases u <;>
    norm_num [policy, Policy.recordLaw, Law.mix, Law.point, Law.avg, Item.row, Item.tilt,
      Item.bias, menu, Fintype.sum_prod_type, Fintype.sum_bool]

theorem out_tv : tv (policy.output menu Law.point) = 1 := by
  have h (s u : Bool) : (policy.output menu Law.point s).mass u = if u = s then 1 else 0 := by
    simp [Policy.output, Law.mix, Law.avg, Law.point, rows]
  norm_num [tv, Law.tv, Fintype.sum_bool, h]

theorem cost (s : Bool) : policy.cost menu s (V menu) = 1 := by
  cases s <;> norm_num [policy, Policy.cost, Law.avg, rate, Item.row, Item.tilt,
    Item.bias, menu, Fintype.sum_prod_type, Fintype.sum_bool]

theorem count (s : Bool) : policy.extra menu s false = 1/2 := by
  cases s <;> norm_num [policy, Policy.extra, Law.avg, Item.row, Item.tilt,
    Item.bias, menu, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Even dropping the entire J₀ term does not rescue (18). -/
theorem obstruction (e : ℝ) {w : ℝ} (hw : 0 < w) :
    Closed variationPrice ∧ (∀ i, 0 < charges variationPrice menu i) ∧
    (menu false).z (false,false) = 0 ∧
    ∀ s, policy.bill menu (shift menu (charges variationPrice menu) e) w s <
      variationPrice Bool (policy.output menu Law.point) + e*tv (policy.output menu Law.point) := by
  rw [charge_variation]
  refine ⟨variation_closed, ?_, rfl, ?_⟩
  · intro i
    rw [rate]
    split <;> norm_num
  · intro s
    unfold Policy.bill shift variationPrice
    rw [Policy.cost_shift, cost, count, out_tv]
    linarith
end Erasure

#print axioms PositiveShift.Erasure.obstruction


/-- A direct pathwise version of (20). No transition at or beyond the
last purchase is needed. The initial posterior may even be nonzero. -/
theorem pathwise (x z : ℕ → Mean) (n : ℕ)
    (h : ∀ j < n-1, d ≤ |(z j).val| ∧ 0 < 1 + (x j).val*(z j).val ∧
      x (j+1) = update (x j) (z j)) :
    d * ((n-1 : ℕ) : ℝ) ≤ 2 * ∑ j ∈ range n, |(x j).val| := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one] at h ⊢
    have ht (j : ℕ) (hj : j ∈ range n) : d ≤ |(x j).val| + |(x (j+1)).val| := by
      obtain ⟨hd,hp,he⟩ := h j (mem_range.mp hj)
      rw [he]
      exact hd.trans (edge _ _ hp)
    have hs := sum_le_sum ht
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
    have he := sum_range_succ (fun j => |(x j).val|) n
    have hf := sum_range_succ' (fun j => |(x j).val|) n
    linarith only [hs, he, hf, abs_nonneg (x n).val, abs_nonneg (x 0).val]

section FiniteMenu
variable [Fintype I] [Nonempty I] [Nonempty A]

/-- All menu bounds are attained, including those for asymmetric rows. -/
theorem menu_bounds (hp : ∀ i, 0 < p i) (hz : ∀ i y, (M i).z y ≠ 0) :
    ∃ a d m U, Bounds M p a d m U := by
  obtain ⟨⟨i₀,y₀⟩,_,hmin⟩ :=
    exists_min_image univ (fun t : I × A => |(M t.1).z t.2|) univ_nonempty
  have hd := abs_pos.mpr (hz i₀ y₀)
  have hd' : ∀ i y, |(M i₀).z y₀| ≤ |(M i).z y| :=
    fun i y => hmin (i,y) (mem_univ _)
  have hv (i : I) : 0 < V M i := by
    have h := (M i).fair.mono (hd' i)
    rw [Law.const] at h
    exact hd.trans_le h
  obtain ⟨i₁,_,ha⟩ := exists_min_image univ (V M) univ_nonempty
  obtain ⟨i₂,_,hl⟩ := exists_min_image univ (fun i => p i / V M i) univ_nonempty
  obtain ⟨i₃,_,hu⟩ := exists_max_image univ (fun i => p i / V M i) univ_nonempty
  exact ⟨V M i₁, |(M i₀).z y₀|, p i₂ / V M i₂, p i₃ / V M i₃,
    hv i₁, hd, div_pos (hp i₂) (hv i₂), hl i₃ (mem_univ _), hd',
    fun i => ha i (mem_univ _),
    fun i => (le_div_iff (hv i)).mp (hl i (mem_univ _)),
    fun i => (div_le_iff (hv i)).mp (hu i (mem_univ _))⟩

/-- One discount works simultaneously for all policies, record spaces and
readout alphabets, with no choice of bounds required from the caller. -/
theorem uniform_fresh {P : Price} (cl : Closed P) (hp : ∀ i, 0 < charges P M i)
    (hz : ∀ i y, (M i).z y ≠ 0) (he : 0 < e) :
    ∃ w : ℝ, 0 < w ∧ (∀ i, w ≤ shift M (charges P M) e i / 2) ∧
      ∀ (T Y : Type) [Fintype T] [Fintype Y] (t : Policy I A T) (k : T → Law Y),
      ∃ s, Maximizes M (charges P M) t s ∧
        P Y (t.output M k) + e*tv (t.output M k) + e*t.loss M ≤
          t.bill M (shift M (charges P M) e) w s := by
  obtain ⟨a,d,m,U,H⟩ := menu_bounds hp hz
  refine ⟨omega a d m U e, omega_pos H he, omega_cap H he, ?_⟩
  intro T Y _ _ t k
  exact (fresh cl H he t k).2.2
open Tables

/-- The table size threshold is uniform over all shifts in (0,E], all
finite reader trees and all finite output spaces. The input entry floor
μ is shared across the compatible tables. -/
theorem table_scale {P : Price} (cl : Closed P) (hp : ∀ i, 0 < charges P M i)
    (hz : ∀ i y, (M i).z y ≠ 0) (hf : ∀ i y, 0 < (M i).fair.mass y)
    (R : Revelation M) {μ E : ℝ} (hμ : 0 < μ) (hE : 0 < E) :
    ∃ c j K : ℝ, 0 < c ∧ 0 < j ∧ 0 < K ∧
      ∀ (e L : ℝ) (_ : 0 < e) (_ : e ≤ E) (hL : 0 < L) (_ : K/e ≤ L)
        (T Y : Type) [Fintype T] [Fintype Y] (t : Plan I A T)
        (_ : ∀ s, t.valid ⟨L,μ,hL,hμ⟩ M s 1) (k : T → Law Y)
        (J : T → Bool) (_ : ∀ u, J u → t.partialRecord M u),
      ∃ s, P Y (t.output k) + e*tv (t.output k) ≤
        t.requested (shift M (charges P M) e) (e*c) s 1 - (e*j)*t.prob s J := by
  obtain ⟨a,d,m,U,H⟩ := menu_bounds hp hz
  obtain ⟨⟨i₀,y₀⟩,_,hmin⟩ :=
    exists_min_image univ (fun z : I × A => (M z.1).fair.mass z.2) univ_nonempty
  let δ := (M i₀).fair.mass y₀
  have hδ : 0 < δ := hf _ _
  have hδ' : ∀ i y, δ ≤ (M i).fair.mass y := fun i y => hmin (i,y) (mem_univ _)
  let b := min (a/2) (m*a*d / (2*(m+U)))
  have hb : 0 < b := by simpa only [omega, one_mul] using omega_pos H zero_lt_one
  let C := 4*(U+E)*(2+8*(U+E)/(m*a))/μ
  have hB := add_pos (H.hm.trans_le H.hu) hE
  have hC : 0 < C := div_pos (mul_pos (mul_pos (by norm_num) hB)
      (add_pos (by norm_num) (div_pos (mul_pos (by norm_num) hB) (mul_pos H.hm H.ha)))) hμ
  refine ⟨b/2, 2*d*δ, 2*C/b, half_pos hb, mul_pos (mul_pos (by norm_num) H.hd) hδ,
    div_pos (mul_pos (by norm_num) hC) hb, ?_⟩
  intro e L he he' hL hK T Y _ _ t hv k J hj
  have hk : 2*constant ⟨L,μ,hL,hμ⟩ (m*a) (U+E) / omega a d m U e ≤ L := by
    rw [div_div, mul_comm b e] at hK
    exact hK
  obtain ⟨s,hs⟩ := t.absorbed cl H he R (shifted_rates H he he') hk hδ hδ' hv k J hj
  refine ⟨s, ?_⟩
  rw [show e*(b/2) = omega a d m U e / 2 from (mul_div_assoc e b 2).symm,
    show e*(2*d*δ) = 2*e*d*δ by ring]
  exact hs
end FiniteMenu

#print axioms PositiveShift.Item.gain
#print axioms PositiveShift.Policy.signed_gain
#print axioms PositiveShift.pathwise
#print axioms PositiveShift.uniform_fresh
#print axioms PositiveShift.Tables.shifted_rates
#print axioms PositiveShift.Tables.Plan.partial_loss
#print axioms PositiveShift.table_scale
end PositiveShift
