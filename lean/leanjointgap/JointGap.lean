import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two individually worthless cuts can be valuable together

A fixed positive text task, starting at equation (7) of the bundle derivation.
All decisions and terminal allocations range over the reals.
-/

namespace JointGap

noncomputable section

inductive Letter where
  | a | b | c

open Letter

abbrev Row := Letter → ℝ

def row (x y z : ℝ) : Row
  | a => x
  | b => y
  | c => z

def total (p : Row) : ℝ := p a + p b + p c

def scale (t : ℝ) (p : Row) : Row := fun i => t * p i

def NonnegRow (p : Row) : Prop := ∀ i, 0 ≤ p i

def PositiveLaw (p : Row) : Prop := (∀ i, 0 < p i) ∧ total p = 1

theorem total_scale (t : ℝ) (p : Row) : total (scale t p) = t * total p := by
  unfold total scale
  ring

theorem total_mono {p q : Row} (h : ∀ i, p i ≤ q i) : total p ≤ total q :=
  add_le_add (add_le_add (h a) (h b)) (h c)

/-- The common unread allocation has to fit under both input demands. -/
def Fits (s : ℝ) (p q w : Row) : Prop :=
  NonnegRow w ∧ total w ≤ s ∧ (∀ i, w i ≤ p i) ∧ (∀ i, w i ≤ q i)

def overlap (p q : Row) : Row := fun i => min (p i) (q i)

def terminal (s : ℝ) (p q : Row) : ℝ := min s (total (overlap p q))

theorem Fits.bound {s : ℝ} {p q w : Row} (h : Fits s p q w) :
    total w ≤ terminal s p q :=
  le_min h.2.1 (total_mono fun i => le_min (h.2.2.1 i) (h.2.2.2 i))

/-- Retain the entire overlap when it fits, otherwise thin it proportionally. -/
theorem terminal_attained {s : ℝ} {p q : Row}
    (hs : 0 ≤ s) (hp : NonnegRow p) (hq : NonnegRow q) :
    ∃ w, Fits s p q w ∧ total w = terminal s p q := by
  have hn : NonnegRow (overlap p q) := fun i => le_min (hp i) (hq i)
  have hl : ∀ i, overlap p q i ≤ p i := fun i => min_le_left _ _
  have hr : ∀ i, overlap p q i ≤ q i := fun i => min_le_right _ _
  rcases le_or_lt (total (overlap p q)) s with h | h
  · exact ⟨_, ⟨hn, h, hl, hr⟩, (min_eq_right h).symm⟩
  · have hd : 0 < total (overlap p q) := lt_of_le_of_lt hs h
    let t := s / total (overlap p q)
    have ht : 0 ≤ t := div_nonneg hs hd.le
    have h1 : t ≤ 1 := (div_le_one hd).mpr h.le
    have eq : total (scale t (overlap p q)) = s := by
      rw [total_scale]
      exact div_mul_cancel₀ _ hd.ne'
    have sub : ∀ i, scale t (overlap p q) i ≤ overlap p q i :=
      fun i => mul_le_of_le_one_left (hn i) h1
    exact ⟨_, ⟨fun i => mul_nonneg ht (hn i), eq.le, fun i => (sub i).trans (hl i),
      fun i => (sub i).trans (hr i)⟩, eq.trans (min_eq_left h.le).symm⟩

/-- Choosing either row at each letter gives a global affine upper bound. -/
theorem terminal_le_selection {s : ℝ} {p q w : Row}
    (h : ∀ i, w i = p i ∨ w i = q i) : terminal s p q ≤ total w := by
  refine (min_le_right _ _).trans (total_mono ?_)
  intro i
  rcases h i with l | r
  · rw [l]
    exact min_le_left _ _
  · rw [r]
    exact min_le_right _ _

/-! ## Input laws and independent channels -/

def q₁ := row (32/64) (31/64) (1/64)
def q₂ := row (16/64) (1/64) (47/64)
def uniform := row (1/3) (1/3) (1/3)

/-- The first block has weight p/2, the complementary block has weight 1-p/2. -/
def PositiveTask (p : ℝ) (q : Row) : Prop :=
  PositiveLaw q ∧ PositiveLaw uniform ∧
  (∀ i, 0 < scale (p/2) q i) ∧ (∀ i, 0 < scale (1-p/2) uniform i) ∧
  total (scale (p/2) q) + total (scale (1-p/2) uniform) = 1

theorem positive_targets : PositiveTask 1 q₁ ∧ PositiveTask (3/2) q₂ := by
  constructor <;> unfold PositiveTask PositiveLaw <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    (try intro i; cases i) <;> norm_num [total, scale, q₁, q₂, uniform, row]

/-- For each of the first two devices, a is shared, b is unread-only, c is read-only.
The argument is the read flag. -/
def dev₁ : Bool → Row
  | false => row (1/2) (1/2) 0
  | true => row (1/2) 0 (1/2)

def dev₂ : Bool → Row
  | false => row (2/9) (7/9) 0
  | true => row (2/3) 0 (1/3)

/-- The second argument chooses the high (true) or low (false) outcome. -/
def dev₃ (paid z : Bool) : ℝ :=
  if paid then (if z then 2/3 else 1/3) else 1/2

def support (x : Bool) : Letter := if x then a else b

def X (x : Bool) := dev₁ true (support x) / dev₁ false (support x)
def Y (y : Bool) := dev₂ true (support y) / dev₂ false (support y)
def Z (z : Bool) := dev₃ true z / dev₃ false z

theorem channels (flag : Bool) :
    (NonnegRow (dev₁ flag) ∧ total (dev₁ flag) = 1) ∧
    (NonnegRow (dev₂ flag) ∧ total (dev₂ flag) = 1) ∧
    (∀ z, 0 < dev₃ flag z) ∧ dev₃ flag true + dev₃ flag false = 1 := by
  cases flag <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    (try intro i; cases i) <;> norm_num [total, dev₁, dev₂, dev₃, row]

theorem unread_support :
    dev₁ false c = 0 ∧ dev₂ false c = 0 ∧
    ∀ x, 0 < dev₁ false (support x) ∧ 0 < dev₂ false (support x) := by
  refine ⟨rfl, rfl, ?_⟩
  intro x
  cases x <;> norm_num [support, dev₁, dev₂, row]

@[simp] theorem X_high : X true = 1 := by norm_num [X, dev₁, support, row]
@[simp] theorem X_zero : X false = 0 := by norm_num [X, dev₁, support, row]
@[simp] theorem Y_high : Y true = 3 := by norm_num [Y, dev₂, support, row]
@[simp] theorem Y_zero : Y false = 0 := by norm_num [Y, dev₂, support, row]
@[simp] theorem Z_high : Z true = 4/3 := by norm_num [Z, dev₃]
@[simp] theorem Z_low : Z false = 2/3 := by norm_num [Z, dev₃]

theorem ratios_nonneg (x y z : Bool) : 0 ≤ X x ∧ 0 ≤ Y y ∧ 0 ≤ Z z := by
  cases x <;> cases y <;> cases z <;> norm_num


abbrev Paths := Bool → Bool → Bool → ℝ

def avg (w f : Bool → ℝ) := w true * f true + w false * f false

def expect (f : Paths) : ℝ :=
  avg (fun x => dev₁ false (support x)) fun x =>
    avg (fun y => dev₂ false (support y)) fun y =>
      avg (dev₃ false) (f x y)

theorem avg_mono {w f g : Bool → ℝ} (hw : ∀ x, 0 ≤ w x) (h : ∀ x, f x ≤ g x) :
    avg w f ≤ avg w g :=
  add_le_add (mul_le_mul_of_nonneg_left (h true) (hw true))
    (mul_le_mul_of_nonneg_left (h false) (hw false))

theorem expect_mono {f g : Paths} (h : ∀ x y z, f x y z ≤ g x y z) :
    expect f ≤ expect g := by
  refine avg_mono (fun x => (unread_support.2.2 x).1.le) (fun x => ?_)
  refine avg_mono (fun y => (unread_support.2.2 y).2.le) (fun y => ?_)
  exact avg_mono (fun z => ((channels false).2.2.1 z).le) (h x y)

/-- Keep the exceptional pair separate from the other six paths. -/
def rest (f : Paths) : ℝ :=
  7/2 * (f true false true + f true false false) +
  (f false true true + f false true false) +
  7/2 * (f false false true + f false false false)

theorem expect_split (f : Paths) :
    18 * expect f = rest f + f true true false + f true true true := by
  norm_num [expect, avg, dev₁, dev₂, dev₃, support, row, rest]
  ring

/-! ## Policies and equation (7)

The first-block variables use normalized mass, v uses original probability.
The function domains enforce that neither decision sees a future observation.
-/

structure Policy where
  u : ℝ
  v : ℝ
  d₁ : Bool → ℝ
  d₂ : Bool → Bool → ℝ

structure Feasible (first second : Bool) (π : Policy) : Prop where
  u0 : 0 ≤ π.u
  u1 : π.u ≤ 1
  v0 : 0 ≤ π.v
  v1 : π.v ≤ 1/4
  d10 : ∀ x, 0 ≤ π.d₁ x
  d20 : ∀ x y, 0 ≤ π.d₂ x y
  budget : ∀ x y, π.d₁ x + π.d₂ x y ≤ π.u
  off₁ : first = false → ∀ x, π.d₁ x = 0
  off₂ : second = false → ∀ x y, π.d₂ x y = 0

variable {first second : Bool} {π : Policy}

/-- The read part at the root can supply the residual on both blocks for either input. -/
theorem Feasible.root (h : Feasible first second π) {p : ℝ} (hi : p = 1 ∨ p = 3/2) :
    0 ≤ π.u/2 + π.v ∧ π.u/2 + π.v ≤ 1 ∧
    0 ≤ p/2 - π.u/2 ∧ 0 ≤ (1-p/2) - π.v ∧
    (p/2 - π.u/2) + ((1-p/2) - π.v) = 1 - (π.u/2 + π.v) := by
  rcases hi with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [h.u0, h.u1, h.v0, h.v1]

def supply (π : Policy) (x y : Bool) := π.u - π.d₁ x - π.d₂ x y

def mass (π : Policy) (p : ℝ) (x y z : Bool) : ℝ :=
  X x * Y y * Z z * (p - π.u) +
    (supply π x y + Y y * Z z * π.d₁ x + Z z * π.d₂ x y)

theorem Feasible.supply_nonneg (h : Feasible first second π) (x y : Bool) :
    0 ≤ supply π x y := by
  unfold supply
  linarith only [h.budget x y]

theorem Feasible.supply_le (h : Feasible first second π) {p : ℝ} (hp : 1 ≤ p)
    (x y z : Bool) : supply π x y ≤ mass π p x y z := by
  obtain ⟨hx, hy, hz⟩ := ratios_nonneg x y z
  have hp' := sub_nonneg.mpr (h.u1.trans hp)
  unfold mass
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hx hy) hz) hp',
    mul_nonneg (mul_nonneg hy hz) (h.d10 x), mul_nonneg hz (h.d20 x y)]

def H (π : Policy) (x y z : Bool) :=
  terminal (supply π x y) (scale (mass π 1 x y z) q₁) (scale (mass π (3/2) x y z) q₂)

def value (π : Policy) := π.v + expect (H π) / 2

/-- Allocations before marginalizing any of the reports. -/
structure Allocation where
  main : Bool → Bool → Bool → Row
  other : Row

structure Realizes (π : Policy) (w : Allocation) : Prop where
  main : ∀ x y z, Fits (supply π x y)
    (scale (mass π 1 x y z) q₁) (scale (mass π (3/2) x y z) q₂) (w.main x y z)
  other : Fits π.v (scale (1/2) uniform) (scale (1/4) uniform) w.other

def survival (w : Allocation) :=
  total w.other + expect (fun x y z => total (w.main x y z)) / 2

theorem Realizes.bound {w : Allocation} (h : Realizes π w) : survival w ≤ value π := by
  have he : expect (fun x y z => total (w.main x y z)) ≤ expect (H π) :=
    expect_mono fun x y z => (h.main x y z).bound
  unfold survival value
  linarith only [he, h.other.2.1]

theorem Feasible.attained (h : Feasible first second π) :
    ∃ w, Realizes π w ∧ survival w = value π := by
  have every (x y z : Bool) :
      ∃ r, Fits (supply π x y)
        (scale (mass π 1 x y z) q₁) (scale (mass π (3/2) x y z) q₂) r ∧
        total r = H π x y z := by
    have hs := h.supply_nonneg x y
    exact terminal_attained hs
      (fun i => mul_nonneg (hs.trans (h.supply_le le_rfl x y z))
        (positive_targets.1.1.1 i).le)
      (fun i => mul_nonneg (hs.trans (h.supply_le (by norm_num : (1:ℝ) ≤ 3/2) x y z))
        (positive_targets.2.1.1 i).le)
  let m := fun x y z => Classical.choose (every x y z)
  have spec := fun x y z => Classical.choose_spec (every x y z)
  have unif := positive_targets.1.2.1
  have fits : Fits π.v (scale (1/2) uniform) (scale (1/4) uniform) (scale π.v uniform) := by
    refine ⟨fun i => mul_nonneg h.v0 (unif.1 i).le, ?_, ?_, ?_⟩
    · rw [total_scale, unif.2, mul_one]
    · exact fun i => mul_le_mul_of_nonneg_right (h.v1.trans (by norm_num)) (unif.1 i).le
    · exact fun i => mul_le_mul_of_nonneg_right h.v1 (unif.1 i).le
  have eq : (fun x y z => total (m x y z)) = H π :=
    funext fun x => funext fun y => funext fun z => (spec x y z).2
  refine ⟨⟨m, scale π.v uniform⟩, ⟨fun x y z => (spec x y z).1, fits⟩, ?_⟩
  change total (scale π.v uniform) + expect (fun x y z => total (m x y z)) / 2 = _
  rw [eq, total_scale, unif.2, mul_one]
  rfl


/-! ## Reducing the eight paths

Write m for the first input's mass. The second input's mass is m + t/2.
The two selections differ only on the first letter.
-/

def response (s m t : ℝ) :=
  terminal s (scale m q₁) (scale (m + t/2) q₂)

def leftPlane (m t : ℝ) := 9/32 * m + 17/128 * t
def rightPlane (m t : ℝ) := 17/32 * m + t/128

theorem response_left (s m t : ℝ) : response s m t ≤ leftPlane m t := by
  let w := row ((m + t/2) * (16/64)) ((m + t/2) * (1/64)) (m * (1/64))
  have eq : leftPlane m t = total w := by
    norm_num [leftPlane, total, w, row]
    ring
  rw [eq]
  apply terminal_le_selection
  intro i
  cases i
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem response_right (s m t : ℝ) : response s m t ≤ rightPlane m t := by
  let w := row (m * (32/64)) ((m + t/2) * (1/64)) (m * (1/64))
  have eq : rightPlane m t = total w := by
    norm_num [rightPlane, total, w, row]
    ring
  rw [eq]
  apply terminal_le_selection
  intro i
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- On this cone the second and third letters always select inputs two and one. -/
theorem response_formula {m t : ℝ} (s : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (htm : t ≤ 60*m) :
    response s m t = min s (min (leftPlane m t) (rightPlane m t)) := by
  unfold response terminal
  congr 1
  simp only [total, overlap, scale, q₁, q₂, row]
  rw [min_eq_right (show (m+t/2)*(1/64) ≤ m*(31/64) by linarith only [htm]),
    min_eq_left (show m*(1/64) ≤ (m+t/2)*(47/64) by linarith only [ht, hm])]
  unfold leftPlane rightPlane
  rcases le_total (m*(32/64)) ((m+t/2)*(16/64)) with h | h
  · rw [min_eq_left h, min_eq_right (by linarith only [h])]
    ring
  · rw [min_eq_right h, min_eq_left (by linarith only [h])]
    ring

theorem H_response (π : Policy) (x y z : Bool) :
    H π x y z = response (supply π x y) (mass π 1 x y z) (X x * Y y * Z z) := by
  have eq : mass π (3/2) x y z = mass π 1 x y z + X x * Y y * Z z / 2 := by
    unfold mass
    ring
  unfold H
  rw [eq]
  rfl

/-- The only two parameters affecting the pair with positive product. -/
def deficit (π : Policy) := 1 - π.u + π.d₁ true
def late (π : Policy) := π.d₂ true true

theorem H_low (π : Policy) :
    H π true true false =
      response (1 - deficit π - late π) (1 + deficit π - late π/3) 2 := by
  rw [H_response]
  simp only [mass, supply, deficit, late, X_high, Y_high, Z_low]
  congr 1 <;> ring

theorem H_high (π : Policy) :
    H π true true true =
      response (1 - deficit π - late π) (1 + 3 * deficit π + late π/3) 4 := by
  rw [H_response]
  simp only [mass, supply, deficit, late, X_high, Y_high, Z_high]
  congr 1 <;> ring

/-- At product zero the second read cancels upon averaging over the last device. -/
theorem rest_mass (π : Policy) :
    rest (mass π 1) = 9*π.u - 3*π.d₁ false + 7*(1-deficit π) := by
  simp only [rest, mass, supply, deficit, X_high, X_zero, Y_high, Y_zero, Z_high, Z_low]
  ring

theorem H_zero_bound (π : Policy) (x y z : Bool) (h : X x * Y y = 0) :
    H π x y z ≤ 9/32 * mass π 1 x y z := by
  rw [H_response, h, zero_mul]
  simpa only [leftPlane, mul_zero, add_zero] using
    (response_left (supply π x y) (mass π 1 x y z) 0)

theorem rest_bound (π : Policy) :
    rest (H π) ≤ 9/32 * (9*π.u - 3*π.d₁ false + 7*(1-deficit π)) := by
  rw [← rest_mass]
  have h₁ := H_zero_bound π true false
  have h₂ := H_zero_bound π false true
  have h₃ := H_zero_bound π false false
  unfold rest
  linarith only [h₁ true (by simp), h₁ false (by simp), h₂ true (by simp),
    h₂ false (by simp), h₃ true (by simp), h₃ false (by simp)]


/-! ## Three affine bounds and their intersection

Use units of 1/1152 of the original task. Moving the root deficits and
the first read on X = 0 to the left makes the remaining bounds planar.
-/

def base : ℝ := 935/2304

def adjustedGain (π : Policy) :=
  1152*(value π - base) + 1152*(1/4 - π.v) + 81*(1 - π.u) + 27*π.d₁ false

theorem gain_bound (π : Policy) :
    adjustedGain π ≤ -63 * deficit π +
      32*(H π true true false - 35/64) + 32*(H π true true true - 9/16) := by
  unfold adjustedGain value base
  linarith only [expect_split (H π), rest_bound π]

/-- The inequalities are simultaneous, even for policies outside the feasible region. -/
structure Envelope (g r b : ℝ) : Prop where
  left : g ≤ -3*r + 8*b/3
  right : g ≤ 5*r
  cap : g ≤ 14 - 86*r - 35*b

theorem envelope (π : Policy) : Envelope (adjustedGain π) (deficit π) (late π) := by
  have hg := gain_bound π
  rw [H_low, H_high] at hg
  let s := 1 - deficit π - late π
  let m := 1 + deficit π - late π/3
  let n := 1 + 3 * deficit π + late π/3
  have hl := response_left s m 2
  have hr := response_right s m 2
  have hh := response_right s n 4
  have hc : response s n 4 ≤ s := min_le_left _ _
  unfold leftPlane at hl
  unfold rightPlane at hr hh
  dsimp only [s, m, n] at hl hr hh hc
  constructor
  · linarith only [hg, hl, hh]
  · linarith only [hg, hr, hh]
  · linarith only [hg, hl, hc]

/-- Multipliers 105 and 8 cancel b. The resulting bound meets 5r at r = 1/14. -/
theorem Envelope.eliminate {g r b : ℝ} (h : Envelope g r b) :
    113*g ≤ 112 - 1003*r := by
  linarith only [h.left, h.cap]

theorem Envelope.bound {g r b : ℝ} (h : Envelope g r b) : g ≤ 5/14 := by
  linarith only [h.eliminate, h.right]

theorem Envelope.tight {g r b : ℝ} (h : Envelope g r b) (eq : 5/14 ≤ g) :
    r = 1/14 ∧ b = 3/14 := by
  have hr : r = 1/14 := by linarith only [h.eliminate, h.right, eq]
  exact ⟨hr, by linarith only [hr, h.left, h.cap, eq]⟩

theorem Feasible.first_bound (h : Feasible first false π) : value π ≤ base := by
  have h₁ := (envelope π).left
  unfold adjustedGain deficit late at h₁
  rw [h.off₂ rfl] at h₁
  linarith only [h₁, h.u1, h.v1, h.d10 false, h.d10 true]

theorem Feasible.second_bound (h : Feasible false second π) : value π ≤ base := by
  have h₂ := (envelope π).right
  unfold adjustedGain deficit at h₂
  rw [h.off₁ rfl true] at h₂
  linarith only [h₂, h.u1, h.v1, h.d10 false]

theorem Feasible.joint_bound (h : Feasible first second π) :
    value π ≤ base + 5/16128 := by
  have hb := (envelope π).bound
  unfold adjustedGain at hb
  linarith only [hb, h.u1, h.v1, h.d10 false]

/-- Only the listed coordinates are forced. The second reads off the positive
product prefix are deliberately left unspecified. -/
theorem Feasible.joint_necessary (h : Feasible first second π)
    (eq : base + 5/16128 ≤ value π) :
    π.u = 1 ∧ π.v = 1/4 ∧ π.d₁ false = 0 ∧ π.d₁ true = 1/14 ∧
      π.d₂ true true = 3/14 := by
  have hg : 5/14 ≤ adjustedGain π := by
    unfold adjustedGain
    linarith only [eq, h.u1, h.v1, h.d10 false]
  obtain ⟨hr, hb⟩ := (envelope π).tight hg
  have top := (envelope π).bound
  unfold adjustedGain at top
  unfold deficit at hr
  refine ⟨?_, ?_, ?_, ?_, hb⟩ <;> linarith only [eq, top, h.u1, h.v1, h.d10 false, hr]


/-! ## Attainment along a one-parameter family

The low-product path stays at the tie. The high-product path first runs out
of supply at δ = 1/14, well before the read budget runs out at δ = 1/4.
-/

def ray (δ : ℝ) : Policy where
  u := 1
  v := 1/4
  d₁ := fun x => if x then δ else 0
  d₂ := fun x y => if x && y then 3*δ else 0

theorem ray_feasible {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/4) :
    Feasible true true (ray δ) := by
  refine ⟨by norm_num [ray], le_rfl, by norm_num [ray], le_rfl, ?_, ?_, ?_,
    fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · intro x
    cases x <;> simp [ray, h0]
  · intro x y
    cases x <;> cases y <;> simp [ray]
    linarith only [h0]
  · intro x y
    cases x <;> cases y <;> simp [ray] <;> linarith only [h1]

theorem baseline_feasible (first second : Bool) : Feasible first second (ray 0) := by
  have h := ray_feasible (δ := 0) le_rfl (by norm_num)
  exact ⟨h.u0, h.u1, h.v0, h.v1, h.d10, h.d20, h.budget, by simp [ray], by simp [ray]⟩

theorem response_zero {s : ℝ} (hs : 0 ≤ s) : response s s 0 = 9/32*s := by
  rw [response_formula s hs le_rfl (by linarith only [hs])]
  unfold leftPlane rightPlane
  rw [min_eq_left (show 9/32*s + 17/128*0 ≤ 17/32*s + 0/128 by linarith only [hs]),
    min_eq_right (by linarith only [hs])]
  ring

theorem ray_zero {δ : ℝ} (h1 : δ ≤ 1/4) (x y z : Bool)
    (h : x = false ∨ y = false) :
    H (ray δ) x y z = 9/32 * mass (ray δ) 1 x y z := by
  rw [H_response]
  have h₀ : X x * Y y = 0 := by rcases h with rfl | rfl <;> simp
  have he : mass (ray δ) 1 x y z = supply (ray δ) x y := by
    rcases h with rfl | rfl <;> simp [mass, ray]
  rw [h₀, zero_mul, he]
  apply response_zero
  rcases h with rfl | rfl
  · norm_num [supply, ray]
  · cases x <;> norm_num [supply, ray]
    linarith only [h1]

theorem ray_rest {δ : ℝ} (h1 : δ ≤ 1/4) :
    rest (H (ray δ)) = 9/32 * (9 + 7*(1-δ)) := by
  have he : rest (H (ray δ)) = 9/32 * rest (mass (ray δ) 1) := by
    unfold rest
    rw [ray_zero h1 true false true (Or.inr rfl), ray_zero h1 true false false (Or.inr rfl),
      ray_zero h1 false true true (Or.inl rfl), ray_zero h1 false true false (Or.inl rfl),
      ray_zero h1 false false true (Or.inl rfl), ray_zero h1 false false false (Or.inl rfl)]
    ring
  rw [he, rest_mass]
  simp [deficit, ray]

theorem ray_low {δ : ℝ} (h1 : δ ≤ 1/14) :
    H (ray δ) true true false = 35/64 := by
  rw [H_low]
  simp [deficit, late, ray]
  rw [response_formula _ (by norm_num) (by norm_num) (by norm_num),
    show min (leftPlane 1 2) (rightPlane 1 2) = 35/64 by norm_num [leftPlane, rightPlane]]
  exact min_eq_right (by linarith only [h1])

theorem ray_high {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/14) :
    H (ray δ) true true true = 9/16 + 17/8*δ := by
  rw [H_high]
  simp [deficit, late, ray]
  rw [show 1 + 3*δ + δ = 1 + 4*δ by ring,
    response_formula _ (by linarith only [h0]) (by norm_num) (by linarith only [h0])]
  have hr : rightPlane (1+4*δ) 4 ≤ leftPlane (1+4*δ) 4 := by
    unfold leftPlane rightPlane
    linarith only [h1]
  rw [min_eq_right hr, min_eq_right (by unfold rightPlane; linarith only [h1])]
  unfold rightPlane
  ring

theorem ray_value {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/14) :
    value (ray δ) = base + 5/1152 * δ := by
  have he := expect_split (H (ray δ))
  rw [ray_rest (by linarith only [h1] : δ ≤ 1/4), ray_low h1, ray_high h0 h1] at he
  have hv : (ray δ).v = 1/4 := rfl
  unfold value base
  rw [hv]
  linarith only [he]


/-! ## Exact optima, including the terminal decisions -/

def achievable (first second : Bool) : Set ℝ :=
  {s | ∃ π w, Feasible first second π ∧ Realizes π w ∧ survival w = s}

def Witness (first second : Bool) (π : Policy) (s : ℝ) : Prop :=
  Feasible first second π ∧ ∃ w, Realizes π w ∧ survival w = s

theorem witness_of_value {s : ℝ} (h : Feasible first second π) (e : value π = s) :
    Witness first second π s := by
  obtain ⟨w, hw, eq⟩ := h.attained
  exact ⟨h, w, hw, eq.trans e⟩

theorem baseline_witness (first second : Bool) :
    Witness first second (ray 0) base := by
  apply witness_of_value (baseline_feasible _ _)
  rw [ray_value le_rfl (by norm_num), mul_zero, add_zero]

theorem paper_witness : Witness true true (ray (1/16)) (base + 5/18432) := by
  apply witness_of_value (ray_feasible (by norm_num) (by norm_num))
  rw [ray_value (by norm_num) (by norm_num)]
  ring

theorem optimal_witness : Witness true true (ray (1/14)) (base + 5/16128) := by
  apply witness_of_value (ray_feasible (by norm_num) (by norm_num))
  rw [ray_value (by norm_num) le_rfl]
  ring

theorem Witness.greatest {s : ℝ} (w : Witness first second π s)
    (upper : ∀ τ, Feasible first second τ → value τ ≤ s) :
    IsGreatest (achievable first second) s := by
  obtain ⟨hπ, a, ha, he⟩ := w
  refine ⟨⟨π, a, hπ, ha, he⟩, ?_⟩
  rintro _ ⟨τ, b, hτ, hb, rfl⟩
  exact hb.bound.trans (upper τ hτ)

/-- Both comparisons optimize the incoming reservations afresh. -/
theorem separation :
    IsGreatest (achievable false false) base ∧
    IsGreatest (achievable true false) base ∧
    IsGreatest (achievable false true) base ∧
    IsGreatest (achievable true true) (base + 5/16128) ∧
    base < base + 5/18432 ∧ base + 5/18432 < base + 5/16128 := by
  exact ⟨(baseline_witness _ _).greatest (fun _ h => h.first_bound),
    (baseline_witness _ _).greatest (fun _ h => h.first_bound),
    (baseline_witness _ _).greatest (fun _ h => h.second_bound),
    optimal_witness.greatest (fun _ h => h.joint_bound), by linarith, by linarith⟩

/-- One irreversible read costs one. -/
def prices (first second : Bool) : Set ℝ :=
  {p | ∃ s ∈ achievable first second, p = 1 - s}

theorem least_of_greatest {s p : ℝ} (h : IsGreatest (achievable first second) s)
    (eq : p = 1 - s) : IsLeast (prices first second) p := by
  refine ⟨⟨s, h.1, eq⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [eq]
  exact sub_le_sub_left (h.2 ht) 1

theorem read_prices :
    IsLeast (prices false false) (1369/2304) ∧
    IsLeast (prices true false) (1369/2304) ∧
    IsLeast (prices false true) (1369/2304) ∧
    IsLeast (prices true true) (4789/8064) ∧
    (1369:ℝ)/2304 - 4789/8064 = 5/16128 := by
  obtain ⟨h₀, h₁, h₂, h₁₂, _⟩ := separation
  exact ⟨least_of_greatest h₀ (by norm_num [base]), least_of_greatest h₁ (by norm_num [base]),
    least_of_greatest h₂ (by norm_num [base]), least_of_greatest h₁₂ (by norm_num [base]),
    by norm_num⟩

theorem exact_gains :
    value (ray (1/16)) - value (ray 0) = 5/18432 ∧
    value (ray (1/14)) - value (ray 0) = 5/16128 ∧
    value (ray (1/14)) - value (ray (1/16)) = 5/129024 := by
  rw [ray_value (δ := 1/16) (by norm_num) (by norm_num),
    ray_value (δ := 0) le_rfl (by norm_num), ray_value (δ := 1/14) (by norm_num) le_rfl]
  norm_num [base]

/-! ## What single-cut optimality actually forces -/

theorem first_necessary (h : Feasible true false π) (hv : base ≤ value π) :
    π.u = 1 ∧ π.v = 1/4 ∧ ∀ x, π.d₁ x = 0 := by
  have hl := (envelope π).left
  unfold adjustedGain deficit late at hl
  rw [h.off₂ rfl] at hl
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hl, hv, h.u1, h.v1, h.d10 false, h.d10 true]
  · linarith only [hl, hv, h.u1, h.v1, h.d10 false, h.d10 true]
  · intro x
    cases x <;> linarith only [hl, hv, h.u1, h.v1, h.d10 false, h.d10 true]

/-- Use the other low-path plane with the high-path supply bound.
This fourth combination is only needed to describe the second-cut optimizers. -/
theorem second_necessary (h : Feasible false true π) (hv : base ≤ value π) :
    π.u = 1 ∧ π.v = 1/4 ∧ late π ≤ 42/113 := by
  have hr := (envelope π).right
  have hc : adjustedGain π ≤ 14 - 78*deficit π - 113*late π/3 := by
    have hg := gain_bound π
    rw [H_low, H_high] at hg
    have low := response_right (1-deficit π-late π) (1+deficit π-late π/3) 2
    have high : response (1-deficit π-late π) (1+3*deficit π+late π/3) 4 ≤
        1-deficit π-late π := min_le_left _ _
    unfold rightPlane at low
    linarith only [hg, low, high]
  unfold adjustedGain deficit at hr hc
  rw [h.off₁ rfl true] at hr hc
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hr, hc, hv, h.u1, h.v1, h.d10 false]

def delay (b : ℝ) : Policy :=
  { ray 0 with d₂ := fun x y => if x && y then b else 0 }

theorem delay_witness {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 42/113) :
    Witness false true (delay b) base := by
  have hf : Feasible false true (delay b) := by
    have h := baseline_feasible false true
    refine ⟨h.u0, h.u1, h.v0, h.v1, h.d10, ?_, ?_, h.off₁, fun e => Bool.noConfusion e⟩
    · intro x y
      cases x <;> cases y <;> simp [delay, h0]
    · intro x y
      cases x <;> cases y <;> simp [delay, ray]
      linarith only [h1]
  apply witness_of_value hf
  have he := expect_split (H (delay b))
  have hr : rest (H (delay b)) = rest (H (ray 0)) := rfl
  have hd : deficit (delay b) = 0 := by simp [deficit, delay, ray]
  have hl : late (delay b) = b := rfl
  rw [hr, ray_rest (δ := 0) (by norm_num), H_low, H_high, hd, hl] at he
  have active (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) (htm : t ≤ 60*m)
      (hc : rightPlane m t ≤ leftPlane m t) (hs : rightPlane m t ≤ 1-0-b) :
      response (1-0-b) m t = rightPlane m t := by
    rw [response_formula _ hm ht htm, min_eq_right hc, min_eq_right hs]
  rw [active, active] at he
  · have hv : (delay b).v = 1/4 := rfl
    unfold value base
    rw [hv]
    unfold rightPlane at he
    linarith only [he]
  all_goals
    try simp only [rightPlane, leftPlane]
    linarith only [h0, h1]

/-- The projection of the entire set of second-cut optima onto the positive prefix. -/
theorem second_range (b : ℝ) :
    (∃ τ, Witness false true τ base ∧ late τ = b) ↔ 0 ≤ b ∧ b ≤ 42/113 := by
  constructor
  · rintro ⟨τ, ⟨hf, w, hw, he⟩, rfl⟩
    exact ⟨hf.d20 true true, (second_necessary hf (he ▸ hw.bound)).2.2⟩
  · rintro ⟨h0, h1⟩
    exact ⟨delay b, delay_witness h0 h1, rfl⟩

#print axioms positive_targets
#print axioms channels
#print axioms unread_support
#print axioms Feasible.root
#print axioms Feasible.supply_le
#print axioms Feasible.attained
#print axioms Feasible.first_bound
#print axioms Feasible.second_bound
#print axioms Feasible.joint_bound
#print axioms Feasible.joint_necessary
#print axioms ray_value
#print axioms baseline_witness
#print axioms paper_witness
#print axioms optimal_witness
#print axioms separation
#print axioms read_prices
#print axioms exact_gains
#print axioms first_necessary
#print axioms second_range

end
end JointGap
