import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# The sign of a finite-horizon choice

The gap is the cost of T minus the cost of S. A positive gap favors S.
The integer labels in the abstract test encode only a three-way partition.
-/

noncomputable section
namespace ChoiceJump

abbrev Op (X : Type*) := (X → ℝ) →ₗ[ℝ] (X → ℝ)

section Abstract

variable {X : Type*} (T S : Op X) (f : X → ℝ)

def bell (v : X → ℝ) : X → ℝ := fun x => min (T v x) (S v x)

def value : ℕ → X → ℝ
  | 0 => f
  | n + 1 => bell T S (value n)

def gap (v : X → ℝ) : X → ℝ := T v - S v
def plus (u : X → ℝ) : X → ℝ := fun x => max (u x) 0
def minus (u : X → ℝ) : X → ℝ := fun x => max (-u x) 0

theorem bell_sub_plus : bell T S f = T f - plus (gap T S f) := by
  funext x
  change min (T f x) (S f x) = T f x - max (T f x - S f x) 0
  rw [← min_sub_sub_left, sub_sub_cancel, sub_zero, min_comm]

theorem bell_sub_minus : bell T S f = S f - minus (gap T S f) := by
  funext x
  change min (T f x) (S f x) = S f x - max (-(T f x - S f x)) 0
  rw [neg_sub, ← min_sub_sub_left, sub_sub_cancel, sub_zero]

/-- Equation (1). Positivity is only needed for the subsequent sign test. -/
theorem gap_step (comm : Function.Commute T S) :
    gap T S (bell T S f) = S (plus (gap T S f)) - T (minus (gap T S f)) := by
  change T (bell T S f) - S (bell T S f) = _
  rw [congrArg T (bell_sub_minus T S f), congrArg S (bell_sub_plus T S f),
      map_sub, map_sub, comm f, sub_sub_sub_cancel_left]

theorem bell_mono (ht : Monotone T) (hs : Monotone S) :
    Monotone (bell T S) := by
  intro v w h x
  exact min_le_min (ht h x) (hs h x)

/-- A one-step comparison at the terminal loss rules out paying for an idle step. -/
theorem value_decreases (ht : Monotone T) (hs : Monotone S) (init : bell T S f ≤ f)
    (n : ℕ) : value T S f (n + 1) ≤ value T S f n := by
  induction n with
  | zero => exact init
  | succ n ih => exact bell_mono T S ht hs ih

variable (tag : X → ℤ)

/-- Two closed sides. At any neutral state both inequalities are required. -/
structure Signed (u : X → ℝ) : Prop where
  right : ∀ x, 0 ≤ tag x → 0 ≤ u x
  left : ∀ x, tag x ≤ 0 → u x ≤ 0

/-- The zero tests are operator formulations of support restrictions. -/
structure Barrier : Prop where
  comm : Function.Commute T S
  monoT : Monotone T
  monoS : Monotone S
  rightT : ∀ g : X → ℝ, (∀ y, 0 ≤ tag y → g y = 0) → ∀ x, 0 < tag x → T g x = 0
  leftS : ∀ g : X → ℝ, (∀ y, tag y ≤ 0 → g y = 0) → ∀ x, tag x < 0 → S g x = 0

variable {T S tag f}

theorem Signed.tie {u : X → ℝ} (h : Signed tag u) (x : X) (hx : tag x = 0) :
    u x = 0 := le_antisymm (h.left x hx.le) (h.right x hx.ge)

theorem Barrier.no_minus (b : Barrier T S tag) {u : X → ℝ} (h : Signed tag u)
    (x : X) (hx : 0 < tag x) : T (minus u) x = 0 :=
  b.rightT _ (fun y hy => max_eq_right (neg_nonpos.mpr (h.right y hy))) x hx

theorem Barrier.no_plus (b : Barrier T S tag) {u : X → ℝ} (h : Signed tag u)
    (x : X) (hx : tag x < 0) : S (plus u) x = 0 :=
  b.leftS _ (fun y hy => max_eq_right (h.left y hy)) x hx

theorem op_nonneg {A : Op X} (ha : Monotone A) {g : X → ℝ} (hg : ∀ y, 0 ≤ g y)
    (x : X) : 0 ≤ A g x := by
  have h : A 0 ≤ A g := ha hg
  rw [map_zero] at h
  exact h x

theorem Barrier.step (b : Barrier T S tag) (h : Signed tag (gap T S f))
    (tie : ∀ x, tag x = 0 → gap T S (bell T S f) x = 0) :
    Signed tag (gap T S (bell T S f)) := by
  constructor
  · intro x hx
    rcases hx.eq_or_lt with e | p
    · exact (tie x e.symm).ge
    rw [gap_step T S f b.comm, Pi.sub_apply, b.no_minus h x p, sub_zero]
    exact op_nonneg b.monoS (fun y => le_max_right _ _) x
  · intro x hx
    rcases hx.eq_or_lt with e | p
    · exact (tie x e).le
    rw [gap_step T S f b.comm, Pi.sub_apply, b.no_plus h x p]
    exact sub_nonpos.mpr (op_nonneg b.monoT (fun y => le_max_right _ _) x)

/-- With the two support restrictions, neutral balance is the exact remaining test. -/
theorem Barrier.sign_iff (b : Barrier T S tag) (init : Signed tag (gap T S f)) :
    (∀ n, Signed tag (gap T S (value T S f n))) ↔
      ∀ n x, tag x = 0 → gap T S (value T S f n) x = 0 := by
  constructor
  · exact fun h n => (h n).tie
  · intro hz n
    induction n with
    | zero => exact init
    | succ n ih => exact b.step ih (hz (n + 1))

/-- Restrict to the positive region, extending by zero outside it. -/
def cut (tag : X → ℤ) (u : X → ℝ) : X → ℝ :=
  fun x => if 0 < tag x then u x else 0

theorem Signed.plus_eq_cut {u : X → ℝ} (h : Signed tag u) : plus u = cut tag u := by
  funext x
  unfold cut plus
  split
  · next hx => exact max_eq_left (h.right x hx.le)
  · next hx => exact max_eq_right (h.left x (le_of_not_gt hx))

/-- The positive restriction evolves linearly under S killed on exit. -/
theorem killed_walk (b : Barrier T S tag)
    (h : ∀ n, Signed tag (gap T S (value T S f n))) (n : ℕ) :
    cut tag (gap T S (value T S f n)) =
      (fun u => cut tag (S u))^[n] (cut tag (gap T S f)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, value, gap_step T S _ b.comm,
        (h n).plus_eq_cut]
    funext x
    by_cases hx : 0 < tag x
    · simp only [cut, if_pos hx, Pi.sub_apply, b.no_minus (h n) x hx, sub_zero]
    · simp only [cut, if_neg hx]


/-- S breaks ties here. The signed test also permits T on the neutral set. -/
def choose (T S : Op X) (tag : X → ℤ) (v : X → ℝ) : X → ℝ :=
  fun x => if tag x < 0 then T v x else S v x

theorem Signed.choose_eq (h : Signed tag (gap T S f)) :
    choose T S tag f = bell T S f := by
  funext x
  unfold choose bell
  split
  · next hx => exact (min_eq_left (sub_nonpos.mp (h.left x hx.le))).symm
  · next hx => exact (min_eq_right (sub_nonneg.mp (h.right x (le_of_not_gt hx)))).symm

theorem stationary (h : ∀ n, Signed tag (gap T S (value T S f n))) (n : ℕ) :
    (choose T S tag)^[n] f = value T S f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact (h n).choose_eq

/-- A sufficient symmetry. Neither linearity nor involutivity of R is used. -/
structure Mirror (T S : Op X) (tag : X → ℤ) (R : (X → ℝ) → X → ℝ) : Prop where
  minimum : ∀ v w, R (fun x => min (v x) (w x)) = fun x => min (R v x) (R w x)
  swapT : ∀ v, R (T v) = S (R v)
  swapS : ∀ v, R (S v) = T (R v)
  neutral : ∀ v x, tag x = 0 → R v x = v x

variable {R : (X → ℝ) → X → ℝ}

theorem Mirror.fixed (m : Mirror T S tag R) (hf : R f = f) (n : ℕ) :
    R (value T S f n) = value T S f n := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [value]
    unfold bell
    rw [m.minimum, m.swapT, m.swapS, ih]
    exact funext fun x => min_comm _ _

theorem Mirror.tie (m : Mirror T S tag R) (hf : R f = f) (n : ℕ)
    (x : X) (hx : tag x = 0) : gap T S (value T S f n) x = 0 := by
  have e := m.neutral (T (value T S f n)) x hx
  rw [m.swapT, m.fixed hf] at e
  exact sub_eq_zero.mpr e.symm

theorem Barrier.signs (b : Barrier T S tag) (m : Mirror T S tag R)
    (hf : R f = f) (init : Signed tag (gap T S f)) :
    ∀ n, Signed tag (gap T S (value T S f n)) :=
  (b.sign_iff init).mpr (m.tie hf)

end Abstract

section Kernels

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- An unnormalized, finitely supported mixture of integer translations. -/
def kernel (w : Y → ℝ) (d : Y → ℤ) : Op ℤ where
  toFun v x := ∑ y, w y * v (x + d y)
  map_add' v u := by
    funext x
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => mul_left_comm _ _ _)

theorem kernel_apply (w : Y → ℝ) (d : Y → ℤ) (v : ℤ → ℝ) (x : ℤ) :
    kernel w d v x = ∑ y, w y * v (x + d y) := rfl

theorem kernel_mono {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) (d : Y → ℤ) :
    Monotone (kernel w d) := by
  intro v u h x
  rw [kernel_apply, kernel_apply]
  exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h _) (hw y))

theorem kernel_commute (w : Y → ℝ) (d : Y → ℤ) (a : Z → ℝ) (e : Z → ℤ) :
    Function.Commute (kernel w d) (kernel a e) := by
  intro v
  funext x
  simp only [kernel_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  rw [add_right_comm x, mul_left_comm]

end Kernels

/-- q/p = r^d, written without division. Common zero columns are harmless. -/
structure Channel (Y : Type*) [Fintype Y] where
  r : ℝ
  hr : 1 < r
  p : Y → ℝ
  q : Y → ℝ
  d : Y → ℤ
  hp : ∀ y, 0 ≤ p y
  hq : ∀ y, 0 ≤ q y
  normP : ∑ y, p y = 1
  normQ : ∑ y, q y = 1
  ratio : ∀ y, q y = p y * r ^ d y

namespace Channel
variable {Y : Type*} [Fintype Y] (C : Channel Y)

def T : Op ℤ := kernel C.q C.d
def S : Op ℤ := kernel C.p (fun y => - C.d y)
def Skip : Prop := ∀ y, -1 ≤ C.d y
def odds (x : ℤ) := C.r ^ (-x)
def loss (x : ℤ) := min (C.odds x) 1
def reflect (v : ℤ → ℝ) (x : ℤ) := C.odds x * v (-x)

theorem odds_pos (x : ℤ) : 0 < C.odds x := zpow_pos_of_pos (zero_lt_one.trans C.hr) _

theorem odds_zero : C.odds 0 = 1 := by simp [odds]

theorem T_apply (v : ℤ → ℝ) (x : ℤ) : C.T v x = ∑ y, C.q y * v (x + C.d y) := rfl

theorem S_apply (v : ℤ → ℝ) (x : ℤ) : C.S v x = ∑ y, C.p y * v (x - C.d y) := by
  simp only [S, kernel_apply, sub_eq_add_neg]

theorem monoT : Monotone C.T := kernel_mono C.hq _
theorem monoS : Monotone C.S := kernel_mono C.hp _
theorem commute : Function.Commute C.T C.S := kernel_commute _ _ _ _

theorem barrier (hd : C.Skip) : Barrier C.T C.S id where
  comm := C.commute
  monoT := C.monoT
  monoS := C.monoS
  rightT := by
    intro g hg x hx
    change 0 < x at hx
    rw [T_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hy := hd y
    rw [hg (x + C.d y) (show 0 ≤ x + C.d y by omega), mul_zero]
  leftS := by
    intro g hg x hx
    change x < 0 at hx
    rw [S_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hy := hd y
    rw [hg (x - C.d y) (show x - C.d y ≤ 0 by omega), mul_zero]

/-- The two changes of scale also identify the genuine branch weights. -/
theorem shiftS (x : ℤ) (y : Y) : C.p y * C.odds (x - C.d y) = C.odds x * C.q y := by
  unfold odds
  rw [show -(x - C.d y) = -x + C.d y by omega,
      zpow_add₀ (zero_lt_one.trans C.hr).ne', C.ratio y, mul_left_comm]

theorem shiftT (x : ℤ) (y : Y) : C.q y * C.odds (x + C.d y) = C.odds x * C.p y := by
  have h := C.shiftS (x + C.d y) y
  rw [add_sub_cancel_right] at h
  rw [mul_comm, ← h, mul_comm]

theorem mirror : Mirror C.T C.S id C.reflect where
  minimum := by
    intro v w
    funext x
    exact mul_min_of_nonneg _ _ (C.odds_pos x).le
  swapT := by
    intro v
    funext x
    simp only [reflect, T_apply, S_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← mul_assoc, C.shiftS, show -(x - C.d y) = -x + C.d y by omega]
  swapS := by
    intro v
    funext x
    simp only [reflect, T_apply, S_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← mul_assoc, C.shiftT, show -(x + C.d y) = -x - C.d y by omega]
  neutral := by
    intro v x hx
    change x = 0 at hx
    simp [hx, reflect, odds_zero]

theorem reflect_loss : C.reflect C.loss = C.loss := by
  funext x
  have h : C.odds x * C.odds (-x) = 1 := by
    unfold odds
    rw [← zpow_add₀ (zero_lt_one.trans C.hr).ne', neg_neg, show -x + x = 0 by omega, zpow_zero]
  unfold reflect loss
  rw [mul_min_of_nonneg _ _ (C.odds_pos x).le, h, mul_one, min_comm]

theorem T_odds (x : ℤ) : C.T C.odds x = C.odds x := by
  simp only [T_apply, shiftT, ← Finset.mul_sum, normP, mul_one]

theorem S_odds (x : ℤ) : C.S C.odds x = C.odds x := by
  simp only [S_apply, shiftS, ← Finset.mul_sum, normQ, mul_one]

theorem T_one (x : ℤ) : C.T (fun _ => 1) x = 1 := by
  simp only [T_apply, mul_one, normQ]

theorem S_one (x : ℤ) : C.S (fun _ => 1) x = 1 := by
  simp only [S_apply, mul_one, normP]

theorem T_loss_le (x : ℤ) : C.T C.loss x ≤ C.loss x := by
  have a : C.loss ≤ C.odds := fun _ => min_le_left _ _
  have b : C.loss ≤ fun _ => 1 := fun _ => min_le_right _ _
  exact le_min ((C.monoT a x).trans_eq (C.T_odds x)) ((C.monoT b x).trans_eq (C.T_one x))

theorem S_loss_le (x : ℤ) : C.S C.loss x ≤ C.loss x := by
  have a : C.loss ≤ C.odds := fun _ => min_le_left _ _
  have b : C.loss ≤ fun _ => 1 := fun _ => min_le_right _ _
  exact le_min ((C.monoS a x).trans_eq (C.S_odds x)) ((C.monoS b x).trans_eq (C.S_one x))

theorem loss_right {x : ℤ} (hx : 0 ≤ x) : C.loss x = C.odds x :=
  min_eq_left (zpow_le_one_of_nonpos C.hr.le (neg_nonpos.mpr hx))

theorem loss_left {x : ℤ} (hx : x ≤ 0) : C.loss x = 1 :=
  min_eq_right (one_le_zpow_of_nonneg C.hr.le (neg_nonneg.mpr hx))

theorem T_exact {x : ℤ} (hx : 0 ≤ x) (safe : ∀ y, 0 ≤ x + C.d y) :
    C.T C.loss x = C.loss x := by
  rw [C.loss_right hx]
  refine Eq.trans ?_ (C.T_odds x)
  rw [T_apply, T_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [C.loss_right (safe y)]

theorem S_exact {x : ℤ} (hx : x ≤ 0) (safe : ∀ y, x - C.d y ≤ 0) :
    C.S C.loss x = C.loss x := by
  rw [C.loss_left hx]
  refine Eq.trans ?_ (C.S_one x)
  rw [S_apply, S_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [C.loss_left (safe y)]

theorem initial (hd : C.Skip) : Signed id (gap C.T C.S C.loss) := by
  have hz : gap C.T C.S C.loss 0 = 0 := C.mirror.tie C.reflect_loss 0 0 rfl
  constructor
  · intro x hx
    change 0 ≤ x at hx
    rcases hx.eq_or_lt with e | p
    · exact e ▸ hz.ge
    have safe (y : Y) : 0 ≤ x + C.d y := by have := hd y; omega
    exact sub_nonneg.mpr ((C.S_loss_le x).trans_eq (C.T_exact hx safe).symm)
  · intro x hx
    change x ≤ 0 at hx
    rcases hx.eq_or_lt with e | p
    · exact e.symm ▸ hz.le
    have safe (y : Y) : x - C.d y ≤ 0 := by have := hd y; omega
    exact sub_nonpos.mpr ((C.T_loss_le x).trans_eq (C.S_exact hx safe).symm)

abbrev V := value C.T C.S C.loss

theorem decreasing (n : ℕ) : C.V (n + 1) ≤ C.V n :=
  value_decreases C.T C.S C.loss C.monoT C.monoS
    (fun x => (min_le_left _ _).trans (C.T_loss_le x)) n

theorem signs (hd : C.Skip) : ∀ n, Signed id (gap C.T C.S (C.V n)) :=
  (C.barrier hd).signs C.mirror C.reflect_loss (C.initial hd)

theorem optimal_T (hd : C.Skip) (n : ℕ) {x : ℤ} (hx : x ≤ 0) :
    C.V (n + 1) x = C.T (C.V n) x :=
  min_eq_left (sub_nonpos.mp ((C.signs hd n).left x hx))

theorem optimal_S (hd : C.Skip) (n : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    C.V (n + 1) x = C.S (C.V n) x :=
  min_eq_right (sub_nonneg.mp ((C.signs hd n).right x hx))

theorem tie (n : ℕ) : C.T (C.V n) 0 = C.S (C.V n) 0 :=
  sub_eq_zero.mp (C.mirror.tie C.reflect_loss n 0 rfl)

theorem policy_value (hd : C.Skip) (n : ℕ) :
    (choose C.T C.S id)^[n] C.loss = C.V n :=
  stationary (C.signs hd) n

theorem positive_walk (hd : C.Skip) (n : ℕ) :
    cut id (gap C.T C.S (C.V n)) =
      (fun u => cut id (C.S u))^[n] (cut id (gap C.T C.S C.loss)) :=
  killed_walk (C.barrier hd) (C.signs hd) n

end Channel

/-! ## Operational interpretation

A code is a full decision tree. Each internal node specifies both message
inputs, including equal ones. Every output has its own continuation.
A leaf decides whether to announce the first message.
-/

inductive Input where
  | P | Q

universe u

inductive Code (Y : Type u) : ℕ → Type u where
  | leaf (first : Bool) : Code Y 0
  | node {n : ℕ} (i j : Input) (k : Y → Code Y n) : Code Y (n + 1)

namespace Channel

variable {Y : Type*} [Fintype Y] (C : Channel Y)

def row : Input → Y → ℝ
  | .P => C.p
  | .Q => C.q

theorem row_nonneg (i : Input) (y : Y) : 0 ≤ C.row i y := by
  cases i
  · exact C.hp y
  · exact C.hq y

theorem row_sum (i : Input) : ∑ y, C.row i y = 1 := by
  cases i
  · exact C.normP
  · exact C.normQ

/-- Total mass of the wrong decisions, using the two actual input rows.
No minimization or log-odds recursion occurs in this definition. -/
def risk : {n : ℕ} → Code Y n → ℝ → ℝ → ℝ
  | _, .leaf first, a, b => if first then b else a
  | _, .node i j k, a, b => ∑ y, risk (k y) (a * C.row i y) (b * C.row j y)

variable {n : ℕ}

theorem mix (c : Code Y n) (s t a b a' b' : ℝ) :
    C.risk c (s * a + t * a') (s * b + t * b') =
      s * C.risk c a b + t * C.risk c a' b' := by
  induction c generalizing a b a' b' with
  | leaf first => cases first <;> rfl
  | node i j k ih =>
    simp only [risk, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [add_mul, mul_assoc]
    exact ih y _ _ _ _

theorem scale (c : Code Y n) (s a b : ℝ) :
    C.risk c (s * a) (s * b) = s * C.risk c a b := by
  simpa only [zero_mul, add_zero] using C.mix c s 0 a b 0 0

def cost (c : Code Y n) (x : ℤ) := C.risk c (C.odds x) 1

def jump : Input → Input → Y → ℤ
  | .P, .Q, y => C.d y
  | .Q, .P, y => - C.d y
  | _, _, _ => 0

theorem weight (i j : Input) (x : ℤ) (y : Y) :
    C.odds x * C.row i y = C.row j y * C.odds (x + C.jump i j y) := by
  cases i <;> cases j
  · simp only [jump, add_zero, mul_comm]
  · exact (C.shiftT x y).symm
  · simpa only [sub_eq_add_neg] using (C.shiftS x y).symm
  · simp only [jump, add_zero, mul_comm]

theorem cost_node (i j : Input) (k : Y → Code Y n) (x : ℤ) :
    C.cost (.node i j k) x =
      ∑ y, C.row j y * C.cost (k y) (x + C.jump i j y) := by
  unfold cost
  rw [risk]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [C.weight i j x y, ← C.scale, mul_one, one_mul]

theorem idle (i : Input) (v : ℤ → ℝ) (x : ℤ) :
    (∑ y, C.row i y * v (x + C.jump i i y)) = v x := by
  have h : ∀ y, C.jump i i y = 0 := by cases i <;> intro y <;> rfl
  simp only [h, add_zero, ← Finset.sum_mul, row_sum, one_mul]

/-- Including both equal-input actions cannot improve the Bellman step. -/
theorem lower_step (i j : Input) (n : ℕ) (x : ℤ) :
    C.V (n + 1) x ≤ ∑ y, C.row j y * C.V n (x + C.jump i j y) := by
  cases i <;> cases j
  · rw [C.idle]
    exact C.decreasing n x
  · exact min_le_left (C.T (C.V n) x) (C.S (C.V n) x)
  · change C.V (n + 1) x ≤ ∑ y, C.p y * C.V n (x + -C.d y)
    simp only [← sub_eq_add_neg, ← S_apply]
    exact min_le_right _ _
  · rw [C.idle]
    exact C.decreasing n x

/-- A lower bound for every deterministic code, even without the jump bound. -/
theorem lower (c : Code Y n) (x : ℤ) : C.V n x ≤ C.cost c x := by
  induction c generalizing x with
  | leaf first =>
    cases first
    · exact min_le_left (C.odds x) 1
    · exact min_le_right (C.odds x) 1
  | @node n i j k ih =>
    rw [cost_node]
    exact (C.lower_step i j n x).trans (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (ih y _) (C.row_nonneg j y))

/-- The Bellman minimum is attainable even for channels that jump across zero. -/
theorem attainable (n : ℕ) (x : ℤ) : ∃ c : Code Y n, C.cost c x = C.V n x := by
  induction n generalizing x with
  | zero =>
    rcases min_choice (C.odds x) 1 with h | h
    · exact ⟨.leaf false, h.symm⟩
    · exact ⟨.leaf true, h.symm⟩
  | succ n ih =>
    let k (z : ℤ) := Classical.choose (ih z)
    have hk (z : ℤ) : C.cost (k z) z = C.V n z := Classical.choose_spec (ih z)
    rcases min_choice (C.T (C.V n) x) (C.S (C.V n) x) with h | h
    · refine ⟨.node .P .Q (fun y => k (x + C.d y)), Eq.trans ?_ h.symm⟩
      rw [cost_node, T_apply]
      simp only [jump, row, hk]
    · refine ⟨.node .Q .P (fun y => k (x - C.d y)), Eq.trans ?_ h.symm⟩
      rw [cost_node, S_apply]
      simp only [jump, row, ← sub_eq_add_neg, hk]

/-- A strict loss at one positive-weight child cannot disappear at the root. -/
theorem strict_child (i j : Input) (k : Y → Code Y n) (x : ℤ)
    (y : Y) (hy : 0 < C.row j y)
    (h : C.V n (x + C.jump i j y) < C.cost (k y) (x + C.jump i j y)) :
    C.V (n + 1) x < C.cost (.node i j k) x := by
  rw [cost_node]
  refine lt_of_le_of_lt (C.lower_step i j n x) (Finset.sum_lt_sum ?_ ?_)
  · exact fun z _ => mul_le_mul_of_nonneg_left (C.lower (k z) _) (C.row_nonneg j z)
  · exact ⟨y, Finset.mem_univ _, mul_lt_mul_of_pos_left h hy⟩

/-- One tree for each closed cell [x,x+1]. At its left endpoint a tie
chooses S. At its right endpoint a tie chooses T. -/
def policy : (n : ℕ) → ℤ → Code Y n
  | 0, x => .leaf (decide (x < 0))
  | n + 1, x =>
    if x < 0 then .node .P .Q (fun y => policy n (x + C.d y))
    else .node .Q .P (fun y => policy n (x - C.d y))

/-- The same tree attains both ends of each cell. -/
theorem endpoints (hd : C.Skip) (n : ℕ) (x z : ℤ) (lo : x ≤ z) (hi : z ≤ x + 1) :
    C.cost (C.policy n x) z = C.V n z := by
  induction n generalizing x z with
  | zero =>
    change (if decide (x < 0) then (1 : ℝ) else C.odds z) = C.loss z
    by_cases h : x < 0
    · simp [h, C.loss_left (show z ≤ 0 by omega)]
    · simp [h, C.loss_right (show 0 ≤ z by omega)]
  | succ n ih =>
    rw [policy]
    split
    · next hx =>
      rw [cost_node, C.optimal_T hd n (show z ≤ 0 by omega), T_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      change C.q y * C.cost (C.policy n (x + C.d y)) (z + C.d y) = _
      rw [ih (x + C.d y) (z + C.d y) (by omega) (by omega)]
    · next hx =>
      rw [cost_node, C.optimal_S hd n (show 0 ≤ z by omega), S_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      change C.p y * C.cost (C.policy n (x - C.d y)) (z + -C.d y) = _
      rw [← sub_eq_add_neg, ih (x - C.d y) (z - C.d y) (by omega) (by omega)]

theorem minimum_cost (n : ℕ) (x : ℤ) :
    IsLeast {v | ∃ c : Code Y n, C.cost c x = v} (C.V n x) := by
  constructor
  · exact C.attainable n x
  · rintro v ⟨c, rfl⟩
    exact C.lower c x

theorem fair (hd : C.Skip) (n : ℕ) :
    IsLeast {v | ∃ c : Code Y n, C.risk c (1/2) (1/2) = v} ((1/2) * C.V n 0) := by
  have h (c : Code Y n) : C.risk c (1/2) (1/2) = (1/2) * C.cost c 0 := by
    simpa only [cost, odds_zero, mul_one] using C.scale c (1/2) (C.odds 0) 1
  constructor
  · refine ⟨C.policy n 0, ?_⟩
    rw [h, C.endpoints hd n 0 0 le_rfl (by omega)]
  · rintro v ⟨c, rfl⟩
    rw [h]
    exact mul_le_mul_of_nonneg_left (C.lower c 0) (div_nonneg zero_le_one zero_le_two)

/-! ## Arbitrary positive starting weights

Work in the cone spanned by the adjacent odds vectors. The interpolation
identity holds for each tree separately, before optimizing. -/

def InCell (x : ℤ) (a b : ℝ) : Prop :=
  C.odds (x + 1) * b ≤ a ∧ a ≤ C.odds x * b

theorem exists_cell {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ x, C.InCell x a b := by
  obtain ⟨m, h₁, h₂⟩ := exists_mem_Ico_zpow (div_pos ha hb) C.hr
  refine ⟨-(m + 1), ?_⟩
  unfold InCell odds
  rw [show -(-(m + 1) + 1) = m by omega, neg_neg]
  exact ⟨(le_div_iff hb).mp h₁, (div_le_iff hb).mp h₂.le⟩

/-- Even a zero-probability column takes the weights into the closed next cone. -/
theorem next_cell (i j : Input) (y : Y) {x : ℤ} {a b : ℝ} (h : C.InCell x a b) :
    C.InCell (x + C.jump i j y) (a * C.row i y) (b * C.row j y) := by
  have e (z : ℤ) :
      C.odds (z + C.jump i j y) * (b * C.row j y) = (C.odds z * b) * C.row i y := by
    rw [mul_comm b, ← mul_assoc, mul_comm (C.odds _), ← C.weight, mul_right_comm]
  unfold InCell
  rw [add_right_comm x, e, e]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (C.row_nonneg i y),
         mul_le_mul_of_nonneg_right h.2 (C.row_nonneg i y)⟩

theorem cell_side {x : ℤ} {a b : ℝ} (h : C.InCell x a b) (hb : 0 ≤ b) :
    (x < 0 → b ≤ a) ∧ (0 ≤ x → a ≤ b) := by
  constructor
  · intro hx
    have hu : 1 ≤ C.odds (x + 1) := one_le_zpow_of_nonneg C.hr.le (by omega)
    exact (le_mul_of_one_le_left hb hu).trans h.1
  · intro hx
    have hu : C.odds x ≤ 1 := zpow_le_one_of_nonpos C.hr.le (neg_nonpos.mpr hx)
    exact h.2.trans (mul_le_of_le_one_left hb hu)

theorem split_cost (c : Code Y n) (x : ℤ) (a b : ℝ) :
    (C.odds x - C.odds (x + 1)) * C.risk c a b =
      (a - C.odds (x + 1) * b) * C.cost c x + (C.odds x * b - a) * C.cost c (x + 1) := by
  unfold cost
  rw [← C.mix, ← C.scale]
  congr 1
  · rw [sub_mul, sub_mul, sub_mul, mul_comm a, mul_comm a,
        mul_right_comm (C.odds (x + 1)) b, mul_comm (C.odds (x + 1)) (C.odds x),
        mul_right_comm (C.odds x) b, sub_add_sub_cancel]
  · rw [mul_one, mul_one, add_comm (a - _), sub_add_sub_cancel, sub_mul]

theorem cell_optimal (hd : C.Skip) (c : Code Y n) {x : ℤ} {a b : ℝ}
    (h : C.InCell x a b) : C.risk (C.policy n x) a b ≤ C.risk c a b := by
  have hpos : 0 < C.odds x - C.odds (x + 1) :=
    sub_pos.mpr (zpow_strictMono C.hr (show -(x + 1) < -x by omega))
  apply le_of_mul_le_mul_left _ hpos
  rw [C.split_cost _ x, C.split_cost c x,
      C.endpoints hd n x x le_rfl (by omega),
      C.endpoints hd n x (x + 1) (by omega) le_rfl]
  exact add_le_add (mul_le_mul_of_nonneg_left (C.lower c x) (sub_nonneg.mpr h.1))
    (mul_le_mul_of_nonneg_left (C.lower c (x + 1)) (sub_nonneg.mpr h.2))

/-- One initial cell works simultaneously for every deadline and competitor. -/
theorem all_priors (hd : C.Skip) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ x, C.InCell x a b ∧
      ∀ n (c : Code Y n), C.risk (C.policy n x) a b ≤ C.risk c a b := by
  obtain ⟨x, hx⟩ := C.exists_cell ha hb
  exact ⟨x, hx, fun _ c => C.cell_optimal hd c hx⟩

/-- A finite lottery independent of the message cannot improve the chosen tree. -/
theorem lottery {I : Type*} [Fintype I] (hd : C.Skip) {x : ℤ} {a b : ℝ} (h : C.InCell x a b)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (c : I → Code Y n) :
    C.risk (C.policy n x) a b ≤ ∑ i, w i * C.risk (c i) a b := by
  calc
    _ = ∑ i, w i * C.risk (C.policy n x) a b := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (C.cell_optimal hd (c i) h) (hw i)

end Channel

/-! ## Two boundary checks -/

namespace Boundary

/-- Two deterministic shifts. Only the neutral balance condition is missing. -/
def move (d : ℤ) : Op ℤ := kernel (fun _ : Unit => 1) (fun _ => d)

theorem move_apply (d : ℤ) (v : ℤ → ℝ) (x : ℤ) : move d v x = v (x + d) := by
  simp only [move, kernel_apply, Fintype.sum_unique, one_mul]

def bump (x : ℤ) : ℝ := if x = 0 ∨ x = 1 then 1 else 0

theorem lost_tie :
    Barrier (move 0) (move 1) id ∧ Signed id (gap (move 0) (move 1) bump) ∧
      gap (move 0) (move 1) (bell (move 0) (move 1) bump) 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨kernel_commute _ _ _ _, kernel_mono (fun _ => zero_le_one) _,
           kernel_mono (fun _ => zero_le_one) _, ?_, ?_⟩
    · intro g hg x hx
      rw [move_apply, add_zero]
      exact hg x hx.le
    · intro g hg x hx
      change x < 0 at hx
      rw [move_apply]
      exact hg _ (show x + 1 ≤ 0 by omega)
  · constructor <;> intro x hx <;>
      simp only [id_eq, gap, Pi.sub_apply, move_apply, bump] at * <;>
      split_ifs <;> first | norm_num <;> done | omega
  · norm_num [gap, bell, move_apply, bump, min_def]

/-- The common lattice example from greedy/proof.md, with odds 2^(-x). -/
def crossing : Channel Bool where
  r := 2
  hr := by norm_num
  p y := if y then 28/31 else 3/31
  q y := if y then 7/31 else 24/31
  d y := if y then -2 else 3
  hp := by intro y; cases y <;> norm_num
  hq := by intro y; cases y <;> norm_num
  normP := by norm_num [Fintype.sum_bool]
  normQ := by norm_num [Fintype.sum_bool]
  ratio := by intro y; cases y <;> norm_num

theorem across : ¬ crossing.Skip := by
  intro h
  have hh := h true
  norm_num [crossing] at hh

/-- The counterexample passes the initial sign test at every integer. -/
theorem starts_signed : Signed id (gap crossing.T crossing.S crossing.loss) := by
  have hz : gap crossing.T crossing.S crossing.loss 0 = 0 :=
    crossing.mirror.tie crossing.reflect_loss 0 0 rfl
  have hd (y : Bool) : -2 ≤ crossing.d y := by cases y <;> norm_num [crossing]
  constructor
  · intro x hx
    change 0 ≤ x at hx
    by_cases h : 2 ≤ x
    · have safe (y : Bool) : 0 ≤ x + crossing.d y := by have := hd y; omega
      exact sub_nonneg.mpr ((crossing.S_loss_le x).trans_eq (crossing.T_exact hx safe).symm)
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · exact hz.ge
    · norm_num [gap, Channel.T_apply, Channel.S_apply, Fintype.sum_bool,
        Channel.loss, Channel.odds, crossing, min_def]
  · intro x hx
    change x ≤ 0 at hx
    by_cases h : x ≤ -2
    · have safe (y : Bool) : x - crossing.d y ≤ 0 := by have := hd y; omega
      exact sub_nonpos.mpr ((crossing.T_loss_le x).trans_eq (crossing.S_exact hx safe).symm)
    rcases (show x = 0 ∨ x = -1 by omega) with rfl | rfl
    · exact hz.le
    · norm_num [gap, Channel.T_apply, Channel.S_apply, Fintype.sum_bool,
        Channel.loss, Channel.odds, crossing, min_def]

theorem wrong_sign : gap crossing.T crossing.S (crossing.V 1) (-1) = 56/961 := by
  change gap crossing.T crossing.S (bell crossing.T crossing.S crossing.loss) (-1) = _
  rw [gap_step _ _ _ crossing.commute]
  norm_num [gap, plus, minus, Channel.T_apply, Channel.S_apply, Fintype.sum_bool,
    Channel.loss, Channel.odds, crossing, min_def, max_def]

theorem local_failure : crossing.V 2 (-1) < crossing.cost (crossing.policy 2 (-1)) (-1) := by
  have h : 0 < gap crossing.T crossing.S (crossing.V 1) (-1) := by
    rw [wrong_sign]
    norm_num
  refine lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (sub_pos.mp h) ?_)
  rw [Channel.policy, if_pos (show (-1 : ℤ) < 0 by norm_num), Channel.cost_node,
      Channel.T_apply]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (crossing.lower _ _) (crossing.hq y)

/-- Equal initial weights. The S,S prefix on outputs true,false visits 0,2,-1. -/
theorem equal_failure :
    ∃ c : Code Bool 4, crossing.risk c 1 1 < crossing.risk (crossing.policy 4 0) 1 1 := by
  obtain ⟨c, hc⟩ := crossing.attainable 4 0
  refine ⟨c, ?_⟩
  have loss : crossing.V 4 0 < crossing.cost (crossing.policy 4 0) 0 := by
    rw [Channel.policy, if_neg (show ¬ (0 : ℤ) < 0 by norm_num)]
    apply crossing.strict_child _ _ _ _ true
    · norm_num [Channel.row, crossing]
    change crossing.V 3 2 < crossing.cost (crossing.policy 3 2) 2
    rw [Channel.policy, if_neg (show ¬ (2 : ℤ) < 0 by norm_num)]
    apply crossing.strict_child _ _ _ _ false
    · norm_num [Channel.row, crossing]
    exact local_failure
  have h := hc.trans_lt loss
  simpa only [Channel.cost, Channel.odds_zero] using h

end Boundary

/-- A nontrivial instance with a jump of two in the unrestricted direction. -/
def sevenths : Channel Bool where
  r := 2
  hr := by norm_num
  p y := if y then 6/7 else 1/7
  q y := if y then 3/7 else 4/7
  d y := if y then -1 else 2
  hp := by intro y; cases y <;> norm_num
  hq := by intro y; cases y <;> norm_num
  normP := by norm_num [Fintype.sum_bool]
  normQ := by norm_num [Fintype.sum_bool]
  ratio := by intro y; cases y <;> norm_num

theorem sevenths_optimal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ x, sevenths.InCell x a b ∧
      ∀ n (c : Code Bool n), sevenths.risk (sevenths.policy n x) a b ≤ sevenths.risk c a b :=
  sevenths.all_priors (by intro y; cases y <;> norm_num [sevenths]) ha hb

/- Kernel dependency audit. -/
#print axioms bell_sub_plus
#print axioms bell_sub_minus
#print axioms gap_step
#print axioms Barrier.step
#print axioms Barrier.sign_iff
#print axioms Mirror.tie
#print axioms Barrier.signs
#print axioms stationary
#print axioms killed_walk
#print axioms kernel_commute
#print axioms Channel.barrier
#print axioms Channel.mirror
#print axioms Channel.initial
#print axioms Channel.signs
#print axioms Channel.tie
#print axioms Channel.optimal_T
#print axioms Channel.optimal_S
#print axioms Channel.policy_value
#print axioms Channel.positive_walk
#print axioms Channel.decreasing
#print axioms Channel.cost_node
#print axioms Channel.minimum_cost
#print axioms Channel.endpoints
#print axioms Channel.fair
#print axioms Channel.next_cell
#print axioms Channel.cell_side
#print axioms Channel.split_cost
#print axioms Channel.all_priors
#print axioms Channel.lottery
#print axioms sevenths_optimal
#print axioms Boundary.lost_tie
#print axioms Boundary.starts_signed
#print axioms Boundary.wrong_sign
#print axioms Boundary.equal_failure

end ChoiceJump
end
