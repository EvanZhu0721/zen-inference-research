import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The cost of a promise before an independent erasure

Chapter 4, "What the cost curve remembers". The input is a finite table of
probability rows. We analyze (7) directly, starting with its class and leaf
minima. The policy optimization giving (7) is separate.
-/

noncomputable section
open Finset
namespace ErasureOrder

/-- Each class has its own finite leaf alphabet. No positivity of the
class minima, or common minimizing input, is required. -/
structure Table where
  I : Type
  Y : Type
  Z : Y → Type
  [inputs : Fintype I]
  [inhabitedI : Nonempty I]
  [classes : Fintype Y]
  [leaves : ∀ y, Fintype (Z y)]
  row : I → (y : Y) → Z y → ℝ
  nn : ∀ i y z, 0 ≤ row i y z
  total : ∀ i, (∑ y, ∑ z, row i y z) = 1

attribute [instance] Table.inputs Table.inhabitedI Table.classes Table.leaves

/-- The four terms of (7), with the two constant terms grouped. -/
def formula (e r M C L : ℝ) : ℝ :=
  let G := e * (1 - M)
  let d := M - r
  let s := 1 - e
  max (max 0 (e - C)) (max (L + e * G - e * s * d) (L + G - s * d))

namespace Table
variable (P : Table) {e r t : ℝ}

def m (y : P.Y) := univ.inf' univ_nonempty (fun i => ∑ z, P.row i y z)
def c (y : P.Y) := ∑ z, univ.inf' univ_nonempty (fun i => P.row i y z)
def M := ∑ y, P.m y
def C := ∑ y, P.c y
def L (e : ℝ) := ∑ y, max (e * P.m y - P.c y) 0
def H (e r : ℝ) := formula e r P.M P.C (P.L e)

theorem c_nn (y : P.Y) : 0 ≤ P.c y :=
  sum_nonneg fun z _ => le_inf' _ _ fun i _ => P.nn i y z

theorem c_le_m (y : P.Y) : P.c y ≤ P.m y := by
  apply le_inf'
  intro i _
  exact sum_le_sum fun z _ => inf'_le (fun j => P.row j y z) (mem_univ i)

theorem m_nn (y : P.Y) : 0 ≤ P.m y := (P.c_nn y).trans (P.c_le_m y)

theorem C_nn : 0 ≤ P.C := sum_nonneg fun y _ => P.c_nn y

theorem C_le_M : P.C ≤ P.M := sum_le_sum fun y _ => P.c_le_m y

theorem M_nn : 0 ≤ P.M := P.C_nn.trans P.C_le_M

theorem M_le_one : P.M ≤ 1 := by
  obtain ⟨i⟩ := P.inhabitedI
  rw [← P.total i]
  exact sum_le_sum fun y _ => inf'_le (fun j => ∑ z, P.row j y z) (mem_univ i)

theorem L_nn (e : ℝ) : 0 ≤ P.L e := sum_nonneg fun _ _ => le_max_right _ _

theorem L_lower (e : ℝ) : e * P.M - P.C ≤ P.L e := by
  unfold M C L
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_left _ _

/-- A class contributes at most its erasure rate times its unmatched mass. -/
theorem L_upper (he : 0 ≤ e) (he1 : e ≤ 1) : P.L e ≤ e * (P.M - P.C) := by
  unfold M C L
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun y _ => max_le ?_ (mul_nonneg he (sub_nonneg.mpr (P.c_le_m y)))
  rw [mul_sub]
  exact sub_le_sub_left (mul_le_of_le_one_left (P.c_nn y) he1) _

theorem H_zero (he : 0 ≤ e) (he1 : e ≤ 1) :
    P.H e 0 = max 0 (e - P.C) := by
  have lb := P.L_upper he he1
  have hbase : e * (e - P.C) ≤ max 0 (e - P.C) :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 (e - P.C)) he).trans
      (mul_le_of_le_one_left (le_max_left _ _) he1)
  unfold H formula
  apply max_eq_left
  apply max_le
  · linarith only [lb, hbase]
  · apply le_trans _ (le_max_right _ _)
    linarith only [lb, mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr P.C_le_M)]

theorem H_full (he : 0 ≤ e) (he1 : e ≤ 1) :
    P.H e P.M = P.L e + e * (1 - P.M) := by
  have hg := mul_nonneg he (sub_nonneg.mpr P.M_le_one)
  unfold H formula
  simp only [sub_self, mul_zero, sub_zero]
  rw [max_eq_right (add_le_add_left (mul_le_of_le_one_left hg he1) _)]
  exact max_eq_right (max_le (add_nonneg (P.L_nn e) hg) (by linarith only [P.L_lower e]))

/-- All four pieces are nondecreasing, and none gains faster than 1-e. -/
theorem H_step (he : 0 ≤ e) (he1 : e ≤ 1) (hrt : r ≤ t) :
    P.H e r ≤ P.H e t ∧ P.H e t ≤ P.H e r + (1 - e) * (t - r) := by
  let a (x : ℝ) := P.L e + e * (e * (1 - P.M)) - e * (1 - e) * (P.M - x)
  let b (x : ℝ) := P.L e + e * (1 - P.M) - (1 - e) * (P.M - x)
  let d := (1 - e) * (t - r)
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hrt)
  have ha : a t = a r + e * d := by dsimp [a, d]; ring
  have hb : b t = b r + d := by dsimp [b, d]; ring
  let k := max 0 (e - P.C)
  change max k (max (a r) (b r)) ≤ max k (max (a t) (b t)) ∧
    max k (max (a t) (b t)) ≤ max k (max (a r) (b r)) + d
  rw [ha, hb]
  constructor
  · exact max_le_max le_rfl (max_le_max (le_add_of_nonneg_right (mul_nonneg he hd))
      (le_add_of_nonneg_right hd))
  · conv_rhs =>
      rw [← max_add_add_right]
      arg 2
      rw [← max_add_add_right]
    exact max_le_max (le_add_of_nonneg_right hd)
      (max_le_max (add_le_add_left (mul_le_of_le_one_left hd he1) _) le_rfl)

/-- Keep the dependence on C before maximizing over tables. -/
theorem gain_cap (he : 0 ≤ e) (he1 : e ≤ 1) (hrm : r ≤ P.M) :
    P.H e r - P.H e 0 ≤ min ((1 - e) * P.C) (e * (1 - P.C)) := by
  have htop : P.H e r ≤ e * (1 - P.C) := by
    apply (P.H_step he he1 hrm).1.trans
    rw [P.H_full he he1]
    linarith only [P.L_upper he he1]
  rw [P.H_zero he he1]
  exact le_min (by linarith only [htop, le_max_right 0 (e - P.C)])
    (sub_le_self _ (le_max_left _ _) |>.trans htop)

/-- Chapter 4, sharp uniform premium for the early class commitment. -/
theorem gain_bound (he : 0 ≤ e) (he1 : e ≤ 1) (hr : 0 ≤ r) (hrm : r ≤ P.M) :
    0 ≤ P.H e r - P.H e 0 ∧ P.H e r - P.H e 0 ≤ (1 - e) * min r e := by
  obtain ⟨h, h'⟩ := P.H_step he he1 hr
  rw [sub_zero] at h'
  refine ⟨sub_nonneg.mpr h, ?_⟩
  rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr he1)]
  refine le_min (by linarith only [h']) ?_
  have cap := P.gain_cap he he1 hrm
  rcases le_total P.C e with hc | hc
  · exact (cap.trans (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr he1))
  · rw [mul_comm]
    exact (cap.trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hc _) he)

theorem gain_quarter (he : 0 ≤ e) (he1 : e ≤ 1) (hr : 0 ≤ r) (hrm : r ≤ P.M) :
    P.H e r - P.H e 0 ≤ 1 / 4 := by
  apply (P.gain_bound he he1 hr hrm).2.trans
  apply (mul_le_mul_of_nonneg_left (min_le_right r e) (sub_nonneg.mpr he1)).trans
  linarith only [sq_nonneg (e - 1 / 2)]

end Table

/-! ## Attainment with two inputs and three leaves -/

namespace Witness

def Leaf : Bool → Type
  | false => Unit
  | true => Bool

instance leafFin : ∀ y, Fintype (Leaf y)
  | false => inferInstanceAs (Fintype Unit)
  | true => inferInstanceAs (Fintype Bool)

/-- Input false has row (1-u+e, u-e, 0), input true has row (e, 0, 1-e).
The first class is a singleton, the other has two leaves. -/
def rows (e u : ℝ) : Bool → (y : Bool) → Leaf y → ℝ
  | false, false => fun _ => 1 - u + e
  | true,  false => fun _ => e
  | false, true  => fun z => cond z 0 (u - e)
  | true,  true  => fun z => cond z (1 - e) 0

variable {e u : ℝ}

def table (he : 0 ≤ e) (heu : e ≤ u) (hu : u ≤ 1) : Table where
  I := Bool
  Y := Bool
  Z := Leaf
  row := rows e u
  nn := by
    intro i y z
    cases y with
    | false => cases i <;> simp only [rows] <;> linarith
    | true =>
      change Bool at z
      cases i <;> cases z <;> simp [rows] <;> linarith
  total := by
    intro i
    rw [Fintype.sum_bool]
    change (∑ z : Bool, rows e u i true z) + (∑ z : Unit, rows e u i false z) = 1
    cases i <;> simp [Fintype.sum_bool, Fintype.sum_unique, rows]

private theorem bool_inf (f : Bool → ℝ) :
    univ.inf' univ_nonempty f = min (f true) (f false) := by
  simp only [Fintype.univ_bool, inf'_insert (singleton_nonempty _), inf'_singleton, inf_eq_min]

variable (he : 0 ≤ e) (heu : e ≤ u) (hu : u ≤ 1)

theorem masses :
    (table he heu hu).m false = e ∧ (table he heu hu).m true = u - e ∧
    (table he heu hu).c false = e ∧ (table he heu hu).c true = 0 := by
  have ha : e ≤ 1 - u + e := by linarith
  have hb : u - e ≤ 1 - e := by linarith
  have hc : 0 ≤ 1 - e := by linarith
  have hd := sub_nonneg.mpr heu
  simp only [Table.m, Table.c, table, bool_inf]
  change min (∑ z : Unit, rows e u true false z) (∑ z : Unit, rows e u false false z) = e ∧
    min (∑ z : Bool, rows e u true true z) (∑ z : Bool, rows e u false true z) = u - e ∧
    (∑ z : Unit, min (rows e u true false z) (rows e u false false z)) = e ∧
    (∑ z : Bool, min (rows e u true true z) (rows e u false true z)) = 0
  simp [Fintype.sum_bool, Fintype.sum_unique, rows, min_eq_left ha, min_eq_right hb,
    min_eq_right hc, min_eq_left hd]

theorem totals :
    (table he heu hu).M = u ∧ (table he heu hu).C = e ∧
    (table he heu hu).L e = e * (u - e) := by
  obtain ⟨ma, mb, ca, cb⟩ := masses he heu hu
  have h : e * e - e ≤ 0 := sub_nonpos.mpr (mul_le_of_le_one_left he (heu.trans hu))
  have h' := mul_nonneg he (sub_nonneg.mpr heu)
  let P := table he heu hu
  have sum2 : ∀ f : P.Y → ℝ, ∑ y, f y = f true + f false := Fintype.sum_bool
  simp only [Table.M, Table.C, Table.L, sum2, ma, mb, ca, cb, sub_zero, max_eq_right h,
    max_eq_left h', zero_add, add_zero, sub_add_cancel, and_self]

end Witness

/-- The bound is attained simultaneously with the prescribed M and C.
The construction is valid also when a leaf or an entire class has mass zero. -/
theorem sharp (e r : ℝ) (he : 0 ≤ e) (he1 : e ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ P : Table, P.M = max e r ∧ P.C = e ∧ r ≤ P.M ∧
      P.H e r - P.H e 0 = (1 - e) * min r e := by
  have heu := le_max_left e r
  have hu := max_le he1 hr1
  let P := Witness.table he heu hu
  obtain ⟨hm, hc, hl⟩ := Witness.totals he heu hu
  have hrm : r ≤ P.M := (le_max_right e r).trans hm.ge
  refine ⟨P, hm, hc, hrm, le_antisymm (P.gain_bound he he1 hr hrm).2 ?_⟩
  rw [P.H_zero he he1, hc, sub_self, max_self, sub_zero]
  unfold Table.H formula
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (le_max_right _ _)
  rw [hl, hm]
  rcases le_total r e with h | h
  · rw [min_eq_left h, max_eq_left h]
    exact le_of_eq (by ring)
  · rw [min_eq_right h, max_eq_right h]
    exact le_of_eq (by ring)

theorem positive_gain (e r : ℝ) (he : 0 < e) (he1 : e < 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ P : Table, r ≤ P.M ∧ P.H e 0 < P.H e r := by
  obtain ⟨P, _, _, hrm, h⟩ := sharp e r he.le he1.le hr.le hr1
  refine ⟨P, hrm, sub_pos.mp ?_⟩
  rw [h]
  exact mul_pos (sub_pos.mpr he1) (lt_min hr he)

theorem attains_quarter :
    ∃ P : Table, 1 ≤ P.M ∧ P.H (1/2) 1 - P.H (1/2) 0 = 1/4 := by
  obtain ⟨P, _, _, hrm, h⟩ := sharp (1/2) 1 (by norm_num) (by norm_num) zero_le_one le_rfl
  exact ⟨P, hrm, h.trans (by norm_num)⟩

/-! ## The conditional agreement law -/

def put (t x : ℝ) := max (t - x) 0

theorem convex_put (t : ℝ) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (put t) := by
  have hs : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  exact ((convexOn_const t hs).sub (concaveOn_id hs)).sup (convexOn_const 0 hs)

namespace Table
variable (P : Table) {e : ℝ}

/-- At a zero-weight class the quotient takes Lean's value zero. -/
def x (y : P.Y) := P.c y / P.m y

theorem mass_x (y : P.Y) : P.m y * P.x y = P.c y := by
  rcases (P.m_nn y).eq_or_lt with h | h
  · have hc := le_antisymm ((P.c_le_m y).trans h.ge) (P.c_nn y)
    rw [← h, zero_mul, hc]
  · exact mul_div_cancel₀ _ h.ne'

theorem x_unit (y : P.Y) : P.x y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (P.c_nn y) (P.m_nn y), ?_⟩
  rcases (P.m_nn y).eq_or_lt with h | h
  · simp [x, ← h]
  · exact (div_le_one h).mpr (P.c_le_m y)

/-- Integration against (1-M) times the atom at zero, plus each class
atom with its original weight. Coincident values are added, not deduplicated. -/
def E (f : ℝ → ℝ) := (1 - P.M) * f 0 + ∑ y, P.m y * f (P.x y)

/-- Candidate atom locations. This includes zero even if its weight vanishes. -/
def knots : Finset ℝ := insert 0 (univ.image P.x)

theorem knots_unit {t : ℝ} (ht : t ∈ P.knots) : t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases mem_insert.mp ht with rfl | ht
  · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨y, _, rfl⟩ := mem_image.mp ht
  exact P.x_unit y

theorem E_congr {f g : ℝ → ℝ} (h : ∀ t ∈ P.knots, f t = g t) : P.E f = P.E g := by
  unfold E
  rw [h 0 (mem_insert_self _ _)]
  congr 1
  exact sum_congr rfl fun y hy =>
    congrArg (P.m y * ·) (h _ (mem_insert_of_mem (mem_image_of_mem _ hy)))

theorem E_const (b : ℝ) : P.E (fun _ => b) = b := by
  unfold E M
  rw [← sum_mul]
  ring

theorem E_id : P.E id = P.C := by
  simp [E, C, mass_x]

theorem E_add_mul (f g : ℝ → ℝ) (a : ℝ) :
    P.E (fun x => f x + a * g x) = P.E f + a * P.E g := by
  have h : ∀ y, P.m y * (f (P.x y) + a * g (P.x y)) =
      P.m y * f (P.x y) + a * (P.m y * g (P.x y)) := by intro y; ring
  simp only [E, h, sum_add_distrib, ← mul_sum]
  ring

theorem E_affine (b k : ℝ) : P.E (fun x => b + k * x) = b + k * P.C := by
  simpa only [P.E_const, P.E_id, id] using P.E_add_mul (fun _ => b) id k

theorem H_put (he : 0 ≤ e) (he1 : e ≤ 1) : P.H e P.M = P.E (put e) := by
  have h : ∀ y, P.m y * put e (P.x y) = max (e * P.m y - P.c y) 0 := by
    intro y
    rw [put, mul_max_of_nonneg _ _ (P.m_nn y), mul_sub, P.mass_x, mul_zero, mul_comm]
  rw [P.H_full he he1]
  simp only [E, h, L, show put e 0 = e by simp [put, max_eq_left he]]
  rw [mul_comm, add_comm]

end Table

/-! ## A finite interpolation argument

The predicate A can express either an expectation comparison or an equality.
We add hinges from right to left. For convex data the interpolant dominates
the test function everywhere, so comparison only needs the right law's knots.
For equality we can interpolate arbitrary data on the union of both grids.
-/

private def sec (f : ℝ → ℝ) (a b : ℝ) := (f b - f a) / (b - a)

private theorem sec_mul (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    sec f a b * (b - a) = f b - f a :=
  div_mul_cancel₀ _ (sub_pos.mpr hab).ne'

private theorem chord {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    {a b x : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    f x ≤ f a + sec f a b * (x - a) := by
  rcases hax.eq_or_lt with rfl | hax
  · simp
  rcases hxb.eq_or_lt with rfl | hxb
  · rw [sec_mul f hab]
    exact le_of_eq (by ring)
  have h := (div_le_iff (sub_pos.mpr hax)).mp (hf.secant_mono_aux2 ha hb hax hxb)
  exact sub_le_iff_le_add'.mp h

private theorem interpolate (S : Finset ℝ)
    (hs : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (f : ℝ → ℝ) (A : (ℝ → ℝ) → Prop)
    (aff : ∀ b k, A (fun x => b + k * x))
    (step : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      ∀ g, A g → A (fun x => g x + (sec f b c - sec f a b) * put b x)) :
    ∃ g, A g ∧ (∀ x ∈ S, g x = f x) ∧
      (ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f → ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ g x) := by
  -- The unprocessed part lies to the left of b, where g is still a line.
  have aux : ∀ T : Finset ℝ, T ⊆ S → ∀ a ∈ S, ∀ b ∈ S, a < b →
      (∀ x ∈ T, b < x) → 1 ∈ insert b T →
      ∃ g, A g ∧ (∀ x ∈ T, g x = f x) ∧
        (∀ x, x ≤ b → g x = f a + sec f a b * (x - a)) ∧
        (ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f → ∀ x ∈ Set.Icc a 1, f x ≤ g x) := by
    intro T
    induction T using Finset.induction_on_min with
    | h0 =>
      intro _ a ha b hb hab _ hlast
      have hb1 : (1 : ℝ) = b := by simpa using hlast
      refine ⟨fun x => f a + sec f a b * (x - a), ?_, by simp, fun _ _ => rfl, ?_⟩
      · convert aff (f a - sec f a b * a) (sec f a b) using 1
        funext x
        ring
      · exact fun hf x hx => chord hf (hs _ ha) (hs _ hb) hab hx.1 (hx.2.trans hb1.le)
    | step c T hmin ih =>
      intro hsub a ha b hb hab hfirst hlast
      have hc := hsub (mem_insert_self c T)
      have hbc := hfirst c (mem_insert_self _ _)
      have hb1 := hbc.trans_le (hs c hc).2
      obtain ⟨g, hg, hT, hline, hmajor⟩ := ih
        (fun _ hx => hsub (mem_insert_of_mem hx)) b hb c hc hbc hmin
        ((mem_insert.mp hlast).resolve_left hb1.ne')
      let v x := g x + (sec f b c - sec f a b) * put b x
      have right : ∀ x, b ≤ x → v x = g x := by
        intro x h
        simp [v, put, max_eq_right (sub_nonpos.mpr h)]
      have left : ∀ x, x ≤ b → v x = f a + sec f a b * (x - a) := by
        intro x h
        dsimp [v, put]
        rw [hline x (h.trans hbc.le), max_eq_left (sub_nonneg.mpr h)]
        linarith only [sec_mul f hab]
      refine ⟨v, step a ha b hb c hc hab hbc g hg, ?_, left, ?_⟩
      · intro x hx
        rw [right x (hfirst x hx).le]
        rcases mem_insert.mp hx with rfl | hx
        · rw [hline x le_rfl, sec_mul f hbc]
          ring
        · exact hT _ hx
      · intro hf x hx
        rcases le_total x b with h | h
        · rw [left x h]
          exact chord hf (hs a ha) (hs b hb) hab hx.1 h
        · rw [right x h]
          exact hmajor hf x ⟨h, hx.2⟩
  have hpos : (1 : ℝ) ∈ S.erase 0 := mem_erase.mpr ⟨one_ne_zero, h1⟩
  obtain ⟨b, hb, hmin⟩ := exists_min_image (S.erase 0) id ⟨1, hpos⟩
  obtain ⟨hb0, hbS⟩ := mem_erase.mp hb
  have h0b := lt_of_le_of_ne (hs b hbS).1 hb0.symm
  let T := (S.erase 0).erase b
  have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have first : ∀ x ∈ T, b < x := fun x hx =>
    lt_of_le_of_ne (hmin x (mem_erase.mp hx).2) (mem_erase.mp hx).1.symm
  have last : 1 ∈ insert b T := by rw [show insert b T = S.erase 0 from insert_erase hb]; exact hpos
  obtain ⟨g, hg, hT, hline, hmajor⟩ := aux T sub 0 h0 b hbS h0b first last
  refine ⟨g, hg, ?_, hmajor⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    simp [hline 0 h0b.le]
  by_cases hxb : x = b
  · subst x
    rw [hline b le_rfl, sec_mul f h0b]
    ring
  exact hT x (mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hx0, hx⟩⟩)

/-! ## Cost comparison and identification -/

namespace Table

variable (P Q : Table)

theorem E_mono {f g : ℝ → ℝ} (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ g x) :
    P.E f ≤ P.E g :=
  add_le_add (mul_le_mul_of_nonneg_left (h 0 ⟨le_rfl, zero_le_one⟩)
      (sub_nonneg.mpr P.M_le_one))
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h _ (P.x_unit y)) (P.m_nn y))

/-- All convex real-valued tests on the closed unit interval, with no
smoothness restriction and no assumption of continuity at its endpoints. -/
def ConvexLE : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f → P.E f ≤ Q.E f

/-- Costs are compared on the feasible domain of P. We use this relation
with equal M so that the domains coincide. -/
def CostLE : Prop :=
  ∀ e ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc 0 P.M, P.H e r ≤ Q.H e r

/-- Only the right law's knots need to be checked. -/
theorem convex_iff_knots (hC : P.C = Q.C) :
    P.ConvexLE Q ↔ ∀ t ∈ Q.knots, P.E (put t) ≤ Q.E (put t) := by
  refine ⟨fun h t _ => h _ (convex_put t), ?_⟩
  intro h f hf
  let S := insert 1 Q.knots
  have hs : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨zero_le_one, le_rfl⟩
    · exact Q.knots_unit hx
  have h0 : 0 ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨g, hg, agree, major⟩ := interpolate S hs h0 (mem_insert_self _ _) f
    (fun g => P.E g ≤ Q.E g)
    (by intro b k; rw [P.E_affine, Q.E_affine, hC])
    (by
      intro a ha b hb c hc hab hbc g hg
      have hbk := (mem_insert.mp hb).resolve_left (hbc.trans_le (hs c hc).2).ne
      have slope : sec f a b ≤ sec f b c :=
        hf.slope_mono_adjacent (hs a ha) (hs c hc) hab hbc
      rw [P.E_add_mul, Q.E_add_mul]
      exact add_le_add hg (mul_le_mul_of_nonneg_left (h b hbk) (sub_nonneg.mpr slope)))
  have eq : Q.E g = Q.E f := Q.E_congr (fun x hx => agree x (mem_insert_of_mem hx))
  exact (P.E_mono (major hf)).trans (hg.trans eq.le)

theorem H_one : P.H 1 P.M = 1 - P.C := by
  have h := P.H_step (e := 1) zero_le_one le_rfl P.M_nn
  rw [P.H_zero zero_le_one le_rfl, max_eq_right (sub_nonneg.mpr
    (P.C_le_M.trans P.M_le_one)), sub_self, zero_mul, add_zero] at h
  exact le_antisymm h.2 h.1

/-- Full commitment alone suffices, even for unequal C. The comparison
at erasure probability one recovers the direction of the C inequality. -/
theorem cost_iff_full (hM : P.M = Q.M) :
    P.CostLE Q ↔ ∀ e ∈ Set.Icc (0 : ℝ) 1, P.H e P.M ≤ Q.H e Q.M := by
  constructor
  · intro h e he
    exact (h e he P.M ⟨P.M_nn, le_rfl⟩).trans_eq (congrArg (Q.H e) hM)
  · intro h e he r _
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    rw [P.H_one, Q.H_one] at h1
    have hC : Q.C ≤ P.C := by linarith only [h1]
    have hfull := h e he
    rw [P.H_full he.1 he.2, Q.H_full he.1 he.2, hM] at hfull
    have hL : P.L e ≤ Q.L e := le_of_add_le_add_right hfull
    unfold H formula
    rw [hM]
    exact max_le_max (max_le_max le_rfl (sub_le_sub_left hC _))
      (max_le_max (sub_le_sub_right (add_le_add_right hL _) _)
        (sub_le_sub_right (add_le_add_right hL _) _))

/-- Finite decision rule using raw erasure prices, with arbitrary and
possibly different input sets, classes and leaf alphabets on the two sides. -/
theorem cost_iff_knots (hM : P.M = Q.M) (hC : P.C = Q.C) :
    P.CostLE Q ↔ ∀ e ∈ Q.knots, P.H e P.M ≤ Q.H e Q.M := by
  rw [P.cost_iff_full Q hM]
  refine ⟨fun h e he => h e (Q.knots_unit he), ?_⟩
  intro h e he
  rw [P.H_put he.1 he.2, Q.H_put he.1 he.2]
  apply (P.convex_iff_knots Q hC).mpr _ _ (convex_put e)
  intro t ht
  obtain ⟨h0, h1⟩ := Q.knots_unit ht
  rw [← P.H_put h0 h1, ← Q.H_put h0 h1]
  exact h t ht

theorem cost_iff_convex (hM : P.M = Q.M) (hC : P.C = Q.C) :
    P.CostLE Q ↔ P.ConvexLE Q := by
  rw [P.cost_iff_knots Q hM hC, P.convex_iff_knots Q hC]
  exact forall_congr' fun e => forall_congr' fun he => by
    obtain ⟨h0, h1⟩ := Q.knots_unit he
    rw [P.H_put h0 h1, Q.H_put h0 h1]

/-- A finite-law equality test. No common M or C is required. The right
side includes indicators, so it identifies all atom masses. -/
theorem full_eq_iff_law :
    (∀ e ∈ Set.Icc (0 : ℝ) 1, P.H e P.M = Q.H e Q.M) ↔ ∀ f, P.E f = Q.E f := by
  refine ⟨?_, fun h e he => by rw [P.H_put he.1 he.2, Q.H_put he.1 he.2, h]⟩
  intro h f
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  rw [P.H_one, Q.H_one] at h1
  have hC : P.C = Q.C := by linarith only [h1]
  let S := insert 1 (P.knots ∪ Q.knots)
  have hs : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨zero_le_one, le_rfl⟩
    exact (mem_union.mp hx).elim (P.knots_unit) (Q.knots_unit)
  have hp : P.knots ⊆ S := fun _ hx => mem_insert_of_mem (mem_union_left _ hx)
  have hq : Q.knots ⊆ S := fun _ hx => mem_insert_of_mem (mem_union_right _ hx)
  obtain ⟨g, hg, agree, _⟩ := interpolate S hs (hp (mem_insert_self _ _)) (mem_insert_self _ _) f
    (fun g => P.E g = Q.E g)
    (by intro b k; rw [P.E_affine, Q.E_affine, hC])
    (by
      intro a _ b hb c _ _ _ g hg
      obtain ⟨hb0, hb1⟩ := hs b hb
      rw [P.E_add_mul, Q.E_add_mul, hg, ← P.H_put hb0 hb1, ← Q.H_put hb0 hb1, h b ⟨hb0, hb1⟩])
  exact (P.E_congr (fun x hx => agree x (hp hx))).symm.trans
    (hg.trans (Q.E_congr (fun x hx => agree x (hq hx))))

theorem cost_eq_iff_law (hM : P.M = Q.M) :
    (∀ e ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc 0 P.M, P.H e r = Q.H e r) ↔
      ∀ f, P.E f = Q.E f := by
  rw [← P.full_eq_iff_law Q]
  refine ⟨fun h e he => (h e he _ ⟨P.M_nn, le_rfl⟩).trans (congrArg (Q.H e) hM), ?_⟩
  intro h e he r hr
  exact le_antisymm ((P.cost_iff_full Q hM).mpr (fun t ht => (h t ht).le) e he r hr)
    ((Q.cost_iff_full P hM.symm).mpr (fun t ht => (h t ht).ge) e he r (hM ▸ hr))

end Table

/-! ## Why the two side conditions matter -/

theorem Witness.law {e u : ℝ} (he : 0 ≤ e) (heu : e ≤ u) (hu : u ≤ 1) (f : ℝ → ℝ) :
    (Witness.table he heu hu).E f = (1 - e) * f 0 + e * f 1 := by
  let P := Witness.table he heu hu
  have sum2 : ∀ g : P.Y → ℝ, ∑ y, g y = g true + g false := Fintype.sum_bool
  obtain ⟨ma, mb, ca, cb⟩ := Witness.masses he heu hu
  have hm := (Witness.totals he heu hu).1
  simp only [Table.E, sum2, hm, Table.x, ma, mb, ca, cb, zero_div]
  rcases he.eq_or_lt with h | h
  · rw [← h]
    ring
  · rw [div_self h.ne']
    ring

/-- Both tasks admit r = 1/2. Moving zero-agreement mass from the blank
to a real class changes the cost there, although all tests of X agree. -/
theorem law_without_M :
    ∃ P Q : Table, P.M = 1/2 ∧ Q.M = 1 ∧ P.C = Q.C ∧ (∀ f, P.E f = Q.E f) ∧
      P.H (1/2) (1/2) = 1/4 ∧ Q.H (1/2) (1/2) = 1/8 := by
  have he : (0 : ℝ) ≤ 1/2 := by norm_num
  have hu : (1 : ℝ)/2 ≤ 1 := by norm_num
  obtain ⟨mp, cp, lp⟩ := Witness.totals he le_rfl hu
  obtain ⟨mq, cq, lq⟩ := Witness.totals he hu le_rfl
  refine ⟨Witness.table he le_rfl hu, Witness.table he hu le_rfl, mp, mq, cp.trans cq.symm,
    fun f => (Witness.law he le_rfl hu f).trans (Witness.law he hu le_rfl f).symm, ?_, ?_⟩
  · rw [Table.H, mp, cp, lp]
    norm_num [formula, max_def]
  · rw [Table.H, mq, cq, lq]
    norm_num [formula, max_def]

/-- Cost dominance with different means does not imply convex order. -/
theorem cost_without_C :
    ∃ P Q : Table, P.M = Q.M ∧ P.C = 1 ∧ Q.C = 0 ∧ P.CostLE Q ∧ ¬P.ConvexLE Q := by
  have h : (0 : ℝ) ≤ 1 := zero_le_one
  let P := Witness.table h le_rfl le_rfl
  let Q := Witness.table le_rfl h le_rfl
  obtain ⟨mp, cp, _⟩ := Witness.totals h le_rfl le_rfl
  obtain ⟨mq, cq, _⟩ := Witness.totals le_rfl h le_rfl
  have hm : P.M = Q.M := mp.trans mq.symm
  refine ⟨P, Q, hm, cp, cq, (P.cost_iff_full Q hm).mpr ?_, ?_⟩
  · intro e he
    rw [P.H_put he.1 he.2, Q.H_put he.1 he.2, Witness.law, Witness.law]
    simp [put, max_eq_right (sub_nonpos.mpr he.2), max_eq_left he.1, he.1]
  · intro hconv
    have bad := hconv id (convexOn_id (convex_Icc 0 1))
    rw [P.E_id, Q.E_id, cp, cq] at bad
    exact (not_le.mpr zero_lt_one) bad

/-! ## The right slope at an atom -/

namespace Table

variable (P : Table) {e : ℝ}

def cdf (e : ℝ) := P.E (fun x => if x ≤ e then 1 else 0)

/-- Use the next strictly larger knot, or one if there is none. This
counts all atoms exactly at e, including the possible blank at e = 0. -/
theorem right_affine (he : 0 ≤ e) (he1 : e < 1) :
    ∃ b, e < b ∧ b ≤ 1 ∧ ∀ t ∈ Set.Icc e b,
      P.H t P.M = P.H e P.M + (t - e) * P.cdf e := by
  let T := (insert 1 P.knots).filter (e < ·)
  have h1 : 1 ∈ T := mem_filter.mpr ⟨mem_insert_self _ _, he1⟩
  obtain ⟨b, hb, hmin⟩ := exists_min_image T id ⟨1, h1⟩
  have hb1 : b ≤ 1 := hmin 1 h1
  refine ⟨b, (mem_filter.mp hb).2, hb1, ?_⟩
  intro t ht
  rw [P.H_put (he.trans ht.1) (ht.2.trans hb1), P.H_put he he1.le, cdf, ← P.E_add_mul]
  apply P.E_congr
  intro x hx
  by_cases h : x ≤ e
  · simp only [if_pos h, put, max_eq_left (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr (h.trans ht.1))]
    ring
  · have hex := lt_of_not_ge h
    have hbx : b ≤ x := hmin x (mem_filter.mpr ⟨mem_insert_of_mem hx, hex⟩)
    simp [h, put, max_eq_right (sub_nonpos.mpr (ht.2.trans hbx)),
      max_eq_right (sub_nonpos.mpr hex.le)]

open Filter Set
open scoped Topology

theorem right_derivative (he : 0 ≤ e) (he1 : e < 1) :
    HasDerivWithinAt (fun t => P.H t P.M) (P.cdf e) (Ioi e) e := by
  obtain ⟨b, heb, _, h⟩ := P.right_affine he he1
  rw [hasDerivWithinAt_iff_tendsto_slope' (show e ∉ Ioi e from lt_irrefl e)]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds heb)] with t het htb
  have ht : e < t := het
  rw [slope_def_field, h t ⟨ht.le, le_of_lt htb⟩, add_sub_cancel_left,
    mul_comm, mul_div_cancel_right₀ _ (sub_pos.mpr ht).ne']

end Table

/-! ## Changing what can be seen before the promise

At u = 1 the witness gives a family containing (6), up to relabeling.
If the reveal flag is available at the first deadline, a deterministic
choice of class and a function of the time-one report alone suffice.
-/

namespace Witness

/-- True means that the input will be disclosed. -/
def report (reveal i : Bool) : Option Bool := if reveal then some i else none

open scoped Classical in
def atom (answer : Sigma Leaf) (y : Bool) (z : Leaf y) : ℝ :=
  if answer = ⟨y, z⟩ then 1 else 0

/-- The first function commits on every path and has access to the flag
only. The second has no input on the erased branch and no final read.
The weighted law of these two outputs is checked separately on every leaf. -/
theorem visible_flag {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) :
    (table he he1 le_rfl).M = 1 ∧ (table he he1 le_rfl).H e 1 = (1 - e) * e ∧
    ∃ (promise : Bool → Bool) (finish : Option Bool → Sigma Leaf),
      (∀ i flag, (finish (report flag i)).1 = promise flag) ∧
      ∀ i y z, e * atom (finish none) y z + (1 - e) * atom (finish (some i)) y z =
        (table he he1 le_rfl).row i y z := by
  obtain ⟨hm, _, hl⟩ := totals he he1 le_rfl
  let finish : Option Bool → Sigma Leaf
    | none => ⟨false, ()⟩
    | some i => ⟨true, i⟩
  refine ⟨hm, ?_, id, finish, ?_, ?_⟩
  · have hf := (table he he1 le_rfl).H_full he he1
    rw [hm, hl] at hf
    rw [hf]
    ring
  · intro i flag
    cases flag <;> rfl
  · intro i y z
    change _ = rows e 1 i y z
    cases y with
    | false =>
      change Unit at z
      cases z
      cases i <;> simp [finish, atom, rows]
    | true =>
      change Bool at z
      cases z <;> cases i <;> simp [finish, atom, rows]

end Witness

end ErasureOrder

#print axioms ErasureOrder.Table.gain_cap
#print axioms ErasureOrder.Table.gain_bound
#print axioms ErasureOrder.Table.gain_quarter
#print axioms ErasureOrder.sharp
#print axioms ErasureOrder.positive_gain
#print axioms ErasureOrder.attains_quarter
#print axioms ErasureOrder.Table.E_const
#print axioms ErasureOrder.Table.E_id
#print axioms ErasureOrder.Table.H_put
#print axioms ErasureOrder.Table.cost_iff_full
#print axioms ErasureOrder.Table.cost_iff_knots
#print axioms ErasureOrder.Table.cost_iff_convex
#print axioms ErasureOrder.Table.full_eq_iff_law
#print axioms ErasureOrder.Table.cost_eq_iff_law
#print axioms ErasureOrder.law_without_M
#print axioms ErasureOrder.cost_without_C
#print axioms ErasureOrder.Table.right_affine
#print axioms ErasureOrder.Table.right_derivative
#print axioms ErasureOrder.Witness.visible_flag
