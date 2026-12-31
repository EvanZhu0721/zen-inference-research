import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Common flows on a box of likelihood rays

All masses are in units of the common mass at the cut. A flow describes
one visible prefix and one arriving table. Its paid coordinates combine
all dates of payment, separately for each possible answer.
-/

open Finset
noncomputable section
namespace RayCorner

variable {I Y : Type*}

structure Stock (I : Type*) where
  u : ℝ
  paid : I → ℝ

structure Flow (I Y : Type*) where
  src : Stock I
  query : ℝ
  dst : Y → Stock I

instance : Zero (Stock I) := ⟨⟨0, fun _ => 0⟩⟩
instance : Add (Stock I) := ⟨fun a b => ⟨a.u + b.u, fun i => a.paid i + b.paid i⟩⟩
instance : Sub (Stock I) := ⟨fun a b => ⟨a.u - b.u, fun i => a.paid i - b.paid i⟩⟩
instance : LE (Stock I) := ⟨fun a b => a.u ≤ b.u ∧ ∀ i, a.paid i ≤ b.paid i⟩
instance : Zero (Flow I Y) := ⟨⟨0, 0, fun _ => 0⟩⟩
instance : Add (Flow I Y) :=
  ⟨fun a b => ⟨a.src + b.src, a.query + b.query, fun y => a.dst y + b.dst y⟩⟩
instance : Sub (Flow I Y) :=
  ⟨fun a b => ⟨a.src - b.src, a.query - b.query, fun y => a.dst y - b.dst y⟩⟩
instance : LE (Flow I Y) :=
  ⟨fun a b => a.src ≤ b.src ∧ a.query ≤ b.query ∧ ∀ y, a.dst y ≤ b.dst y⟩

theorem stock_trans {a b c : Stock I} (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  ⟨h.1.trans k.1, fun i => (h.2 i).trans (k.2 i)⟩

theorem flow_trans {a b c : Flow I Y} (h : a ≤ b) (k : b ≤ c) : a ≤ c :=
  ⟨stock_trans h.1 k.1, h.2.1.trans k.2.1, fun y => stock_trans (h.2.2 y) (k.2.2 y)⟩

theorem stock_diff {a b : Stock I} (h : a ≤ b) : 0 ≤ b - a :=
  ⟨sub_nonneg.mpr h.1, fun i => sub_nonneg.mpr (h.2 i)⟩

theorem flow_diff {a b : Flow I Y} (h : a ≤ b) : 0 ≤ b - a :=
  ⟨stock_diff h.1, sub_nonneg.mpr h.2.1, fun y => stock_diff (h.2.2 y)⟩

variable [Fintype Y]

/-- Both conservation equations at one node. -/
structure Valid (a : Flow I Y) : Prop where
  nn : 0 ≤ a
  unread : (∑ y, (a.dst y).u) + a.query = a.src.u
  pool (i : I) : (∑ y, (a.dst y).paid i) = a.src.paid i + a.query

/-- The two inequalities needed of capacities, with no normalization. -/
structure Sufficient (c : Flow I Y) : Prop where
  unread : c.src.u ≤ (∑ y, (c.dst y).u) + c.query
  pool (i : I) : c.src.paid i + c.query ≤ ∑ y, (c.dst y).paid i

theorem valid_zero : Valid (0 : Flow I Y) := by
  constructor
  · exact ⟨⟨le_rfl, fun _ => le_rfl⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => le_rfl⟩⟩
  · change (∑ _ : Y, (0 : ℝ)) + 0 = 0
    simp
  · intro _
    change (∑ _ : Y, (0 : ℝ)) = 0 + 0
    simp

/-- The exact same subtraction law holds after any number of refinements. -/
theorem Valid.residual {a b : Flow I Y} (hb : Valid b) (ha : Valid a) (h : a ≤ b) :
    Valid (b - a) := by
  refine ⟨flow_diff h, ?_, fun i => ?_⟩
  · change (∑ y, ((b.dst y).u - (a.dst y).u)) + (b.query - a.query) = b.src.u - a.src.u
    rw [sum_sub_distrib, ← hb.unread, ← ha.unread]
    ring1
  · change (∑ y, ((b.dst y).paid i - (a.dst y).paid i)) =
      b.src.paid i - a.src.paid i + (b.query - a.query)
    rw [sum_sub_distrib, hb.pool, ha.pool]
    ring1

theorem stock_add_nn {x y : Stock I} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y :=
  ⟨add_nonneg hx.1 hy.1, fun i => add_nonneg (hx.2 i) (hy.2 i)⟩

theorem Valid.combine {a g : Flow I Y} (ha : Valid a) (hg : Valid g) : Valid (a + g) := by
  refine ⟨⟨stock_add_nn ha.nn.1 hg.nn.1, add_nonneg ha.nn.2.1 hg.nn.2.1,
    fun y => stock_add_nn (ha.nn.2.2 y) (hg.nn.2.2 y)⟩, ?_, fun i => ?_⟩
  · change (∑ y, ((a.dst y).u + (g.dst y).u)) + (a.query + g.query) = a.src.u + g.src.u
    rw [sum_add_distrib, ← ha.unread, ← hg.unread]
    ring1
  · change (∑ y, ((a.dst y).paid i + (g.dst y).paid i)) =
      a.src.paid i + g.src.paid i + (a.query + g.query)
    rw [sum_add_distrib, ha.pool, hg.pool]
    ring1

theorem stock_add_le {x y z : Stock I} (h : y ≤ z - x) : x + y ≤ z :=
  ⟨le_sub_iff_add_le'.mp h.1, fun i => le_sub_iff_add_le'.mp (h.2 i)⟩

theorem flow_add_le {a g f : Flow I Y} (h : g ≤ f - a) : a + g ≤ f :=
  ⟨stock_add_le h.1, le_sub_iff_add_le'.mp h.2.1, fun y => stock_add_le (h.2.2 y)⟩

/-- Fill the available gaps proportionally. Lean's division at zero returns zero. -/
def spread (amount : ℝ) (gap : Y → ℝ) (y : Y) : ℝ :=
  (amount / ∑ z, gap z) * gap y

theorem spread_spec {amount : ℝ} {gap : Y → ℝ} (hn : 0 ≤ amount)
    (hg : ∀ y, 0 ≤ gap y) (h : amount ≤ ∑ y, gap y) :
    (∑ y, spread amount gap y) = amount ∧
    ∀ y, 0 ≤ spread amount gap y ∧ spread amount gap y ≤ gap y := by
  unfold spread
  rw [← mul_sum]
  rcases (hn.trans h).eq_or_lt with hz | hp
  · have ha : amount = 0 := le_antisymm (h.trans hz.ge) hn
    simp [ha, hg]
  · refine ⟨div_mul_cancel₀ _ hp.ne', fun y => ⟨mul_nonneg (div_nonneg hn hp.le) (hg y), ?_⟩⟩
    exact mul_le_of_le_one_left (hg y) ((div_le_iff hp).mpr (by simpa))

/-- Keep the previous allocation. Use the query gap first, then distribute
the remaining increase to unread children. Each answer has its own paid pool. -/
def grow (a c : Flow I Y) (x : Stock I) : Flow I Y :=
  let q := min (x.u - a.src.u) (c.query - a.query)
  ⟨x, a.query + q, fun y =>
    ⟨(a.dst y).u + spread (x.u - a.src.u - q) (fun z => (c.dst z).u - (a.dst z).u) y,
     fun i => (a.dst y).paid i + spread (x.paid i - a.src.paid i + q)
       (fun z => (c.dst z).paid i - (a.dst z).paid i) y⟩⟩

/-- A deterministic extension for any finite alphabet. The caller supplies
only the current capacities, current coarser move and new parent masses. -/
theorem grow_spec {a c : Flow I Y} {x : Stock I} (ha : Valid a) (hc : Sufficient c)
    (h : a ≤ c) (hl : a.src ≤ x) (hu : x ≤ c.src) :
    Valid (grow a c x) ∧ a ≤ grow a c x ∧ grow a c x ≤ c := by
  let q := min (x.u - a.src.u) (c.query - a.query)
  have qn : 0 ≤ q := le_min (sub_nonneg.mpr hl.1) (sub_nonneg.mpr h.2.1)
  have qu : q ≤ c.query - a.query := min_le_right _ _
  have u := spread_spec (gap := fun z => (c.dst z).u - (a.dst z).u)
    (sub_nonneg.mpr (show q ≤ x.u - a.src.u from min_le_left _ _))
    (fun y => sub_nonneg.mpr (h.2.2 y).1) (by
      rw [sum_sub_distrib]
      apply sub_le_comm.mpr
      apply le_min
      · have e := sum_le_sum (s := univ) (fun y _ => (h.2.2 y).1)
        linarith only [e]
      · linarith only [ha.unread, hc.unread, hu.1])
  have p (i : I) := spread_spec (gap := fun z => (c.dst z).paid i - (a.dst z).paid i)
    (add_nonneg (sub_nonneg.mpr (hl.2 i)) qn)
    (fun y => sub_nonneg.mpr ((h.2.2 y).2 i)) (by
      rw [sum_sub_distrib]
      linarith only [qu, ha.pool i, hc.pool i, hu.2 i])
  have low : a ≤ grow a c x := by
    refine ⟨hl, le_add_of_nonneg_right qn, fun y => ⟨?_, fun i => ?_⟩⟩
    · exact le_add_of_nonneg_right (u.2 y).1
    · exact le_add_of_nonneg_right ((p i).2 y).1
  refine ⟨⟨flow_trans ha.nn low, ?_, fun i => ?_⟩, low, hu, ?_, fun y => ⟨?_, fun i => ?_⟩⟩
  · unfold grow
    dsimp only
    rw [sum_add_distrib, u.1]
    linarith only [ha.unread]
  · unfold grow
    dsimp only
    rw [sum_add_distrib, (p i).1, ha.pool]
    ring1
  · exact (le_sub_iff_add_le'.mp qu)
  · exact le_sub_iff_add_le'.mp (u.2 y).2
  · exact le_sub_iff_add_le'.mp ((p i).2 y).2


/-! ## Exact masses from row probabilities -/

structure Table (I Y : Type*) [Fintype Y] where
  row : I → Y → ℝ
  nn (i : I) (y : Y) : 0 ≤ row i y
  total (i : I) : ∑ y, row i y = 1

def child (P : I → ℝ) (T : Table I Y) (y : Y) (i : I) := P i * T.row i y

theorem child_nn {P : I → ℝ} (hP : 0 ≤ P) (T : Table I Y) (y : Y) :
    0 ≤ child P T y := fun i => mul_nonneg (hP i) (T.nn i y)

theorem row_sum (r P : I → ℝ) (T : Table I Y) (i : I) :
    ∑ y, r i * child P T y i = r i * P i := by
  unfold child
  rw [← mul_sum, ← mul_sum, T.total, mul_one]

variable [Fintype I] [Nonempty I]

def mass (r P : I → ℝ) : ℝ := univ.inf' univ_nonempty (fun i => r i * P i)

theorem mass_le (r P : I → ℝ) (i : I) : mass r P ≤ r i * P i :=
  inf'_le (fun j => r j * P j) (mem_univ i)

theorem le_mass {r P : I → ℝ} {x : ℝ} (h : ∀ i, x ≤ r i * P i) : x ≤ mass r P :=
  le_inf' _ _ (fun i _ => h i)

theorem mass_attained (r P : I → ℝ) : ∃ i, mass r P = r i * P i := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset I).Nonempty)
    (fun j => r j * P j)
  exact ⟨i, hi⟩

theorem mass_nn {r P : I → ℝ} (hr : 0 ≤ r) (hP : 0 ≤ P) : 0 ≤ mass r P :=
  le_mass fun i => mul_nonneg (hr i) (hP i)

theorem mass_mono {r s P : I → ℝ} (h : r ≤ s) (hP : 0 ≤ P) : mass r P ≤ mass s P :=
  le_mass fun i => (mass_le r P i).trans (mul_le_mul_of_nonneg_right (h i) (hP i))

theorem mass_sum_le (r P : I → ℝ) (T : Table I Y) :
    (∑ y, mass r (child P T y)) ≤ mass r P :=
  le_mass fun i => (sum_le_sum (fun y _ => mass_le r (child P T y) i)).trans_eq
    (row_sum r P T i)

def paid (r P : I → ℝ) (i : I) := r i * P i - mass r P

def first (r P : I → ℝ) (T : Table I Y) := mass r P - ∑ y, mass r (child P T y)

def fullStock (r P : I → ℝ) : Stock I := ⟨mass r P, paid r P⟩

def full (r P : I → ℝ) (T : Table I Y) : Flow I Y :=
  ⟨fullStock r P, first r P T, fun y => fullStock r (child P T y)⟩

theorem paid_sum (r P : I → ℝ) (T : Table I Y) (i : I) :
    ∑ y, paid r (child P T y) i = paid r P i + first r P T := by
  unfold paid first
  rw [sum_sub_distrib, row_sum]
  ring1

theorem fullStock_nn {r P : I → ℝ} (hr : 0 ≤ r) (hP : 0 ≤ P) : 0 ≤ fullStock r P :=
  ⟨mass_nn hr hP, fun i => sub_nonneg.mpr (mass_le r P i)⟩

theorem full_valid {r P : I → ℝ} (hr : 0 ≤ r) (hP : 0 ≤ P) (T : Table I Y) :
    Valid (full r P T) := by
  refine ⟨⟨fullStock_nn hr hP, sub_nonneg.mpr (mass_sum_le r P T),
    fun y => fullStock_nn hr (child_nn hP T y)⟩, ?_, paid_sum r P T⟩
  change (∑ y, mass r (child P T y)) + first r P T = mass r P
  unfold first
  ring1

/-! ## One simultaneous minimizing ray for each paid answer -/

/-- Closed box in ray coordinates. The ratio bound is the exponential of
a log-width bound. Pinning is needed only for the root quotas. -/
structure Box (I : Type*) where
  lo : I → ℝ
  hi : I → ℝ
  factor : ℝ
  low : 0 ≤ lo
  ordered : lo ≤ hi
  ge_one : 1 ≤ factor
  width (i : I) : hi i ≤ factor * lo i

namespace Box

variable {b d : Box I} {r P : I → ℝ}

def Contains (b : Box I) (r : I → ℝ) := b.lo ≤ r ∧ r ≤ b.hi

def Refines (d b : Box I) := b.lo ≤ d.lo ∧ d.hi ≤ b.hi ∧ d.factor ≤ b.factor

theorem pos (b : Box I) : 0 < b.factor := zero_lt_one.trans_le b.ge_one

theorem Contains.nn (h : b.Contains r) : 0 ≤ r := b.low.trans h.1

theorem Refines.contains (h : d.Refines b) (hr : d.Contains r) : b.Contains r :=
  ⟨h.1.trans hr.1, hr.2.trans h.2.1⟩

def corner (b : Box I) (i j : I) : ℝ := by
  classical
  exact if j = i then b.lo j else b.hi j

theorem corner_mem (b : Box I) (i : I) : b.Contains (b.corner i) := by
  constructor <;> intro j <;> unfold corner <;> split <;> first | exact le_rfl | exact b.ordered j

/-- The paid capacity of the audit. -/
def D (b : Box I) (P : I → ℝ) (i : I) := max 0 (b.lo i * P i - mass b.hi P)

theorem D_le (hr : b.Contains r) (hP : 0 ≤ P) (i : I) : b.D P i ≤ paid r P i :=
  max_le (sub_nonneg.mpr (mass_le r P i))
    (sub_le_sub (mul_le_mul_of_nonneg_right (hr.1 i) (hP i)) (mass_mono hr.2 hP))

/-- The witness depends on the answer and the box alone, even at ties. -/
theorem corner_eq (b : Box I) (hP : 0 ≤ P) (i : I) :
    paid (b.corner i) P i = b.D P i := by
  apply le_antisymm _ (D_le (b.corner_mem i) hP i)
  obtain ⟨j, hj⟩ := mass_attained (b.corner i) P
  unfold paid
  rw [hj]
  by_cases h : j = i
  · subst j
    rw [sub_self]
    exact le_max_left _ _
  · have h1 : b.corner i i = b.lo i := by simp [corner]
    have h2 : b.corner i j = b.hi j := by simp [corner, h]
    rw [h1, h2]
    exact (sub_le_sub_left (mass_le b.hi P j) _).trans (le_max_right _ _)

/-- Subtract any common paid coordinate. The same corner still works. -/
theorem corner_after (b : Box I) (hP : 0 ≤ P) (i : I) (z : ℝ) :
    paid (b.corner i) P i - z = b.D P i - z ∧
    ∀ s, b.Contains s → b.D P i - z ≤ paid s P i - z :=
  ⟨congrArg (· - z) (b.corner_eq hP i), fun _ hs => sub_le_sub_right (D_le hs hP i) z⟩

/-- One corner witnesses all children, including when the minimizing
record in the definition of the common mass changes from child to child. -/
theorem corner_balance (b : Box I) (hP : 0 ≤ P) (T : Table I Y) (i : I) :
    ∑ y, b.D (child P T y) i = b.D P i + first (b.corner i) P T := by
  rw [← b.corner_eq hP, ← paid_sum]
  exact sum_congr rfl fun y _ => (b.corner_eq (child_nn hP T y) i).symm

theorem paid_extension (b : Box I) (hP : 0 ≤ P) (T : Table I Y) {q : ℝ}
    (hq : ∀ s, b.Contains s → q ≤ first s P T) (i : I) :
    b.D P i + q ≤ ∑ y, b.D (child P T y) i := by
  rw [b.corner_balance hP]
  exact add_le_add_left (hq _ (b.corner_mem i)) _


/-! ## Multiplicative unread reserve and refinement -/

def C (b : Box I) (t : ℕ) (P : I → ℝ) := mass b.lo P / b.factor ^ t

def Q (b : Box I) (P : I → ℝ) (T : Table I Y) :=
  max 0 (mass b.lo P - ∑ y, mass b.hi (child P T y))

theorem Q_le (hr : b.Contains r) (hP : 0 ≤ P) (T : Table I Y) :
    b.Q P T ≤ first r P T :=
  max_le (sub_nonneg.mpr (mass_sum_le r P T)) (sub_le_sub (mass_mono hr.1 hP)
    (sum_le_sum fun y _ => mass_mono hr.2 (child_nn hP T y)))

theorem mass_width (b : Box I) (hP : 0 ≤ P) :
    mass b.hi P ≤ b.factor * mass b.lo P := by
  obtain ⟨i, hi⟩ := mass_attained b.lo P
  rw [hi, ← mul_assoc]
  exact (mass_le b.hi P i).trans (mul_le_mul_of_nonneg_right (b.width i) (hP i))

theorem pow_ge_one (b : Box I) (t : ℕ) : 1 ≤ b.factor ^ t := by
  simpa using pow_le_pow_left (zero_le_one : (0 : ℝ) ≤ 1) b.ge_one t

theorem C_split (b : Box I) (hP : 0 ≤ P) (T : Table I Y) (t : ℕ) :
    b.C (t+1) P ≤ (∑ y, b.C t (child P T y)) + b.Q P T := by
  have w : (∑ y, mass b.hi (child P T y)) ≤
      b.factor * ∑ y, mass b.lo (child P T y) := by
    rw [mul_sum]
    exact sum_le_sum fun y _ => b.mass_width (child_nn hP T y)
  have hq : mass b.lo P - (∑ y, mass b.hi (child P T y)) ≤ b.Q P T := le_max_right _ _
  have qq := le_mul_of_one_le_right (show 0 ≤ b.Q P T from le_max_left _ _)
    (b.pow_ge_one (t+1))
  unfold C
  rw [← sum_div, div_le_iff (pow_pos b.pos _), add_mul, pow_succ, ← mul_assoc,
    div_mul_cancel₀ _ (pow_pos b.pos t).ne']
  rw [pow_succ] at qq
  linarith only [w, hq, qq]

def cap (b : Box I) (t : ℕ) (P : I → ℝ) : Stock I := ⟨b.C t P, b.D P⟩

/-- The parameter t counts the calls left *after* this emission. -/
def limits (b : Box I) (t : ℕ) (P : I → ℝ) (T : Table I Y) : Flow I Y :=
  ⟨b.cap (t+1) P, b.Q P T, fun y => b.cap t (child P T y)⟩

theorem limits_sufficient (b : Box I) (hP : 0 ≤ P) (T : Table I Y) (t : ℕ) :
    Sufficient (b.limits t P T) :=
  ⟨b.C_split hP T t, b.paid_extension hP T (fun _ hr => Q_le hr hP T)⟩

theorem cap_nn (b : Box I) (hP : 0 ≤ P) (t : ℕ) : 0 ≤ b.cap t P :=
  ⟨div_nonneg (mass_nn b.low hP) (pow_pos b.pos t).le, fun _ => le_max_left _ _⟩

theorem limits_nn (b : Box I) (hP : 0 ≤ P) (T : Table I Y) (t : ℕ) :
    0 ≤ b.limits t P T :=
  ⟨b.cap_nn hP _, le_max_left _ _, fun y => b.cap_nn (child_nn hP T y) _⟩

theorem Refines.cap_le (h : d.Refines b) (hP : 0 ≤ P) (t : ℕ) : b.cap t P ≤ d.cap t P :=
  ⟨(div_le_div_of_nonneg_left (mass_nn b.low hP) (pow_pos d.pos t)
    (pow_le_pow_left d.pos.le h.2.2 t)).trans
    (div_le_div_of_nonneg_right (mass_mono h.1 hP) (pow_pos d.pos t).le),
    fun i => max_le_max le_rfl
      (sub_le_sub (mul_le_mul_of_nonneg_right (h.1 i) (hP i)) (mass_mono h.2.1 hP))⟩

theorem Refines.limits_le (h : d.Refines b) (hP : 0 ≤ P) (T : Table I Y) (t : ℕ) :
    b.limits t P T ≤ d.limits t P T :=
  ⟨h.cap_le hP _, max_le_max le_rfl (sub_le_sub (mass_mono h.1 hP)
      (sum_le_sum fun y _ => mass_mono h.2.1 (child_nn hP T y))),
    fun y => h.cap_le (child_nn hP T y) _⟩

def singleton (r : I → ℝ) (hr : 0 ≤ r) : Box I :=
  ⟨r, r, 1, hr, le_rfl, le_rfl, fun _ => (one_mul _).ge⟩

theorem singleton_cap (hr : 0 ≤ r) (P : I → ℝ) (t : ℕ) :
    (singleton r hr).cap t P = fullStock r P := by
  have h (i : I) : max 0 (r i * P i - mass r P) = r i * P i - mass r P :=
    max_eq_right (sub_nonneg.mpr (mass_le r P i))
  unfold cap fullStock
  congr 1
  · simp [C, singleton]
  · funext i
    exact h i

theorem singleton_exact (hr : 0 ≤ r) (P : I → ℝ) (T : Table I Y) (t : ℕ) :
    (singleton r hr).limits t P T = full r P T := by
  unfold limits full
  simp only [singleton_cap]
  have h : (singleton r hr).Q P T = first r P T :=
    max_eq_right (sub_nonneg.mpr (mass_sum_le r P T))
  rw [h]

theorem limits_le_full (hr : b.Contains r) (hP : 0 ≤ P) (T : Table I Y) (t : ℕ) :
    b.limits t P T ≤ full r P T := by
  have h : (singleton r hr.nn).Refines b := ⟨hr.1, hr.2, b.ge_one⟩
  rw [← singleton_exact hr.nn P T t]
  exact h.limits_le hP T t

/-- One refinement, including the two valid differences on either side of it. -/
theorem refine_step {T : Table I Y} {a : Flow I Y} {x : Stock I} {t : ℕ}
    (hP : 0 ≤ P) (h : d.Refines b) (ha : Valid a) (hc : a ≤ b.limits t P T)
    (hl : a.src ≤ x) (hu : x ≤ d.cap (t+1) P) :
    let g := grow a (d.limits t P T) x
    Valid g ∧ a ≤ g ∧ g ≤ d.limits t P T ∧ Valid (g - a) ∧
      ∀ s, d.Contains s → Valid (full s P T - g) := by
  obtain ⟨vg, ag, gc⟩ := grow_spec ha (d.limits_sufficient hP T t)
    (flow_trans hc (h.limits_le hP T t)) hl hu
  exact ⟨vg, ag, gc, vg.residual ha ag, fun _ hs =>
    (full_valid hs.nn hP T).residual vg (flow_trans gc (limits_le_full hs hP T t))⟩


/-! ## Additive reserve after a common subtraction

The reference belongs to the box. Only the perturbation estimate uses
it. Paid coordinates always use their own simultaneous minimizing rays.
-/

variable {s : I → ℝ} {δ : ℝ}

structure Relative (b : Box I) (s : I → ℝ) (δ : ℝ) : Prop where
  ref : b.Contains s
  nn : 0 ≤ δ
  lower (i : I) : (1 - δ) * s i ≤ b.lo i
  upper (i : I) : b.hi i ≤ (1 + δ) * s i

theorem relative_lo (b : Box I) : b.Relative b.lo (b.factor - 1) := by
  refine ⟨⟨le_rfl, b.ordered⟩, sub_nonneg.mpr b.ge_one, fun i => ?_, fun i => ?_⟩
  · exact mul_le_of_le_one_left (b.low i) (sub_le_self _ (sub_nonneg.mpr b.ge_one))
  · rw [add_sub_cancel]
    exact b.width i

theorem Relative.mass_bounds (h : b.Relative s δ) (hr : b.Contains r) (hP : 0 ≤ P) :
    (1 - δ) * mass s P ≤ mass r P ∧ mass r P ≤ (1 + δ) * mass s P := by
  constructor
  · rcases le_total 0 (1 - δ) with hn | hn
    · apply le_mass
      intro i
      refine (mul_le_mul_of_nonneg_left (mass_le s P i) hn).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((h.lower i).trans (hr.1 i)) (hP i)
    · exact (mul_nonpos_of_nonpos_of_nonneg hn (mass_nn h.ref.nn hP)).trans (mass_nn hr.nn hP)
  · obtain ⟨i, hi⟩ := mass_attained s P
    rw [hi, ← mul_assoc]
    exact (mass_le r P i).trans (mul_le_mul_of_nonneg_right ((hr.2 i).trans (h.upper i)) (hP i))

theorem Relative.first_bound (h : b.Relative s δ) (hr : b.Contains r) (hP : 0 ≤ P)
    (T : Table I Y) : first s P T - 2 * δ * mass s P ≤ first r P T := by
  have e : (∑ y, mass r (child P T y)) ≤ (1 + δ) * ∑ y, mass s (child P T y) := by
    rw [mul_sum]
    exact sum_le_sum fun y _ => (h.mass_bounds hr (child_nn hP T y)).2
  have k := mul_le_mul_of_nonneg_left (mass_sum_le s P T) h.nn
  unfold first
  linarith only [e, k, (h.mass_bounds hr hP).1]

def tax (t : ℕ) (δ : ℝ) := (2 * (t : ℝ) + 1) * δ

theorem tax_ge (hd : 0 ≤ δ) (t : ℕ) : δ ≤ tax t δ :=
  le_mul_of_one_le_left hd (le_add_of_nonneg_left (mul_nonneg (by norm_num) (Nat.cast_nonneg t)))

def safeU (s P : I → ℝ) (δ : ℝ) (t : ℕ) (old : ℝ) :=
  max 0 (mass s P - old - tax t δ * mass s P)

def safeQ (s P : I → ℝ) (T : Table I Y) (δ old : ℝ) :=
  max 0 (first s P T - old - 2 * δ * mass s P)

def spare (b : Box I) (s P : I → ℝ) (δ : ℝ) (t : ℕ) (z : Stock I) : Stock I :=
  ⟨safeU s P δ t z.u, fun i => b.D P i - z.paid i⟩

def reserve (b : Box I) (s P : I → ℝ) (T : Table I Y) (δ : ℝ) (t : ℕ)
    (a : Flow I Y) : Flow I Y :=
  ⟨b.spare s P δ (t+1) a.src, safeQ s P T δ a.query,
    fun y => b.spare s (child P T y) δ t (a.dst y)⟩

/-- The subtraction must be the same for all rays. -/
def Common (b : Box I) (P : I → ℝ) (T : Table I Y) (a : Flow I Y) :=
  ∀ r, b.Contains r → a ≤ full r P T

theorem spare_nn (b : Box I) (s : I → ℝ) (δ : ℝ) (hP : 0 ≤ P) (t : ℕ) {z : Stock I}
    (hz : ∀ r, b.Contains r → z ≤ fullStock r P) : 0 ≤ b.spare s P δ t z := by
  refine ⟨le_max_left _ _, fun i => sub_nonneg.mpr ?_⟩
  rw [← b.corner_eq hP i]
  exact (hz _ (b.corner_mem i)).2 i

theorem Relative.spare_le (h : b.Relative s δ) (hr : b.Contains r) (hP : 0 ≤ P)
    (t : ℕ) {z : Stock I} (hz : z ≤ fullStock r P) :
    b.spare s P δ t z ≤ fullStock r P - z := by
  refine ⟨max_le (sub_nonneg.mpr hz.1) ?_, fun i => sub_le_sub_right (D_le hr hP i) _⟩
  change mass s P - z.u - tax t δ * mass s P ≤ mass r P - z.u
  have k := mul_le_mul_of_nonneg_right (tax_ge h.nn t) (mass_nn h.ref.nn hP)
  linarith only [k, (h.mass_bounds hr hP).1]

theorem Relative.safeQ_le (h : b.Relative s δ) (hr : b.Contains r) (hP : 0 ≤ P)
    (T : Table I Y) {z : ℝ} (hz : z ≤ first r P T) :
    safeQ s P T δ z ≤ first r P T - z :=
  max_le (sub_nonneg.mpr hz) (by linarith only [h.first_bound hr hP T])

variable {T : Table I Y} {a : Flow I Y}

theorem Relative.reserve_le (h : b.Relative s δ) (hr : b.Contains r) (hP : 0 ≤ P)
    (ha : a ≤ full r P T) (t : ℕ) : b.reserve s P T δ t a ≤ full r P T - a :=
  ⟨h.spare_le hr hP _ ha.1, h.safeQ_le hr hP T ha.2.1,
    fun y => h.spare_le hr (child_nn hP T y) _ (ha.2.2 y)⟩

theorem Common.reserve_nn (ha : b.Common P T a) (s : I → ℝ) (δ : ℝ) (hP : 0 ≤ P) (t : ℕ) :
    0 ≤ b.reserve s P T δ t a :=
  ⟨b.spare_nn s δ hP _ (fun r hr => (ha r hr).1), le_max_left _ _,
    fun y => b.spare_nn s δ (child_nn hP T y) _ (fun r hr => (ha r hr).2.2 y)⟩

theorem safeU_split (s P : I → ℝ) (hd : 0 ≤ δ) (ha : Valid a) (T : Table I Y) (t : ℕ) :
    safeU s P δ (t+1) a.src.u ≤
      (∑ y, safeU s (child P T y) δ t (a.dst y).u) + safeQ s P T δ a.query := by
  apply max_le
  · exact add_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (le_max_left _ _)
  · have w : (∑ y, (mass s (child P T y) - (a.dst y).u -
        tax t δ * mass s (child P T y))) ≤ ∑ y, safeU s (child P T y) δ t (a.dst y).u :=
      sum_le_sum fun _ _ => le_max_right _ _
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum] at w
    have q : first s P T - a.query - 2 * δ * mass s P ≤ safeQ s P T δ a.query :=
      le_max_right _ _
    have e : tax (t+1) δ = tax t δ + 2 * δ := by
      unfold tax
      rw [Nat.cast_succ]
      ring1
    rw [e]
    unfold first at q
    have k := mul_le_mul_of_nonneg_left (mass_sum_le s P T) (hd.trans (tax_ge hd t))
    linarith only [w, q, k, ha.unread]

theorem Relative.reserve_sufficient (h : b.Relative s δ) (hP : 0 ≤ P) (ha : Valid a)
    (hc : b.Common P T a) (t : ℕ) : Sufficient (b.reserve s P T δ t a) := by
  refine ⟨safeU_split s P h.nn ha T t, fun i => ?_⟩
  change b.D P i - a.src.paid i + safeQ s P T δ a.query ≤
    ∑ y, (b.D (child P T y) i - (a.dst y).paid i)
  rw [sum_sub_distrib, b.corner_balance hP, ha.pool]
  have k := h.safeQ_le (b.corner_mem i) hP T (hc _ (b.corner_mem i)).2.1
  linarith only [k]

/-- Extract any prescribed stock under the additive reserve. The cumulative
allocation is reusable on any subbox. Every ray retains a valid residual. -/
theorem extract {x : Stock I} {t : ℕ} (h : b.Relative s δ) (hP : 0 ≤ P) (ha : Valid a)
    (hc : b.Common P T a) (hl : 0 ≤ x) (hu : x ≤ b.spare s P δ (t+1) a.src) :
    let g := grow 0 (b.reserve s P T δ t a) x
    Valid g ∧ g ≤ b.reserve s P T δ t a ∧ Valid (a + g) ∧ b.Common P T (a + g) ∧
      ∀ r, b.Contains r → Valid (full r P T - a - g) := by
  obtain ⟨vg, _, gc⟩ := grow_spec valid_zero (h.reserve_sufficient hP ha hc t)
    (hc.reserve_nn s δ hP t) hl hu
  refine ⟨vg, gc, ha.combine vg, fun r hr => ?_, fun r hr => ?_⟩
  · exact flow_add_le (flow_trans gc (h.reserve_le hr hP (hc r hr) t))
  exact ((full_valid hr.nn hP T).residual ha (hc r hr)).residual vg
    (flow_trans gc (h.reserve_le hr hP (hc r hr) t))

theorem Common.restrict (hc : b.Common P T a) (h : d.Refines b) : d.Common P T a :=
  fun r hr => hc r (h.contains hr)


/-! ## Iterating the nested construction

Box j holds the cumulative allocation at stage j+1. Stage zero is empty.
The implementation of a stage has no argument for the exact ray, the
number of finer stages, or any future table.
-/

def before (x : ℕ → Stock I) : ℕ → Stock I
  | 0 => 0
  | j+1 => x j

def stage (B : ℕ → Box I) (t : ℕ) (P : I → ℝ) (T : Table I Y)
    (x : ℕ → Stock I) : ℕ → Flow I Y
  | 0 => 0
  | j+1 => grow (stage B t P T x j) ((B j).limits t P T) (x j)

def next (B : ℕ → Box I) (t : ℕ) (P : I → ℝ) (T : Table I Y)
    (x : ℕ → Stock I) (y : Y) (j : ℕ) : Stock I :=
  (stage B t P T x (j+1)).dst y

variable {B : ℕ → Box I} {n t : ℕ} {x : ℕ → Stock I}

theorem stage_src (B : ℕ → Box I) (t : ℕ) (P : I → ℝ) (T : Table I Y)
    (x : ℕ → Stock I) (j : ℕ) :
    (stage B t P T x j).src = before x j := by cases j <;> rfl

theorem stage_dst (B : ℕ → Box I) (t : ℕ) (P : I → ℝ) (T : Table I Y)
    (x : ℕ → Stock I) (y : Y) (j : ℕ) :
    (stage B t P T x j).dst y = before (next B t P T x y) j := by cases j <;> rfl

/-- Only the first n boxes and parent stocks are constrained. -/
structure Ready (B : ℕ → Box I) (n t : ℕ) (r P : I → ℝ) (x : ℕ → Stock I) : Prop where
  ray : 0 ≤ r
  prob : 0 ≤ P
  contains (j : ℕ) : j < n → (B j).Contains r
  finer (j : ℕ) : j+1 < n → (B (j+1)).Refines (B j)
  order (j : ℕ) : j < n → before x j ≤ x j
  bound (j : ℕ) : j < n → x j ≤ (B j).cap t P

theorem Ready.fill (h : Ready B n (t+1) r P x) (T : Table I Y) (j : ℕ) (hj : j < n) :
    let L := stage B t P T x
    Valid (L (j+1)) ∧ L j ≤ L (j+1) ∧ L (j+1) ≤ (B j).limits t P T := by
  induction j with
  | zero =>
    exact grow_spec valid_zero ((B 0).limits_sufficient h.prob T t)
      ((B 0).limits_nn h.prob T t) (h.order 0 hj) (h.bound 0 hj)
  | succ j ih =>
    obtain ⟨v, _, c⟩ := ih (Nat.lt_of_succ_lt hj)
    exact grow_spec v ((B (j+1)).limits_sufficient h.prob T t)
      (flow_trans c ((h.finer j hj).limits_le h.prob T t)) (h.order _ hj) (h.bound _ hj)

theorem Ready.covered (h : Ready B n (t+1) r P x) (T : Table I Y) (j : ℕ) (hj : j ≤ n) :
    Valid (stage B t P T x j) ∧ stage B t P T x j ≤ full r P T := by
  cases j with
  | zero => exact ⟨valid_zero, (full_valid h.ray h.prob T).nn⟩
  | succ j =>
    obtain ⟨v, _, c⟩ := h.fill T j hj
    exact ⟨v, flow_trans c (limits_le_full (h.contains j hj) h.prob T t)⟩

theorem Ready.advance (h : Ready B n (t+1) r P x) (T : Table I Y) (y : Y) :
    Ready B n t r (child P T y) (next B t P T x y) := by
  refine ⟨h.ray, child_nn h.prob T y, h.contains, h.finer, fun j hj => ?_, fun j hj => ?_⟩
  · rw [← stage_dst]
    exact (h.fill T j hj).2.1.2.2 y
  · exact (h.fill T j hj).2.2.2.2 y

theorem Ready.final_bound (h : Ready B n t r P x) : before x n ≤ fullStock r P := by
  cases n with
  | zero => exact fullStock_nn h.ray h.prob
  | succ j =>
    have hr := h.contains j (Nat.lt_succ_self j)
    have sub : (singleton r h.ray).Refines (B j) := ⟨hr.1, hr.2, (B j).ge_one⟩
    rw [← singleton_cap h.ray P t]
    exact stock_trans (h.bound j (Nat.lt_succ_self j)) (sub.cap_le h.prob t)

universe v

/-- Every next table, on any finite alphabet, is quantified *inside* the
recursion. At the deadline only nonnegative terminal differences remain. -/
def Runs (B : ℕ → Box I) (n : ℕ) (r : I → ℝ) :
    ℕ → (I → ℝ) → (ℕ → Stock I) → Prop
  | 0, P, x =>
      (∀ j, j < n → 0 ≤ x j - before x j) ∧ 0 ≤ fullStock r P - before x n
  | t+1, P, x =>
      ∀ (Y : Type v) [Fintype Y] (T : Table I Y),
        let L := stage B t P T x
        (∀ j, j < n → Valid (L (j+1) - L j)) ∧ Valid (full r P T - L n) ∧
        ∀ y, Runs B n r t (child P T y) (next B t P T x y)

theorem Ready.runs (h : Ready B n t r P x) : Runs B n r t P x := by
  induction t generalizing P x with
  | zero =>
    exact ⟨fun j hj => stock_diff (h.order j hj), stock_diff h.final_bound⟩
  | succ t ih =>
    rw [Runs]
    intro Y _ T
    obtain ⟨v, le⟩ := h.covered T n le_rfl
    refine ⟨fun j hj => ?_, (full_valid h.ray h.prob T).residual v le,
      fun y => ih (h.advance T y)⟩
    obtain ⟨vj, inc, _⟩ := h.fill T j hj
    exact vj.residual (h.covered T j hj.le).1 inc

/-! ## Root quotas and the exact last level -/


def Normal (r : I → ℝ) := (∀ i, 1 ≤ r i) ∧ ∃ i, r i = 1

def Pinned (b : Box I) := (∀ i, 1 ≤ b.lo i) ∧ ∃ i, b.hi i = 1

theorem Normal.nn (hr : Normal r) : 0 ≤ r := fun i => zero_le_one.trans (hr.1 i)

theorem Normal.unit (hr : Normal r) : mass r 1 = 1 := by
  obtain ⟨i, hi⟩ := hr.2
  apply le_antisymm
  · simpa [hi] using mass_le r 1 i
  · exact le_mass fun j => by simpa using hr.1 j

theorem Pinned.normal (hb : b.Pinned) (hr : b.Contains r) : Normal r := by
  have low (i : I) := (hb.1 i).trans (hr.1 i)
  obtain ⟨i, hi⟩ := hb.2
  exact ⟨low, i, le_antisymm ((hr.2 i).trans_eq hi) (low i)⟩

def root (I : Type*) (u : ℝ) : Stock I := ⟨u, fun _ => 0⟩

theorem Pinned.root_fit (hb : b.Pinned) {u : ℝ} (hu : u ≤ 1 / b.factor ^ t) :
    root I u ≤ b.cap t 1 := by
  have h := (hb.normal (show b.Contains b.lo from ⟨le_rfl, b.ordered⟩)).unit
  refine ⟨?_, fun _ => le_max_left _ _⟩
  change u ≤ mass b.lo 1 / b.factor ^ t
  rwa [h]

/-- The additive rule recovers the residual root quota in the plan. -/
theorem Pinned.spare_root (hb : b.Pinned) (h : b.Relative s δ) {z : Stock I}
    (hz : ∀ r, b.Contains r → z ≤ fullStock r 1) (t : ℕ) :
    root I (max 0 (1 - z.u - (2 * (t : ℝ) + 1) * δ)) ≤ b.spare s 1 δ t z := by
  refine ⟨?_, (b.spare_nn s δ (P := 1) (fun _ => zero_le_one) t hz).2⟩
  change max 0 _ ≤ safeU s 1 δ t z.u
  unfold safeU tax
  rw [(hb.normal h.ref).unit, mul_one]

theorem inverse_power (b : Box I) (t : ℕ) :
    1 - (t : ℝ) * (b.factor - 1) ≤ 1 / b.factor ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : 1 / b.factor ^ (t+1) * b.factor = 1 / b.factor ^ t := by
      apply (eq_div_iff (pow_pos b.pos t).ne').mpr
      rw [mul_assoc, ← pow_succ', div_mul_cancel₀ _ (pow_pos b.pos _).ne']
    have k := mul_le_mul_of_nonneg_right
      (div_le_self zero_le_one (b.pow_ge_one (t+1))) (sub_nonneg.mpr b.ge_one)
    rw [Nat.cast_succ]
    linarith only [h, k, ih]

def tail (j : ℕ) := (1 / 2 : ℝ) ^ j

def quota (I : Type*) (j : ℕ) := root I (1 - tail (j+1))

theorem tail_step (j : ℕ) : tail j = tail (j+1) + tail (j+1) := by
  unfold tail
  rw [pow_succ]
  ring1

theorem before_quota (I : Type*) (j : ℕ) :
    before (quota I) j = root I (1 - tail j) := by
  cases j with
  | zero =>
    have h : 1 - tail 0 = 0 := by simp [tail]
    rw [h]
    rfl
  | succ => rfl

theorem quota_increment (I : Type*) (j : ℕ) :
    quota I j - before (quota I) j = root I (tail (j+1)) := by
  rw [before_quota]
  change Stock.mk (1 - tail (j+1) - (1 - tail j)) (fun _ : I => (0 : ℝ) - 0) = _
  have h : 1 - tail (j+1) - (1 - tail j) = tail (j+1) := by linarith only [tail_step j]
  rw [h, sub_self]
  rfl

/-- Only the exact remainder carries initial paid paths. -/
theorem exact_root (hr : Normal r) (n : ℕ) :
    fullStock r 1 - before (quota I) n = ⟨tail n, fun i => r i - 1⟩ := by
  rw [before_quota]
  change Stock.mk (mass r 1 - (1 - tail n)) (fun i => r i * (1 : I → ℝ) i - mass r 1 - 0) = _
  simp [hr.unit]

theorem quota_fit (hp : b.Pinned) {H : ℕ} (hH : 0 < H) (j : ℕ)
    (hw : b.factor ≤ 1 + tail (j+1) / H) : quota I j ≤ b.cap H 1 := by
  have hn : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have w : b.factor - 1 ≤ tail (j+1) / H := by linarith only [hw]
  apply hp.root_fit
  exact (sub_le_sub_left (by rw [mul_comm]; exact (le_div_iff hn).mp w) 1).trans
    (b.inverse_power H)

/-- The dyadic schedule, including zero coarse levels. The exact ray is
needed only to complete the last difference. -/
theorem schedule {H : ℕ} (hH : 0 < H) (hr : Normal r)
    (hm : ∀ j, j < n → (B j).Contains r)
    (hp : ∀ j, j < n → (B j).Pinned)
    (hf : ∀ j, j+1 < n → (B (j+1)).Refines (B j))
    (hw : ∀ j, j < n → (B j).factor ≤ 1 + tail (j+1) / H) :
    Runs B n r H 1 (quota I) ∧
    (∀ j, j < n → quota I j - before (quota I) j = root I (tail (j+1))) ∧
    fullStock r 1 - before (quota I) n = ⟨tail n, fun i => r i - 1⟩ := by
  refine ⟨Ready.runs ?_, fun j _ => quota_increment I j, exact_root hr n⟩
  refine ⟨hr.nn, fun _ => zero_le_one, hm, hf, fun j _ => ?_,
    fun j hj => quota_fit (hp j hj) hH j (hw j hj)⟩
  rw [before_quota]
  have hn : 0 ≤ tail (j+1) := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _
  exact ⟨sub_le_sub_left (by linarith only [tail_step j, hn]) _, fun _ => le_rfl⟩


/-! ## A two-ray obstruction

Componentwise minima over an arbitrary finite menu need not suffice.
The pinned record is none. Raising either one of the other two
coordinates moves its entire paid deficit to a different letter.
-/

namespace Obstruction

def ray (a : Bool) : Option Bool → ℝ
  | none => 1
  | some j => if j = a then 2 else 1

def test : Table (Option Bool) Bool where
  row i y := match i with
    | none => 1 / 2
    | some j => if y = j then 1 / 4 else 3 / 4
  nn i y := by cases i with
    | none => norm_num
    | some j => cases y <;> cases j <;> norm_num
  total i := by
    rw [Fintype.sum_bool]
    cases i with
    | none => norm_num
    | some j => cases j <;> norm_num

theorem normalized (a : Bool) : Normal (ray a) := by
  refine ⟨fun i => ?_, none, rfl⟩
  cases i with
  | none => exact le_rfl
  | some j => cases j <;> cases a <;> norm_num [ray]

theorem at_child (a y : Bool) :
    mass (ray a) (child 1 test y) = if y = a then 1/2 else 1/4 := by
  apply le_antisymm
  · by_cases h : y = a
    · exact (mass_le _ _ none).trans (by norm_num [child, test, ray, h])
    · exact (mass_le _ _ (some y)).trans (by norm_num [child, test, ray, h])
  · apply le_mass
    intro i
    cases i with
    | none => cases a <;> cases y <;> norm_num [child, test, ray]
    | some j => cases a <;> cases y <;> cases j <;> norm_num [child, test, ray]

/-- Each exact query is 1/4, yet no positive part of it can be shared.
The missing rectangular corner raises both free coordinates together. -/
theorem crossed :
    (∀ a, Normal (ray a) ∧ first (ray a) 1 test = 1/4) ∧
    ∀ g : Flow (Option Bool) Bool, Valid g →
      (∀ a, g ≤ full (ray a) 1 test) → g.query = 0 := by
  constructor
  · intro a
    refine ⟨normalized a, ?_⟩
    unfold first
    rw [(normalized a).unit, Fintype.sum_bool, at_child, at_child]
    cases a <;> norm_num
  · intro g hg hc
    have zero (y : Bool) : (g.dst y).paid none = 0 := by
      apply le_antisymm _ ((hg.nn.2.2 y).2 none)
      apply ((hc y).2.2 y).2 none |>.trans
      change paid (ray y) (child 1 test y) none ≤ 0
      unfold paid
      rw [at_child]
      norm_num [ray, child, test]
    have e := hg.pool none
    rw [sum_eq_zero (fun y _ => zero y)] at e
    have k : 0 ≤ g.src.paid none := hg.nn.1.2 none
    have q : 0 ≤ g.query := hg.nn.2.1
    linarith only [k, q, e]

end Obstruction
end Box


/-! ## Execution and reconstruction -/

/-- Multiplying a conditional probability back by its pool recovers the
prescribed mass, including when the whole pool vanishes. -/
theorem recover {w p : ℝ} (hw : 0 ≤ w) (hp : w ≤ p) : p * (w / p) = w := by
  rcases (hw.trans hp).eq_or_lt with hz | h
  · have z := le_antisymm (hp.trans hz.ge) hw
    rw [z, zero_div, mul_zero]
  · exact mul_div_cancel₀ _ h.ne'

theorem Valid.unread_kernel {a : Flow I Y} (ha : Valid a) :
    let u := a.src.u
    (∀ y, 0 ≤ (a.dst y).u / u) ∧ 0 ≤ a.query / u ∧
    (0 < u → (∑ y, (a.dst y).u / u) + a.query / u = 1) ∧
    (∀ y, u * ((a.dst y).u / u) = (a.dst y).u) ∧ u * (a.query / u) = a.query := by
  have nn (y : Y) : 0 ≤ (a.dst y).u := (ha.nn.2.2 y).1
  have hn : 0 ≤ a.src.u := ha.nn.1.1
  have hq : 0 ≤ a.query := ha.nn.2.1
  refine ⟨fun y => div_nonneg (nn y) hn, div_nonneg hq hn, fun h => ?_,
    fun y => recover (nn y) ?_, recover hq ?_⟩
  · rw [← sum_div, ← add_div, ha.unread, div_self h.ne']
  · rw [← ha.unread]
    exact (single_le_sum (fun z _ => nn z) (mem_univ y)).trans (le_add_of_nonneg_right hq)
  · rw [← ha.unread]
    exact le_add_of_nonneg_left (sum_nonneg fun y _ => nn y)

/-- One kernel is used on both incoming branches. The last identity
distinguishes their contributions, even if either one has zero mass. -/
theorem Valid.paid_kernel {a : Flow I Y} (ha : Valid a) (i : I) :
    let p := a.src.paid i + a.query
    let k := fun y => (a.dst y).paid i / p
    (∀ y, 0 ≤ k y) ∧ (0 < p → ∑ y, k y = 1) ∧
    ∀ y, a.src.paid i * k y + a.query * k y = (a.dst y).paid i := by
  have nn (y : Y) : 0 ≤ (a.dst y).paid i := (ha.nn.2.2 y).2 i
  have hn : 0 ≤ a.src.paid i + a.query := add_nonneg (ha.nn.1.2 i) ha.nn.2.1
  refine ⟨fun y => div_nonneg (nn y) hn, fun h => ?_, fun y => ?_⟩
  · rw [← sum_div, ha.pool, div_self h.ne']
  · rw [← add_mul]
    apply recover (nn y)
    rw [← ha.pool]
    exact single_le_sum (fun z _ => nn z) (mem_univ y)

variable [Fintype I] [Nonempty I]

/-- Equation (2) of unread-memory, at a prefix rescaled to unit unread
mass. Kernel normalization when reachable follows from Valid.paid_kernel. -/
theorem unit_pool {r : I → ℝ} (hr : Box.Normal r) (T : Table I Y) (i : I) :
    let a := fun y => mass r (child 1 T y)
    let A := ∑ y, a y
    let g := full r 1 T
    Valid g ∧ g.query = 1 - A ∧ g.src.paid i + g.query = r i - A ∧
    ∀ y, (g.dst y).paid i / (g.src.paid i + g.query) =
      (r i * T.row i y - a y) / (r i - A) := by
  have h : (full r 1 T).src.paid i + (full r 1 T).query =
      r i - ∑ y, mass r (child 1 T y) := by
    change paid r 1 i + first r 1 T = _
    unfold paid first
    simp
  refine ⟨full_valid hr.nn (fun _ => zero_le_one) T, ?_, h, fun y => ?_⟩
  · change first r 1 T = _
    unfold first
    rw [hr.unit]
  · rw [h]
    change paid r (child 1 T y) i / _ = _
    simp [paid, child]

/-- The next ray is defined on a positive common child only. -/
theorem update_ray (r : I → ℝ) (T : Table I Y) (y : Y)
    (h : 0 < mass r (child 1 T y)) :
    Box.Normal (fun i => r i * T.row i y / mass r (child 1 T y)) := by
  constructor
  · intro i
    apply (le_div_iff h).mpr
    simpa [child] using mass_le r (child 1 T y) i
  · obtain ⟨i, e⟩ := mass_attained r (child 1 T y)
    refine ⟨i, (div_eq_iff h.ne').mpr ?_⟩
    simpa [child] using e.symm

namespace Box

variable {B B' : ℕ → Box I} {x x' : ℕ → Stock I}

/-- Computing a stage never inspects a finer label. -/
theorem stage_prefix (t : ℕ) (P : I → ℝ) (T : Table I Y) (k : ℕ)
    (he : ∀ j, j < k → B j = B' j ∧ x j = x' j) :
    stage B t P T x k = stage B' t P T x' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hb, hx⟩ := he k (Nat.lt_succ_self k)
    rw [stage, stage, ih (fun j hj => he j (Nat.lt_succ_of_lt hj)), hb, hx]

theorem telescope (f : ℕ → ℝ) (h : f 0 = 0) (n : ℕ) (z : ℝ) :
    (∑ j ∈ range n, (f (j+1) - f j)) + (z - f n) = z := by
  rw [sum_range_sub, h]
  ring1

/-- The sum of the actual level flows and the last difference recovers
each first-read mass and each output coordinate, path by path. -/
theorem reconstruct (B : ℕ → Box I) (t : ℕ) (r P : I → ℝ) (T : Table I Y)
    (x : ℕ → Stock I) (n : ℕ) :
    let L := stage B t P T x
    let part := fun j => L (j+1) - L j
    let last := full r P T - L n
    (∑ j ∈ range n, (part j).query) + last.query = first r P T ∧
    (∀ y, (∑ j ∈ range n, ((part j).dst y).u) + (last.dst y).u = mass r (child P T y)) ∧
    (∀ y i, (∑ j ∈ range n, ((part j).dst y).paid i) + (last.dst y).paid i =
      paid r (child P T y) i) :=
  ⟨telescope (fun j => (stage B t P T x j).query) rfl n (first r P T),
   fun y => telescope (fun j => ((stage B t P T x j).dst y).u) rfl n _,
   fun y i => telescope (fun j => ((stage B t P T x j).dst y).paid i) rfl n _⟩

end Box

universe w

/-- Return to the original units of a positive first column. No
normalization across records is required of the column itself. -/
theorem cut_units (p : I → ℝ) (hp : ∀ i, 0 < p i) :
    let f := mass p 1
    let r := fun i => p i / f
    0 < f ∧ Box.Normal r ∧
    (∀ P, f * mass r P = mass p P ∧ ∀ i, f * paid r P i = paid p P i) ∧
    (∀ (Y : Type w) [Fintype Y] (T : Table I Y) P, f * first r P T = first p P T) ∧
    ∀ n i, f * (fullStock r 1 - Box.before (Box.quota I) n).paid i = p i - f := by
  let f := mass p 1
  let r := fun i => p i / f
  obtain ⟨j, hj⟩ := mass_attained p 1
  have ej : f = p j := by simpa [f] using hj
  have hf : 0 < f := ej.symm ▸ hp j
  have nr : Box.Normal r := by
    refine ⟨fun i => (le_div_iff hf).mpr ?_, j, (div_eq_iff hf.ne').mpr ?_⟩
    · simpa [f] using mass_le p 1 i
    · simpa using ej.symm
  have e (i : I) : f * r i = p i := mul_div_cancel₀ _ hf.ne'
  have m (P : I → ℝ) : f * mass r P = mass p P := by
    apply le_antisymm
    · apply le_mass
      intro i
      apply (mul_le_mul_of_nonneg_left (mass_le r P i) hf.le).trans
      rw [← mul_assoc, e]
    · obtain ⟨i, hi⟩ := mass_attained r P
      rw [hi, ← mul_assoc, e]
      exact mass_le p P i
  refine ⟨hf, nr, fun P => ⟨m P, fun i => ?_⟩, fun Y _ T P => ?_, fun n i => ?_⟩
  · change f * paid r P i = _
    unfold paid
    rw [mul_sub, m, ← mul_assoc, e]
  · change f * first r P T = _
    unfold first
    simp only [mul_sub, mul_sum, m]
  · change f * (fullStock r 1 - Box.before (Box.quota I) n).paid i = p i - f
    rw [Box.exact_root nr]
    change f * (r i - 1) = _
    rw [mul_sub, e, mul_one]

end RayCorner
end

#print axioms RayCorner.Valid.residual
#print axioms RayCorner.grow_spec
#print axioms RayCorner.full_valid
#print axioms RayCorner.Box.corner_after
#print axioms RayCorner.Box.corner_balance
#print axioms RayCorner.Box.limits_sufficient
#print axioms RayCorner.Box.Refines.limits_le
#print axioms RayCorner.Box.singleton_exact
#print axioms RayCorner.Box.refine_step
#print axioms RayCorner.Box.Relative.reserve_le
#print axioms RayCorner.Box.Relative.reserve_sufficient
#print axioms RayCorner.Box.extract
#print axioms RayCorner.Box.Pinned.spare_root
#print axioms RayCorner.Box.Ready.runs
#print axioms RayCorner.Box.schedule
#print axioms RayCorner.Box.Obstruction.crossed
#print axioms RayCorner.Valid.unread_kernel
#print axioms RayCorner.Valid.paid_kernel
#print axioms RayCorner.unit_pool
#print axioms RayCorner.update_ray
#print axioms RayCorner.Box.stage_prefix
#print axioms RayCorner.Box.reconstruct
#print axioms RayCorner.cut_units
