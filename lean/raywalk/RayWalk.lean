import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Lattice

open scoped BigOperators
noncomputable section
namespace RayWalk

/-!
Finite ray families, with records indexed by I and histories by A.
Table columns and all mass vectors are in units of the first minimum.
No normalization is needed until we specialize to the initial cut.
-/

variable {I A Y : Type} [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]

/-- A minimum with an attained witness, including on singleton types. -/
def lo (f : I → ℝ) : ℝ :=
  f (Finset.exists_min_image Finset.univ f Finset.univ_nonempty).choose

theorem lo_attain (f : I → ℝ) : ∃ i, lo f = f i := ⟨_, rfl⟩

theorem lo_le (f : I → ℝ) (i : I) : lo f ≤ f i :=
  (Finset.exists_min_image Finset.univ f Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ _)

theorem le_lo {x : ℝ} {f : I → ℝ} (h : ∀ i, x ≤ f i) : x ≤ lo f :=
  h _

def hi (f : I → ℝ) : ℝ :=
  f (Finset.exists_max_image Finset.univ f Finset.univ_nonempty).choose

theorem hi_attain (f : I → ℝ) : ∃ i, hi f = f i := ⟨_, rfl⟩

theorem le_hi (f : I → ℝ) (i : I) : f i ≤ hi f :=
  (Finset.exists_max_image Finset.univ f Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ _)

theorem hi_le {x : ℝ} {f : I → ℝ} (h : ∀ i, f i ≤ x) : hi f ≤ x :=
  h _

def Pos (p : I → ℝ) : Prop := ∀ i, 0 < p i

theorem lo_pos {f : I → ℝ} (hf : Pos f) : 0 < lo f := hf _

theorem lo_scale {x : ℝ} (hx : 0 ≤ x) (f : I → ℝ) :
    lo (fun i => x * f i) = x * lo f := by
  apply le_antisymm
  · obtain ⟨i, hi'⟩ := lo_attain f
    rw [hi']
    exact lo_le _ i
  · exact le_lo fun i => mul_le_mul_of_nonneg_left (lo_le f i) hx

def F (r p : I → ℝ) : ℝ := lo fun i => r i * p i

def G (r p : I → ℝ) (i : I) : ℝ := r i * p i - F r p

theorem G_nonneg (r p : I → ℝ) (i : I) : 0 ≤ G r p i :=
  sub_nonneg.mpr (lo_le _ i)

theorem F_pos {r p : I → ℝ} (hr : Pos r) (hp : Pos p) : 0 < F r p :=
  lo_pos fun i => mul_pos (hr i) (hp i)

theorem F_scale {x : ℝ} (hx : 0 ≤ x) (r p : I → ℝ) :
    F (fun i => x * r i) p = x * F r p := by
  unfold F
  simp only [mul_assoc]
  exact lo_scale hx _

/-- Rows may be arbitrary positive probability vectors of the same finite arity. -/
structure Table (I Y : Type) [Fintype Y] where
  prob : I → Y → ℝ
  pos : ∀ i y, 0 < prob i y
  total : ∀ i, ∑ y, prob i y = 1

variable [Fintype Y]

def child (p : I → ℝ) (T : Table I Y) (y : Y) (i : I) := p i * T.prob i y

theorem child_pos {p : I → ℝ} (hp : Pos p) (T : Table I Y) (y : Y) :
    Pos (child p T y) := fun i => mul_pos (hp i) (T.pos i y)

def loss (r p : I → ℝ) (T : Table I Y) : ℝ := F r p - ∑ y, F r (child p T y)

theorem paid_balance (r p : I → ℝ) (T : Table I Y) (i : I) :
    G r p i + loss r p T = ∑ y, G r (child p T y) i := by
  unfold G loss child
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, T.total]
  ring

theorem loss_nonneg (r p : I → ℝ) (T : Table I Y) : 0 ≤ loss r p T := by
  obtain ⟨i, h⟩ := lo_attain (fun j => r j * p j)
  have hz : G r p i = 0 := sub_eq_zero.mpr h.symm
  have he := paid_balance r p T i
  rw [hz, zero_add] at he
  rw [he]
  exact Finset.sum_nonneg fun y _ => G_nonneg _ _ _

structure Family (I A : Type) where
  r : A → I → ℝ
  pos : ∀ a, Pos (r a)

namespace Family

variable (S : Family I A)

def ell (i : I) := lo fun a => S.r a i
def M (i j : I) := hi fun a => S.r a j / S.r a i

def b : ℕ → I → ℝ
  | 0 => S.ell
  | n+1 => fun i => lo fun j => b n j / S.M i j

def C (n : ℕ) (p : I → ℝ) := F (S.b n) p
def c (n : ℕ) := lo (S.b n)

theorem root (n : ℕ) : S.C n (fun _ => 1) = S.c n := by
  simp only [C, c, F, mul_one]

theorem ell_pos : Pos S.ell := fun _ => lo_pos fun _ => S.pos _ _

theorem ratio (a : A) (i j : I) : S.r a j / S.r a i ≤ S.M i j :=
  le_hi (fun a => S.r a j / S.r a i) a

theorem M_pos (i j : I) : 0 < S.M i j := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact lt_of_lt_of_le (div_pos (S.pos a j) (S.pos a i)) (S.ratio a i j)

theorem M_diag (i : I) : S.M i i = 1 := by
  obtain ⟨a, h⟩ := hi_attain fun a => S.r a i / S.r a i
  exact h.trans (div_self (S.pos a i).ne')

theorem ray_le (a : A) (i j : I) : S.r a j ≤ S.M i j * S.r a i :=
  (div_le_iff (S.pos a i)).mp (S.ratio a i j)

theorem M_tri (i j k : I) : S.M i k ≤ S.M i j * S.M j k := by
  apply hi_le
  intro a
  rw [div_le_iff (S.pos a i)]
  calc
    _ ≤ S.M j k * S.r a j := S.ray_le a j k
    _ ≤ S.M j k * (S.M i j * S.r a i) :=
      mul_le_mul_of_nonneg_left (S.ray_le a i j) (S.M_pos _ _).le
    _ = _ := by ring

theorem b_pos (n : ℕ) : Pos (S.b n) := by
  induction n with
  | zero => exact S.ell_pos
  | succ n ih => exact fun i => lo_pos fun j => div_pos (ih j) (S.M_pos i j)

theorem b_le (n : ℕ) (i j : I) : S.b (n+1) i ≤ S.b n j / S.M i j :=
  lo_le (fun j => S.b n j / S.M i j) j

theorem b_le_ell (n : ℕ) (i : I) : S.b n i ≤ S.ell i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h := S.b_le n i i
    rw [S.M_diag, div_one] at h
    exact h.trans ih

theorem C_pos (n : ℕ) {p : I → ℝ} (hp : Pos p) : 0 < S.C n p :=
  F_pos (S.b_pos n) hp

theorem c_pos (n : ℕ) : 0 < S.c n := lo_pos (S.b_pos n)

/-- The region contains the original rays and the auxiliary ones. -/
structure Region (v : I → ℝ) : Prop where
  floor : ∀ i, S.ell i ≤ v i
  ratio : ∀ i j, v j ≤ S.M i j * v i

theorem member (a : A) : S.Region (S.r a) :=
  ⟨fun _ => lo_le _ a, S.ray_le a⟩

variable {S} {v p : I → ℝ}

theorem Region.pos (hv : S.Region v) : Pos v :=
  fun i => lt_of_lt_of_le (S.ell_pos i) (hv.floor i)

theorem C_le_F (hv : S.Region v) (n : ℕ) (hp : Pos p) : S.C n p ≤ F v p := by
  apply le_lo
  intro i
  exact (lo_le (fun j => S.b n j * p j) i).trans
    (mul_le_mul_of_nonneg_right ((S.b_le_ell n i).trans (hv.floor i)) (hp i).le)

variable (S)

theorem terminal (hp : Pos p) : S.C 0 p = lo (fun a => F (S.r a) p) := by
  refine le_antisymm (le_lo fun a => C_le_F (S.member a) 0 hp) ?_
  unfold C F
  apply le_lo
  intro i
  obtain ⟨a, ha⟩ := lo_attain fun a => S.r a i
  change _ ≤ S.ell i * p i
  unfold ell
  rw [ha]
  exact (lo_le (fun a => F (S.r a) p) a).trans (lo_le _ i)

/-! The recurrence and its minimizing experiment, equation (3). -/

def alpha (n : ℕ) (v : I → ℝ) := lo fun j => S.b n j / v j

theorem alpha_pos (n : ℕ) (hv : Pos v) : 0 < S.alpha n v :=
  lo_pos fun j => div_pos (S.b_pos n j) (hv j)

variable {S}

theorem alpha_le_one (hv : S.Region v) (n : ℕ) : S.alpha n v ≤ 1 := by
  obtain ⟨j, h⟩ := lo_attain fun i => S.b n i / v i
  exact h.le.trans ((div_le_one (hv.pos j)).mpr ((S.b_le_ell n j).trans (hv.floor j)))

theorem step_coeff (hv : S.Region v) (n : ℕ) (i : I) :
    S.b (n+1) i ≤ S.alpha n v * v i := by
  obtain ⟨j, hj⟩ := lo_attain fun j => S.b n j / v j
  unfold alpha
  rw [hj, div_mul_eq_mul_div, le_div_iff (hv.pos j)]
  calc
    _ ≤ S.b (n+1) i * (S.M i j * v i) :=
      mul_le_mul_of_nonneg_left (hv.ratio i j) (S.b_pos _ _).le
    _ = S.b (n+1) i * S.M i j * v i := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff (S.M_pos i j)).mp (S.b_le n i j))
      (hv.pos i).le

theorem step_upper (hv : S.Region v) (n : ℕ) (hp : Pos p) :
    S.C (n+1) p ≤ S.alpha n v * F v p := by
  rw [← F_scale (S.alpha_pos n hv.pos).le]
  apply le_lo
  intro i
  exact (lo_le (fun j => S.b (n+1) j * p j) i).trans
    (mul_le_mul_of_nonneg_right (step_coeff hv n i) (hp i).le)

theorem step_lower (hv : S.Region v) (n : ℕ) (hp : Pos p) :
    S.alpha n v * F v p ≤ S.C n p := by
  rw [← F_scale (S.alpha_pos n hv.pos).le]
  unfold C F
  apply le_lo
  intro i
  have h := (le_div_iff (hv.pos i)).mp (lo_le (fun j => S.b n j / v j) i)
  exact (lo_le (fun j => S.alpha n v * v j * p j) i).trans
    (mul_le_mul_of_nonneg_right h (hp i).le)

variable (S)

theorem bellman (n : ℕ) (hp : Pos p) :
    S.C (n+1) p = lo (fun a => S.alpha n (S.r a) * F (S.r a) p) := by
  refine le_antisymm (le_lo fun a => step_upper (S.member a) n hp) ?_
  unfold C F
  apply le_lo
  intro i
  obtain ⟨j, hj⟩ := lo_attain fun j => S.b n j / S.M i j
  obtain ⟨a, ha⟩ := hi_attain fun a => S.r a j / S.r a i
  have he : S.b (n+1) i = S.b n j / S.M i j := hj
  have hm : S.M i j = S.r a j / S.r a i := ha
  calc
    _ ≤ S.alpha n (S.r a) * F (S.r a) p := lo_le _ a
    _ ≤ (S.b n j / S.r a j) * (S.r a i * p i) :=
      mul_le_mul (lo_le (fun k => S.b n k / S.r a k) j)
        (lo_le (fun k => S.r a k * p k) i) (F_pos (S.pos a) hp).le
        (div_pos (S.b_pos _ _) (S.pos _ _)).le
    _ = _ := by rw [he, hm, div_div_eq_mul_div, ← mul_assoc, div_mul_eq_mul_div]

/-- A ray tied at level x has column x/v. -/
def tied (x : ℝ) (v : I → ℝ) : I → ℝ := fun i => x / v i

theorem tied_pos {x : ℝ} (hx : 0 < x) (hv : Pos v) : Pos (tied x v) :=
  fun i => div_pos hx (hv i)

theorem F_tied {x : ℝ} (hx : 0 ≤ x) (s v : I → ℝ) :
    F s (tied x v) = x * lo (fun i => s i / v i) := by
  rw [← lo_scale hx]
  unfold F tied
  apply congrArg lo
  funext i
  rw [← mul_div_assoc, ← mul_div_assoc, mul_comm x]

theorem bellman_tied (n : ℕ) (hp : Pos p) :
    S.C (n+1) p = lo (fun a => S.C n (tied (F (S.r a) p) (S.r a))) := by
  rw [S.bellman n hp]
  apply congrArg lo
  funext a
  unfold C alpha
  rw [F_tied (F_pos (S.pos a) hp).le, mul_comm]

/-! A supporting vector for each paid coordinate, equations (4) to (6). -/

def w (i j : I) := S.ell i * S.M i j
def D (p : I → ℝ) (i : I) := G (S.w i) p i

theorem w_diag (i : I) : S.w i i = S.ell i := by rw [w, M_diag, mul_one]

theorem w_mem (i : I) : S.Region (S.w i) := by
  constructor
  · intro j
    obtain ⟨a, ha⟩ := lo_attain fun a => S.r a i
    calc
      _ ≤ S.r a j := (S.member a).floor j
      _ ≤ S.M i j * S.r a i := S.ray_le a i j
      _ = S.w i j := by unfold w ell; rw [ha, mul_comm]
  · intro j k
    calc
      _ ≤ S.ell i * (S.M i j * S.M j k) :=
        mul_le_mul_of_nonneg_left (S.M_tri i j k) (S.ell_pos i).le
      _ = _ := by unfold w; ring

theorem D_formula (p : I → ℝ) (i : I) :
    S.D p i = S.ell i * (p i - lo fun j => S.M i j * p j) := by
  unfold D G
  rw [S.w_diag, mul_sub]
  exact congrArg (S.ell i * p i - ·) (F_scale (S.ell_pos i).le (S.M i) p)

theorem D_nonneg (p : I → ℝ) (i : I) : 0 ≤ S.D p i := G_nonneg _ _ _

variable {S}

theorem D_le_G (hv : S.Region v) (hp : Pos p) (i : I) : S.D p i ≤ G v p i := by
  have h : F (S.M i) p ≤ p i := by
    have h' := lo_le (fun j => S.M i j * p j) i
    rw [S.M_diag, one_mul] at h'
    exact h'
  have hF : F v p ≤ v i * F (S.M i) p := by
    rw [← F_scale (hv.pos i).le]
    apply le_lo
    intro j
    change F v p ≤ v i * S.M i j * p j
    rw [mul_comm (v i)]
    exact (lo_le (fun k => v k * p k) j).trans
      (mul_le_mul_of_nonneg_right (hv.ratio i j) (hp j).le)
  rw [S.D_formula]
  exact (mul_le_mul_of_nonneg_right (hv.floor i) (sub_nonneg.mpr h)).trans
    (by rw [mul_sub]; exact sub_le_sub_left hF _)

theorem D_min (S : Family I A) (hp : Pos p) (i : I) :
    IsLeast {d | ∃ v, S.Region v ∧ d = G v p i} (S.D p i) := by
  refine ⟨⟨S.w i, S.w_mem i, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact D_le_G hv hp i

theorem deficit (hv : S.Region v) (n : ℕ) (hp : Pos p) (T : Table I Y) :
    S.C (n+1) p - ∑ y, S.C n (child p T y) ≤ S.alpha n v * loss v p T ∧
    S.alpha n v * loss v p T ≤ loss v p T := by
  constructor
  · unfold loss
    rw [mul_sub, Finset.mul_sum]
    exact sub_le_sub (step_upper hv n hp)
      (Finset.sum_le_sum fun y _ => step_lower hv n (child_pos hp T y))
  · exact mul_le_of_le_one_left (loss_nonneg v p T) (alpha_le_one hv n)

/-- The mandatory first-read mass when unread children fill up. -/
def charge (S : Family I A) (n : ℕ) (p : I → ℝ) (T : Table I Y) (u : ℝ) :=
  max 0 (u - ∑ y, S.C n (child p T y))

theorem charge_le (hv : S.Region v) {u : ℝ} {n : ℕ} (hu : u ≤ S.C (n+1) p)
    (hp : Pos p) (T : Table I Y) : S.charge n p T u ≤ loss v p T := by
  obtain ⟨h, h'⟩ := deficit hv n hp T
  exact max_le (loss_nonneg v p T) ((sub_le_sub_right hu _).trans (h.trans h'))

theorem paid_room {u d : ℝ} {n : ℕ} (hu : u ≤ S.C (n+1) p)
    (hp : Pos p) (T : Table I Y) (i : I) (hd : d ≤ S.D p i) :
    d + S.charge n p T u ≤ S.D p i + loss (S.w i) p T ∧
    S.D p i + loss (S.w i) p T = ∑ y, S.D (child p T y) i :=
  ⟨add_le_add hd (charge_le (S.w_mem i) hu hp T), paid_balance (S.w i) p T i⟩

/-! A strictly positive binary experiment. The true column continues. -/

variable {η : ℝ}

def balance (hv : Pos v) (hp : Pos p) (hη : 0 < η) (h1 : η < 1) : Table I Bool where
  prob i y :=
    let x := (1 - η) * F v p / (v i * p i)
    if y then x else 1 - x
  pos i y := by
    have hx := F_pos hv hp
    have hd := mul_pos (hv i) (hp i)
    cases y
    · apply sub_pos.mpr
      exact (div_lt_one hd).mpr ((mul_lt_of_lt_one_left hx (sub_lt_self 1 hη)).trans_le
        (lo_le (fun j => v j * p j) i))
    · exact div_pos (mul_pos (sub_pos.mpr h1) hx) hd
  total i := by rw [Fintype.sum_bool]; simp

theorem continue_child (hv : Pos v) (hp : Pos p) (hη : 0 < η) (h1 : η < 1) :
    child p (balance hv hp hη h1) true = tied ((1 - η) * F v p) v := by
  funext i
  change p i * ((1 - η) * F v p / (v i * p i)) = (1 - η) * F v p / v i
  rw [← div_div, mul_div_cancel₀ _ (hp i).ne']

theorem ties (hv : Pos v) (hp : Pos p) (hη : 0 < η) (h1 : η < 1) (i : I) :
    v i * child p (balance hv hp hη h1) true i = (1 - η) * F v p := by
  rw [continue_child]
  exact mul_div_cancel₀ _ (hv i).ne'

theorem continue_F (hv : Pos v) (hp : Pos p) (hη : 0 < η) (h1 : η < 1) :
    F v (child p (balance hv hp hη h1) true) = (1 - η) * F v p := by
  obtain ⟨i, hi'⟩ := lo_attain fun i => v i * child p (balance hv hp hη h1) true i
  exact hi'.trans (ties hv hp hη h1 i)

theorem depart_F (hv : Pos v) (hp : Pos p) (hη : 0 < η) (h1 : η < 1) :
    F v (child p (balance hv hp hη h1) false) = η * F v p := by
  let T := balance hv hp hη h1
  have he (i : I) : v i * child p T false i = v i * p i - (1 - η) * F v p := by
    have hs := T.total i
    rw [Fintype.sum_bool] at hs
    rw [← ties hv hp hη h1 i]
    change v i * (p i * T.prob i false) = v i * p i - v i * (p i * T.prob i true)
    rw [← mul_assoc, ← mul_assoc, eq_sub_iff_add_eq, ← mul_add, add_comm, hs, mul_one]
  apply le_antisymm
  · obtain ⟨i, hi'⟩ := lo_attain fun i => v i * p i
    have hm : F v p = v i * p i := hi'
    refine (lo_le (fun i => v i * child p T false i) i).trans ?_
    rw [he, ← hm]
    exact le_of_eq (by ring)
  · apply le_lo
    intro i
    change _ ≤ v i * child p T false i
    rw [he]
    have hm : F v p ≤ v i * p i := lo_le (fun j => v j * p j) i
    linarith

theorem zero_loss (hv : Pos v) (hp : Pos p) (hη : 0 < η) (h1 : η < 1) :
    loss v p (balance hv hp hη h1) = 0 := by
  rw [loss, Fintype.sum_bool, continue_F, depart_F]
  ring

theorem balance_step (S : Family I A) (n : ℕ) (hp : Pos p) :
    ∃ a, ∀ (η : ℝ) (hη : 0 < η) (h1 : η < 1),
      S.C n (child p (balance (S.pos a) hp hη h1) true) = (1 - η) * S.C (n+1) p := by
  obtain ⟨a, ha⟩ := lo_attain fun a => S.alpha n (S.r a) * F (S.r a) p
  refine ⟨a, ?_⟩
  intro η hη h1
  rw [continue_child, S.bellman n hp, ha]
  unfold C alpha
  rw [F_tied (mul_pos (sub_pos.mpr h1) (F_pos (S.pos a) hp)).le]
  ring

/-!
A mass-level game. A move must conserve unread and paid mass, including
the residual after subtraction from every history. The strategy may see
the current table, never later tables. There is no capacity in the rules.
-/

structure Mass (I : Type) where
  u : ℝ
  paid : I → ℝ

def target (v p : I → ℝ) : Mass I := ⟨F v p, G v p⟩

def rest (v p : I → ℝ) (m : Mass I) : Mass I :=
  ⟨F v p - m.u, fun i => G v p i - m.paid i⟩

/-- Signs of parent and child states are checked separately at their own nodes. -/
structure Flow (m : Mass I) (q : ℝ) (z : Y → Mass I) : Prop where
  read_nonneg : 0 ≤ q
  unread : m.u = q + ∑ y, (z y).u
  paid : ∀ i, m.paid i + q = ∑ y, (z y).paid i

theorem target_flow (v p : I → ℝ) (T : Table I Y) :
    Flow (target v p) (loss v p T) (fun y => target v (child p T y)) := by
  refine ⟨loss_nonneg v p T, ?_, paid_balance v p T⟩
  simp only [target, loss, sub_add_cancel]

variable {m : Mass I} {q : ℝ} {z : Y → Mass I}

theorem residual_flow (T : Table I Y) (h : Flow m q z) (hq : q ≤ loss v p T) :
    Flow (rest v p m) (loss v p T - q) (fun y => rest v (child p T y) (z y)) := by
  refine ⟨sub_nonneg.mpr hq, ?_, ?_⟩
  · simp only [rest, Finset.sum_sub_distrib, h.unread, loss]
    ring
  · intro i
    simp only [rest, Finset.sum_sub_distrib, ← h.paid, ← paid_balance]
    ring

structure Fits (S : Family I A) (p : I → ℝ) (m : Mass I) : Prop where
  unread : 0 ≤ m.u
  paid : ∀ i, 0 ≤ m.paid i
  unread_le : ∀ a, m.u ≤ F (S.r a) p
  paid_le : ∀ a i, m.paid i ≤ G (S.r a) p i

structure Move (S : Family I A) (p : I → ℝ) (T : Table I Y) (m : Mass I)
    (q : ℝ) (z : Y → Mass I) : Prop where
  common : Flow m q z
  residual : ∀ a, Flow (rest (S.r a) p m) (loss (S.r a) p T - q)
    (fun y => rest (S.r a) (child p T y) (z y))

variable (S)

def Viable : ℕ → (I → ℝ) → Mass I → Prop
  | 0, p, m => S.Fits p m
  | n+1, p, m => S.Fits p m ∧ ∀ (Y : Type) (_ : Fintype Y) (T : Table I Y),
      ∃ q z, S.Move p T m q z ∧ ∀ y, Viable n (child p T y) (z y)

/-- A fixed binary suffix. Even advance knowledge of this suffix is allowed here. -/
def Pass : List (Table I Bool) → (I → ℝ) → Mass I → Prop
  | [], p, m => S.Fits p m
  | T :: ts, p, m => S.Fits p m ∧ ∃ q z, S.Move p T m q z ∧
      ∀ y, Pass ts (child p T y) (z y)

variable {S}

theorem pass_fits {ts : List (Table I Bool)} (h : S.Pass ts p m) : S.Fits p m := by
  cases ts with
  | nil => exact h
  | cons _ _ => exact h.1

theorem passes {ts : List (Table I Bool)} (h : S.Viable ts.length p m) :
    S.Pass ts p m := by
  induction ts generalizing p m with
  | nil => exact h
  | cons T ts ih =>
    obtain ⟨q, z, hm, hz⟩ := h.2 Bool inferInstance T
    exact ⟨h.1, q, z, hm, fun y => ih (hz y)⟩

/-- For each tolerance, one list works for all initial masses and all flows.
The remaining tables are the same on both branches. -/
theorem binary_test (S : Family I A) (n : ℕ) (hp : Pos p) (ε : ℝ) (hε : 0 < ε) :
    ∃ ts : List (Table I Bool), ts.length = n ∧
      ∀ m, S.Pass ts p m → m.u ≤ S.C n p + ε := by
  induction n generalizing p ε with
  | zero =>
    refine ⟨[], rfl, fun m hm => ?_⟩
    rw [S.terminal hp]
    exact (le_lo (pass_fits hm).unread_le).trans (le_add_of_nonneg_right hε.le)
  | succ n ih =>
    obtain ⟨a, ha⟩ := S.balance_step n hp
    have hf := F_pos (S.pos a) hp
    let η := min (1/2 : ℝ) ((ε/2) / F (S.r a) p)
    have hη : 0 < η := lt_min (by norm_num) (div_pos (half_pos hε) hf)
    have h1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have he : η * F (S.r a) p ≤ ε/2 := (le_div_iff hf).mp (min_le_right _ _)
    let T := balance (S.pos a) hp hη h1
    obtain ⟨ts, ht, hts⟩ := ih (child_pos hp T true) (ε/2) (half_pos hε)
    refine ⟨T :: ts, by rw [List.length_cons, ht], fun m hm => ?_⟩
    obtain ⟨q, z, hmove, hz⟩ := hm.2
    have hq : q ≤ loss (S.r a) p T := sub_nonneg.mp (hmove.residual a).read_nonneg
    rw [zero_loss] at hq
    have hu := hmove.common.unread
    rw [Fintype.sum_bool] at hu
    have ht' := hts (z true) (hz true)
    rw [ha η hη h1] at ht'
    have hf' := (pass_fits (hz false)).unread_le a
    rw [depart_F] at hf'
    have hc := mul_nonneg hη.le (S.C_pos (n+1) hp).le
    linarith only [hu, hq, ht', hf', he, hc]

theorem universal_upper {n : ℕ} (hp : Pos p)
    (h : ∀ ts : List (Table I Bool), ts.length = n → S.Pass ts p m) :
    m.u ≤ S.C n p := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨ts, ht, test⟩ := S.binary_test n hp ε hε
  exact test m (h ts ht)

theorem viable_upper {n : ℕ} (hp : Pos p) (h : S.Viable n p m) : m.u ≤ S.C n p := by
  apply universal_upper hp
  intro ts ht
  exact passes (ht.symm ▸ h)

/-! Proportional splitting works even for a zero paid pool. -/

def fill (d : Y → ℝ) (x : ℝ) (y : Y) := (x / ∑ k, d k) * d y

theorem fill_spec {d : Y → ℝ} {x : ℝ} (hd : ∀ y, 0 ≤ d y) (hx : 0 ≤ x)
    (h : x ≤ ∑ y, d y) :
    (∑ y, fill d x y) = x ∧ (∀ y, 0 ≤ fill d x y) ∧ ∀ y, fill d x y ≤ d y := by
  have hs : 0 ≤ ∑ y, d y := hx.trans h
  have h1 : x / (∑ y, d y) ≤ 1 := by
    rcases hs.eq_or_lt with he | ht
    · rw [← he, div_zero]; exact zero_le_one
    · exact (div_le_one ht).mpr h
  refine ⟨?_, fun y => mul_nonneg (div_nonneg hx hs) (hd y),
    fun y => mul_le_of_le_one_left (hd y) h1⟩
  unfold fill
  rw [← Finset.mul_sum]
  rcases hs.eq_or_lt with he | ht
  · rw [← he, mul_zero]
    exact le_antisymm hx (h.trans he.ge)
  · exact div_mul_cancel₀ _ ht.ne'

/-- A sufficient invariant for the common component. No claim of necessity
is made for the paid bounds. -/
structure Inside (S : Family I A) (n : ℕ) (p : I → ℝ) (m : Mass I) : Prop where
  unread : 0 ≤ m.u
  paid : ∀ i, 0 ≤ m.paid i
  cap : m.u ≤ S.C n p
  room : ∀ i, m.paid i ≤ S.D p i

theorem Inside.fits {n : ℕ} (h : S.Inside n p m) (hp : Pos p) : S.Fits p m :=
  ⟨h.unread, h.paid, fun a => h.cap.trans (C_le_F (S.member a) n hp),
    fun a i => (h.room i).trans (D_le_G (S.member a) hp i)⟩

theorem allocate {n : ℕ} (h : S.Inside (n+1) p m) (hp : Pos p) (T : Table I Y) :
    ∃ z, S.Move p T m (S.charge n p T m.u) z ∧ ∀ y, S.Inside n (child p T y) (z y) := by
  let q := S.charge n p T m.u
  let d := fun y => S.C n (child p T y)
  have hd (y) : 0 ≤ d y := (S.C_pos n (child_pos hp T y)).le
  have hq : 0 ≤ q := le_max_left _ _
  have hqu : q ≤ m.u :=
    max_le h.unread (sub_le_self _ (Finset.sum_nonneg fun y _ => hd y))
  have hr : m.u - q ≤ ∑ y, d y := sub_le_comm.mp (le_max_right 0 (m.u - ∑ y, d y))
  obtain ⟨hu, hu0, hu1⟩ := fill_spec hd (sub_nonneg.mpr hqu) hr
  let e := fun i y => S.D (child p T y) i
  have he (i) : m.paid i + q ≤ ∑ y, e i y := by
    obtain ⟨hl, he'⟩ := paid_room h.cap hp T i (h.room i)
    exact hl.trans he'.le
  have hb (i) := fill_spec (fun y => S.D_nonneg (child p T y) i)
    (add_nonneg (h.paid i) hq) (he i)
  let z : Y → Mass I := fun y =>
    ⟨fill d (m.u - q) y, fun i => fill (e i) (m.paid i + q) y⟩
  have flow : Flow m q z := by
    refine ⟨hq, ?_, fun i => (hb i).1.symm⟩
    change m.u = q + ∑ y, fill d (m.u - q) y
    rw [hu, add_sub_cancel]
  exact ⟨z, ⟨flow, fun a => residual_flow T flow (charge_le (S.member a) h.cap hp T)⟩,
    fun y => ⟨hu0 y, fun i => (hb i).2.1 y, hu1 y, fun i => (hb i).2.2 y⟩⟩

theorem viable_of_inside {n : ℕ} (hp : Pos p) (h : S.Inside n p m) :
    S.Viable n p m := by
  induction n generalizing p m with
  | zero => exact h.fits hp
  | succ n ih =>
    refine ⟨h.fits hp, ?_⟩
    intro Y inst T
    obtain ⟨z, hz, hin⟩ := allocate h hp T
    exact ⟨_, z, hz, fun y => ih (child_pos hp T y) (hin y)⟩

def unpaid (I : Type) (u : ℝ) : Mass I := ⟨u, fun _ => 0⟩

theorem exact_prefix (S : Family I A) (n : ℕ) (hp : Pos p) (u : ℝ) :
    S.Viable n p (unpaid I u) ↔ 0 ≤ u ∧ u ≤ S.C n p := by
  constructor
  · intro h
    refine ⟨?_, viable_upper hp h⟩
    cases n with
    | zero => exact Fits.unread h
    | succ _ => exact h.1.unread
  · rintro ⟨h0, hu⟩
    exact viable_of_inside hp ⟨h0, fun _ => le_rfl, hu, S.D_nonneg p⟩

/-- Equation (2) in the causal mass game. -/
theorem capacity (S : Family I A) (n : ℕ) :
    IsGreatest {u | S.Viable n (fun _ => 1) (unpaid I u)} (S.c n) := by
  have hp : Pos (fun _ : I => (1 : ℝ)) := fun _ => zero_lt_one
  constructor
  · exact (S.exact_prefix n hp _).mpr ⟨(S.c_pos n).le, (S.root n).ge⟩
  · intro u hu
    exact ((S.exact_prefix n hp u).mp hu).2.trans (S.root n).le

def Normalized (S : Family I A) : Prop := ∀ a, lo (S.r a) = 1

theorem initial_rest (hn : S.Normalized) (a : A) (u : ℝ) :
    rest (S.r a) (fun _ => 1) (unpaid I u) =
      ⟨1 - u, fun i => S.r a i - 1⟩ := by
  simp only [rest, unpaid, G, F, mul_one, hn a, sub_zero]

/-! Expand the optimum as a product along a walk through histories. -/

variable (S)

def factor (a b : A) := lo fun i => S.r b i / S.r a i

theorem factor_pos (a b : A) : 0 < S.factor a b :=
  lo_pos fun i => div_pos (S.pos b i) (S.pos a i)

/-- Remaining multiplier with history a already chosen. -/
def tail (a : A) : ℕ → ℝ
  | 0 => 1
  | n+1 => S.alpha n (S.r a)

theorem tail_pos (a : A) (n : ℕ) : 0 < S.tail a n := by
  cases n with
  | zero => exact zero_lt_one
  | succ n => exact S.alpha_pos n (S.pos a)

theorem expand (n : ℕ) (hp : Pos p) :
    S.C n p = lo (fun a => F (S.r a) p * S.tail a n) := by
  cases n with
  | zero => simpa only [tail, mul_one] using S.terminal hp
  | succ n =>
    rw [S.bellman n hp]
    apply congrArg lo
    funext a
    exact mul_comm _ _

theorem tail_succ (a : A) (n : ℕ) :
    S.tail a (n+1) = lo (fun b => S.factor a b * S.tail b n) := by
  have h := S.expand n (tied_pos zero_lt_one (S.pos a))
  simp only [C, F_tied zero_le_one, one_mul] at h
  exact h

theorem c_tail (hn : S.Normalized) (n : ℕ) :
    S.c n = lo (fun a => S.tail a n) := by
  rw [← S.root, S.expand n (fun _ => zero_lt_one)]
  simp only [F, mul_one, show ∀ a, lo (S.r a) = 1 from hn, one_mul]

/-- The first vertex is separate. A suffix of length n gives exactly n edges. -/
def product : A → List A → ℝ
  | _, [] => 1
  | a, b :: as => S.factor a b * product b as

theorem product_lower (a : A) (as : List A) :
    S.tail a as.length ≤ S.product a as := by
  induction as generalizing a with
  | nil => exact le_rfl
  | cons b as ih =>
    rw [List.length_cons, S.tail_succ, product]
    exact (lo_le (fun b => S.factor a b * S.tail b as.length) b).trans
      (mul_le_mul_of_nonneg_left (ih b) (S.factor_pos a b).le)

theorem optimal_suffix (a : A) (n : ℕ) :
    ∃ as : List A, as.length = n ∧ S.tail a n = S.product a as := by
  induction n generalizing a with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := lo_attain fun b => S.factor a b * S.tail b n
    obtain ⟨as, ha, he⟩ := ih b
    exact ⟨b :: as, by rw [List.length_cons, ha], by rw [S.tail_succ, hb, he, product]⟩

/-- Equation (7), with repetitions permitted and the empty product equal to one. -/
theorem path_formula (hn : S.Normalized) (n : ℕ) :
    IsLeast {x | ∃ (a : A) (as : List A), as.length = n ∧ x = S.product a as} (S.c n) := by
  rw [S.c_tail hn]
  constructor
  · obtain ⟨a, ha⟩ := lo_attain fun a => S.tail a n
    obtain ⟨as, hl, he⟩ := S.optimal_suffix a n
    exact ⟨a, as, hl, ha.trans he⟩
  · rintro _ ⟨a, as, rfl, rfl⟩
    exact (lo_le (fun a => S.tail a as.length) a).trans (S.product_lower a as)

/-!
Logarithmic radius. The lower estimate will use a finite average of
the Bellman values, without a cycle-mean or asymptotic theorem.
-/

def height (a : A) (i : I) := Real.log (S.r a i)
def peak (z : I → ℝ) (a : A) := hi fun i => S.height a i - z i
def base (z : I → ℝ) (a : A) := lo fun i => S.height a i - z i
def rad (z : I → ℝ) := hi fun a => S.peak z a - S.base z a

theorem peak_ge (z : I → ℝ) (a : A) (i : I) : S.height a i - z i ≤ S.peak z a :=
  le_hi (fun i => S.height a i - z i) i

theorem base_le (z : I → ℝ) (a : A) (i : I) : S.base z a ≤ S.height a i - z i :=
  lo_le (fun i => S.height a i - z i) i

theorem rad_ge (z : I → ℝ) (a : A) : S.peak z a - S.base z a ≤ S.rad z :=
  le_hi (fun a => S.peak z a - S.base z a) a

theorem rad_nonneg (z : I → ℝ) : 0 ≤ S.rad z := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (sub_nonneg.mpr ((S.base_le z a i).trans (S.peak_ge z a i))).trans (S.rad_ge z a)

theorem rad_le {z : I → ℝ} {d : ℝ}
    (h : ∀ a i j, (S.height a i - z i) - (S.height a j - z j) ≤ d) :
    S.rad z ≤ d := by
  apply hi_le
  intro a
  obtain ⟨i, hi'⟩ := hi_attain fun i => S.height a i - z i
  obtain ⟨j, hj⟩ := lo_attain fun j => S.height a j - z j
  unfold peak base
  rw [hi', hj]
  exact h a i j

theorem rad_shift (z : I → ℝ) (x : ℝ) : S.rad (fun i => z i + x) ≤ S.rad z := by
  apply S.rad_le
  intro a i j
  linarith only [S.peak_ge z a i, S.base_le z a j, S.rad_ge z a]

private theorem continuous_hi {X : Type} [TopologicalSpace X] {f : I → X → ℝ}
    (h : ∀ i, Continuous (f i)) : Continuous (fun x => hi fun i => f i x) := by
  have he (g : I → ℝ) : hi g = Finset.univ.sup' Finset.univ_nonempty g :=
    le_antisymm (hi_le fun i => Finset.le_sup' g (Finset.mem_univ i))
      (Finset.sup'_le _ _ fun i _ => le_hi g i)
  simp only [he]
  exact Continuous.finset_sup'_apply (f := f) _ fun i _ => h i

private theorem continuous_lo {X : Type} [TopologicalSpace X] {f : I → X → ℝ}
    (h : ∀ i, Continuous (f i)) : Continuous (fun x => lo fun i => f i x) := by
  have he (g : I → ℝ) : lo g = Finset.univ.inf' Finset.univ_nonempty g :=
    le_antisymm (Finset.le_inf' _ _ fun i _ => lo_le g i)
      (le_lo fun i => Finset.inf'_le g (Finset.mem_univ i))
  simp only [he]
  exact Continuous.finset_inf'_apply (f := f) _ fun i _ => h i

theorem continuous_rad : Continuous S.rad := by
  apply continuous_hi (f := fun a z => S.peak z a - S.base z a)
  intro a
  have h (i : I) : Continuous (fun z : I → ℝ => S.height a i - z i) :=
    continuous_const.sub (continuous_apply i)
  exact (continuous_hi h).sub (continuous_lo h)

/-- Translate any competing center into a fixed compact box around one ray. -/
theorem center_exists : ∃ z, ∀ z', S.rad z ≤ S.rad z' := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let l := S.height a
  let u := fun i => l i + S.rad l
  have hl : l ∈ Set.Icc l u :=
    ⟨le_rfl, fun _ => le_add_of_nonneg_right (S.rad_nonneg l)⟩
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMinOn ⟨l, hl⟩ S.continuous_rad.continuousOn
  refine ⟨z, fun y => ?_⟩
  by_cases h : S.rad l ≤ S.rad y
  · exact le_trans (hz hl) h
  have hy : (fun i => y i + S.peak y a) ∈ Set.Icc l u := by
    constructor
    · intro i
      change S.height a i ≤ y i + S.peak y a
      linarith only [S.peak_ge y a i]
    · intro i
      change y i + S.peak y a ≤ S.height a i + S.rad l
      linarith only [S.base_le y a i, S.rad_ge y a, h]
  exact le_trans (hz hy) (S.rad_shift y _)

def radius := S.rad S.center_exists.choose

theorem radius_min : IsLeast (Set.range S.rad) S.radius := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact S.center_exists.choose_spec y

def cost (a : A) (n : ℕ) := -Real.log (S.tail a n)

theorem cost_zero (a : A) : S.cost a 0 = 0 := by
  rw [cost, tail, Real.log_one, neg_zero]

theorem cost_le (hn : S.Normalized) (a : A) (n : ℕ) :
    S.cost a n ≤ -Real.log (S.c n) := by
  have h : S.c n ≤ S.tail a n := by rw [S.c_tail hn]; exact lo_le _ a
  exact neg_le_neg (Real.log_le_log (S.c_pos n) h)

theorem cost_step (a b : A) (i : I) (n : ℕ) :
    S.height a i - S.height b i + S.cost b n ≤ S.cost a (n+1) := by
  have h : S.tail a (n+1) ≤ S.r b i / S.r a i * S.tail b n := by
    rw [S.tail_succ]
    exact (lo_le (fun b => S.factor a b * S.tail b n) b).trans
      (mul_le_mul_of_nonneg_right (lo_le (fun j => S.r b j / S.r a j) i)
        (S.tail_pos b n).le)
  have hl := Real.log_le_log (S.tail_pos a (n+1)) h
  rw [Real.log_mul (div_pos (S.pos b i) (S.pos a i)).ne' (S.tail_pos b n).ne',
    Real.log_div (S.pos b i).ne' (S.pos a i).ne'] at hl
  unfold height cost
  linarith only [hl]

theorem cost_step_attain (a : A) (n : ℕ) :
    ∃ b i, S.cost a (n+1) = S.height a i - S.height b i + S.cost b n := by
  obtain ⟨b, hb⟩ := lo_attain fun b => S.factor a b * S.tail b n
  obtain ⟨i, hi'⟩ := lo_attain fun i => S.r b i / S.r a i
  refine ⟨b, i, ?_⟩
  unfold height cost
  rw [S.tail_succ, hb, factor, hi',
    Real.log_mul (div_pos (S.pos b i) (S.pos a i)).ne' (S.tail_pos b n).ne',
    Real.log_div (S.pos b i).ne' (S.pos a i).ne']
  ring

theorem endpoints (hn : S.Normalized) (z : I → ℝ) (a : A) :
    0 ≤ S.peak z a + lo z ∧ S.peak z a + lo z ≤ S.rad z := by
  obtain ⟨i, hi'⟩ := lo_attain z
  obtain ⟨j, hj⟩ := lo_attain (S.r a)
  have h0 : 0 ≤ S.height a i :=
    Real.log_nonneg ((hn a).ge.trans (lo_le (S.r a) i))
  have h1 : S.height a j = 0 := by rw [height, ← hj, hn a, Real.log_one]
  constructor
  · linarith only [hi', h0, S.peak_ge z a i]
  · linarith only [h1, lo_le z j, S.base_le z a j, S.rad_ge z a]

theorem cost_upper (hn : S.Normalized) (z : I → ℝ) (a : A) (n : ℕ) :
    S.cost a n ≤ S.peak z a + lo z + (n : ℝ) * S.rad z := by
  induction n generalizing a with
  | zero =>
    rw [S.cost_zero, Nat.cast_zero, zero_mul, add_zero]
    exact (S.endpoints hn z a).1
  | succ n ih =>
    obtain ⟨b, i, he⟩ := S.cost_step_attain a n
    rw [he, Nat.cast_succ]
    linarith only [ih b, S.peak_ge z a i, S.base_le z b i, S.rad_ge z b]

theorem log_upper (hn : S.Normalized) (z : I → ℝ) (n : ℕ) :
    -Real.log (S.c n) ≤ ((n : ℝ) + 1) * S.rad z := by
  obtain ⟨a, ha⟩ := lo_attain fun a => S.tail a n
  rw [S.c_tail hn, ha]
  change S.cost a n ≤ _
  linarith only [S.cost_upper hn z a n, (S.endpoints hn z a).2]

/-- Offset from the first n finite-horizon costs, including cost zero. -/
def offset (n : ℕ) (a : A) := (∑ t ∈ Finset.range n, S.cost a t) / (n : ℝ)

theorem average_step (hn : S.Normalized) {n : ℕ} (hn' : 0 < n) (a b : A) (i : I) :
    S.height a i - S.height b i ≤
      S.offset n a - S.offset n b + (-Real.log (S.c n)) / (n : ℝ) := by
  have hs := Finset.sum_le_sum (s := Finset.range n)
    (fun t _ => S.cost_step a b i t)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have ht := Finset.sum_range_succ' (S.cost a) n
  rw [Finset.sum_range_succ, S.cost_zero] at ht
  unfold offset
  rw [div_sub_div_same, div_add_div_same, le_div_iff (Nat.cast_pos.mpr hn' : (0:ℝ) < n)]
  linarith only [hs, ht, S.cost_le hn a n]

/-- A concrete enclosing center at any positive horizon. -/
def trial (n : ℕ) (i : I) := lo fun a => S.height a i - S.offset n a

theorem trial_bound (hn : S.Normalized) {n : ℕ} (h : 0 < n) :
    S.rad (S.trial n) ≤ (-Real.log (S.c n)) / (n : ℝ) := by
  apply S.rad_le
  intro a i j
  obtain ⟨b, hb⟩ := lo_attain fun b => S.height b i - S.offset n b
  have hj := lo_le (fun b => S.height b j - S.offset n b) a
  unfold trial
  rw [hb]
  linarith only [S.average_step hn h a b i, hj]

theorem log_lower (hn : S.Normalized) (n : ℕ) :
    (n : ℝ) * S.radius ≤ -Real.log (S.c n) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst n
    obtain ⟨a⟩ := ‹Nonempty A›
    rw [Nat.cast_zero, zero_mul, ← S.cost_zero a]
    exact S.cost_le hn a 0
  · have hm : S.radius ≤ S.rad (S.trial n) := S.center_exists.choose_spec _
    rw [mul_comm]
    exact (le_div_iff (Nat.cast_pos.mpr h : (0:ℝ) < n)).mp (hm.trans (S.trial_bound hn h))

/-- Both dimension-free estimates for the actual minimum enclosing radius. -/
theorem radius_bounds (hn : S.Normalized) (n : ℕ) :
    (n : ℝ) * S.radius ≤ -Real.log (S.c n) ∧
    -Real.log (S.c n) ≤ ((n : ℝ) + 1) * S.radius :=
  ⟨S.log_lower hn n, S.log_upper hn _ n⟩

end Family

/-! Sharpness in two records for every real t ≥ 1 and every horizon. -/

namespace Two

variable {t : ℝ} (ht : 1 ≤ t)

def pair : Family Bool Bool where
  r a i := if a && i then t else 1
  pos a i := by
    change 0 < if a && i then t else 1
    split
    · exact lt_of_lt_of_le zero_lt_one ht
    · exact zero_lt_one

theorem normalized : (pair ht).Normalized := by
  intro a
  apply le_antisymm
  · exact (lo_le ((pair ht).r a) false).trans (by cases a <;> exact le_rfl)
  · apply le_lo
    intro i
    change 1 ≤ if a && i then t else 1
    split
    · exact ht
    · exact le_rfl

theorem heights (a i : Bool) :
    (pair ht).height a i = if a && i then Real.log t else 0 := by
  cases a <;> cases i <;> simp [Family.height, pair]

/-- On the invariant interval, one update interchanges the two costs
and charges the full log drop to the second one. -/
theorem swap (n : ℕ)
    (h : (pair ht).cost false n ≤ (pair ht).cost true n)
    (h' : (pair ht).cost true n ≤ Real.log t + (pair ht).cost false n) :
    (pair ht).cost false (n+1) = (pair ht).cost true n ∧
    (pair ht).cost true (n+1) = Real.log t + (pair ht).cost false n := by
  constructor
  · apply le_antisymm
    · obtain ⟨b, i, he⟩ := (pair ht).cost_step_attain false n
      rw [he, heights, heights]
      cases b <;> cases i <;> simp <;> linarith
    · simpa [heights] using (pair ht).cost_step false true false n
  · apply le_antisymm
    · obtain ⟨b, i, he⟩ := (pair ht).cost_step_attain true n
      rw [he, heights, heights]
      cases b <;> cases i <;> simp <;> linarith
    · simpa [heights] using (pair ht).cost_step true false true n

theorem even_cost (k : ℕ) :
    (pair ht).cost false (2*k) = (k : ℝ) * Real.log t ∧
    (pair ht).cost true (2*k) = (k : ℝ) * Real.log t := by
  induction k with
  | zero => simp [Family.cost_zero]
  | succ k ih =>
    obtain ⟨hl, hr⟩ := ih
    have hn := Real.log_nonneg ht
    obtain ⟨ha, hb⟩ := swap ht (2*k) (by linarith) (by linarith)
    obtain ⟨hc, hd⟩ := swap ht (2*k+1) (by linarith) (by linarith)
    rw [Nat.mul_succ, Nat.cast_succ]
    constructor <;> linarith

theorem max_cost (n : ℕ) (h : (pair ht).cost false n ≤ (pair ht).cost true n) :
    -Real.log ((pair ht).c n) = (pair ht).cost true n := by
  refine le_antisymm ?_ ((pair ht).cost_le (normalized ht) true n)
  obtain ⟨a, ha⟩ := lo_attain fun a => (pair ht).tail a n
  rw [(pair ht).c_tail (normalized ht), ha]
  change (pair ht).cost a n ≤ _
  cases a
  · exact h
  · exact le_rfl

theorem both_costs (k : ℕ) :
    -Real.log ((pair ht).c (2*k)) = (k : ℝ) * Real.log t ∧
    -Real.log ((pair ht).c (2*k+1)) = ((k : ℝ)+1) * Real.log t := by
  obtain ⟨hl, hr⟩ := even_cost ht k
  have hn := Real.log_nonneg ht
  obtain ⟨ha, hb⟩ := swap ht (2*k) (by linarith) (by linarith)
  constructor
  · exact (max_cost ht (2*k) (by linarith)).trans hr
  · rw [max_cost ht (2*k+1) (by linarith)]
    linarith

theorem radius_value : (pair ht).radius = Real.log t / 2 := by
  have hu := ((pair ht).radius_bounds (normalized ht) 1).2
  have hl := ((pair ht).radius_bounds (normalized ht) 2).1
  have h1 := (both_costs ht 0).2
  have h2 := (both_costs ht 1).1
  norm_num at hu hl h1 h2
  linarith

theorem sharp (k : ℕ) :
    -Real.log ((pair ht).c (2*k)) = ((2*k : ℕ) : ℝ) * (pair ht).radius ∧
    -Real.log ((pair ht).c (2*k+1)) = (((2*k+1 : ℕ) : ℝ) + 1) * (pair ht).radius := by
  rw [radius_value, (both_costs ht k).1, (both_costs ht k).2]
  push_cast
  constructor <;> ring

end Two

/-! Dropping normalization invalidates (7), even at positive horizons. -/

namespace Scale

variable {t : ℝ} (ht : 1 < t)

def single : Family Unit Unit where
  r _ _ := t
  pos _ _ := lt_trans zero_lt_one ht

theorem coeff (n : ℕ) : (single ht).b n () = t := by
  induction n with
  | zero =>
    obtain ⟨_, ha⟩ := lo_attain fun a => (single ht).r a ()
    exact ha
  | succ n ih =>
    obtain ⟨j, hj⟩ := lo_attain fun j => (single ht).b n j / (single ht).M () j
    cases j
    rw [Family.M_diag, div_one, ih] at hj
    exact hj

theorem counterexample (n : ℕ) :
    (single ht).c n = t ∧
    (∀ a as, (single ht).product a as = 1) ∧
    -Real.log ((single ht).c n) < (n : ℝ) * (single ht).radius := by
  have hc : (single ht).c n = t := by
    obtain ⟨i, hi'⟩ := lo_attain ((single ht).b n)
    cases i
    exact hi'.trans (coeff ht n)
  refine ⟨hc, ?_, ?_⟩
  · intro a as
    induction as generalizing a with
    | nil => rfl
    | cons b as ih =>
      have hf : (single ht).factor a b = 1 := by
        obtain ⟨i, hi'⟩ := lo_attain fun i => (single ht).r b i / (single ht).r a i
        exact hi'.trans (div_self (lt_trans zero_lt_one ht).ne')
      rw [Family.product, hf, ih, one_mul]
  · rw [hc]
    exact lt_of_lt_of_le (neg_lt_zero.mpr (Real.log_pos ht))
      (mul_nonneg (Nat.cast_nonneg _) ((single ht).rad_nonneg _))

end Scale

end RayWalk

#print axioms RayWalk.Family.bellman
#print axioms RayWalk.Family.bellman_tied
#print axioms RayWalk.Family.zero_loss
#print axioms RayWalk.Family.balance_step
#print axioms RayWalk.Family.D_min
#print axioms RayWalk.Family.deficit
#print axioms RayWalk.Family.paid_room
#print axioms RayWalk.Family.binary_test
#print axioms RayWalk.Family.allocate
#print axioms RayWalk.Family.exact_prefix
#print axioms RayWalk.Family.capacity
#print axioms RayWalk.Family.path_formula
#print axioms RayWalk.Family.radius_min
#print axioms RayWalk.Family.radius_bounds
#print axioms RayWalk.Two.sharp
#print axioms RayWalk.Scale.counterexample
