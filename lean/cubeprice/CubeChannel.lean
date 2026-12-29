import Cut

/-! Chapter 6, Theorem 4. The Boolean arguments indicate membership in the
charged group. Private values need not be Boolean or have equal types. -/

noncomputable section
open Finset TwoReads
namespace CubePrice

variable {A B C Y : Type}

structure Factor (A Y : Type) where
  val : A → Y → ℝ
  nn : ∀ a y, 0 ≤ val a y

namespace Factor
variable [Fintype A] [Nonempty A] (F : Factor A Y)

def m (y : Y) := low fun x => F.val x y

lemma m_nn (y) : 0 ≤ F.m y := le_low fun a => F.nn a y

lemma m_le (a y) : F.m y ≤ F.val a y := low_le _ a

lemma attained (y) : ∃ a, F.val a y = F.m y := by
  obtain ⟨a, _, ha⟩ := exists_min_image univ (fun x => F.val x y) univ_nonempty
  exact ⟨a, le_antisymm (le_low fun x => ha x (mem_univ x)) (F.m_le a y)⟩

def pick (i : Bool) (a : A) (y : Y) := if i then F.m y else F.val a y

lemma pick_nn (i a y) : 0 ≤ F.pick i a y := by
  cases i
  · exact F.nn a y
  · exact F.m_nn y

lemma m_le_pick (i a y) : F.m y ≤ F.pick i a y := by
  cases i
  · exact F.m_le a y
  · exact le_rfl

lemma pick_le (i a x y) : F.pick i a y ≤ F.val (if i then x else a) y := by
  cases i
  · exact le_rfl
  · exact F.m_le x y

end Factor

/-- Equation (19), including zero factors. The product itself is normalized. -/
structure Channel (A B C Y : Type) [Fintype Y] where
  w : Y → ℝ
  wn : ∀ y, 0 ≤ w y
  f : Factor A Y
  g : Factor B Y
  k : Factor C Y
  norm : ∀ a b c, mass (fun y => w y * f.val a y * g.val b y * k.val c y) = 1

lemma mono4 {w a b c x y z : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h : a ≤ x) (i : b ≤ y) (j : c ≤ z) :
    w * a * b * c ≤ w * x * y * z :=
  mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h hw) i hb
    (mul_nonneg hw (ha.trans h))) j hc
    (mul_nonneg (mul_nonneg hw (ha.trans h)) (hb.trans i))

namespace Channel
variable [Fintype Y] (P : Channel A B C Y)

def row (a : A) (b : B) (c : C) : Law Y where
  p y := P.w y * P.f.val a y * P.g.val b y * P.k.val c y
  pos y := mul_nonneg (mul_nonneg (mul_nonneg (P.wn y) (P.f.nn a y))
    (P.g.nn b y)) (P.k.nn c y)
  total := P.norm a b c

/-- All completions of the charged coordinates, with the exterior held fixed. -/
def vary (i j l : Bool) (a : A) (b : B) (c : C) (x : A × B × C) : Law Y :=
  P.row (if i then x.1 else a) (if j then x.2.1 else b) (if l then x.2.2 else c)

/-- Cyclic renaming lets us construct one continuation and reuse it on each axis. -/
def rot : Channel B C A Y where
  w := P.w
  wn := P.wn
  f := P.g
  g := P.k
  k := P.f
  norm b c a := by
    rw [← P.norm a b c]
    congr 1
    funext y
    ring

lemma rot_row (a b c y) : (P.rot.row b c a).p y = (P.row a b c).p y := by
  simp only [rot, row]
  ring

variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]

def env (i j l : Bool) (a : A) (b : B) (c : C) (y : Y) :=
  P.w y * P.f.pick i a y * P.g.pick j b y * P.k.pick l c y

def base (y : Y) := P.w y * P.f.m y * P.g.m y * P.k.m y

def R := 1 - mass P.base

def price (i j l : Bool) (a : A) (b : B) (c : C) := 1 - mass (P.env i j l a b c)

/-- Each answer may use its own minimizing completion in (3). -/
theorem env_common (i j l a b c y) :
    P.env i j l a b c y = common (P.vary i j l a b c) y := by
  apply le_antisymm
  · apply le_common
    intro x
    exact mono4 (P.wn y) (P.f.pick_nn i a y) (P.g.pick_nn j b y) (P.k.pick_nn l c y)
      (P.f.pick_le i a x.1 y) (P.g.pick_le j b x.2.1 y) (P.k.pick_le l c x.2.2 y)
  obtain ⟨u, hu⟩ := P.f.attained y
  obtain ⟨v, hv⟩ := P.g.attained y
  obtain ⟨s, hs⟩ := P.k.attained y
  refine (common_le _ (u, v, s) y).trans_eq ?_
  cases i <;> cases j <;> cases l <;> simp [vary, row, env, Factor.pick, hu, hv, hs]

/-- The benchmark is the actual single-group optimum of the frozen Cut model. -/
theorem price_least (i j l a b c) :
    IsLeast {r | ∃ G, TwoReads.Group.Correct (P.vary i j l a b c) G ∧ G.pay = r}
      (P.price i j l a b c) := by
  unfold price
  rw [funext (P.env_common i j l a b c)]
  exact group_price _

lemma base_nn (y) : 0 ≤ P.base y :=
  mul_nonneg (mul_nonneg (mul_nonneg (P.wn y) (P.f.m_nn y)) (P.g.m_nn y)) (P.k.m_nn y)

lemma base_le (i j l a b c y) : P.base y ≤ P.env i j l a b c y :=
  mono4 (P.wn y) (P.f.m_nn y) (P.g.m_nn y) (P.k.m_nn y)
    (P.f.m_le_pick i a y) (P.g.m_le_pick j b y) (P.k.m_le_pick l c y)

lemma base_row (a b c y) : P.base y ≤ (P.row a b c).p y :=
  P.base_le false false false a b c y

lemma rot_base : P.rot.base = P.base := by
  funext y
  simp only [base, rot]
  ring

lemma rot_R : P.rot.R = P.R := by rw [R, P.rot_base]; rfl

lemma rot_price (i j l a b c) :
    P.rot.price j l i b c a = P.price i j l a b c := by
  have h : P.rot.env j l i b c a = P.env i j l a b c := by
    funext y
    simp only [rot, env]
    ring
  rw [price, h]; rfl

lemma price_empty (a b c) : P.price false false false a b c = 0 :=
  sub_eq_zero.mpr (P.norm a b c).symm

lemma price_full (a b c) : P.price true true true a b c = P.R := rfl

lemma price_bounds (i j l a b c) :
    0 ≤ P.price i j l a b c ∧ P.price i j l a b c ≤ P.R := by
  have h : mass (P.env i j l a b c) ≤ mass (P.row a b c).p := by
    apply mass_mono
    intro y
    rw [P.env_common]
    have t := common_le (P.vary i j l a b c) (a, b, c) y
    simpa only [vary, ite_self] using t
  rw [(P.row a b c).total] at h
  exact ⟨sub_nonneg.mpr h, sub_le_sub_left (mass_mono (P.base_le i j l a b c)) _⟩

lemma R_bounds : 0 ≤ P.R ∧ P.R ≤ 1 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨c⟩ := ‹Nonempty C›
  exact ⟨(P.price_bounds true true true a b c).1,
    sub_le_self _ (sum_nonneg fun y _ => P.base_nn y)⟩


/-- The term containing just the first deviation from the minimum. -/
def atom (a : A) (y : Y) :=
  P.w y * (P.f.val a y - P.f.m y) * P.g.m y * P.k.m y

def single (a : A) := mass (P.atom a)

def M := -low fun a => -P.single a

lemma atom_nn (a y) : 0 ≤ P.atom a y :=
  mul_nonneg (mul_nonneg (mul_nonneg (P.wn y) (sub_nonneg.mpr (P.f.m_le a y)))
    (P.g.m_nn y)) (P.k.m_nn y)

lemma single_nn (a) : 0 ≤ P.single a := sum_nonneg fun y _ => P.atom_nn a y

lemma single_le_M (a) : P.single a ≤ P.M := by
  have h : low (fun x => -P.single x) ≤ -P.single a := low_le _ a
  exact le_neg.mpr h

lemma max_at : ∃ a, P.single a = P.M := by
  obtain ⟨a, _, h⟩ := exists_max_image univ P.single univ_nonempty
  refine ⟨a, le_antisymm (P.single_le_M a) ?_⟩
  exact neg_le.mpr (le_low fun x => neg_le_neg (h x (mem_univ x)))

lemma M_nn : 0 ≤ P.M := by
  obtain ⟨a, ha⟩ := P.max_at
  exact (P.single_nn a).trans_eq ha

lemma price_pair (a b c) : P.price false true true a b c = P.R - P.single a := by
  have e : P.env false true true a b c = fun y => P.base y + P.atom a y := by
    funext y
    simp only [env, base, atom, Factor.pick, Bool.false_eq_true, if_false, if_true]
    ring
  rw [price, e]
  simp only [R, single, mass, sum_add_distrib]
  ring

/-- Change the charged coordinate to its maximizing value while keeping
the exterior fixed. The single-coordinate price cannot depend on that change. -/
lemma M_le_price (a b c) : P.M ≤ P.price true false false a b c := by
  obtain ⟨x, hx⟩ := P.max_at
  have h : mass (fun y => P.env true false false a b c y + P.atom x y)
      ≤ mass (P.row x b c).p := by
    apply mass_mono
    intro y
    have e := mono4 (P.wn y) (sub_nonneg.mpr (P.f.m_le x y)) (P.g.m_nn y)
      (P.k.m_nn y) le_rfl (P.g.m_le b y) (P.k.m_le c y)
    simp only [env, atom, Factor.pick, row, Bool.false_eq_true, if_false, if_true]
    linarith only [e]
  rw [(P.row x b c).total] at h
  rw [← hx, price]
  simp only [single, mass, sum_add_distrib] at h ⊢
  linarith only [h]

/-- Three nonnegative terms telescope up to a single product row.
We only enlarge the factors multiplying the second and third deviations. -/
lemma singles_leaf (a b c y) :
    P.base y + P.atom a y + P.rot.atom b y + P.rot.rot.atom c y ≤ (P.row a b c).p y := by
  have h₂ := mono4 (P.wn y) (P.f.m_nn y) (sub_nonneg.mpr (P.g.m_le b y))
    (P.k.m_nn y) (P.f.m_le a y) le_rfl le_rfl
  have h₃ := mono4 (P.wn y) (P.f.m_nn y) (P.g.m_nn y) (sub_nonneg.mpr (P.k.m_le c y))
    (P.f.m_le a y) (P.g.m_le b y) le_rfl
  simp only [base, atom, rot, row]
  linarith only [h₂, h₃]

theorem maxima_fit : P.M + P.rot.M + P.rot.rot.M ≤ P.R := by
  obtain ⟨a, ha⟩ := P.max_at
  obtain ⟨b, hb⟩ := P.rot.max_at
  obtain ⟨c, hc⟩ := P.rot.rot.max_at
  have h := mass_mono (P.singles_leaf a b c)
  rw [(P.row a b c).total] at h
  rw [← ha, ← hb, ← hc]
  simp only [R, single, mass, sum_add_distrib] at h ⊢
  linarith only [h]

end Channel
end CubePrice
