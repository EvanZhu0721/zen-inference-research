import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local mergers and global cuts

Algebra of independent report blocks for Proposition 2 of "When can a sampler
ignore an opportunity to read?". All numbers are real. The statistics refer
only to the unread support. We recover the single-positive-value bit by an
equality test, with a separate test for empty positive support.
-/

namespace Slopes

noncomputable section

/-- Maximum, mean and probability of a positive ratio. No realizability
hypothesis beyond these scalar constraints is needed. -/
@[ext] structure Block where
  m : ℝ
  e : ℝ
  p : ℝ
  m0 : 0 ≤ m
  e0 : 0 ≤ e
  p0 : 0 ≤ p
  e1 : e ≤ 1
  p1 : p ≤ 1
  bound : e ≤ m * p
  ez : e = 0 ↔ m = 0
  pz : p = 0 ↔ m = 0

namespace Block

instance : One Block where
  one := ⟨1, 1, 1, zero_le_one, zero_le_one, zero_le_one, le_rfl, le_rfl,
    by simp, Iff.rfl, Iff.rfl⟩

private theorem unit_mul {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (hy0 : 0 ≤ y) :
    x * y ≤ 1 := by
  simpa using (mul_le_mul hx hy hy0 zero_le_one)

instance : Mul Block where
  mul a b := {
    m := a.m * b.m
    e := a.e * b.e
    p := a.p * b.p
    m0 := mul_nonneg a.m0 b.m0
    e0 := mul_nonneg a.e0 b.e0
    p0 := mul_nonneg a.p0 b.p0
    e1 := unit_mul a.e1 b.e1 b.e0
    p1 := unit_mul a.p1 b.p1 b.p0
    bound := by
      rw [mul_mul_mul_comm a.m b.m]
      exact mul_le_mul a.bound b.bound b.e0 (mul_nonneg a.m0 a.p0)
    ez := by simp only [mul_eq_zero, a.ez, b.ez]
    pz := by simp only [mul_eq_zero, a.pz, b.pz]
  }

@[simp] theorem one_m : (1 : Block).m = 1 := rfl
@[simp] theorem one_e : (1 : Block).e = 1 := rfl
@[simp] theorem one_p : (1 : Block).p = 1 := rfl
@[simp] theorem mul_m (a b : Block) : (a * b).m = a.m * b.m := rfl
@[simp] theorem mul_e (a b : Block) : (a * b).e = a.e * b.e := rfl
@[simp] theorem mul_p (a b : Block) : (a * b).p = a.p * b.p := rfl

instance : Monoid Block where
  mul_assoc a b c := by ext <;> simp [mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp

variable {a b c : Block}

theorem epos (h : 0 < a.m) : 0 < a.e :=
  lt_of_le_of_ne a.e0 (Ne.symm (mt a.ez.mp h.ne'))

/-- Saturation includes empty positive support. -/
def Sat (a : Block) : Prop := a.e = a.m * a.p

/-- Exactly one distinct positive ratio on the unread support. -/
def Single (a : Block) : Prop := 0 < a.m ∧ a.Sat

theorem sat_mul (ha : a.Sat) (hb : b.Sat) : (a * b).Sat := by
  unfold Sat at *
  rw [mul_e, mul_m, mul_p, ha, hb, mul_mul_mul_comm a.m a.p]

theorem sat_factors (ha : 0 < a.m) (hb : 0 < b.m) (h : (a * b).Sat) :
    a.Sat ∧ b.Sat := by
  unfold Sat at *
  rw [mul_e, mul_m, mul_p, mul_mul_mul_comm a.m b.m] at h
  constructor
  · apply a.bound.antisymm
    apply (mul_le_mul_right (epos hb)).mp
    rw [h]
    exact mul_le_mul_of_nonneg_left b.bound (mul_nonneg a.m0 a.p0)
  · apply b.bound.antisymm
    apply (mul_le_mul_left (epos ha)).mp
    rw [h]
    exact mul_le_mul_of_nonneg_right a.bound (mul_nonneg b.m0 b.p0)

theorem single_mul_iff : (a * b).Single ↔ a.Single ∧ b.Single := by
  constructor
  · rintro ⟨h, hs⟩
    have ha : 0 < a.m := lt_of_le_of_ne a.m0 (by
      intro he; simp [← he] at h)
    have hb : 0 < b.m := lt_of_le_of_ne b.m0 (by
      intro he; simp [← he] at h)
    exact ⟨⟨ha, (sat_factors ha hb hs).1⟩, hb, (sat_factors ha hb hs).2⟩
  · rintro ⟨⟨ha, hsa⟩, hb, hsb⟩
    exact ⟨mul_pos ha hb, sat_mul hsa hsb⟩

end Block

open Block

/-- The two-device test, including both automatic branches of Theorem 1. -/
def Pass (a b : Block) : Prop :=
  b.m ≤ 1 ∨ a.p = 0 ∨
    (1 < b.m ∧ a.Single ∧ (b.m - 1) * (1 - a.e) ≤ (a.e - a.p) * (1 - b.e))

variable {a b c : Block}

@[simp] theorem pass_one_left (b : Block) : Pass 1 b := by
  rcases le_or_gt b.m 1 with h | h
  · exact .inl h
  · simp [Pass, Single, Sat, h]

@[simp] theorem pass_one_right (a : Block) : Pass a 1 := .inl le_rfl

theorem pass_zero (ha : a.m = 0) : Pass a b := .inr (.inl (a.pz.mpr ha))

/-- Signed area of the two consecutive increments in the slope plot. -/
def area (a b : Block) : ℝ :=
  (a.m - 1) * (a.e * (1 - b.e)) - (1 - a.e) * (a.m * (b.m - 1))

theorem area_chord (a b : Block) :
    area a b = (a.m - 1) * (1 - (a * b).e) - (1 - a.e) * ((a * b).m - 1) := by
  unfold area
  rw [mul_e, mul_m]
  ring

theorem area_test (hs : a.Sat) (b : Block) :
    area a b = a.m * ((a.e - a.p) * (1 - b.e) - (b.m - 1) * (1 - a.e)) := by
  unfold Sat at hs
  unfold area
  rw [hs]
  ring

theorem pass_iff_area (ha : 0 < a.m) (hb : 1 < b.m) :
    Pass a b ↔ a.Sat ∧ 0 ≤ area a b := by
  have hp : a.p ≠ 0 := mt a.pz.mp ha.ne'
  simp only [Pass, not_le.mpr hb, hp, false_or, hb, true_and, Single, ha]
  constructor
  · rintro ⟨hs, h⟩
    rw [area_test hs]
    exact ⟨hs, mul_nonneg ha.le (sub_nonneg.mpr h)⟩
  · rintro ⟨hs, h⟩
    rw [area_test hs] at h
    exact ⟨hs, sub_nonneg.mp (nonneg_of_mul_nonneg_right h ha)⟩

/-- Equation (10) of Section 4 in the nonautomatic regime. -/
theorem pass_iff_chord (ha : 0 < a.m) (hb : 1 < b.m) :
    Pass a b ↔ a.Single ∧
      ((a * b).m - 1) * (1 - a.e) ≤ (a.m - 1) * (1 - (a * b).e) := by
  rw [pass_iff_area ha hb, area_chord, sub_nonneg, mul_comm (1 - a.e)]
  simp only [Single, ha, true_and]

/-- If the suffix grows, a passing nonzero prefix is neutral or grows. -/
theorem Pass.rigid (h : Pass a b) (ha : 0 < a.m) (hb : 1 < b.m) :
    a = 1 ∨ 1 < a.m := by
  rcases lt_or_ge 1 a.m with hgt | hle
  · exact .inr hgt
  left
  have hd := (pass_iff_area ha hb).mp h |>.2
  have ht := (sub_nonneg.mp hd).trans (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hle) (mul_nonneg a.e0 (sub_nonneg.mpr b.e1)))
  have he : a.e = 1 := by
    apply a.e1.antisymm
    by_contra! hn
    exact (mul_pos (sub_pos.mpr hn) (mul_pos ha (sub_pos.mpr hb))).not_le ht
  have hmp : 1 ≤ a.m * a.p := he ▸ a.bound
  have hm := hle.antisymm (hmp.trans (mul_le_of_le_one_right a.m0 a.p1))
  rw [hm, one_mul] at hmp
  exact Block.ext _ _ hm he (a.p1.antisymm hmp)

theorem Pass.ge_one (h : Pass a b) (ha : 0 < a.m) (hb : 1 < b.m) :
    1 ≤ a.m := by
  rcases h.rigid ha hb with rfl | hgt
  · exact le_rfl
  · exact hgt.le

theorem grows {x y : ℝ} (hx : 1 ≤ x) (hy : 1 < y) : 1 < x * y :=
  hy.trans_le (le_mul_of_one_le_left (zero_lt_one.trans hy).le hx)

/-! Three determinant identities for the consecutive increments A, B, C.
All scale factors are explicit. In particular a zero horizontal increment
is never cancelled. -/

theorem area_middle (a b c : Block) :
    (b.m - 1) * area a (b * c) =
      ((b * c).m - 1) * area a b + (a.m - 1) * a.e * area b c := by
  simp only [area, mul_m, mul_e]
  ring

theorem area_left (a b c : Block) :
    ((a * b).m - 1) * area a (b * c) =
      ((a * b * c).m - 1) * area a b + (a.m - 1) * area (a * b) c := by
  simp only [area, mul_m, mul_e]
  ring

theorem area_right (a b c : Block) :
    ((b * c).m - 1) * area (a * b) c =
      b.m * (c.m - 1) * area a (b * c) + ((a * b * c).m - 1) * a.e * area b c := by
  simp only [area, mul_m, mul_e]
  ring

/-- Core propagation step. If the whole right side passes but its first
factor fails, the next cut passes locally as soon as b is saturated. -/
theorem propagate (hab : ¬ Pass a b) (h : Pass a (b * c)) (hs : b.Sat)
    (hc : 1 < c.m) : Pass b c := by
  have ha : 0 < a.m := lt_of_le_of_ne a.m0 (fun he => hab (pass_zero he.symm))
  have hb : 1 < b.m := lt_of_not_ge (fun he => hab (.inl he))
  have hbc : 1 < (b * c).m := grows hb.le hc
  obtain ⟨hsa, hd⟩ := (pass_iff_area ha hbc).mp h
  have hneg : area a b < 0 := lt_of_not_ge (fun he =>
    hab ((pass_iff_area ha hb).mpr ⟨hsa, he⟩))
  have hz := mul_nonneg (sub_nonneg.mpr hb.le) hd
  rw [area_middle] at hz
  refine (pass_iff_area (zero_lt_one.trans hb) hc).mpr ⟨hs, ?_⟩
  by_contra! hf
  exact (add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (sub_pos.mpr hbc) hneg)
    (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr (h.ge_one ha hbc)) a.e0) hf.le)).not_le hz

/-- A suffix of maximum at most one preserves a pass on its left. -/
theorem Pass.append_small (h : Pass a b) (hc : c.m ≤ 1) : Pass a (b * c) := by
  rcases le_or_gt (b * c).m 1 with hbc | hbc
  · exact .inl hbc
  rcases a.m0.eq_or_lt with ha | ha
  · exact pass_zero ha.symm
  have hm : (b * c).m ≤ b.m := mul_le_of_le_one_right b.m0 hc
  have he : (b * c).e ≤ b.e := mul_le_of_le_one_right b.e0 c.e1
  have hb := hbc.trans_le hm
  obtain ⟨hs, hd⟩ := (pass_iff_area ha hb).mp h
  refine (pass_iff_area ha hbc).mpr ⟨hs, hd.trans ?_⟩
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) a.e0)
      (sub_nonneg.mpr (h.ge_one ha hb))
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hm 1) a.m0)
      (sub_nonneg.mpr a.e1)

/-- Transfer an internal cut of the left child to its parent. -/
theorem Pass.left_cut (hab : Pass a b) (h : Pass (a * b) c) : Pass a (b * c) := by
  rcases le_or_gt c.m 1 with hc | hc
  · exact hab.append_small hc
  rcases le_or_gt (b * c).m 1 with hbc | hbc
  · exact .inl hbc
  rcases a.m0.eq_or_lt with ha | ha
  · exact pass_zero ha.symm
  have hb : 0 < b.m := lt_of_le_of_ne b.m0 (by
    intro he; simp [← he] at hbc; exact (not_lt_of_ge zero_le_one) hbc)
  have hp : 0 < (a * b).m := mul_pos ha hb
  obtain ⟨hs, hd⟩ := (pass_iff_area hp hc).mp h
  refine (pass_iff_area ha hbc).mpr ⟨(sat_factors ha hb hs).1, ?_⟩
  have hge : 1 ≤ a.m := by
    rcases le_or_gt b.m 1 with ht | ht
    · exact (h.ge_one hp hc).trans (mul_le_of_le_one_right a.m0 ht)
    · exact hab.ge_one ha ht
  have h₁ := sub_nonneg.mpr hge
  rcases h.rigid hp hc with he | hg
  · have he' : a.e = 1 := a.e1.antisymm (calc
      1 = (a * b).e := by rw [he, one_e]
      _ ≤ a.e := mul_le_of_le_one_right a.e0 b.e1)
    unfold area
    rw [he', sub_self, zero_mul, sub_zero, one_mul]
    exact mul_nonneg h₁ (sub_nonneg.mpr (b * c).e1)
  have hdab : 0 ≤ area a b := by
    rcases le_or_gt b.m 1 with ht | ht
    · exact sub_nonneg.mpr (le_trans
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a.e1)
          (mul_nonpos_of_nonneg_of_nonpos a.m0 (sub_nonpos.mpr ht)))
        (mul_nonneg h₁ (mul_nonneg a.e0 (sub_nonneg.mpr b.e1))))
    · exact ((pass_iff_area ha ht).mp hab).2
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hg)
  rw [area_left]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (grows hg.le hc).le) hdab)
    (mul_nonneg h₁ hd)

/-- Transfer an internal cut of the right child to its parent. -/
theorem Pass.right_cut (hbc : Pass b c) (h : Pass a (b * c)) : Pass (a * b) c := by
  rcases le_or_gt c.m 1 with hc | hc
  · exact .inl hc
  rcases a.m0.eq_or_lt with ha | ha
  · exact pass_zero (by rw [mul_m, ← ha, zero_mul])
  rcases b.m0.eq_or_lt with hb | hb
  · exact pass_zero (by rw [mul_m, ← hb, mul_zero])
  have hbm := hbc.ge_one hb hc
  have hg : 1 < (b * c).m := grows hbm hc
  obtain ⟨hsb, hdbc⟩ := (pass_iff_area hb hc).mp hbc
  obtain ⟨hsa, hd⟩ := (pass_iff_area ha hg).mp h
  have htot : 1 < (a * b * c).m := by
    rw [mul_assoc]
    exact grows (h.ge_one ha hg) hg
  refine (pass_iff_area (a := a * b) (mul_pos ha hb) hc).mpr ⟨sat_mul hsa hsb, ?_⟩
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hg)
  rw [area_right]
  exact add_nonneg
    (mul_nonneg (mul_nonneg b.m0 (sub_nonneg.mpr hc.le)) hd)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr htot.le) a.e0) hdbc)

/-- Two overlapping moves can finish their triple unless the shared
block is neutral. In the neutral case their first results already agree. -/
theorem overlap (hab : Pass a b) (hbc : Pass b c) (hn : b ≠ 1) :
    Pass (a * b) c ∧ Pass a (b * c) := by
  suffices h : Pass a (b * c) from ⟨hbc.right_cut h, h⟩
  rcases le_or_gt c.m 1 with hc | hc
  · exact hab.append_small hc
  rcases a.m0.eq_or_lt with ha | ha
  · exact pass_zero ha.symm
  rcases b.m0.eq_or_lt with hb | hb
  · exact .inl (by simp [← hb])
  have hbg := (hbc.rigid hb hc).resolve_left hn
  have hg : 1 < (b * c).m := grows hbg.le hc
  obtain ⟨hs, hdab⟩ := (pass_iff_area ha hbg).mp hab
  have hdbc := ((pass_iff_area hb hc).mp hbc).2
  refine (pass_iff_area ha hg).mpr ⟨hs, ?_⟩
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hbg)
  rw [area_middle]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hg.le) hdab)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hab.ge_one ha hbg)) a.e0) hdbc)

/-! ## Ordered lists, cuts and moves -/

abbrev Table := List Block

/-- Includes the two vacuous endpoint cuts for ease of composition. -/
def AllCuts (xs : Table) : Prop :=
  ∀ l r : Table, xs = l ++ r → Pass l.prod r.prod

theorem allCuts_iff_interior (xs : Table) :
    AllCuts xs ↔ ∀ l r : Table, l ≠ [] → r ≠ [] → xs = l ++ r → Pass l.prod r.prod := by
  refine ⟨fun h l r _ _ => h l r, ?_⟩
  intro h l r he
  by_cases hl : l = []
  · simp [hl]
  by_cases hr : r = []
  · simp [hr]
  exact h l r hl hr he

theorem allCuts_single (a : Block) : AllCuts [a] := by
  intro l r he
  cases l with
  | nil => simp
  | cons b t =>
    have hr := (List.append_eq_nil.mp (List.cons.inj he.symm).2).2
    simp [hr]

/-- The new boundary and the two families of inherited cuts. -/
theorem AllCuts.join {xs ys : Table} (hx : AllCuts xs) (hy : AllCuts ys)
    (h : Pass xs.prod ys.prod) : AllCuts (xs ++ ys) := by
  intro l r he
  rcases List.append_eq_append_iff.mp he with ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
  · rw [List.prod_append] at h ⊢
    exact (hy u r rfl).right_cut h
  · rw [List.prod_append] at h ⊢
    exact (hx l u rfl).left_cut h

/-- Merge at the head or skip one position. No permutation rule. -/
inductive Step : Table → Table → Prop
  | merge {a b : Block} {t : Table} (h : Pass a b) :
      Step (a :: b :: t) ((a * b) :: t)
  | skip (a : Block) {xs ys : Table} (h : Step xs ys) :
      Step (a :: xs) (a :: ys)

abbrev Run := Relation.ReflTransGen Step

def Normal (xs : Table) : Prop := ∀ ys, ¬ Step xs ys

/-- A maximal run includes a zero-step run from an irreducible table. -/
def Maximal (xs ys : Table) : Prop := Run xs ys ∧ Normal ys

variable {xs ys zs : Table}

theorem Step.length (h : Step xs ys) : xs.length = ys.length + 1 := by
  induction h with
  | merge => simp
  | skip _ _ ih => simp [ih]

theorem Step.product (h : Step xs ys) : xs.prod = ys.prod := by
  induction h with
  | merge => simp [mul_assoc]
  | skip _ _ ih => simp [ih]

theorem Step.nonempty (h : Step xs ys) : ys ≠ [] := by
  cases h <;> simp

theorem Step.lift_cut (h : Step xs ys) (l r : Table) (he : ys = l ++ r) :
    ∃ u v : Table, xs = u ++ v ∧ u.prod = l.prod ∧ v.prod = r.prod := by
  induction h generalizing l with
  | @merge a b t hab =>
    cases l with
    | nil =>
      rw [List.nil_append] at he
      subst r
      exact ⟨[], a :: b :: t, rfl, rfl, (Step.merge hab).product⟩
    | cons d u =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      exact ⟨a :: b :: u, r, rfl, by simp [mul_assoc], rfl⟩
  | @skip a x y hs ih =>
    cases l with
    | nil =>
      rw [List.nil_append] at he
      subst r
      exact ⟨[], a :: x, rfl, rfl, (Step.skip a hs).product⟩
    | cons d u =>
      obtain ⟨rfl, hu⟩ := List.cons.inj he
      obtain ⟨p, q, rfl, hp, hq⟩ := ih u hu
      exact ⟨a :: p, q, rfl, by simp [hp], hq⟩

theorem AllCuts.step (hx : AllCuts xs) (h : Step xs ys) : AllCuts ys := by
  intro l r he
  obtain ⟨u, v, hu, hp, hq⟩ := h.lift_cut l r he
  rw [← hp, ← hq]
  exact hx u v hu

theorem AllCuts.run (hx : AllCuts xs) (h : Run xs ys) : AllCuts ys := by
  induction h with
  | refl => exact hx
  | tail _ hs ih => exact ih.step hs

theorem Normal.tail (h : Normal (a :: xs)) : Normal xs :=
  fun _ hs => h _ (.skip a hs)

theorem Normal.fails (h : Normal (a :: b :: xs)) : ¬ Pass a b :=
  fun hab => h _ (.merge hab)

theorem Normal.first_pos (h : Normal (a :: b :: xs)) : 0 < a.m :=
  lt_of_le_of_ne a.m0 (fun he => h.fails (pass_zero he.symm))

theorem Normal.second_gt (h : Normal (a :: b :: xs)) : 1 < b.m :=
  lt_of_not_ge (fun he => h.fails (.inl he))

theorem Normal.tail_gt (h : Normal (a :: b :: xs)) : 1 < (b :: xs).prod.m := by
  induction xs generalizing a b with
  | nil => simpa using h.second_gt
  | cons c t ih =>
    rw [List.prod_cons, mul_m]
    exact grows h.second_gt.le (ih h.tail)

/-- Only the final cut of the original list. -/
def LastCut (xs : Table) : Prop :=
  ∀ (u : Table) (z : Block), xs = u ++ [z] → Pass u.prod z

theorem AllCuts.last (h : AllCuts xs) : LastCut xs := by
  intro u z he
  simpa using h u [z] he

/-- In a stopped suffix, the last cut forces saturation all the way
back to the positive accumulator and the first block of this suffix. -/
theorem Normal.saturated (h : Normal (a :: b :: xs)) (l : Table) (hp : 0 < l.prod.m)
    (hl : LastCut (l ++ a :: b :: xs)) : (l.prod * a).Sat := by
  induction xs generalizing l a b with
  | nil =>
    have hh := hl (l ++ [a]) b (by simp)
    simp only [List.prod_append, List.prod_singleton] at hh
    exact ((pass_iff_area (a := l.prod * a) (mul_pos hp h.first_pos) h.second_gt).mp hh).1
  | cons c t ih =>
    have hp' : 0 < (l ++ [a]).prod.m := by
      simpa using mul_pos hp h.first_pos
    have hs := ih h.tail (l ++ [a]) hp' (by simpa using hl)
    exact (sat_factors (a := l.prod * a) (b := b) (mul_pos hp h.first_pos)
      h.tail.first_pos (by simpa using hs)).1

/-- Push the first passing test one place to the right. The old last cut
supplies saturation at each iteration. The base case is a legal move. -/
theorem Normal.obstruction (h : Normal (a :: b :: xs)) (l : Table) (hp : 0 < l.prod.m)
    (hl : LastCut (l ++ a :: b :: xs)) (hf : Pass a (b :: xs).prod) : False := by
  induction xs generalizing l a b with
  | nil => exact h.fails (by simpa using hf)
  | cons c t ih =>
    have hp' : 0 < (l ++ [a]).prod.m := by
      simpa using mul_pos hp h.first_pos
    have hl' : LastCut ((l ++ [a]) ++ b :: c :: t) := by simpa using hl
    have hs := (sat_factors hp' h.tail.first_pos (h.tail.saturated _ hp' hl')).2
    rw [List.prod_cons] at hf
    exact ih h.tail _ hp' hl' (propagate h.fails hf hs h.tail.tail_gt)

/-- Stronger local existence lemma: the first and last cuts already suffice
to find one move. They need not suffice for complete reduction. -/
theorem outer_progress (hf : Pass a (b :: xs).prod) (hl : LastCut (a :: b :: xs)) :
    ∃ ys, Step (a :: b :: xs) ys := by
  by_contra hn
  have h : Normal (a :: b :: xs) := fun ys hs => hn ⟨ys, hs⟩
  exact h.obstruction [] (by simp) hl hf

theorem progress (hall : AllCuts xs) (hn : 2 ≤ xs.length) : ∃ ys, Step xs ys := by
  match xs with
  | [] | [_] => simp at hn
  | a :: b :: t =>
    exact outer_progress (by simpa using hall [a] (b :: t) rfl) hall.last

/-! ## The converse, without an appeal to policy semantics -/

/-- Every current block summarizes a nonempty contiguous part of the
input whose own cuts all pass. -/
inductive Groups : Table → Table → Prop
  | nil : Groups [] []
  | cons {l r ys : Table} (hne : l ≠ []) (hl : AllCuts l) (t : Groups r ys) :
      Groups (l ++ r) (l.prod :: ys)

theorem Groups.initial (xs : Table) : Groups xs xs := by
  induction xs with
  | nil => exact .nil
  | cons a t ih => simpa using Groups.cons (by simp) (allCuts_single a) ih

theorem Groups.step (g : Groups xs ys) (h : Step ys zs) : Groups xs zs := by
  induction h generalizing xs with
  | merge hab =>
    cases g with
    | cons hne hl t =>
      cases t with
      | cons _ hr u =>
        simpa only [List.append_assoc, List.prod_append] using
          Groups.cons (by simp [hne]) (hl.join hr hab) u
  | skip a _ ih =>
    cases g with
    | cons hne hl t => exact .cons hne hl (ih t)

theorem groups_run (h : Run xs ys) : Groups xs ys := by
  induction h with
  | refl => exact Groups.initial _
  | tail _ hs ih => exact ih.step hs

theorem cuts_of_singleton (h : Run xs [a]) : AllCuts xs := by
  cases groups_run h with
  | cons _ hl t =>
    cases t
    simpa using hl

theorem run_product (h : Run xs ys) : xs.prod = ys.prod := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.product

theorem run_nonempty (h : Run xs ys) (hn : xs ≠ []) : ys ≠ [] := by
  cases h with
  | refl => exact hn
  | tail _ hs => exact hs.nonempty

theorem step_wellFounded : WellFounded (fun ys xs => Step xs ys) := by
  apply Subrelation.wf _ (measure (fun xs : Table => xs.length)).wf
  intro ys xs hs
  show ys.length < xs.length
  rw [hs.length]
  exact Nat.lt_succ_self _

theorem maximal_exists (xs : Table) : ∃ ys, Maximal xs ys := by
  induction xs using step_wellFounded.induction with
  | h xs ih =>
    by_cases hn : Normal xs
    · exact ⟨xs, .refl, hn⟩
    unfold Normal at hn
    push_neg at hn
    obtain ⟨ys, hs⟩ := hn
    obtain ⟨zs, hr, hz⟩ := ih ys hs
    exact ⟨zs, .head hs hr, hz⟩

theorem normal_single (a : Block) : Normal [a] := by
  intro ys hs
  cases hs with
  | skip _ ht => cases ht

theorem AllCuts.finish (hx : AllCuts xs) (hn : xs ≠ []) (hm : Maximal xs ys) :
    ys = [xs.prod] := by
  obtain ⟨hr, hs⟩ := hm
  match ys with
  | [] => exact (run_nonempty hr hn rfl).elim
  | [b] => rw [run_product hr, List.prod_singleton]
  | b :: c :: t =>
    obtain ⟨zs, h⟩ := progress (hx.run hr) (by simp)
    exact (hs zs h).elim

/-- Proposition 2, universal form, identifying the surviving summary. -/
theorem allCuts_iff_every (hn : xs ≠ []) :
    AllCuts xs ↔ ∀ ys, Maximal xs ys → ys = [xs.prod] := by
  refine ⟨fun hx _ => hx.finish hn, ?_⟩
  intro h
  obtain ⟨ys, hm⟩ := maximal_exists xs
  exact cuts_of_singleton ((h ys hm) ▸ hm.1 : Run xs [xs.prod])

/-- Proposition 2, existential form. -/
theorem allCuts_iff_some (hn : xs ≠ []) :
    AllCuts xs ↔ ∃ a, Run xs [a] := by
  constructor
  · intro hx
    obtain ⟨ys, hm⟩ := maximal_exists xs
    exact ⟨xs.prod, hx.finish hn hm ▸ hm.1⟩
  · rintro ⟨a, hr⟩
    exact cuts_of_singleton hr

/-- Literal length formulation of the two equivalences. -/
theorem proposition2 (hn : xs ≠ []) :
    (AllCuts xs ↔ ∀ ys, Maximal xs ys → ys.length = 1) ∧
    (AllCuts xs ↔ ∃ ys, Run xs ys ∧ ys.length = 1) := by
  have back : ∀ ys, Run xs ys → ys.length = 1 → AllCuts xs := by
    intro ys hr hlen
    obtain ⟨a, rfl⟩ := List.length_eq_one.mp hlen
    exact cuts_of_singleton hr
  constructor
  · constructor
    · intro h ys hm
      rw [h.finish hn hm]
      rfl
    · intro h
      obtain ⟨ys, hm⟩ := maximal_exists xs
      exact back ys hm.1 (h ys hm)
  · constructor
    · intro h
      obtain ⟨a, hr⟩ := (allCuts_iff_some hn).mp h
      exact ⟨[a], hr, rfl⟩
    · rintro ⟨ys, hr, hl⟩
      exact back ys hr hl

/-! ## Uniqueness, even when reduction is incomplete -/

/-- The strong diamond property uses at most one extra step on each side. -/
def Diamond (ys zs : Table) : Prop :=
  ys = zs ∨ ∃ w, Step ys w ∧ Step zs w

theorem Diamond.symm (d : Diamond ys zs) : Diamond zs ys := by
  rcases d with he | ⟨w, hy, hz⟩
  · exact .inl he.symm
  · exact .inr ⟨w, hz, hy⟩

theorem Diamond.skip (a : Block) (d : Diamond ys zs) : Diamond (a :: ys) (a :: zs) := by
  rcases d with he | ⟨w, hy, hz⟩
  · exact .inl (congrArg (List.cons a) he)
  · exact .inr ⟨a :: w, .skip a hy, .skip a hz⟩

theorem head_diamond (hab : Pass a b) (h : Step (a :: b :: xs) ys) :
    Diamond ((a * b) :: xs) ys := by
  cases h with
  | merge => exact .inl rfl
  | skip _ ht =>
    cases ht with
    | @merge _ c t hbc =>
      by_cases hn : b = 1
      · exact .inl (by simp [hn])
      obtain ⟨hl, hr⟩ := overlap hab hbc hn
      right
      refine ⟨(a * b * c) :: t, .merge hl, ?_⟩
      rw [mul_assoc]
      exact .merge hr
    | skip _ hs => exact .inr ⟨_, .skip _ hs, .merge hab⟩

theorem diamond (hy : Step xs ys) (hz : Step xs zs) : Diamond ys zs := by
  induction hy generalizing zs with
  | merge hab => exact head_diamond hab hz
  | skip a hs ih =>
    cases hz with
    | merge hab => exact (head_diamond hab (.skip a hs)).symm
    | skip _ ht => exact (ih ht).skip a

theorem confluence (hy : Run xs ys) (hz : Run xs zs) :
    ∃ w, Run ys w ∧ Run zs w := by
  apply Relation.church_rosser _ hy hz
  intro x y z h k
  rcases diamond h k with rfl | ⟨w, hw, kw⟩
  · exact ⟨_, .refl, .refl⟩
  · exact ⟨w, .single hw, .single kw⟩

/-- Ordered summary lists agree. Original boundary positions are absent. -/
theorem unique_normal (hy : Maximal xs ys) (hz : Maximal xs zs) : ys = zs := by
  obtain ⟨w, hw, kw⟩ := confluence hy.1 hz.1
  exact ((Relation.reflTransGen_iff_eq hy.2).mp hw).symm.trans
    ((Relation.reflTransGen_iff_eq hz.2).mp kw)

/-! ## Top-of-stack algorithm

The stack has its top at the head. A result records the resulting stack
and the number of pair tests. The real comparison oracle is noncomputable.
-/

theorem Step.prepend (l : Table) (h : Step xs ys) : Step (l ++ xs) (l ++ ys) := by
  induction l with
  | nil => exact h
  | cons a _ ih => exact .skip a ih

theorem Step.append (r : Table) (h : Step xs ys) : Step (xs ++ r) (ys ++ r) := by
  induction h with
  | merge hp => exact .merge hp
  | skip a _ ih => exact .skip a ih

theorem Normal.init (h : Normal (xs ++ ys)) : Normal xs :=
  fun _ hs => h _ (hs.append ys)

theorem Normal.cons (hf : ¬ Pass a b) (h : Normal (b :: xs)) : Normal (a :: b :: xs) := by
  intro ys hs
  cases hs with
  | merge hp => exact hf hp
  | skip _ ht => exact h _ ht

theorem Normal.extend (h : Normal (xs ++ [a])) (hf : ¬ Pass a b) :
    Normal (xs ++ [a, b]) := by
  induction xs with
  | nil => exact Normal.cons hf (normal_single b)
  | cons c t ih =>
    have ht := ih h.tail
    cases t with
    | nil => exact Normal.cons (a := c) (b := a) h.fails ht
    | cons d u => exact Normal.cons (a := c) (b := d) h.fails ht

open Classical in
def push (x : Block) : Table → Table × ℕ
  | [] => ([x], 0)
  | y :: s =>
    if Pass y x then
      let r := push (y * x) s
      (r.1, r.2 + 1)
    else (x :: y :: s, 1)

def scan (s : Table) : Table → Table × ℕ
  | [] => (s, 0)
  | x :: t =>
    let u := push x s
    let v := scan u.1 t
    (v.1, u.2 + v.2)

theorem push_spec (x : Block) (s : Table) (hs : Normal s.reverse) :
    Maximal (s.reverse ++ [x]) (push x s).1.reverse ∧
    (push x s).2 + (push x s).1.length ≤ s.length + 2 := by
  induction s generalizing x with
  | nil =>
    exact ⟨⟨.refl, normal_single x⟩, by simp [push]⟩
  | cons y s ih =>
    rw [List.reverse_cons] at hs ⊢
    rw [List.append_assoc, List.singleton_append, push]
    split
    next hp =>
      obtain ⟨⟨hr, hn⟩, hb⟩ := ih (y * x) hs.init
      refine ⟨⟨.head ((Step.merge hp).prepend s.reverse) hr, hn⟩, ?_⟩
      simp only [List.length_cons]
      omega
    next hf =>
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨⟨.refl, hs.extend hf⟩, by simp; omega⟩

theorem scan_spec (s xs : Table) (hs : Normal s.reverse) :
    Maximal (s.reverse ++ xs) (scan s xs).1.reverse ∧
    (scan s xs).2 + (scan s xs).1.length ≤ s.length + 2 * xs.length := by
  induction xs generalizing s with
  | nil => simp [scan, Maximal, hs, Relation.ReflTransGen.refl]
  | cons x t ih =>
    obtain ⟨⟨hr, hn⟩, hu⟩ := push_spec x s hs
    obtain ⟨⟨ht, hm⟩, hv⟩ := ih _ hn
    have hr' : Run ((s.reverse ++ [x]) ++ t) ((push x s).1.reverse ++ t) :=
      Relation.ReflTransGen.lift (· ++ t) (fun _ _ h => h.append t) hr
    rw [List.append_assoc, List.singleton_append] at hr'
    rw [scan]
    refine ⟨⟨hr'.trans ht, hm⟩, ?_⟩
    simp only [List.length_cons]
    omega

def stackResult (xs : Table) : Table := (scan [] xs).1.reverse

theorem stack_maximal (xs : Table) : Maximal xs (stackResult xs) := by
  have hn : Normal [].reverse := by intro _ h; cases h
  simpa [stackResult] using (scan_spec [] xs hn).1

theorem stack_iff (hn : xs ≠ []) : AllCuts xs ↔ (stackResult xs).length = 1 := by
  constructor
  · intro hx
    rw [hx.finish hn (stack_maximal xs)]
    rfl
  · intro h
    obtain ⟨a, ha⟩ := List.length_eq_one.mp h
    exact cuts_of_singleton (ha ▸ (stack_maximal xs).1 : Run xs [a])

theorem test_bound (hn : xs ≠ []) : (scan [] xs).2 ≤ 2 * xs.length - 2 := by
  cases xs with
  | nil => contradiction
  | cons x t =>
    have hk := (scan_spec [x] t (by simpa using normal_single x)).2
    have hp := run_nonempty (stack_maximal (x :: t)).1 hn
    simp only [stackResult, scan, push, List.length_cons,
      List.length_nil, zero_add] at hk hp ⊢
    have hl := List.length_pos_of_ne_nil hp
    rw [List.length_reverse] at hl
    omega

/-! ## Interpretation on finite reporting devices

Lean's division gives zero on a zero unread mass. Such symbols cannot
supply a positive ratio, even if the read row places mass there.
-/

structure Device (α : Type*) [Fintype α] where
  unread : α → ℝ
  read : α → ℝ
  u0 : ∀ i, 0 ≤ unread i
  v0 : ∀ i, 0 ≤ read i
  u1 : ∑ i, unread i = 1
  v1 : ∑ i, read i = 1

namespace Device

variable {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
variable (d : Device α) (f : Device β)

def ratio (i : α) : ℝ := d.read i / d.unread i

def peak : ℝ := Finset.univ.sup' Finset.univ_nonempty d.ratio

def mean : ℝ := ∑ i, d.unread i * d.ratio i

def mass (i : α) : ℝ := if 0 < d.ratio i then d.unread i else 0

def prob : ℝ := ∑ i, d.mass i

theorem ratio_nonneg (i : α) : 0 ≤ d.ratio i := div_nonneg (d.v0 i) (d.u0 i)

theorem ratio_pos {i : α} : 0 < d.ratio i ↔ 0 < d.unread i ∧ 0 < d.read i := by
  constructor
  · intro h
    constructor
    · apply lt_of_le_of_ne (d.u0 i)
      intro he
      simp [ratio, ← he] at h
    · apply lt_of_le_of_ne (d.v0 i)
      intro he
      simp [ratio, ← he] at h
  · rintro ⟨hu, hv⟩
    exact div_pos hv hu

theorem attained : ∃ i, d.peak = d.ratio i := by
  obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d.ratio
  exact ⟨i, he⟩

theorem ratio_le (i : α) : d.ratio i ≤ d.peak :=
  Finset.le_sup' d.ratio (Finset.mem_univ i)

theorem peak_nonneg : 0 ≤ d.peak := by
  obtain ⟨i, he⟩ := d.attained
  exact he.symm ▸ d.ratio_nonneg i

theorem term_le_read (i : α) : d.unread i * d.ratio i ≤ d.read i := by
  rcases (d.u0 i).eq_or_lt with hu | hu
  · rw [← hu, zero_mul]
    exact d.v0 i
  · exact (mul_div_cancel₀ (d.read i) hu.ne').le

theorem mean_le_one : d.mean ≤ 1 :=
  (Finset.sum_le_sum (fun i _ => d.term_le_read i)).trans d.v1.le

theorem mass_nonneg (i : α) : 0 ≤ d.mass i := by
  unfold mass
  split
  · exact d.u0 i
  · exact le_rfl

theorem prob_le_one : d.prob ≤ 1 := by
  refine le_trans (b := ∑ i, d.unread i) (Finset.sum_le_sum ?_) d.u1.le
  intro i _
  unfold mass
  split
  · exact le_rfl
  · exact d.u0 i

theorem term_eq (i : α) : d.unread i * d.ratio i = d.mass i * d.ratio i := by
  rcases (d.ratio_nonneg i).eq_or_lt with he | hp
  · rw [← he, mul_zero, mul_zero]
  · rw [mass, if_pos hp]

theorem term_le (i : α) : d.unread i * d.ratio i ≤ d.mass i * d.peak := by
  rw [d.term_eq i]
  exact mul_le_mul_of_nonneg_left (d.ratio_le i) (d.mass_nonneg i)

theorem mean_bound : d.mean ≤ d.peak * d.prob := by
  unfold mean prob
  rw [mul_comm, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => d.term_le i)

theorem mean_zero : d.mean = 0 ↔ d.peak = 0 := by
  have h0 := fun i (_ : i ∈ Finset.univ) => mul_nonneg (d.u0 i) (d.ratio_nonneg i)
  constructor
  · intro he
    obtain ⟨i, hi⟩ := d.attained
    have hz := (Finset.sum_eq_zero_iff_of_nonneg h0).mp he i (Finset.mem_univ i)
    rcases (d.ratio_nonneg i).eq_or_lt with hr | hr
    · exact hi.trans hr.symm
    · exact ((mul_pos (d.ratio_pos.mp hr).1 hr).ne' hz).elim
  · intro he
    exact le_antisymm (d.mean_bound.trans (by rw [he, zero_mul])) (Finset.sum_nonneg h0)

theorem prob_zero : d.prob = 0 ↔ d.peak = 0 := by
  constructor
  · intro he
    apply d.mean_zero.mp
    exact le_antisymm (d.mean_bound.trans (by rw [he, mul_zero]))
      (Finset.sum_nonneg (fun i _ => mul_nonneg (d.u0 i) (d.ratio_nonneg i)))
  · intro he
    exact Finset.sum_eq_zero fun i _ => if_neg (not_lt.mpr ((d.ratio_le i).trans_eq he))

def summary : Block where
  m := d.peak
  e := d.mean
  p := d.prob
  m0 := d.peak_nonneg
  e0 := Finset.sum_nonneg (fun i _ => mul_nonneg (d.u0 i) (d.ratio_nonneg i))
  p0 := Finset.sum_nonneg (fun i _ => d.mass_nonneg i)
  e1 := d.mean_le_one
  p1 := d.prob_le_one
  bound := d.mean_bound
  ez := d.mean_zero
  pz := d.prob_zero

/-- Neutral summaries correspond exactly to identical rows, including
symbols outside the unread support. -/
theorem identity_iff : d.summary = 1 ↔ d.unread = d.read := by
  constructor
  · intro h
    have hm : d.peak = 1 := congrArg Block.m h
    have he : ∑ i, d.unread i * d.ratio i = 1 := congrArg Block.e h
    have hu := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun i _ => mul_le_of_le_one_right (d.u0 i) ((d.ratio_le i).trans_eq hm))).mp
        (he.trans d.u1.symm)
    have hv := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (fun i _ => d.term_le_read i)).mp (he.trans d.v1.symm)
    funext i
    exact (hu i (Finset.mem_univ i)).symm.trans (hv i (Finset.mem_univ i))
  · intro he
    have hpeak : d.peak ≤ 1 := by
      apply Finset.sup'_le
      intro i _
      rcases (d.u0 i).eq_or_lt with hu | hu
      · simp [ratio, ← hu]
      · rw [ratio, ← he, div_self hu.ne']
    have hmean : d.mean = 1 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) d.u1
      intro i _
      rcases (d.u0 i).eq_or_lt with hu | hu
      · rw [← hu, zero_mul]
      · rw [ratio, ← he, div_self hu.ne', mul_one]
    have hmp : 1 ≤ d.peak * d.prob := hmean ▸ d.mean_bound
    have hm := hpeak.antisymm (hmp.trans (mul_le_of_le_one_right d.peak_nonneg d.prob_le_one))
    rw [hm, one_mul] at hmp
    exact Block.ext _ _ hm hmean (d.prob_le_one.antisymm hmp)

theorem saturated_iff :
    d.summary.Sat ↔ ∀ i, 0 < d.ratio i → d.ratio i = d.peak := by
  change d.mean = d.peak * d.prob ↔ _
  unfold mean prob
  rw [mul_comm, Finset.sum_mul,
    Finset.sum_eq_sum_iff_of_le (fun i _ => d.term_le i)]
  constructor
  · intro he i hp
    have h := he i (Finset.mem_univ i)
    rw [mass, if_pos hp] at h
    exact mul_left_cancel₀ (d.ratio_pos.mp hp).1.ne' h
  · intro h i _
    rw [d.term_eq i]
    rcases (d.ratio_nonneg i).eq_or_lt with hz | hp
    · rw [mass, if_neg (not_lt.mpr hz.ge), zero_mul, zero_mul]
    · rw [h i hp]

/-- The quantifier ranges over values rather than symbols. The witness
must actually occur and have strictly positive unread probability. -/
theorem single_iff :
    d.summary.Single ↔ ∃! x : ℝ, 0 < x ∧ ∃ i, 0 < d.unread i ∧ d.ratio i = x := by
  change (0 < d.peak ∧ d.summary.Sat) ↔ _
  rw [d.saturated_iff]
  obtain ⟨j, hj⟩ := d.attained
  constructor
  · rintro ⟨hp, he⟩
    refine ⟨d.peak, ⟨hp, j, (d.ratio_pos.mp (hj ▸ hp)).1, hj.symm⟩, ?_⟩
    rintro x ⟨hx, i, _, rfl⟩
    exact he i hx
  · rintro ⟨x, ⟨hx, i, _, hi⟩, hu⟩
    have hp : 0 < d.peak := hx.trans_le (hi ▸ d.ratio_le i)
    have he := hu d.peak ⟨hp, j, (d.ratio_pos.mp (hj ▸ hp)).1, hj.symm⟩
    exact ⟨hp, fun k hk => (hu _ ⟨hk, k, (d.ratio_pos.mp hk).1, rfl⟩).trans he.symm⟩

private theorem sum_pair (u : α → ℝ) (v : β → ℝ) :
    (∑ ij : α × β, u ij.1 * v ij.2) = (∑ i, u i) * (∑ j, v j) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Conditional independence given the flag, with both report labels retained. -/
def pair : Device (α × β) where
  unread ij := d.unread ij.1 * f.unread ij.2
  read ij := d.read ij.1 * f.read ij.2
  u0 ij := mul_nonneg (d.u0 ij.1) (f.u0 ij.2)
  v0 ij := mul_nonneg (d.v0 ij.1) (f.v0 ij.2)
  u1 := by rw [sum_pair, d.u1, f.u1, one_mul]
  v1 := by rw [sum_pair, d.v1, f.v1, one_mul]

theorem pair_ratio (ij : α × β) :
    (d.pair f).ratio ij = d.ratio ij.1 * f.ratio ij.2 :=
  mul_div_mul_comm _ _ _ _

theorem pair_peak : (d.pair f).peak = d.peak * f.peak := by
  obtain ⟨i, hi⟩ := d.attained
  obtain ⟨j, hj⟩ := f.attained
  apply le_antisymm
  · apply Finset.sup'_le
    intro ij _
    rw [pair_ratio]
    exact mul_le_mul (d.ratio_le _) (f.ratio_le _) (f.ratio_nonneg _) d.peak_nonneg
  · rw [hi, hj]
    exact ((d.pair_ratio f (i, j)).symm.le).trans ((d.pair f).ratio_le _)

theorem pair_mean : (d.pair f).mean = d.mean * f.mean := by
  unfold mean
  rw [← sum_pair]
  apply Finset.sum_congr rfl
  intro ij _
  rw [pair_ratio]
  exact mul_mul_mul_comm (d.unread ij.1) (f.unread ij.2) _ _

theorem pair_prob : (d.pair f).prob = d.prob * f.prob := by
  unfold prob
  rw [← sum_pair]
  apply Finset.sum_congr rfl
  intro ij _
  unfold mass
  rw [pair_ratio]
  rcases (d.ratio_nonneg ij.1).eq_or_lt with hx | hx
  · simp [← hx]
  rcases (f.ratio_nonneg ij.2).eq_or_lt with hy | hy
  · simp [← hy]
  rw [if_pos (mul_pos hx hy), if_pos hx, if_pos hy]
  rfl

theorem summary_pair : (d.pair f).summary = d.summary * f.summary :=
  Block.ext _ _ (d.pair_peak f) (d.pair_mean f) (d.pair_prob f)

/-- Literal test on the two rows, with uniqueness quantified over observed
ratio values. It coincides with the summary test used in all list theorems. -/
theorem pass_iff :
    Pass d.summary f.summary ↔
      f.peak ≤ 1 ∨ d.prob = 0 ∨
      (1 < f.peak ∧
        (∃! x : ℝ, 0 < x ∧ ∃ i, 0 < d.unread i ∧ d.ratio i = x) ∧
        (f.peak - 1) * (1 - d.mean) ≤ (d.mean - d.prob) * (1 - f.mean)) := by
  unfold Pass
  rw [d.single_iff]
  rfl

end Device

/-! ## Which shortcuts can replace the stack? -/

/-- A legal move preserves and reflects global safety, even if subsequent
mergers cannot reach a single block. -/
theorem Step.cuts_iff (h : Step xs ys) : AllCuts xs ↔ AllCuts ys := by
  refine ⟨fun hx => hx.step h, ?_⟩
  intro hy
  obtain ⟨z, hr⟩ := (allCuts_iff_some h.nonempty).mp hy
  exact cuts_of_singleton (.head h hr)

theorem run_cuts_iff (h : Run xs ys) : AllCuts xs ↔ AllCuts ys := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hs ih => exact ih.trans hs.cuts_iff

/-- The neighbors are tested once, on the original list. -/
def Neighbors (xs : Table) : Prop :=
  ∀ (l : Table) (u v : Block) (r : Table), xs = l ++ u :: v :: r → Pass u v

/-- Neutral endpoints are unrestricted. -/
def InteriorNonneutral (xs : Table) : Prop :=
  ∀ (l : Table) (u v w : Block) (r : Table), xs = l ++ u :: v :: w :: r → v ≠ 1

theorem neighbors_suffice (hp : Neighbors xs) (hn : InteriorNonneutral xs) : AllCuts xs := by
  induction xs with
  | nil =>
    intro l r he
    simp [(List.append_eq_nil.mp he.symm).1]
  | cons a t ih =>
    have ht := ih
      (fun l u v r he => hp (a :: l) u v r (congrArg (List.cons a) he))
      (fun l u v w r he => hn (a :: l) u v w r (congrArg (List.cons a) he))
    have h : Pass a t.prod := by
      match t with
      | [] => simp
      | [b] => simpa using hp [] a b [] rfl
      | b :: c :: r =>
        have hh : Pass b (c :: r).prod := by simpa using ht [b] (c :: r) rfl
        rw [List.prod_cons]
        exact (overlap (hp [] a b (c :: r) rfl) hh (hn [] a b c r rfl)).2
    exact (allCuts_single a).join ht (by simpa using h)


theorem Neighbors.cons (hab : Pass a b) (hx : Neighbors (b :: xs)) :
    Neighbors (a :: b :: xs) := by
  intro l u v r he
  cases l with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at he
    exact he.1 ▸ he.2.1 ▸ hab
  | cons d t => exact hx t u v r (List.cons.inj he).2

theorem neighbors_single (a : Block) : Neighbors [a] := by
  intro l u v r he
  have h := congrArg List.length he
  simp at h
  omega

/-- Even the conjunction of every original neighbor test and both outer
cuts can miss an interior failure. -/
theorem hidden_failure (hf : ¬ Pass a b) :
    Neighbors [1, a, 1, b, 1] ∧ Pass 1 [a, 1, b, 1].prod ∧
    LastCut [1, a, 1, b, 1] ∧ ¬ AllCuts [1, a, 1, b, 1] := by
  refine ⟨Neighbors.cons (pass_one_left _) (Neighbors.cons (pass_one_right _)
    (Neighbors.cons (pass_one_left _) (Neighbors.cons (pass_one_right _) (neighbors_single _)))),
    pass_one_left _, ?_, ?_⟩
  · intro u z he
    have hz := congrArg List.reverse he
    simp at hz
    rw [← hz.1]
    exact pass_one_right _
  · intro h
    exact hf (by simpa using h [1, a] [1, b, 1] rfl)

/-- The two distinct original boundaries in a,1,b yield the same
stopped summaries if the outer pair fails. -/
theorem neutral_middle (hf : ¬ Pass a b) :
    Pass a 1 ∧ Pass 1 b ∧ [a * 1, b] = [a, 1 * b] ∧ Maximal [a, 1, b] [a, b] := by
  have hs : Step [a, 1, b] [a * 1, b] := .merge (pass_one_right _)
  rw [mul_one] at hs
  exact ⟨pass_one_right _, pass_one_left _, by simp, .single hs,
    Normal.cons hf (normal_single b)⟩

namespace Examples

open Device

/-- The two rows from Section 2, with the first symbol labelled true. -/
def deviceD : Device Bool where
  unread i := if i then 1 else 0
  read _ := 1 / 2
  u0 := by simp [Bool.forall_bool]
  v0 := by norm_num
  u1 := by norm_num [Fintype.sum_bool]
  v1 := by norm_num [Fintype.sum_bool]

def deviceH : Device Bool where
  unread _ := 1 / 2
  read i := if i then 1 else 0
  u0 := by norm_num
  v0 := by simp [Bool.forall_bool]
  u1 := by norm_num [Fintype.sum_bool]
  v1 := by norm_num [Fintype.sum_bool]

abbrev D := deviceD.summary
abbrev H := deviceH.summary

theorem d_peak : D.m = 1 / 2 := by
  change deviceD.peak = _
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    cases i <;> norm_num [ratio, deviceD]
  · exact le_trans (by norm_num [ratio, deviceD]) (deviceD.ratio_le true)

theorem h_peak : H.m = 2 := by
  change deviceH.peak = _
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    cases i <;> norm_num [ratio, deviceH]
  · exact le_trans (by norm_num [ratio, deviceH]) (deviceH.ratio_le true)

theorem dh_fails : ¬ Pass D H := by
  intro h
  exact (show D.m < 1 by rw [d_peak]; norm_num).not_le
    (h.ge_one (by rw [d_peak]; norm_num) (by rw [h_peak]; norm_num))

theorem false_accept :
    Neighbors [1, D, 1, H, 1] ∧ Pass 1 [D, 1, H, 1].prod ∧
    LastCut [1, D, 1, H, 1] ∧ ¬ AllCuts [1, D, 1, H, 1] :=
  hidden_failure dh_fails

theorem false_reject : ¬ Neighbors [D, H, D] ∧ AllCuts [D, H, D] := by
  refine ⟨fun h => dh_fails (h [] D H [D] rfl), ?_⟩
  have hd : Pass H D := .inl (by rw [d_peak]; norm_num)
  have hp : Pass D (H * D) := .inl (by rw [mul_m, h_peak, d_peak]; norm_num)
  exact cuts_of_singleton (.head (.skip _ (.merge hd)) (.single (.merge hp)))

end Examples

end
end Slopes

#print axioms Slopes.proposition2
#print axioms Slopes.pass_iff_chord
#print axioms Slopes.outer_progress
#print axioms Slopes.progress
#print axioms Slopes.step_wellFounded
#print axioms Slopes.allCuts_iff_every
#print axioms Slopes.allCuts_iff_some
#print axioms Slopes.run_cuts_iff
#print axioms Slopes.unique_normal
#print axioms Slopes.stack_maximal
#print axioms Slopes.stack_iff
#print axioms Slopes.test_bound
#print axioms Slopes.Device.identity_iff
#print axioms Slopes.Device.pass_iff
#print axioms Slopes.Device.summary_pair
#print axioms Slopes.neighbors_suffice
#print axioms Slopes.Examples.false_accept
#print axioms Slopes.Examples.false_reject
