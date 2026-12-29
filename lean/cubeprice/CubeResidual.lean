import CubeChannel

/-! Conditional trees for the full residual distribution, including the case
of zero residual mass. All charges below sum probabilities of actual paths. -/

noncomputable section
open Finset TwoReads
namespace CubePrice
variable {A B C Y : Type} [Fintype Y]

def out₂ (T : Tree B C Y) (b : B) (c : C) (y : Y) :=
  T.z y + T.cut.f b y + T.cut.g c y + T.both b c y

/-- Each path reading both addresses is charged at most once. -/
def hit₂ (T : Tree B C Y) (j l : Bool) (b : B) (c : C) :=
  (if j then mass (T.cut.f b) else 0) + (if l then mass (T.cut.g c) else 0) +
  (if j || l then mass (T.both b c) else 0)

/-- The surviving submass when at least one address is charged. -/
def avoid (D : Cut B C Y) (j l : Bool) (b : B) (c : C) (y : Y) :=
  D.z y + (if j then 0 else D.f b y) + (if l then 0 else D.g c y)

lemma hit₂_avoid {T : Tree B C Y} {Q : Table B C Y} (h : T.Exact Q)
    (j l : Bool) (b : B) (c : C) (hne : (j || l) = true) :
    hit₂ T j l b c = 1 - mass (avoid T.cut j l b c) := by
  obtain ⟨hi, hj, hu, _⟩ := tree_charges h b c
  cases j <;> cases l
  · contradiction
  · simpa [hit₂, avoid, Cut.hitJ, mass, sum_add_distrib] using hj.symm
  · simpa [hit₂, avoid, Cut.hitI, mass, sum_add_distrib] using hi.symm
  · simpa [hit₂, avoid, Cut.anyHit, mass] using hu.symm

/-- Convert the surviving leaf masses into the corresponding hit price. -/
lemma scaled_charge {r : ℝ} {z e p : Y → ℝ} (hr : r = 1 - mass z)
    (h : ∀ y, r * p y = e y - z y) : r * (1 - mass p) = 1 - mass e := by
  have H : r * mass p = mass e - mass z := by
    unfold mass
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => h y
  rw [mul_sub, mul_one, H, hr]
  ring

namespace Channel
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
variable (P : Channel A B C Y)

def residual (hr : 0 < P.R) (a : A) : Table B C Y := fun b c =>
  { p := fun y => ((P.row a b c).p y - P.base y) / P.R
    pos := fun y => div_nonneg (sub_nonneg.mpr (P.base_row a b c y)) hr.le
    total := by
      change (∑ y, ((P.row a b c).p y - P.base y) / P.R) = 1
      rw [← sum_div, sum_sub_distrib]
      change (mass (P.row a b c).p - mass P.base) / P.R = 1
      rw [(P.row a b c).total]
      exact div_self hr.ne' }

/-- The no-read, B-only and C-only submasses after reading A.
Only the no-read part loses the original common mass. -/
def split (a : A) : Cut B C Y where
  z y := P.atom a y / P.R
  f b y := P.w y * P.f.val a y * (P.g.val b y - P.g.m y) * P.k.m y / P.R
  g c y := P.w y * P.f.val a y * P.g.m y * (P.k.val c y - P.k.m y) / P.R

/-- The unassigned mass is exactly the mixed deviation, even after subtraction. -/
theorem mixed_remainder (hr : 0 < P.R) (a b c y) :
    (P.residual hr a b c).p y -
      ((P.split a).z y + (P.split a).f b y + (P.split a).g c y) =
    P.w y * P.f.val a y * (P.g.val b y - P.g.m y) *
      (P.k.val c y - P.k.m y) / P.R := by
  simp only [residual, split, row, base, atom, ← add_div, ← sub_div]
  congr 1
  ring

theorem split_fits (hr : 0 < P.R) (a : A) :
    Fits (P.residual hr a) (P.split a) := by
  refine ⟨fun y => div_nonneg (P.atom_nn a y) hr.le, ?_, ?_, ?_⟩
  · intro b y
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (P.wn y) (P.f.nn a y))
      (sub_nonneg.mpr (P.g.m_le b y))) (P.k.m_nn y)) hr.le
  · intro c y
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (P.wn y) (P.f.nn a y))
      (P.g.m_nn y)) (sub_nonneg.mpr (P.k.m_le c y))) hr.le
  · intro b c y
    apply sub_nonneg.mp
    rw [P.mixed_remainder hr]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (P.wn y) (P.f.nn a y))
      (sub_nonneg.mpr (P.g.m_le b y))) (sub_nonneg.mpr (P.k.m_le c y))) hr.le

/-- The three envelopes of (4) are saturated. For the reverse inequalities
use minimizers of the original factors, chosen separately for each answer. -/
theorem residual_envelopes (hr : 0 < P.R) (a b d y) :
    TwoReads.c (P.residual hr a) y = (P.split a).z y ∧
    u (P.residual hr a) b y = (P.split a).z y + (P.split a).f b y ∧
    v (P.residual hr a) d y = (P.split a).z y + (P.split a).g d y := by
  obtain ⟨b₀, hb⟩ := P.g.attained y
  obtain ⟨d₀, hd⟩ := P.k.attained y
  have fit := P.split_fits hr a
  have hu : ∀ x, u (P.residual hr a) x y = (P.split a).z y + (P.split a).f x y := by
    intro x
    refine le_antisymm ((u_le _ x d₀ y).trans_eq ?_) (fit.envelopes x d y).2.1
    simp only [residual, row, split, base, atom, hd, ← add_div]
    congr 1
    ring
  have hv : v (P.residual hr a) d y = (P.split a).z y + (P.split a).g d y := by
    refine le_antisymm ((v_le _ b₀ d y).trans_eq ?_) (fit.envelopes b d y).2.2
    simp only [residual, row, split, base, atom, hb, ← add_div]
    congr 1
    ring
  refine ⟨le_antisymm ((c_le_u _ b₀ y).trans_eq ?_) (fit.envelopes b d y).1, hu b, hv⟩
  rw [hu]
  simp [split, hb]

theorem residual_gap (hr : 0 < P.R) (a b d y) : gap (P.residual hr a) b d y = 0 := by
  obtain ⟨hc, hu, hv⟩ := P.residual_envelopes hr a b d y
  rw [gap, hc, hu, hv]
  exact max_eq_right (by linarith only [(P.split_fits hr a).leaf b d y])

lemma split_avoid (hr : 0 < P.R) (a j l b c y) (hne : (j || l) = true) :
    P.R * avoid (P.split a) j l b c y = P.env false j l a b c y - P.base y := by
  cases j <;> cases l
  · contradiction
  all_goals
    simp only [avoid, split, env, Factor.pick, Bool.false_eq_true, if_true, if_false,
      add_zero, mul_add, mul_div_cancel₀ _ hr.ne', atom, base]
    ring

/-- A single tree realizes the whole conditional law and all four prices. -/
theorem residual_tree (hr : 0 < P.R) (a : A) :
    ∃ T : Tree B C Y, T.Exact (P.residual hr a) ∧ T.cut = P.split a ∧
      ∀ j l b c, P.R * hit₂ T j l b c = P.price false j l a b c := by
  obtain ⟨T, hex, hcut⟩ := (P.split_fits hr a).can
  refine ⟨T, hex, hcut, ?_⟩
  intro j l b c
  by_cases h : (j || l) = true
  · rw [hit₂_avoid hex j l b c h, hcut]
    exact scaled_charge (z := P.base) rfl (fun y => P.split_avoid hr a j l b c y h)
  · cases j <;> cases l <;> simp [hit₂, price_empty] at h ⊢


lemma constant_row (hz : P.R = 0) (a b c y) : (P.row a b c).p y = P.base y := by
  have h : (∑ t, ((P.row a b c).p t - P.base t)) = 0 := by
    rw [sum_sub_distrib]
    change mass (P.row a b c).p - mass P.base = 0
    rw [(P.row a b c).total]
    exact hz
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun t _ => sub_nonneg.mpr (P.base_row a b c t))).mp h y (mem_univ y))

/-- A division-free interface, valid also when all first-query probabilities
are zero. In that case the unused continuation may read both addresses. -/
theorem continuation (a : A) :
    ∃ T : Tree B C Y,
      (∀ b c y, P.R * out₂ T b c y = (P.row a b c).p y - P.base y) ∧
      ∀ j l b c, P.R * hit₂ T j l b c = P.price false j l a b c := by
  rcases P.R_bounds.1.eq_or_lt with hz | hr
  · let D : Cut B C Y := ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0⟩
    have hd : Fits (P.row a) D := by
      refine ⟨fun _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, ?_⟩
      intro b c y
      simpa [D] using (P.row a b c).pos y
    obtain ⟨T, _, _⟩ := hd.can
    refine ⟨T, ?_, ?_⟩
    · intro b c y
      rw [P.constant_row hz.symm, ← hz, zero_mul, sub_self]
    · intro j l b c
      obtain ⟨h₀, h₁⟩ := P.price_bounds false j l a b c
      rw [← hz, zero_mul]
      exact le_antisymm h₀ (h₁.trans_eq hz.symm)
  obtain ⟨T, hex, _, hit⟩ := P.residual_tree hr a
  refine ⟨T, ?_, hit⟩
  intro b c y
  unfold out₂
  rw [hex b c y]
  exact mul_div_cancel₀ _ hr.ne'

end Channel
end CubePrice
