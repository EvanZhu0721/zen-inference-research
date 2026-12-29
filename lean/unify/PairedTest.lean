import TiedInterval
import TiedArc
import ChordHeight
import RadialCenter
import SlidingMinimum
import PairedTransfer
import ReflectedSwitch
import RepeatEquality

noncomputable section
open Set
namespace Switch.Repeat
open Binomial
open Binomial.RadialCenter
open Binomial.TiedInterval

namespace Pairing

variable {d a b : ℝ} {s j : ℕ}

private theorem central {g : ℝ → ℝ} (h : Arc (2*j) j g) :
    EqOn (height (2*j) j g) (reference (2*j)) (Icc 0 1) := by
  let C := ((2*j).choose j : ℝ) * (1/4)^j
  have hh : EqOn (height (2*j) j g) (fun x => C * radial (2*j+2) x) (Ioo 0 1) :=
    fun _ hx => (div_eq_iff (radial_pos (2*j+2) hx).ne').mp
      (ChordHeight.central_height_ratio h hx)
  have hc : ContinuousOn (height (2*j) j g) (Icc 0 1) := by
    have hm : Continuous (fun x => Binomial.mass x (2*j) j) :=
      continuous_const.mul ((continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _))
    exact hm.comp_continuousOn h.cont
  have hd : ContinuousOn (fun x => C * radial (2*j+2) x) (Icc 0 1) :=
    (continuous_const.mul (radial_continuous _)).continuousOn
  have hclosed : EqOn (height (2*j) j g) (fun x => C * radial (2*j+2) x) (Icc 0 1) := by
    rw [← closure_Ioo (zero_lt_one : (0:ℝ) < 1).ne] at hc hd ⊢
    exact fun _ hx => le_antisymm
      (le_on_closure (fun _ hy => (hh hy).le) hc hd hx)
      (le_on_closure (fun _ hy => (hh hy).ge) hd hc hx)
  have he := height_total h
  have hi : (∫ t in (0:ℝ)..1, height (2*j) j g t) =
      ∫ t in (0:ℝ)..1, C * radial (2*j+2) t :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le zero_le_one]; exact hclosed)
  rw [hi, intervalIntegral.integral_const_mul] at he
  have hnorm : C = normC (2*j+2) / (((2*j:ℕ):ℝ)+1) := by
    apply (eq_div_iff (by positivity : (((2*j:ℕ):ℝ)+1) ≠ 0)).mpr
    rw [normC, ← one_div]
    apply (eq_div_iff (integral_radial_pos _).ne').mpr
    rw [mul_comm C, mul_assoc]
    exact he
  rw [hnorm] at hclosed
  exact hclosed

theorem symmetric (hj : 1 ≤ j) (hd : 0 < d) (hd' : d ≤ 1) :
    fv d (2*j) = center (2*j) d ∧ fv d (2*j+1) = center (2*j+2) d := by
  obtain ⟨g,h⟩ := TiedArc.exists_arc (show 0 < j by omega) (show j < 2*j by omega)
  obtain ⟨hb,ha⟩ := TiedArc.endpoints_of_tie h (by linarith) (by linarith)
    (by linarith) (flip_tie d j)
  rw [show (1+d)/2 - (1-d)/2 = d by ring] at ha hb
  have hu : d ∈ Icc (0:ℝ) 1 := ⟨hd.le,hd'⟩
  have he := central h
  obtain ⟨_,hn,_,hr⟩ := formula_B h hu
  have hi : (∫ t in (0:ℝ)..d, height (2*j) j g t) =
      ∫ t in (0:ℝ)..d, reference (2*j) t :=
    intervalIntegral.integral_congr (by
      rw [uIcc_of_le hd.le]
      exact fun _ hx => he ⟨hx.1,hx.2.trans hd'⟩)
  rw [hi, reference_integral] at hr
  rw [he hu, hr] at hn
  change Test (2*j) ((1+d)/2) ((1-d)/2) = _ ∧
    Test (2*j+1) ((1+d)/2) ((1-d)/2) = _
  rw [ha,hb]
  exact ⟨by linarith only [hn, center_sub_reference (show 2 ≤ 2*j by omega) hu],hr⟩

theorem at_tie (hs : 2 ≤ s) (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ 1)
    (ht : Tie s a b) :
    center s (a-b) ≤ Test s a b ∧ center (s+2) (a-b) ≤ Test (s+1) a b := by
  obtain ⟨_,g,h,hb',ha'⟩ := TiedArc.exists_arc_of_tie hb hab ha ht
  have hd : a-b ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨hp,hq⟩ := bounds h (ChordHeight.height_ratio_antitone h) hd
  rw [center_sub_reference hs hd] at hq
  rw [← ha',← hb'] at hp hq
  exact ⟨hq,hp⟩


theorem minimize {p q : ℝ} (hj : 1 ≤ j) (hq : 0 ≤ q) (hpq : q < p)
    (hp : p ≤ 1) (hd : p-q < 1) :
    fv (p-q) (2*j) ≤ Test (2*j) p q ∧
    fv (p-q) (2*j) + fv (p-q) (2*j+1) ≤ Test (2*j) p q + Test (2*j+1) p q := by
  have hs : 2 ≤ 2*j := by omega
  obtain ⟨he,ho⟩ := symmetric hj (sub_pos.mpr hpq) hd.le
  rw [he,ho]
  constructor
  · obtain ⟨x,y,hy,hyx,hx,hsub,hl,ht⟩ :=
      SlidingMinimum.slide_to_tie false hs hq hpq hp hd
    simp only [Objective, Bool.false_eq_true, ↓reduceIte, add_zero,
      false_and, or_false] at hl ht
    rw [← hsub]
    exact (at_tie hs hy.le hyx hx.le ht).1.trans hl
  · obtain ⟨x,y,hy,hyx,hx,hsub,hl,ht⟩ :=
      SlidingMinimum.slide_to_tie true hs hq hpq hp hd
    simp only [Objective, ↓reduceIte] at hl
    rw [← hsub]
    apply le_trans _ hl
    rcases ht with ht | ⟨_,ht⟩
    · obtain ⟨h₁,h₂⟩ := at_tie hs hy.le hyx hx.le ht
      exact add_le_add h₁ h₂
    · have hc := (at_tie (by omega) hy.le hyx hx.le ht).1
      have hcc := center_concave hs (show x - y ∈ Icc (0:ℝ) 1 from
        ⟨by linarith,by linarith⟩)
      obtain ⟨k,hk,hk',hk''⟩ := ht
      have hprev : Test (2*j) x y = Test (2*j+1) x y :=
        v_prev_of_tie hy.le hyx.le hx.le hk hk'.le hk''
      linarith only [hprev,hcc,hc]

theorem tv_nonneg {Z : Type} [Fintype Z] (p q : Z → ℝ) : 0 ≤ tv p q :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

theorem v_nonneg {Z : Type} [Fintype Z] {p q : Z → ℝ} (k : ℕ) (_ : 0 < k) :
    0 ≤ v p q k := tv_nonneg _ _

theorem fv_one (hd : 0 ≤ d) : fv d 1 = d := by
  rw [fv, Equality.v_one]
  simp only [tv, Fintype.sum_bool, bern, ↓reduceIte, Bool.false_eq_true]
  rw [max_eq_left (by linarith : 0 ≤ (1+d)/2 - (1-d)/2),
      max_eq_right (by linarith : 1-(1+d)/2 - (1-(1-d)/2) ≤ 0)]
  ring

variable {Z : Type} [Fintype Z] {p q : Z → ℝ}

theorem paired (hp : Prob p) (hq : Prob q) (hd : tv p q = d) :
    Paired (fv d) (v p q) := by
  obtain ⟨x,y,hx,hy,hxy,hc⟩ := Equality.positive_grouping hp hq hd
  have hd0 : 0 ≤ d := hd ▸ tv_nonneg p q
  refine ⟨by rw [fv_one hd0,Equality.v_one,hd],?_⟩
  intro j hj
  have he : fv d (2*j) ≤ Test (2*j) x y ∧
      fv d (2*j) + fv d (2*j+1) ≤ Test (2*j) x y + Test (2*j+1) x y := by
    rcases hd0.eq_or_lt with h0|h0
    · have h : ∀ n, fv d n = 0 := by
        intro n
        rw [← h0]
        simp [fv,v,tv]
      rw [h,h,add_zero]
      exact ⟨tv_nonneg _ _,add_nonneg (tv_nonneg _ _) (tv_nonneg _ _)⟩
    rcases (show x-y ≤ 1 by linarith [hx.2,hy.1]).eq_or_lt with h1|h1
    · unfold fv
      rw [show (1+d)/2=x by linarith [hx.2,hy.1],
          show (1-d)/2=y by linarith [hx.2,hy.1]]
      exact ⟨le_rfl,le_rfl⟩
    · rw [← hxy]
      exact minimize hj hy.1 (by linarith) hx.2 h1
  exact ⟨he.1.trans (hc _), he.2.trans (add_le_add (hc _) (hc _))⟩

end Pairing
end Switch.Repeat
