import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
namespace SmoothSum

/-! Finite probability, signed prices, and conical sums for smoothed-price.md. -/

variable {X T I : Type*} [Fintype X] [Fintype T] [Fintype I]

/-- A probability law on a finite space. Zero masses are allowed. -/
structure Law (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable (p : Law X)

def avg (f : X → ℝ) : ℝ := ∑ x, p.mass x * f x

def Fits (g : X → ℝ) (b ε : ℝ) : Prop :=
  ∀ x, 0 < p.mass x → |g x - b| ≤ ε

def second (f : X → ℝ) : ℝ := p.avg (fun x => f x ^ 2)

/-- The variance when the mean is one. -/
def spread (z : X → ℝ) : ℝ := p.second (fun x => z x - 1)

lemma avg_const (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, p.total, one_mul]

lemma avg_add (f g : X → ℝ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sub (f g : X → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_scale (a : ℝ) (f : X → ℝ) :
    p.avg (fun x => a * f x) = a * p.avg f := by
  simp only [avg, mul_sum, mul_left_comm a]

lemma avg_div (f : X → ℝ) (a : ℝ) :
    p.avg (fun x => f x / a) = p.avg f / a := by
  simp only [avg, sum_div, mul_div_assoc]

lemma avg_sum (f : T → X → ℝ) :
    p.avg (fun x => ∑ t, f t x) = ∑ t, p.avg (f t) := by
  simp only [avg, mul_sum]
  exact sum_comm

lemma avg_mono {f g : X → ℝ} (h : ∀ x, 0 < p.mass x → f x ≤ g x) :
    p.avg f ≤ p.avg g := by
  apply sum_le_sum
  intro x _
  rcases (p.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le

lemma avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.avg f :=
  sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (h x)

lemma fit_bounds {g : X → ℝ} {b ε : ℝ} (hg : p.Fits g b ε) :
    b - ε ≤ p.avg g ∧ p.avg g ≤ b + ε := by
  constructor
  · rw [← p.avg_const (b - ε)]
    exact p.avg_mono fun x hx => by linarith [(abs_le.mp (hg x hx)).1]
  · rw [← p.avg_const (b + ε)]
    exact p.avg_mono fun x hx => by linarith [(abs_le.mp (hg x hx)).2]

lemma second_of_spread {z : X → ℝ} (hz : p.avg z = 1) :
    p.second z = p.spread z + 1 := by
  have h : (fun x => (z x - 1)^2) = (fun x => z x ^ 2 - 2 * z x + 1) := by
    funext x
    ring
  unfold spread second
  rw [h, p.avg_add, p.avg_sub, p.avg_scale, hz, p.avg_const]
  ring

/-- Weighted Cauchy–Schwarz. Neither factor has a sign constraint. -/
theorem cauchy (f g : X → ℝ) :
    p.avg (fun x => f x * g x) ^ 2 ≤ p.second f * p.second g := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun x => √(p.mass x) * f x)
    (fun x => √(p.mass x) * g x)
  simp only [mul_mul_mul_comm (√(_ : ℝ)) _ (√(_ : ℝ)), ← sq, mul_pow,
    Real.sq_sqrt (p.nonneg _)] at h
  exact h

theorem error_bound {f g : X → ℝ} {b ε M : ℝ}
    (hf : p.second f ≤ M) (hg : p.Fits g b ε) (he : 0 ≤ ε) :
    |p.avg (fun x => f x * (g x - b))| ≤ ε * √M := by
  have h0 : 0 ≤ M := (p.avg_nonneg (fun x => sq_nonneg (f x))).trans hf
  have herr : p.second (fun x => g x - b) ≤ ε ^ 2 := by
    rw [← p.avg_const (ε ^ 2)]
    apply p.avg_mono
    intro x hx
    exact sq_le_sq' (abs_le.mp (hg x hx)).1 (abs_le.mp (hg x hx)).2
  rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_left (mul_nonneg he (Real.sqrt_nonneg _)),
    mul_pow, Real.sq_sqrt h0, mul_comm (ε ^ 2)]
  exact (p.cauchy _ _).trans (mul_le_mul hf herr
    (p.avg_nonneg fun _ => sq_nonneg _) h0)

end Law

/-- Terms can overlap. For a conjunction use its zero-one indicator. -/
def conical (w : T → ℝ) (f : T → X → ℝ) (x : X) : ℝ := ∑ t, w t * f t x

/-- The local test evaluates the signed price A y dP on a single term. -/
def Test (p n : Law X) (y : X → ℝ) (c A q : ℝ) (f : X → ℝ) : Prop :=
  A * (p.avg (fun x => y x * f x) - c * n.avg f) ≤ q * p.avg f

/-- The signed mass can be zero or negative. No division on null atoms. -/
def Density (p : Law X) (Y z : X → ℝ) (A : ℝ) : Prop :=
  ∀ x, Y x = A * p.mass x * z x

theorem Density.integrate {p : Law X} {Y z : X → ℝ} {A : ℝ}
    (h : Density p Y z A) (f : X → ℝ) :
    (∑ x, Y x * f x) = A * p.avg (fun x => z x * f x) := by
  simp only [Law.avg, h _, mul_sum, mul_assoc]

lemma signed_conical (Y : X → ℝ) (w : T → ℝ) (f : T → X → ℝ) :
    (∑ x, Y x * conical w f x) = ∑ t, w t * ∑ x, Y x * f t x := by
  simp only [conical, mul_sum, mul_left_comm (Y _)]
  exact sum_comm

lemma avg_conical (p : Law X) (w : T → ℝ) (f : T → X → ℝ) :
    p.avg (conical w f) = ∑ t, w t * p.avg (f t) :=
  signed_conical p.mass w f

/-- Raw signed measure version, before taking a maximum width. Specialize
c to (1 + β) A. Neither a density nor a moment bound is needed here. -/
theorem weighted_sum {p n : Law X} {Y : X → ℝ} {c : ℝ}
    {q w : T → ℝ} {f : T → X → ℝ} (hw : ∀ t, 0 ≤ w t)
    (ht : ∀ t, 0 < w t →
      (∑ x, Y x * f t x) - c * n.avg (f t) ≤ q t * p.avg (f t)) :
    (∑ x, Y x * conical w f x) - c * n.avg (conical w f) ≤
      ∑ t, w t * (q t * p.avg (f t)) := by
  rw [signed_conical, avg_conical, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro t _
  rcases (hw t).eq_or_lt with h | h
  · simp [← h]
  rw [mul_left_comm c, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (ht t h) h.le

/-- Only positive coefficients need a width bound or a local certificate. -/
theorem weighted {p n : Law X} {y : X → ℝ} {c A d : ℝ}
    {q w : T → ℝ} {f : T → X → ℝ}
    (hw : ∀ t, 0 ≤ w t) (hf : ∀ t x, 0 ≤ f t x)
    (hd : ∀ t, 0 < w t → q t ≤ d)
    (ht : ∀ t, 0 < w t → Test p n y c A (q t) (f t)) :
    Test p n y c A d (conical w f) := by
  let Y := fun x => A * p.mass x * y x
  have hy : Density p Y y A := fun _ => rfl
  have raw (k : ℝ) (g : X → ℝ) :
      Test p n y c A k g ↔ (∑ x, Y x * g x) - A * c * n.avg g ≤ k * p.avg g := by
    rw [Test, hy.integrate, mul_sub, mul_assoc A c]
  rw [raw]
  refine (weighted_sum hw (fun t h => (raw _ _).mp (ht t h))).trans ?_
  rw [avg_conical, mul_sum]
  apply sum_le_sum
  intro t _
  rcases (hw t).eq_or_lt with h | h
  · simp [← h]
  rw [mul_left_comm d]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hd t h) (p.avg_nonneg (hf t))) h.le

section Single

variable {p n : Law X} {z : X → ℝ} {β A d ε : ℝ}
  {q w : T → ℝ} {f : T → X → ℝ}

/-- Third inequality in (3), with the root moment and approximation bounds. -/
theorem single_bound
    (hw : ∀ t, 0 ≤ w t) (hf : ∀ t x, 0 ≤ f t x)
    (hd : ∀ t, 0 < w t → q t ≤ d) (hd0 : 0 ≤ d)
    (ht : ∀ t, 0 < w t → Test p n z (1 + β) A (q t) (f t))
    (hA : 0 ≤ A) (hb : 0 ≤ 1 + β) (he : 0 ≤ ε)
    (hz : p.avg z = 1) (hv : p.spread z ≤ 2)
    (hp : p.Fits (conical w f) 1 ε) (hn : n.Fits (conical w f) 0 ε) :
    A * (1 - ε * √3 - (1 + β) * ε) ≤ (1 + ε) * d := by
  let g := conical w f
  have hm : p.second z ≤ 3 := by rw [p.second_of_spread hz]; linarith
  have herr := (abs_le.mp (p.error_bound hm hp he)).1
  have hid : p.avg (fun x => z x * (g x - 1)) =
      p.avg (fun x => z x * g x) - 1 := by
    simp only [mul_sub, mul_one, Law.avg_sub, hz]
  rw [hid] at herr
  have hneg : n.avg g ≤ ε := by simpa using (n.fit_bounds hn).2
  calc
    _ ≤ A * (p.avg (fun x => z x * g x) - (1 + β) * n.avg g) :=
      mul_le_mul_of_nonneg_left (sub_le_sub (by linarith)
        (mul_le_mul_of_nonneg_left hneg hb)) hA
    _ ≤ d * p.avg g := weighted hw hf hd ht
    _ ≤ _ := by rw [mul_comm d]; exact mul_le_mul_of_nonneg_right (p.fit_bounds hp).2 hd0

/-- The rational estimates of line 144 actually give 1/60. Take R = r^h. -/
theorem single_third {R : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hf : ∀ t x, 0 ≤ f t x)
    (hd : ∀ t, 0 < w t → q t ≤ d) (hd0 : 0 ≤ d)
    (ht : ∀ t, 0 < w t → Test p n z (1 + β) A (q t) (f t))
    (hR : 0 ≤ R) (hA : 3 / 7 * R ≤ A) (hb : 0 ≤ 1 + β) (hb' : β ≤ 1 / 9)
    (hz : p.avg z = 1) (hv : p.spread z ≤ 2)
    (hp : p.Fits (conical w f) 1 (1 / 3)) (hn : n.Fits (conical w f) 0 (1 / 3)) :
    R / 60 ≤ d ∧ R / 64 ≤ d := by
  have ha := (mul_nonneg (show (0 : ℝ) ≤ 3 / 7 by norm_num) hR).trans hA
  have h := single_bound hw hf hd hd0 ht ha hb (by norm_num) hz hv hp hn
  have hs : √3 ≤ (26 : ℝ) / 15 := Real.sqrt_le_iff.mpr (by norm_num)
  have hbnd : 7 / 135 ≤ 1 - 1 / 3 * √3 - (1 + β) * (1 / 3) := by linarith
  have h' := (mul_le_mul hA hbnd (by norm_num) ha).trans h
  constructor <;> linarith

end Single

section Product

variable [DecidableEq I]

/-- Independent (possibly nonidentical) coordinates. -/
def independent (p : I → Law X) : Law (I → X) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := prod_nonneg fun i _ => (p i).nonneg (x i)
  total := by
    rw [← Fintype.prod_sum (fun i x => (p i).mass x)]
    simp only [Law.total, prod_const_one]

def rect (f : I → X → ℝ) (x : I → X) : ℝ := ∏ i, f i (x i)

theorem avg_rect (p : I → Law X) (f : I → X → ℝ) :
    (independent p).avg (rect f) = ∏ i, (p i).avg (f i) := by
  simp only [Law.avg, independent, rect, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (p i).mass x * f i x)).symm

lemma split_prod (i : I) (a b : I → ℝ) (h : ∀ j, j ≠ i → a j = b j) :
    ∏ j, a j = a i * ∏ j ∈ univ.erase i, b j := by
  rw [← mul_prod_erase univ a (mem_univ i)]
  exact congrArg (a i * ·) (prod_congr rfl fun j hj => h j (mem_erase.mp hj).1)

/-- Keep a single coordinate inside its integral. No division by cylinder masses. -/
theorem avg_coord_rect (p : I → Law X) (f : I → X → ℝ) (i : I) (a : X → ℝ) :
    (independent p).avg (fun x => a (x i) * rect f x) =
      (p i).avg (fun u => a u * f i u) * ∏ j ∈ univ.erase i, (p j).avg (f j) := by
  let k : I → X → ℝ := fun j u => if j = i then a u * f j u else f j u
  have hk : (fun x => a (x i) * rect f x) = rect k := by
    funext x
    unfold rect
    rw [split_prod i (fun j => k j (x j)) (fun j => f j (x j))
      (fun j hj => by simp [k, hj]), ← mul_prod_erase univ (fun j => f j (x j)) (mem_univ i)]
    simp [k, mul_assoc]
  rw [hk, avg_rect, split_prod i (fun j => (p j).avg (k j)) (fun j => (p j).avg (f j))
    (fun j hj => by simp [k, hj])]
  simp [k]

theorem avg_coord (p : I → Law X) (i : I) (a : X → ℝ) :
    (independent p).avg (fun x => a (x i)) = (p i).avg a := by
  simpa [rect, Law.avg_const] using avg_coord_rect p (fun _ _ => 1) i a

/-- Off-diagonal products vanish as soon as the first factor is centered. -/
theorem off_diagonal (p : I → Law X) {i j : I} (hij : i ≠ j)
    (a b : X → ℝ) (ha : (p i).avg a = 0) :
    (independent p).avg (fun x => a (x i) * b (x j)) = 0 := by
  let f : I → X → ℝ := fun k u => if j = k then b u else 1
  have hf : (fun x : I → X => b (x j)) = rect f := by
    funext x
    exact (Fintype.prod_ite_eq j (fun k => b (x k))).symm
  change (independent p).avg (fun x => a (x i) * (fun u : I → X => b (u j)) x) = 0
  rw [hf, avg_coord_rect]
  simp [f, Ne.symm hij, ha]

/-- The centered numerator is useful even for an empty index set. -/
def fluct (z : I → X → ℝ) (x : I → X) := ∑ i, (z i (x i) - 1)

theorem fluct_mean {p : I → Law X} {z : I → X → ℝ}
    (hz : ∀ i, (p i).avg (z i) = 1) :
    (independent p).avg (fluct z) = 0 := by
  unfold fluct
  rw [Law.avg_sum (independent p) (fun i x => z i (x i) - 1)]
  apply sum_eq_zero
  intro i _
  rw [avg_coord p i (fun u => z i u - 1), Law.avg_sub, hz, Law.avg_const, sub_self]

/-- Variances add, with no common-variance assumption. -/
theorem fluct_second {p : I → Law X} {z : I → X → ℝ}
    (hz : ∀ i, (p i).avg (z i) = 1) :
    (independent p).second (fluct z) = ∑ i, (p i).spread (z i) := by
  let a := fun i u => z i u - 1
  have ha : ∀ i, (p i).avg (a i) = 0 := by
    intro i
    simp [a, Law.avg_sub, Law.avg_const, hz]
  have hex : (fun x => fluct z x ^ 2) =
      (fun x => ∑ i, ∑ j, a i (x i) * a j (x j)) := by
    funext x
    simp only [fluct, a, sq, sum_mul, mul_sum]
    exact sum_comm
  unfold Law.second
  rw [hex, Law.avg_sum (independent p) (fun i x => ∑ j, a i (x i) * a j (x j))]
  apply sum_congr rfl
  intro i _
  rw [Law.avg_sum (independent p) (fun j x => a i (x i) * a j (x j)),
    sum_eq_single_of_mem i (mem_univ i)]
  · simp only [← sq]
    exact avg_coord p i (fun u => a i u ^ 2)
  · intro j _ hj
    exact off_diagonal p (Ne.symm hj) _ _ (ha i)

variable [Nonempty I]

lemma count_pos (I : Type*) [Fintype I] [Nonempty I] : 0 < (Fintype.card I : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

noncomputable def sampleMean (z : I → X → ℝ) (x : I → X) : ℝ :=
  (∑ i, z i (x i)) / (Fintype.card I : ℝ)

theorem sample_center (z : I → X → ℝ) (x : I → X) :
    sampleMean z x - 1 = fluct z x / (Fintype.card I : ℝ) := by
  simp only [sampleMean, fluct, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, sub_div, div_self (count_pos I).ne']

theorem sample_mean {p : I → Law X} {z : I → X → ℝ}
    (hz : ∀ i, (p i).avg (z i) = 1) :
    (independent p).avg (sampleMean z) = 1 := by
  have h : (independent p).avg (fun x => sampleMean z x - 1) = 0 := by
    simp only [sample_center, Law.avg_div, fluct_mean hz, zero_div]
  rwa [Law.avg_sub, Law.avg_const, sub_eq_zero] at h

theorem sample_variance {p : I → Law X} {z : I → X → ℝ}
    (hz : ∀ i, (p i).avg (z i) = 1) :
    (independent p).spread (sampleMean z) =
      (∑ i, (p i).spread (z i)) / (Fintype.card I : ℝ) ^ 2 := by
  unfold Law.spread Law.second
  simp only [sample_center, div_pow, Law.avg_div]
  exact congrArg (· / (Fintype.card I : ℝ) ^ 2) (fluct_second hz)

theorem and_error {p : I → Law X} {z : I → X → ℝ} {g : (I → X) → ℝ} {ε : ℝ}
    (hz : ∀ i, (p i).avg (z i) = 1) (hv : ∀ i, (p i).spread (z i) ≤ 2)
    (he : 0 ≤ ε) (hg : (independent p).Fits g 1 ε) :
    |(independent p).avg (fun x => (sampleMean z x - 1) * (g x - 1))| ≤
      ε * √(2 / (Fintype.card I : ℝ)) := by
  apply Law.error_bound _ _ hg he
  change (independent p).spread (sampleMean z) ≤ _
  rw [sample_variance hz]
  have h := sum_le_sum (s := univ) (fun i _ => hv i)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  field_simp [(count_pos I).ne']
  ring

/-- Q first chooses the exceptional block uniformly. -/
noncomputable def uniformMix (p : I → Law X) : Law X where
  mass x := (∑ i, (p i).mass x) / (Fintype.card I : ℝ)
  nonneg x := div_nonneg (sum_nonneg fun i _ => (p i).nonneg x) (count_pos I).le
  total := by
    rw [← sum_div, sum_comm]
    simp only [Law.total, sum_const, card_univ, nsmul_eq_mul, mul_one,
      div_self (count_pos I).ne']

theorem avg_mix_sum (p : I → Law X) (f : X → ℝ) :
    (Fintype.card I : ℝ) * (uniformMix p).avg f = ∑ i, (p i).avg f := by
  simp only [Law.avg, uniformMix, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [mul_div_cancel₀ _ (count_pos I).ne', sum_comm]

def oneBad (p n : I → Law X) (i : I) : Law (I → X) :=
  independent (fun j => if j = i then n j else p j)

theorem avg_oneBad (p n : I → Law X) (i : I) (f : I → X → ℝ) :
    (oneBad p n i).avg (rect f) =
      (n i).avg (f i) * ∏ j ∈ univ.erase i, (p j).avg (f j) := by
  unfold oneBad
  rw [avg_rect, split_prod i (fun j => (if j = i then n j else p j).avg (f j))
    (fun j => (p j).avg (f j)) (fun j hj => by simp [hj])]
  simp

/-- The dual coefficient after summing the shifted tests over blocks. -/
def shifted (z : I → X → ℝ) (β : ℝ) (x : I → X) : ℝ :=
  ∑ i, (z i (x i) - β)

variable {p n : I → Law X} {z : I → X → ℝ} {β A ε d : ℝ}

/-- Multiply each block test by the other positive masses, then add. -/
theorem rect_test {f : I → X → ℝ} {q : I → ℝ}
    (hf : ∀ i x, 0 ≤ f i x)
    (ht : ∀ i, Test (p i) (n i) (fun u => z i u - β) (1 - β) A (q i) (f i)) :
    Test (independent p) (uniformMix (oneBad p n)) (shifted z β)
      ((Fintype.card I : ℝ) * (1 - β)) A (∑ i, q i) (rect f) := by
  have block (i : I) :
      A * ((independent p).avg (fun x => (z i (x i) - β) * rect f x) -
        (1 - β) * (oneBad p n i).avg (rect f)) ≤ q i * (independent p).avg (rect f) := by
    rw [avg_coord_rect p f i (fun u => z i u - β), avg_oneBad, avg_rect,
      ← mul_prod_erase univ (fun j => (p j).avg (f j)) (mem_univ i)]
    rw [← mul_assoc (1 - β), ← sub_mul, ← mul_assoc, ← mul_assoc (q i)]
    exact mul_le_mul_of_nonneg_right (ht i)
      (prod_nonneg fun j _ => (p j).avg_nonneg (hf j))
  have hs := sum_le_sum (s := univ) (fun i _ => block i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← avg_mix_sum, ← sum_mul] at hs
  unfold Test shifted
  simp only [sum_mul]
  rw [Law.avg_sum (independent p) (fun i x => (z i (x i) - β) * rect f x),
    mul_comm (Fintype.card I : ℝ) (1 - β), mul_assoc (1 - β)]
  simpa only [sum_mul] using hs

variable {w : T → ℝ} {f : T → I → X → ℝ} {q : T → I → ℝ}

/-- A certificate for every block of each positive term suffices. -/
theorem and_weighted
    (hw : ∀ t, 0 ≤ w t) (hf : ∀ t i u, 0 ≤ f t i u)
    (hd : ∀ t, 0 < w t → ∑ i, q t i ≤ d)
    (ht : ∀ t, 0 < w t → ∀ i,
      Test (p i) (n i) (fun u => z i u - β) (1 - β) A (q t i) (f t i)) :
    Test (independent p) (uniformMix (oneBad p n)) (shifted z β)
      ((Fintype.card I : ℝ) * (1 - β)) A d (conical w (fun t => rect (f t))) :=
  weighted hw (fun t x => prod_nonneg fun i _ => hf t i (x i)) hd
    (fun t h => rect_test (hf t) (ht t h))

/-- The signed part may be centered against g − 1 because E[Z̄] = 1. -/
theorem and_identity (hz : ∀ i, (p i).avg (z i) = 1) (β : ℝ)
    (g : (I → X) → ℝ) :
    (independent p).avg (fun x => shifted z β x * g x) =
      (Fintype.card I : ℝ) *
      ((1 - β) * (independent p).avg g +
       (independent p).avg (fun x => (sampleMean z x - 1) * (g x - 1))) := by
  have h (x : I → X) : shifted z β x * g x = (Fintype.card I : ℝ) *
      ((1 - β) * g x + (sampleMean z x - 1) * (g x - 1) + (sampleMean z x - 1)) := by
    simp only [shifted, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sampleMean]
    field_simp [(count_pos I).ne']
    ring
  simp only [h, Law.avg_scale, Law.avg_add, Law.avg_sub (independent p) (sampleMean z),
    sample_mean hz, Law.avg_const, sub_self, add_zero]

theorem and_bracket {g : (I → X) → ℝ}
    (hz : ∀ i, (p i).avg (z i) = 1) (hd0 : 0 ≤ d)
    (hp : (independent p).Fits g 1 ε)
    (h : Test (independent p) (uniformMix (oneBad p n)) (shifted z β)
      ((Fintype.card I : ℝ) * (1 - β)) A d g) :
    (Fintype.card I : ℝ) * A * ((1 - β) *
        ((independent p).avg g - (uniformMix (oneBad p n)).avg g) +
        (independent p).avg (fun x => (sampleMean z x - 1) * (g x - 1))) ≤
      (1 + ε) * d := by
  unfold Test at h
  rw [and_identity hz] at h
  have hu := mul_le_mul_of_nonneg_right ((independent p).fit_bounds hp).2 hd0
  rw [mul_comm d] at h
  convert h.trans hu using 1
  ring

/-- The dependence on the number of blocks before selecting L. -/
theorem and_bound
    (hw : ∀ t, 0 ≤ w t) (hf : ∀ t i u, 0 ≤ f t i u)
    (hd : ∀ t, 0 < w t → ∑ i, q t i ≤ d) (hd0 : 0 ≤ d)
    (ht : ∀ t, 0 < w t → ∀ i,
      Test (p i) (n i) (fun u => z i u - β) (1 - β) A (q t i) (f t i))
    (hA : 0 ≤ A) (hb : β ≤ 1) (he : 0 ≤ ε)
    (hz : ∀ i, (p i).avg (z i) = 1) (hv : ∀ i, (p i).spread (z i) ≤ 2)
    (hp : (independent p).Fits (conical w (fun t => rect (f t))) 1 ε)
    (hn : (uniformMix (oneBad p n)).Fits (conical w (fun t => rect (f t))) 0 ε) :
    (Fintype.card I : ℝ) * A *
        ((1 - β) * (1 - 2 * ε) - ε * √(2 / (Fintype.card I : ℝ))) ≤
      (1 + ε) * d := by
  refine le_trans ?_ (and_bracket hz hd0 hp (and_weighted hw hf hd ht))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (count_pos I).le hA)
  rw [sub_eq_add_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (by linarith [((independent p).fit_bounds hp).1,
      ((uniformMix (oneBad p n)).fit_bounds hn).2]) (sub_nonneg.mpr hb))
    (abs_le.mp (and_error hz hv he hp)).1

/-- The power-of-two condition is unnecessary for this numerical estimate. -/
lemma bracket_floor {L : ℝ} (hL : 0 < L) (hb : β ≤ 1 / 9) (he : ε < 1 / 2)
    (hsize : 8 / (3 * (1 - 2 * ε)^2) ≤ L) :
    4 / 9 * (1 - 2 * ε) ≤ (1 - β) * (1 - 2 * ε) - ε * √(2 / L) := by
  have hΔ : 0 < 1 - 2 * ε := by linarith
  have h' := (div_le_iff (mul_pos (show (0 : ℝ) < 3 by norm_num) (pow_pos hΔ 2))).mp hsize
  have hs : √(2 / L) ≤ 8 / 9 * (1 - 2 * ε) := by
    rw [Real.sqrt_le_left (by linarith), div_le_iff hL]
    linarith
  have herr := mul_le_mul he.le hs (Real.sqrt_nonneg _) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hb hΔ.le]

/-- The h ≥ k case of line 174 with R = r^(h-k), for arbitrary finite blocks. -/
theorem and_lower {R : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hf : ∀ t i u, 0 ≤ f t i u)
    (hd : ∀ t, 0 < w t → ∑ i, q t i ≤ d) (hd0 : 0 ≤ d)
    (ht : ∀ t, 0 < w t → ∀ i,
      Test (p i) (n i) (fun u => z i u - β) (1 - β) A (q t i) (f t i))
    (hR : 0 ≤ R) (hA : 3 / 7 * R ≤ A) (hb : β ≤ 1 / 9)
    (he : 0 ≤ ε) (he' : ε < 1 / 2)
    (hsize : 8 / (3 * (1 - 2 * ε)^2) ≤ (Fintype.card I : ℝ))
    (hz : ∀ i, (p i).avg (z i) = 1) (hv : ∀ i, (p i).spread (z i) ≤ 2)
    (hp : (independent p).Fits (conical w (fun t => rect (f t))) 1 ε)
    (hn : (uniformMix (oneBad p n)).Fits (conical w (fun t => rect (f t))) 0 ε) :
    8 / 63 * (1 - 2 * ε) * (Fintype.card I : ℝ) * R ≤ d := by
  have ha := (mul_nonneg (show (0 : ℝ) ≤ 3 / 7 by norm_num) hR).trans hA
  have h := and_bound hw hf hd hd0 ht ha (by linarith) he hz hv hp hn
  have h' := mul_le_mul (mul_le_mul_of_nonneg_left hA (count_pos I).le)
    (bracket_floor (count_pos I) hb he' hsize) (by linarith) (mul_nonneg (count_pos I).le ha)
  linarith [h'.trans h, mul_le_mul_of_nonneg_right he'.le hd0]

end Product

section Density

variable {B : Type*} [Fintype B]

def Law.mix (b : Law B) (p : B → Law X) : Law X where
  mass x := ∑ l, b.mass l * (p l).mass x
  nonneg x := sum_nonneg fun l _ => mul_nonneg (b.nonneg l) ((p l).nonneg x)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, Law.total, mul_one]

theorem Law.avg_mix (b : Law B) (p : B → Law X) (f : X → ℝ) :
    (b.mix p).avg f = b.avg (fun l => (p l).avg f) := by
  simp only [Law.avg, Law.mix, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

lemma Law.avg_congr (p : Law X) {f g : X → ℝ}
    (h : ∀ x, 0 < p.mass x → f x = g x) : p.avg f = p.avg g :=
  le_antisymm (p.avg_mono fun x hx => (h x hx).le)
    (p.avg_mono fun x hx => (h x hx).ge)

theorem Density.mean {p : Law X} {Y z : X → ℝ} {A : ℝ}
    (h : Density p Y z A) (ha : A ≠ 0) (hy : ∑ x, Y x = A) : p.avg z = 1 := by
  apply mul_left_cancel₀ ha
  simpa [hy] using (h.integrate (fun _ => 1)).symm

/-- Passage from q μ₁ ≥ Y₁ − (1 + β) A μ₀ to the density form of the test. -/
theorem Density.to_test {p n : Law X} {Y z f : X → ℝ} {A q β : ℝ}
    (h : Density p Y z A)
    (ht : (∑ x, Y x * f x) - (1 + β) * A * n.avg f ≤ q * p.avg f) :
    Test p n z (1 + β) A q f := by
  rw [h.integrate] at ht
  unfold Test
  linarith

/-- The second inequality in (3) is a different input to the AND proof. -/
theorem Density.to_shifted {p n : Law X} {Y z f : X → ℝ} {A q β : ℝ}
    (h : Density p Y z A)
    (ht : (∑ x, Y x * f x) - β * A * p.avg f - (1 - β) * A * n.avg f ≤ q * p.avg f) :
    Test p n (fun u => z u - β) (1 - β) A q f := by
  rw [h.integrate] at ht
  unfold Test
  simp only [sub_mul, Law.avg_sub, Law.avg_scale]
  linarith

variable [DecidableEq B]

/-- At a gate the latent label pattern selects three independent child laws.
The distinguished pattern l₀ denotes unanimity. -/
def gateLaw (b : Law B) (p : B → Fin 3 → Law X) : Law (Fin 3 → X) :=
  b.mix (fun l => independent (p l))

def flag (l₀ l : B) : ℝ := if l = l₀ then 1 else 0

def Visible (p : B → Fin 3 → Law X) (l₀ : B) (u : (Fin 3 → X) → ℝ) : Prop :=
  ∀ l x, 0 < (independent (p l)).mass x → u x = flag l₀ l

/-- The correction in (2) uses the conditional unanimous law, with no e factor. -/
def gatePrice (b : Law B) (p : B → Fin 3 → Law X) (l₀ : B)
    (Y : B → Fin 3 → X → ℝ) (A C : ℝ) (x : Fin 3 → X) : ℝ :=
  (∑ l, b.mass l * ∑ i, Y l i (x i) *
      ∏ j ∈ univ.erase i, (p l j).mass (x j)) -
    (3 - C) * A * (independent (p l₀)).mass x

noncomputable def gateDensity (z : Fin 3 → X → ℝ) (u : (Fin 3 → X) → ℝ)
    (e C : ℝ) (x : Fin 3 → X) : ℝ :=
  ((∑ i, z i (x i)) - (3 - C) * u x / e) / C

variable {b : Law B} {p : B → Fin 3 → Law X} {l₀ : B} {Y : B → Fin 3 → X → ℝ}
    {z : Fin 3 → X → ℝ} {u : (Fin 3 → X) → ℝ} {A C e V : ℝ}

lemma unanimous_mass (hu : Visible p l₀ u) (b : Law B) (x : Fin 3 → X) :
    (gateLaw b p).mass x * u x = b.mass l₀ * (independent (p l₀)).mass x := by
  change (∑ l, b.mass l * (independent (p l)).mass x) * u x = _
  rw [sum_mul, sum_eq_single_of_mem l₀ (mem_univ l₀)]
  · rcases (independent (p l₀) |>.nonneg x).eq_or_lt with h | h
    · simp [← h]
    simp [hu l₀ x h, flag]
  · intro l _ hl
    rcases (independent (p l) |>.nonneg x).eq_or_lt with h | h
    · simp [← h]
    simp [hu l x h, flag, hl]

/-- Derive the parent density from the three signed replacements in (2). -/
theorem gate_density (hy : ∀ l i, Density (p l i) (Y l i) (z i) A)
    (hu : Visible p l₀ u) (heq : b.mass l₀ = e) (he : 0 < e) (hC : C ≠ 0) :
    Density (gateLaw b p) (gatePrice b p l₀ Y A C) (gateDensity z u e C) (C * A) := by
  intro x
  have hterm (l : B) (i : Fin 3) :
      Y l i (x i) * (∏ j ∈ univ.erase i, (p l j).mass (x j)) =
        A * (independent (p l)).mass x * z i (x i) := by
    rw [hy l i (x i)]
    change _ = A * (∏ j, (p l j).mass (x j)) * _
    rw [← mul_prod_erase univ (fun j => (p l j).mass (x j)) (mem_univ i)]
    ring
  have hsum : (∑ l, b.mass l * ∑ i, Y l i (x i) *
          ∏ j ∈ univ.erase i, (p l j).mass (x j)) =
      A * (gateLaw b p).mass x * ∑ i, z i (x i) := by
    simp only [hterm, ← mul_sum]
    change _ = A * (∑ l, b.mass l * (independent (p l)).mass x) * _
    rw [mul_sum _ _ A, sum_mul]
    apply sum_congr rfl
    intro l _
    ring
  have hmass := unanimous_mass hu b x
  rw [heq, mul_comm e, ← div_eq_iff he.ne'] at hmass
  unfold gatePrice gateDensity
  rw [hsum, ← hmass]
  field_simp [he.ne', hC]
  ring

/-- Conditional shift of the centered child sum. -/
noncomputable def shift (C e v : ℝ) : ℝ := (3 - C) * (1 - v / e)

theorem shift_moments (C : ℝ) (heq : b.mass l₀ = e) (he : 0 < e) :
    b.avg (fun l => shift C e (flag l₀ l)) = 0 ∧
    b.second (fun l => shift C e (flag l₀ l)) = (3 - C)^2 * (1 - e) / e := by
  have hflag : b.avg (flag l₀) = e := by simp [Law.avg, flag, mul_ite, heq]
  have hex (l : B) : shift C e (flag l₀ l) ^ 2 =
      (3 - C)^2 * (1 - 2 * (flag l₀ l / e) + flag l₀ l / e^2) := by
    by_cases h : l = l₀
    · simp only [shift, flag, if_pos h]
      field_simp [he.ne']
      ring
    · simp [shift, flag, h]
  constructor
  · simp only [shift, Law.avg_scale, Law.avg_sub, Law.avg_const, Law.avg_div,
      hflag, div_self he.ne', sub_self, mul_zero]
  · simp only [Law.second, hex, Law.avg_scale, Law.avg_add, Law.avg_sub, Law.avg_const,
      Law.avg_div, hflag]
    field_simp [he.ne']
    ring

lemma gate_center (z : Fin 3 → X → ℝ) (u : (Fin 3 → X) → ℝ)
    (e : ℝ) (hC : C ≠ 0) (x : Fin 3 → X) :
    gateDensity z u e C x - 1 = (fluct z x + shift C e (u x)) / C := by
  simp only [gateDensity, shift, fluct, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [div_sub_one hC]
  ring

/-- Condition on l before taking expectations. The cross term vanishes for
each l separately, even if the conditional variances depend on l. -/
theorem conditional_moments
    (hz : ∀ l i, (p l i).avg (z i) = 1)
    (hu : Visible p l₀ u) (e : ℝ) (hC : C ≠ 0) (l : B) :
    (independent (p l)).avg (fun x => gateDensity z u e C x - 1) =
        shift C e (flag l₀ l) / C ∧
    (independent (p l)).spread (gateDensity z u e C) =
        ((∑ i, (p l i).spread (z i)) + shift C e (flag l₀ l) ^ 2) / C ^ 2 := by
  let D := independent (p l)
  let s := shift C e (flag l₀ l)
  have h (x : Fin 3 → X) (hx : 0 < D.mass x) :
      gateDensity z u e C x - 1 = (fluct z x + s) / C := by
    rw [gate_center z u e hC, hu l x hx]
  constructor
  · rw [D.avg_congr h, Law.avg_div, Law.avg_add, fluct_mean (hz l), Law.avg_const, zero_add]
  · have hex (x : Fin 3 → X) (hx : 0 < D.mass x) :
        (gateDensity z u e C x - 1)^2 = (fluct z x ^ 2 + (2 * s) * fluct z x + s^2) / C^2 := by
      rw [h x hx, div_pow]
      ring
    unfold Law.spread Law.second
    rw [D.avg_congr hex, Law.avg_div, Law.avg_add, Law.avg_add, Law.avg_scale,
      fluct_mean (hz l), Law.avg_const, mul_zero, add_zero]
    exact congrArg (fun v => (v + s ^ 2) / C ^ 2) (fluct_second (hz l))

theorem gate_moments
    (hz : ∀ l i, (p l i).avg (z i) = 1)
    (hu : Visible p l₀ u) (heq : b.mass l₀ = e) (he : 0 < e) (hC : C ≠ 0) :
    (gateLaw b p).avg (gateDensity z u e C) = 1 ∧
    (gateLaw b p).spread (gateDensity z u e C) =
      (b.avg (fun l => ∑ i, (p l i).spread (z i)) + (3 - C)^2 * (1 - e) / e) / C^2 := by
  have hc := conditional_moments hz hu e hC
  obtain ⟨hmean, hsecond⟩ := shift_moments C heq he
  constructor
  · have h : (gateLaw b p).avg (fun x => gateDensity z u e C x - 1) = 0 := by
      unfold gateLaw
      rw [Law.avg_mix]
      simp only [fun l => (hc l).1, Law.avg_div, hmean, zero_div]
    rwa [Law.avg_sub, Law.avg_const, sub_eq_zero] at h
  · change (gateLaw b p).avg (fun x => (gateDensity z u e C x - 1)^2) = _
    rw [gateLaw, Law.avg_mix]
    change b.avg (fun l => (independent (p l)).spread (gateDensity z u e C)) = _
    simp only [fun l => (hc l).2, Law.avg_div, Law.avg_add]
    rw [← hsecond]
    rfl

/-- Common child variance gives the scalar recurrence in lines 127–129. -/
theorem gate_recurrence
    (hz : ∀ l i, (p l i).avg (z i) = 1)
    (hv : ∀ l i, (p l i).spread (z i) = V)
    (hu : Visible p l₀ u) (heq : b.mass l₀ = e) (he : 0 < e) (hC : C ≠ 0) :
    (gateLaw b p).avg (gateDensity z u e C) = 1 ∧
    (gateLaw b p).spread (gateDensity z u e C) =
      (3 * V + (3 - C)^2 * (1 - e) / e) / C^2 := by
  simpa only [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, Law.avg_const] using gate_moments hz hu heq he hC

end Density

section Schedule

noncomputable def r : ℝ := 1 + 2 * √6 / 3
noncomputable def beta : ℝ := 5 - 2 * √6
noncomputable def smooth (j : ℕ) : ℝ := (7 / 8 : ℝ)^j / 16
noncomputable def factor (j : ℕ) := r - 3 * smooth j

/-- First index is depth from the root. Second index is remaining height. -/
noncomputable def price : ℕ → ℕ → ℝ
  | _, 0 => 1
  | j, h + 1 => factor j * price (j + 1) h

noncomputable def variance : ℕ → ℕ → ℝ
  | _, 0 => 0
  | j, h + 1 =>
    (3 * variance (j + 1) h + (3 - factor j)^2 * (1 - smooth j) / smooth j) / (factor j)^2

lemma parameters : 379 / 144 ≤ r ∧ r < 3 ∧ 0 < beta ∧ beta ≤ 1 / 9 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hr := Real.sqrt_nonneg 6
  have hl : 235 / 96 ≤ √6 := by
    nlinarith
  have hu : √6 < 5 / 2 := by nlinarith
  unfold r beta
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma smooth_bounds (j : ℕ) : 0 < smooth j ∧ smooth j ≤ 1 / 16 := by
  unfold smooth
  exact ⟨div_pos (pow_pos (by norm_num) _) (by norm_num),
    div_le_div_of_nonneg_right (pow_le_one j (by norm_num) (by norm_num)) (by norm_num)⟩

lemma factor_bounds (j : ℕ) : 22 / 9 ≤ factor j ∧ factor j < 3 := by
  unfold factor
  obtain ⟨hr, hr', _⟩ := parameters
  obtain ⟨he, he'⟩ := smooth_bounds j
  constructor <;> linarith

lemma factor_pos (j : ℕ) : 0 < factor j := by linarith [(factor_bounds j).1]

/-- Induct with a remaining loss budget (4/7)(7/8)^j. -/
theorem price_floor (j h : ℕ) :
    (1 - 4 / 7 * (7 / 8 : ℝ)^j) * r^h ≤ price j h := by
  have hr := parameters.1
  induction h generalizing j with
  | zero =>
    rw [price, pow_zero, mul_one]
    linarith [pow_pos (show (0 : ℝ) < 7 / 8 by norm_num) j]
  | succ h ih =>
    rw [price, pow_succ' r, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (j + 1)) (factor_pos j).le)
    rw [← mul_assoc, pow_succ]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) h)
    unfold factor smooth
    have ht := pow_pos (show (0 : ℝ) < 7 / 8 by norm_num) j
    linarith [mul_le_mul_of_nonneg_right hr ht.le, sq_nonneg ((7 / 8 : ℝ)^j)]

theorem price_root (h : ℕ) : 3 / 7 * r^h ≤ price 0 h := by
  convert price_floor 0 h using 1
  ring

/-- One induction step at an arbitrary smoothing probability e. -/
lemma variance_step {e C V : ℝ} (he : 0 < e)
    (hc : 22 / 9 ≤ C) (hc' : C < 3) (hv : V ≤ (1 / 8) * (8 / 7) / e) :
    (3 * V + (3 - C)^2 * (1 - e) / e) / C^2 ≤ (1 / 8) / e := by
  have hc0 : 0 < C := by linarith
  have hsq : (3 - C)^2 ≤ (3 - 22 / 9)^2 := sq_le_sq' (by linarith) (by linarith)
  have hs : (22 / 9 : ℝ)^2 ≤ C^2 := sq_le_sq' (by linarith) hc
  have hv' := (le_div_iff he).mp hv
  rw [div_le_iff (pow_pos hc0 2), div_mul_eq_mul_div, add_div' _ _ _ he.ne']
  apply div_le_div_of_nonneg_right _ he.le
  linarith only [hs, hsq, hv', mul_nonneg (sq_nonneg (3 - C)) he.le]

theorem variance_bound (j h : ℕ) : variance j h ≤ (1 / 8) / smooth j := by
  induction h generalizing j with
  | zero =>
    rw [variance]
    exact div_nonneg (by norm_num) (smooth_bounds j).1.le
  | succ h ih =>
    rw [variance]
    apply variance_step (smooth_bounds j).1 (factor_bounds j).1 (factor_bounds j).2
    refine (ih (j + 1)).trans_eq ?_
    unfold smooth
    rw [pow_succ]
    field_simp
    ring

theorem variance_root (h : ℕ) : variance 0 h ≤ 2 := by
  refine (variance_bound 0 h).trans_eq ?_
  norm_num [smooth]

end Schedule

section Tree

/-- A leaf bit, or three disjoint subtrees of equal height. -/
def Cube : ℕ → Type
  | 0 => Bool
  | h + 1 => Fin 3 → Cube h

instance cubeFinite : (h : ℕ) → Fintype (Cube h)
  | 0 => inferInstanceAs (Fintype Bool)
  | h + 1 =>
    letI := cubeFinite h
    inferInstanceAs (Fintype (Fin 3 → Cube h))

def majority (a : Fin 3 → Bool) : Bool :=
  (a 0 && a 1) || (a 0 && a 2) || (a 1 && a 2)

def label : (h : ℕ) → Cube h → Bool
  | 0, x => x
  | h + 1, x => majority (fun i => label h (x i))

def same (a : Fin 3 → Bool) : Bool := (a 0 == a 1) && (a 1 == a 2)

/-- none selects unanimity, some i selects the unique dissenter i. -/
def children (s : Bool) (l : Option (Fin 3)) (i : Fin 3) : Bool :=
  if l = some i then !s else s

lemma patterns : ∀ s l, majority (children s l) = s ∧ same (children s l) = l.isNone := by
  decide

noncomputable def patternLaw (j : ℕ) : Law (Option (Fin 3)) where
  mass l := if l = none then smooth j else (1 - smooth j) / 3
  nonneg l := by
    obtain ⟨he, he'⟩ := smooth_bounds j
    dsimp only
    split <;> linarith
  total := by
    rw [Fintype.sum_option]
    simp only [if_true, Option.some_ne_none, if_false, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring

def leaf (s : Bool) : Law Bool where
  mass x := if x = s then 1 else 0
  nonneg x := by dsimp only; split <;> norm_num
  total := by simp

noncomputable def treeLaw : (j h : ℕ) → Bool → Law (Cube h)
  | _, 0, s => leaf s
  | j, h + 1, s => gateLaw (patternLaw j)
    (fun l i => treeLaw (j + 1) h (children s l i))

noncomputable def childLaws (j h : ℕ) (s : Bool) (l : Option (Fin 3)) (i : Fin 3) :=
  treeLaw (j + 1) h (children s l i)

def unanimous (h : ℕ) (x : Fin 3 → Cube h) : ℝ :=
  if same (fun i => label h (x i)) then 1 else 0

lemma coordinate_pos [DecidableEq I] {p : I → Law X} {x : I → X}
    (hx : 0 < (independent p).mass x) (i : I) : 0 < (p i).mass (x i) := by
  refine ((p i).nonneg (x i)).lt_of_ne ?_
  intro h
  exact hx.ne' (prod_eq_zero (f := fun j => (p j).mass (x j)) (mem_univ i) h.symm)

lemma tree_support (j h : ℕ) (s : Bool) (x : Cube h) (hx : 0 < (treeLaw j h s).mass x) :
    label h x = s := by
  induction h generalizing j s with
  | zero =>
    change 0 < (leaf s).mass x at hx
    simp only [leaf] at hx
    change @Eq Bool x s
    split at hx
    · assumption
    · exact False.elim ((lt_irrefl _) hx)
  | succ h ih =>
    have hl : ∃ l, 0 < (independent (childLaws j h s l)).mass x := by
      by_contra! hn
      apply not_le.mpr hx
      change (∑ l, (patternLaw j).mass l * (independent (childLaws j h s l)).mass x) ≤ 0
      exact sum_nonpos fun l _ => mul_nonpos_of_nonneg_of_nonpos
        ((patternLaw j).nonneg l) (hn l)
    obtain ⟨l, hl⟩ := hl
    have hc : (fun i => label h (x i)) = children s l :=
      funext fun i => ih (j + 1) _ _ (coordinate_pos hl i)
    change majority (fun i => label h (x i)) = s
    rw [hc, (patterns s l).1]

lemma tree_visible (j h : ℕ) (s : Bool) :
    Visible (childLaws j h s) none (unanimous h) := by
  intro l x hx
  have hc : (fun i => label h (x i)) = children s l :=
    funext fun i => tree_support (j + 1) h _ _ (coordinate_pos hx i)
  unfold unanimous
  rw [hc, (patterns s l).2]
  cases l <;> simp [flag]

/-- Signed mass by actual replacements, separately from the density recursion. -/
noncomputable def treePrice : (j h : ℕ) → Bool → Cube h → ℝ
  | _, 0, s => (leaf s).mass
  | j, h + 1, s => gatePrice (patternLaw j) (childLaws j h s) none
      (fun l i => treePrice (j + 1) h (children s l i)) (price (j + 1) h) (factor j)

/-- A single density function works on both supports at a fixed depth and height. -/
noncomputable def treeZ : (j h : ℕ) → Cube h → ℝ
  | _, 0 => fun _ => 1
  | j, h + 1 => gateDensity (fun _ => treeZ (j + 1) h) (unanimous h) (smooth j) (factor j)

theorem tree_density (j h : ℕ) (s : Bool) :
    Density (treeLaw j h s) (treePrice j h s) (treeZ j h) (price j h) := by
  induction h generalizing j s with
  | zero =>
    intro x
    change (leaf s).mass x = 1 * (leaf s).mass x * 1
    ring
  | succ h ih =>
    exact gate_density (p := childLaws j h s) (b := patternLaw j)
      (z := fun _ => treeZ (j + 1) h)
      (Y := fun l i => treePrice (j + 1) h (children s l i))
      (fun l i => ih (j + 1) (children s l i))
      (tree_visible j h s) rfl (smooth_bounds j).1 (factor_pos j).ne'

theorem tree_moments (j h : ℕ) (s : Bool) :
    (treeLaw j h s).avg (treeZ j h) = 1 ∧
    (treeLaw j h s).spread (treeZ j h) = variance j h := by
  induction h generalizing j s with
  | zero =>
    change (leaf s).avg (fun _ => 1) = 1 ∧
      (leaf s).avg (fun _ => ((1 : ℝ) - 1)^2) = 0
    simp [Law.avg_const]
  | succ h ih =>
    exact gate_recurrence (p := childLaws j h s) (b := patternLaw j)
      (z := fun _ => treeZ (j + 1) h) (V := variance (j + 1) h)
      (fun l i => (ih (j + 1) (children s l i)).1)
      (fun l i => (ih (j + 1) (children s l i)).2)
      (tree_visible j h s) rfl (smooth_bounds j).1 (factor_pos j).ne'

theorem root_moments (h : ℕ) (s : Bool) :
    (treeLaw 0 h s).avg (treeZ 0 h) = 1 ∧ (treeLaw 0 h s).spread (treeZ 0 h) ≤ 2 := by
  obtain ⟨hm, hv⟩ := tree_moments 0 h s
  exact ⟨hm, hv.trans_le (variance_root h)⟩

theorem total_price (j h : ℕ) (s : Bool) : ∑ x, treePrice j h s x = price j h := by
  simpa only [mul_one, (tree_moments j h s).1] using
    (tree_density j h s).integrate (fun _ => 1)

end Tree

section Application

/-- A leaf address is a path of h ternary choices. -/
def Address : ℕ → Type
  | 0 => Unit
  | h + 1 => Fin 3 × Address h

def bit : (h : ℕ) → Cube h → Address h → Bool
  | 0, x, _ => x
  | h + 1, x, a => bit h (x a.1) a.2

structure Term (h : ℕ) where
  fixed : Finset (Address h)
  value : Address h → Bool

variable {h : ℕ}

def Term.ind (a : Term h) (x : Cube h) : ℝ :=
  if ∀ i ∈ a.fixed, bit h x i = a.value i then 1 else 0

lemma Term.nonneg (a : Term h) (x : Cube h) : 0 ≤ a.ind x := by
  unfold ind
  split <;> norm_num

/-- Exactly the third constraint of (3) on the positive side, for one cylinder. -/
def Third (a : Term h) : Prop :=
  (∑ x, treePrice 0 h true x * a.ind x) -
      (1 + beta) * price 0 h * (treeLaw 0 h false).avg a.ind ≤
    (a.fixed.card : ℝ) * (treeLaw 0 h true).avg a.ind

/-- Exactly the second constraint of (3) on the positive side, for one cylinder. -/
def Second (a : Term h) : Prop :=
  (∑ x, treePrice 0 h true x * a.ind x) -
      beta * price 0 h * (treeLaw 0 h true).avg a.ind -
      (1 - beta) * price 0 h * (treeLaw 0 h false).avg a.ind ≤
    (a.fixed.card : ℝ) * (treeLaw 0 h true).avg a.ind

/-- Explicit leaf conjunctions, width in distinct literals, error on the whole cube.
Only the per-cylinder gate certificate remains external. -/
theorem direct_majority {w : T → ℝ} {a : T → Term h} {d : ℕ}
    (hw : ∀ t, 0 ≤ w t) (hd : ∀ t, 0 < w t → (a t).fixed.card ≤ d)
    (ht : ∀ t, 0 < w t → Third (a t))
    (hg : ∀ x, |conical w (fun t => (a t).ind) x -
        (if label h x then (1 : ℝ) else 0)| ≤ 1 / 3) :
    r^h / 60 ≤ (d : ℝ) ∧ r^h / 64 ≤ (d : ℝ) := by
  have hr : 0 ≤ r := by linarith [parameters.1]
  obtain ⟨hm, hv⟩ := root_moments h true
  refine single_third (p := treeLaw 0 h true) (n := treeLaw 0 h false)
    (z := treeZ 0 h) (A := price 0 h) (β := beta) (q := fun t => ((a t).fixed.card : ℝ))
    hw (fun t => (a t).nonneg) (fun t hpos => Nat.cast_le.mpr (hd t hpos))
    (Nat.cast_nonneg d) (fun t hpos => (tree_density 0 h true).to_test (ht t hpos))
    (pow_nonneg hr h) (price_root h) (by linarith [parameters.2.2.1])
    parameters.2.2.2 hm hv ?_ ?_
  · intro x hx
    simpa [tree_support 0 h true x hx] using hg x
  · intro x hx
    simpa [tree_support 0 h false x hx] using hg x

variable [DecidableEq I] [Nonempty I]

def allPositive (x : I → Cube h) : ℝ := if ∀ i, label h (x i) = true then 1 else 0

lemma uniform_witness {p : I → Law X} {x : X} (hx : 0 < (uniformMix p).mass x) :
    ∃ i, 0 < (p i).mass x := by
  by_contra! hn
  exact (not_le.mpr hx) (div_nonpos_of_nonpos_of_nonneg
    (sum_nonpos fun i _ => hn i) (count_pos I).le)

lemma and_fits {g : (I → Cube h) → ℝ} {ε : ℝ}
    (hg : ∀ x, |g x - allPositive x| ≤ ε) :
    (independent (fun _ : I => treeLaw 0 h true)).Fits g 1 ε ∧
    (uniformMix (oneBad (fun _ : I => treeLaw 0 h true)
      (fun _ => treeLaw 0 h false))).Fits g 0 ε := by
  constructor
  · intro x hx
    have hh : ∀ i, label h (x i) = true :=
      fun i => tree_support 0 h true _ (coordinate_pos hx i)
    simpa only [allPositive, if_pos hh] using hg x
  · intro x hx
    obtain ⟨i, hi⟩ := uniform_witness hx
    unfold oneBad at hi
    have hi' := coordinate_pos hi i
    simp only [if_pos rfl] at hi'
    have hh : ¬ ∀ j, label h (x j) = true := by
      intro hp
      have hf := tree_support 0 h false _ hi'
      rw [hp i] at hf
      contradiction
    simpa only [allPositive, if_neg hh] using hg x

/-- The restricted AND of arbitrarily many height-h blocks. No hypotheses on
the product test, density, variance, or the expectations of the approximation. -/
theorem and_majority {w : T → ℝ} {a : T → I → Term h} {d : ℕ} {ε : ℝ}
    (hw : ∀ t, 0 ≤ w t) (hd : ∀ t, 0 < w t → ∑ i, (a t i).fixed.card ≤ d)
    (ht : ∀ t, 0 < w t → ∀ i, Second (a t i))
    (he : 0 ≤ ε) (he' : ε < 1 / 2)
    (hsize : 8 / (3 * (1 - 2 * ε)^2) ≤ (Fintype.card I : ℝ))
    (hg : ∀ x, |conical w (fun t => rect (fun i => (a t i).ind)) x - allPositive x| ≤ ε) :
    8 / 63 * (1 - 2 * ε) * (Fintype.card I : ℝ) * r^h ≤ (d : ℝ) := by
  have hr : 0 ≤ r := by linarith [parameters.1]
  obtain ⟨hm, hv⟩ := root_moments h true
  obtain ⟨hp, hn⟩ := and_fits hg
  refine and_lower (z := fun _ => treeZ 0 h) (β := beta) (A := price 0 h)
    (q := fun t i => ((a t i).fixed.card : ℝ)) hw (fun t i => (a t i).nonneg)
    ?_ (Nat.cast_nonneg d) ?_ (pow_nonneg hr h) (price_root h) parameters.2.2.2
    he he' hsize (fun _ => hm) (fun _ => hv) hp hn
  · intro t hpos
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (hd t hpos)
  · intro t hpos i
    exact (tree_density 0 h true).to_shifted (ht t hpos i)

end Application

section Boundaries

/-- Even with all widths at most one and an exact zero-one output, subtracting
a term can break the abstract weighted inequality. Here A = 2, c = 1. -/
theorem signed_failure :
    ∃ (w q : Bool → ℝ) (f : Bool → Bool → ℝ),
      (∃ t, w t < 0) ∧ (∀ t x, 0 ≤ f t x) ∧ (∀ t, q t ≤ 1) ∧
      (∀ t, Test (leaf true) (leaf false) (fun _ => 1) 1 2 (q t) (f t)) ∧
      (∀ x, conical w f x = if x then (1 : ℝ) else 0) ∧
      ¬ Test (leaf true) (leaf false) (fun _ => 1) 1 2 1 (conical w f) := by
  refine ⟨(fun t => if t then 1 else -1), (fun t => if t then 0 else 1),
    (fun t x => if t then 1 else if x then 0 else 1), ⟨false, by norm_num⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    cases t <;> cases x <;> norm_num
  · intro t
    cases t <;> norm_num
  · intro t
    cases t <;> norm_num [Test, leaf, Law.avg, Fintype.sum_bool]
  · intro x
    cases x <;> norm_num [conical, Fintype.sum_bool]
  · norm_num [Test, leaf, Law.avg, conical, Fintype.sum_bool]

/-- The third local inequality does not by itself give the shifted test used
for AND. These laws are marginals of one event, with masses 1 and 3/4. -/
theorem third_insufficient :
    ∃ (p n : Law Bool) (f : Bool → ℝ),
      (∀ x, f x = 0 ∨ f x = 1) ∧
      Test p n (fun _ => 1) (1 + 1 / 9) 5 1 f ∧
      ¬ Test p n (fun _ => 1 - 1 / 9) (1 - 1 / 9) 5 1 f := by
  let n : Law Bool := {
    mass := fun x => if x then 3 / 4 else 1 / 4
    nonneg := by intro x; cases x <;> norm_num
    total := by norm_num [Fintype.sum_bool] }
  refine ⟨leaf true, n, (fun x => if x then 1 else 0), ?_, ?_, ?_⟩
  · intro x
    cases x <;> simp
  · norm_num [Test, Law.avg, leaf, n, Fintype.sum_bool]
  · norm_num [Test, Law.avg, leaf, n, Fintype.sum_bool]

/-- Positive overlap of the two kinds of conditional supports rules out
a pointwise unanimity indicator on the observed space. -/
theorem overlap_not_visible {B : Type*} [DecidableEq B]
    {p : B → Fin 3 → Law X} {l₀ l : B} {x : Fin 3 → X}
    (hl : l ≠ l₀) (h₀ : 0 < (independent (p l₀)).mass x)
    (h : 0 < (independent (p l)).mass x) (u : (Fin 3 → X) → ℝ) :
    ¬ Visible p l₀ u := by
  intro hu
  have he := (hu l₀ x h₀).symm.trans (hu l x h)
  simp [flag, hl] at he

end Boundaries

#print axioms weighted_sum
#print axioms weighted
#print axioms single_third
#print axioms and_weighted
#print axioms sample_variance
#print axioms and_error
#print axioms and_lower
#print axioms gate_density
#print axioms gate_recurrence
#print axioms price_root
#print axioms tree_density
#print axioms total_price
#print axioms root_moments
#print axioms direct_majority
#print axioms and_majority
#print axioms signed_failure
#print axioms third_insufficient
#print axioms overlap_not_visible

end SmoothSum
