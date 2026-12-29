import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Powerset

/-! # Exact sampling with two batches of page reads

A finite proposal construction and the upper bound of Tiles.
The last sections distinguish algebraic and probabilistic lower-bound steps
from a general adaptive query lower bound.
-/

/-! ## 1. Finite laws and product coordinates -/

open Finset Real
noncomputable section
namespace Tile

/-! Finite probability laws. All kernels use ordinary real coefficients. -/
structure Law (I : Type) [Fintype I] where
  mass : I → ℝ
  nn : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law
variable {I J : Type} [Fintype I] [Fintype J] (p : Law I) (q : Law J)

def E (f : I → ℝ) := ∑ i, p.mass i * f i

theorem mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : p.E f ≤ p.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i)

theorem cong {f g : I → ℝ} (h : ∀ i, f i = g i) : p.E f = p.E g :=
  congrArg p.E (funext h)

@[simp] theorem const (a : ℝ) : p.E (fun _ => a) = a := by
  rw [E, ← sum_mul, p.total, one_mul]

theorem add (f g : I → ℝ) : p.E (fun i => f i + g i) = p.E f + p.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (f g : I → ℝ) : p.E (fun i => f i - g i) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem scale (a : ℝ) (f : I → ℝ) : p.E (fun i => a * f i) = a * p.E f := by
  rw [E, E, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem sumE (s : Finset J) (f : J → I → ℝ) :
    p.E (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, p.E (f j) := by
  simp only [E, mul_sum]
  exact sum_comm

theorem swap (f : I → J → ℝ) :
    p.E (fun i => q.E (f i)) = q.E (fun j => p.E fun i => f i j) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pos {f : I → ℝ} (h : ∀ i, 0 < f i) : 0 < p.E f := by
  have hex : ∃ i, 0 < p.mass i := by
    by_contra! hn
    have := sum_nonpos (s := univ) (fun i _ => hn i)
    rw [p.total] at this
    exact one_pos.not_le this
  obtain ⟨i, hi⟩ := hex
  exact sum_pos' (fun j _ => mul_nonneg (p.nn j) (h j).le)
    ⟨i, mem_univ _, mul_pos hi (h i)⟩

def mix (k : I → Law J) : Law J where
  mass j := p.E fun i => (k i).mass j
  nn j := sum_nonneg fun i _ => mul_nonneg (p.nn i) ((k i).nn j)
  total := by
    rw [← p.sumE univ (fun j i => (k i).mass j)]
    simp only [Law.total, const]

def norm (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i) : Law I where
  mass i := w i / ∑ j, w j
  nn i := div_nonneg (hw i) hs.le
  total := by rw [← sum_div, div_self hs.ne']

def pi [DecidableEq I] {K : I → Type} [∀ i, Fintype (K i)]
    (d : ∀ i, Law (K i)) : Law (∀ i, K i) where
  mass x := ∏ i, (d i).mass (x i)
  nn x := prod_nonneg fun i _ => (d i).nn _
  total := by
    rw [← Fintype.prod_sum (fun i => (d i).mass)]
    simp only [Law.total, prod_const_one]

theorem pi_prod [DecidableEq I] {K : I → Type} [∀ i, Fintype (K i)]
    (d : ∀ i, Law (K i)) (f : ∀ i, K i → ℝ) :
    (pi d).E (fun x => ∏ i, f i (x i)) = ∏ i, (d i).E (f i) := by
  simp only [E, pi, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => (d i).mass j * f i j)).symm

theorem marginal [DecidableEq I] {K : I → Type} [∀ i, Fintype (K i)]
    (d : ∀ i, Law (K i)) (j : I) (f : K j → ℝ) :
    (pi d).E (fun x => f (x j)) = (d j).E f := by
  let g : ∀ i, K i → ℝ := fun i => if h : j = i then h ▸ f else fun _ => 1
  have a (x : ∀ i, K i) : ∏ i, g i (x i) = f (x j) := by
    rw [prod_eq_single j]
    · simp [g]
    · intro i _ hi
      simp [g, Ne.symm hi]
    · simp
  rw [← (pi d).cong a,
    pi_prod, prod_eq_single j]
  · simp [g]
  · intro i _ hi
    simp [g, Ne.symm hi]
  · simp

def iid (n : ℕ) := pi (fun _ : Fin n => p)

theorem iid_mass (n : ℕ) (x : Fin n → I) :
    (p.iid n).mass x = ∏ t, p.mass (x t) := rfl

theorem jensen {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1) :
    p.E (fun i => (f i) ^ l) ≤ (p.E f) ^ l :=
  (Real.concaveOn_rpow hl hu).le_map_sum (fun i _ => p.nn i) p.total
    (p := f) (fun i _ => hf i)

end Law

end Tile
end

/-! ## 2. Joint clipping and residual mass -/

open Finset Real
noncomputable section
namespace Tile

variable {I J : Type} [Fintype I] [Fintype J]

/-! Clip only on the fast branch. The residual is taken after averaging the
shared plan. All tuple probabilities, including repetitions, are point masses. -/
namespace Law

def tilt (p : Law I) (D : I → ℝ) (h : ∀ i, 0 < D i) : Law I :=
  norm (fun i => p.mass i * D i) (fun i => mul_nonneg (p.nn i) (h i).le) (p.pos h)

theorem inv_bound (p : Law I) (D : I → ℝ) (hd : ∀ i, 0 < D i)
    {H : ℕ} (hh : 1 ≤ H) :
    ((p.E D)⁻¹)^H ≤ p.E (fun i => (D i)⁻¹ ^ H) := by
  let z := p.E D
  have hz : 0 < z := p.pos hd
  have ha : z⁻¹ ≤ p.E (fun i => (D i)⁻¹) := by
    have ht (i : I) : 2*z⁻¹ - (z^2)⁻¹ * D i ≤ (D i)⁻¹ := by
      have hi := hd i
      rw [← sub_nonneg, show (D i)⁻¹ - (2*z⁻¹ - (z^2)⁻¹ * D i) =
        (z-D i)^2 / (z^2 * D i) by field_simp; ring]
      positivity
    have hb := p.mono ht
    rw [p.sub, p.const, p.scale] at hb
    refine le_trans (le_of_eq ?_) hb
    change z⁻¹ = 2*z⁻¹ - (z^2)⁻¹ * z
    field_simp
    ring
  refine (pow_le_pow_left (inv_nonneg.mpr hz.le) ha H).trans ?_
  have hc : 1 ≤ (H : ℝ) := by exact_mod_cast hh
  have := (convexOn_rpow hc).map_sum_le (fun i _ => p.nn i) p.total
    (p := fun i => (D i)⁻¹) (fun i _ => inv_nonneg.mpr (hd i).le)
  simpa only [E, smul_eq_mul, Real.rpow_natCast] using this

theorem tuple_bound (p : Law I) (D : I → ℝ) (hd : ∀ i, 0 < D i)
    (hu : ∀ i, D i ≤ 1) {H : ℕ} (hh : 1 ≤ H) (x : Fin H → I) :
    ((p.tilt D hd).iid H).mass x ≤
      (p.iid H).mass x * p.E (fun i => (D i)⁻¹ ^ H) := by
  have hz := p.pos hd
  calc
    _ ≤ ∏ t, p.mass (x t) * (p.E D)⁻¹ := by
      rw [iid_mass]
      refine prod_le_prod (fun i _ => (p.tilt D hd).nn _) ?_
      intro t _
      change p.mass (x t) * D (x t) / p.E D ≤ _
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (p.nn _) (hu _))
        (inv_nonneg.mpr hz.le)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, iid_mass]
      exact mul_le_mul_of_nonneg_left (p.inv_bound D hd hh) ((p.iid H).nn x)

def repair (p q : Law I) {e : ℝ} (he : 0 < e)
    (hq : ∀ i, q.mass i ≤ (1+e) * p.mass i) : Law I where
  mass i := ((1+e) * p.mass i - q.mass i) / e
  nn i := div_nonneg (sub_nonneg.mpr (hq i)) he.le
  total := by
    rw [← sum_div, sum_sub_distrib, ← mul_sum, p.total, q.total, mul_one,
      add_sub_cancel_left, div_self he.ne']

theorem exact_repair (p q : Law I) {e : ℝ} (he : 0 < e)
    (hq : ∀ i, q.mass i ≤ (1+e) * p.mass i) (i : I) :
    1/(1+e) * q.mass i + e/(1+e) * (p.repair q he hq).mass i = p.mass i := by
  unfold repair
  dsimp
  field_simp
  ring

end Law

def beta (H : ℕ) (v e : ℝ) := (H:ℝ)*v/2 + log (1/e)/H

def clip (b n : ℝ) := min 1 (exp (n+b))

theorem clip_pos (b n : ℝ) : 0 < clip b n := lt_min one_pos (exp_pos _)

theorem shortfall {H : ℕ} (hh : 1 ≤ H) {e v : ℝ} (he : 0 < e)
    (q : Law J) (n : J → ℝ)
    (mg : q.E (fun j => exp (-(H:ℝ) * n j)) ≤ exp ((H:ℝ)^2*v/2)) :
    q.E (fun j => (clip (beta H v e) (n j))⁻¹ ^ H) ≤ 1+e := by
  let b := beta H v e
  have h (j : J) : (clip b (n j))⁻¹ ^ H ≤
      1 + exp (-(H:ℝ)*b) * exp (-(H:ℝ)*n j) := by
    unfold clip
    rw [← exp_add, show -(H:ℝ)*b + -(H:ℝ)*n j = -((H:ℝ)*(n j+b)) by ring,
      Real.exp_neg, Real.exp_nat_mul]
    rcases le_total 1 (exp (n j+b)) with hl|hl
    · rw [min_eq_left hl, inv_one, one_pow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hl, inv_pow]
      exact le_add_of_nonneg_left zero_le_one
  refine (q.mono h).trans ?_
  rw [q.add, q.const, q.scale]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left mg (exp_pos _).le).trans ?_
  rw [← exp_add, show -(H:ℝ)*b + (H:ℝ)^2*v/2 = -log (1/e) by
    dsimp [b,beta]; field_simp; ring, exp_neg, exp_log (by positivity), one_div, inv_inv]

theorem averaged_bound {H : ℕ} (hh : 1 ≤ H) {e v : ℝ} (he : 0 < e)
    (p : Law I) (q : Law J) (n : J → I → ℝ)
    (mg : ∀ i, q.E (fun j => exp (-(H:ℝ) * n j i)) ≤ exp ((H:ℝ)^2*v/2))
    (x : Fin H → I) :
    (q.mix fun j => (p.tilt (fun i => clip (beta H v e) (n j i))
      (fun _ => clip_pos _ _)).iid H).mass x ≤ (1+e) * (p.iid H).mass x := by
  refine (q.mono (fun j => p.tuple_bound (fun i => clip (beta H v e) (n j i))
    (fun _ => clip_pos _ _) (fun _ => min_le_left _ _) hh x)).trans ?_
  rw [q.scale, q.swap p (fun j i => (clip (beta H v e) (n j i))⁻¹ ^ H),
    mul_comm (1+e)]
  refine mul_le_mul_of_nonneg_left ?_ ((p.iid H).nn x)
  exact (p.mono fun i => shortfall hh he q (fun j => n j i) (mg i)).trans
    (p.const _).le

end Tile
end

/-! ## 3. Centered exponential moments -/

open Finset Real
noncomputable section
namespace Tile

variable {I J : Type} [Fintype I] [Fintype J]

/-! A finite Hoeffding bound with the sharp half-range constant.
Differentiate finite sums, then use monotonicity and the mean value theorem. -/
namespace Law

theorem mgf (p : Law I) (x : I → ℝ) {A : ℝ} (hx : ∀ i, |x i| ≤ A) (t : ℝ) :
    p.E (fun i => exp (t * (x i - p.E x))) ≤ exp (t^2*A^2/2) := by
  let y := fun i => t*x i
  let C := t^2*A^2
  let M := fun s : ℝ => p.E fun i => exp (s*y i)
  let N := fun s : ℝ => p.E fun i => exp (s*y i) * y i
  let B := fun s : ℝ => p.E fun i => exp (s*y i) * y i ^ 2
  have hp (s) : 0 < M s := p.pos fun _ => exp_pos _
  have hM (s) : HasDerivAt M (N s) s := by
    dsimp only [M, N, E]
    apply HasDerivAt.sum
    intro i _
    simpa only [one_mul] using
      ((((hasDerivAt_id' s).mul_const (y i)).exp).const_mul (p.mass i))
  have hN (s) : HasDerivAt N (B s) s := by
    dsimp only [N, B, E]
    apply HasDerivAt.sum
    intro i _
    simpa only [one_mul, sq, mul_assoc] using
      (((((hasDerivAt_id' s).mul_const (y i)).exp).mul_const (y i)).const_mul (p.mass i))
  have hB (s) : B s ≤ C * M s := by
    dsimp only [B, M]
    rw [← p.scale]
    refine p.mono fun i => ?_
    rw [mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    dsimp only [y, C]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left (abs_nonneg _) (hx i) 2

  let F := fun s => s^2*C/2 + s*p.E y - log (M s)
  let G := fun s => s*C + p.E y - N s / M s
  have hF (s) : HasDerivAt F (G s) s := by
    have d := hasDerivAt_id' s
    convert ((((d.pow 2).mul_const C).div_const 2).add
      (d.mul_const (p.E y))).sub ((hM s).log (hp s).ne') using 1
    dsimp [G]
    ring
  have hG : Monotone G := by
    apply monotone_of_hasDerivAt_nonneg
      (fun s => (((hasDerivAt_id' s).mul_const C).add_const (p.E y)).sub
        ((hN s).div (hM s) (hp s).ne'))
    intro s
    change 0 ≤ 1*C - (B s * M s - N s * N s) / M s ^ 2
    rw [sub_nonneg, div_le_iff (pow_pos (hp s) 2)]
    nlinarith only [mul_le_mul_of_nonneg_right (hB s) (hp s).le, sq_nonneg (N s)]
  obtain ⟨s, hs, eq⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (fun z _ => (hF z).continuousAt.continuousWithinAt) (fun z _ => hF z)
  have g0 : G 0 = 0 := by simp [G, N, M]
  have f0 : F 0 = 0 := by simp [F, M]
  have le := hG hs.1.le
  rw [g0, eq, f0, sub_zero, sub_zero, div_one] at le
  simp only [F, one_pow, one_mul, sub_nonneg] at le
  have e1 : M 1 ≤ exp (C/2 + p.E y) := (Real.log_le_iff_le_exp (hp 1)).mp le
  have ey : p.E y = t * p.E x := p.scale t x
  calc
    _ = exp (-p.E y) * M 1 := by
      dsimp only [M]
      rw [← p.scale]
      refine p.cong fun i => ?_
      rw [← exp_add, ey]
      dsimp only [y]
      ring_nf
    _ ≤ exp (-p.E y) * exp (C/2 + p.E y) :=
      mul_le_mul_of_nonneg_left e1 (exp_pos _).le
    _ = _ := by rw [← exp_add]; dsimp only [C]; ring_nf

theorem iid_mgf (p : Law I) (x : I → ℝ) {A v : ℝ} (hx : ∀ i, |x i| ≤ A)
    {m : ℕ} (hm : 0 < (m:ℝ)) (hv : A^2 ≤ m*v) (t : ℝ) :
    (p.iid m).E (fun j => exp (t * ((∑ l, x (j l))/m - p.E x))) ≤
      exp (t^2*v/2) := by
  let f := fun i => exp (t/m * (x i - p.E x))
  have eq (j : Fin m → I) :
      exp (t * ((∑ l, x (j l))/m - p.E x)) = ∏ l, f (j l) := by
    dsimp only [f]
    rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    field_simp
  rw [(p.iid m).cong eq, iid, pi_prod (fun _ : Fin m => p) (fun _ => f),
    prod_const, card_univ, Fintype.card_fin]
  refine (pow_le_pow_left (p.pos (f := f) (fun _ => exp_pos _)).le
    (p.mgf x hx (t/m)) m).trans ?_
  rw [← Real.exp_nat_mul, exp_le_exp,
    show (m:ℝ) * ((t/m)^2*A^2/2) = (t^2/2)*(A^2/m) by field_simp; ring,
    show t^2*v/2 = (t^2/2)*v by ring]
  exact mul_le_mul_of_nonneg_left ((div_le_iff hm).mpr (by rwa [mul_comm])) (by positivity)

end Law

end Tile
end

/-! ## 4. Sampling columns at public rates -/

open Finset Real
noncomputable section
namespace Tile

namespace Probe
variable {J : Type} [Fintype J] [Nonempty J] {u : J → ℝ}

def total (u : J → ℝ) := ∑ j, u j
def count (u : J → ℝ) (v : ℝ) := ⌈total u ^ 2 / v⌉₊

def col (hu : ∀ j, 0 ≤ u j) : Law J :=
  if h : 0 < total u then Law.norm u hu h
  else Law.norm (fun _ => 1) (fun _ => zero_le_one)
    (sum_pos (fun _ _ => one_pos) univ_nonempty)

def term (u x : J → ℝ) (j : J) := total u * (x j / u j)

def estimate (u x : J → ℝ) (v : ℝ) (tape : Fin (count u v) → J) :=
  (∑ l, term u x (tape l)) / count u v

theorem local_estimate [DecidableEq J] (u x y : J → ℝ) (v : ℝ) (tape : Fin (count u v) → J)
    (h : ∀ j ∈ univ.image tape, x j = y j) :
    estimate u x v tape = estimate u y v tape := by
  unfold estimate
  congr 1
  refine sum_congr rfl fun l hl => ?_
  rw [term, term, h _ (mem_image_of_mem tape hl)]

theorem bound (hu : ∀ j, 0 ≤ u j) (x : J → ℝ) (hx : ∀ j, |x j| ≤ u j) (j : J) :
    |term u x j| ≤ total u := by
  have ha : 0 ≤ total u := sum_nonneg fun i _ => hu i
  rw [term, abs_mul, abs_of_nonneg ha, abs_div, abs_of_nonneg (hu j)]
  apply mul_le_of_le_one_right ha
  rcases (hu j).eq_or_lt with h|h
  · simp [← h]
  · exact (div_le_one h).mpr (hx j)

theorem mean (hu : ∀ j, 0 ≤ u j) (x : J → ℝ) (hx : ∀ j, |x j| ≤ u j)
    (ha : 0 < total u) : (col hu).E (term u x) = ∑ j, x j := by
  rw [col, dif_pos ha, Law.E]
  refine sum_congr rfl fun j _ => ?_
  change u j / total u * (total u * (x j / u j)) = x j
  rcases (hu j).eq_or_lt with h|h
  · have hz : x j = 0 := abs_nonpos_iff.mp ((hx j).trans_eq h.symm)
    simp [hz]
  · field_simp
    ring

theorem noise (hu : ∀ j, 0 ≤ u j) (x : J → ℝ) (hx : ∀ j, |x j| ≤ u j)
    {v : ℝ} (hv : 0 < v) (t : ℝ) :
    ((col hu).iid (count u v)).E
      (fun r => exp (t * (estimate u x v r - ∑ j, x j))) ≤ exp (t^2*v/2) := by
  have ha : 0 ≤ total u := sum_nonneg fun j _ => hu j
  rcases ha.eq_or_lt with h|h
  · have hz (j : J) : x j = 0 := by
      apply abs_nonpos_iff.mp
      exact (hx j).trans ((single_le_sum (f := u) (fun i _ => hu i)
        (mem_univ j)).trans_eq h.symm)
    simp only [estimate, term, hz, zero_div, mul_zero, sum_const_zero, sub_zero,
      exp_zero, Law.const]
    exact Real.one_le_exp (by positivity)
  · have hm : total u ^ 2 / v ≤ (count u v:ℝ) := Nat.le_ceil _
    have hm' := lt_of_lt_of_le (div_pos (pow_pos h 2) hv) hm
    have := (col hu).iid_mgf (term u x) (bound hu x hx) hm' ((div_le_iff hv).mp hm) t
    rw [mean hu x hx h] at this
    exact this

end Probe

end Tile
end

/-! ## 5. A finite alternative to exponential races -/

open Finset Real
noncomputable section
namespace Tile

namespace Race
variable {I : Type} [Fintype I] [DecidableEq I]

/-! Bounded proposal tapes with replacement. The empty suffix is an actual
full read. The set of requests sees the proposal tape and the anchors only. -/
theorem step (p : Law I) (n : ℕ) (f : List I → ℝ) :
    (p.iid (n+1)).E (fun x => f (List.ofFn x)) =
      p.E (fun i => (p.iid n).E (fun x => f (i :: List.ofFn x))) := by
  let e : (I × (Fin n → I)) ≃ (Fin (n+1) → I) :=
    { toFun := fun z => Fin.cons z.1 z.2
      invFun := fun x => (x 0, fun j => x j.succ)
      left_inv := by intro z; simp
      right_inv := by
        intro x
        funext i
        cases i using Fin.cases <;> simp }
  unfold Law.E
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Law.iid_mass, Fin.prod_univ_succ, List.ofFn_succ, e,
    Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, mul_assoc]

def requests (B : Finset I) : List I → Finset I
  | [] => univ
  | i :: xs => if i ∈ B then ∅ else insert i (requests B xs)

def answer (p : Law I) (a : I → ℝ) (ha : ∀ i, 0 < a i) (hu : ∀ i, a i ≤ 1) :
    List I → Law I
  | [] => p.tilt a ha
  | i :: xs =>
    { mass := fun j => (if i = j then a i else 0) +
          (1-a i) * (answer p a ha hu xs).mass j
      nn := fun j => add_nonneg (by split; exact (ha i).le; exact le_rfl)
        (mul_nonneg (sub_nonneg.mpr (hu i)) ((answer p a ha hu xs).nn _))
      total := by rw [sum_add_distrib, ← mul_sum, Law.total, mul_one]; simp }

theorem local_answer (p : Law I) (a b : I → ℝ)
    (ha : ∀ i, 0 < a i) (hu : ∀ i, a i ≤ 1)
    (hb : ∀ i, 0 < b i) (hv : ∀ i, b i ≤ 1)
    (B : Finset I) (h1 : ∀ i ∈ B, a i = 1 ∧ b i = 1)
    (xs : List I) (h : ∀ i ∈ requests B xs, a i = b i) (j : I) :
    (answer p a ha hu xs).mass j = (answer p b hb hv xs).mass j := by
  induction xs with
  | nil =>
    have : a = b := funext fun i => h i (mem_univ _)
    subst b
    rfl
  | cons i xs ih =>
    by_cases hi : i ∈ B
    · simp [answer, (h1 i hi).1, (h1 i hi).2]
    · rw [requests, if_neg hi] at h
      simp only [answer, h i (mem_insert_self _ _),
        ih (fun k hk => h k (mem_insert_of_mem hk))]

theorem one_output (p : Law I) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (hu : ∀ i, a i ≤ 1) (n : ℕ) (j : I) :
    (p.iid n).E (fun xs => (answer p a ha hu (List.ofFn xs)).mass j) =
      (p.tilt a ha).mass j := by
  induction n with
  | zero => simp [answer]
  | succ n ih =>
    rw [step p n (fun l => (answer p a ha hu l).mass j)]
    simp only [answer, Law.add, Law.const, Law.scale, ih]
    let z := (p.tilt a ha).mass j
    have e1 : p.E (fun i => if i = j then a i else 0) = p.mass j * a j := by
      simp [Law.E, mul_ite]
    have e2 : p.E a * z = p.mass j * a j := by
      change p.E a * (p.mass j * a j / p.E a) = _
      exact mul_div_cancel₀ _ (p.pos ha).ne'
    rw [e1, ← e2]
    change p.E a * z + p.E (fun i => (1-a i) * z) = z
    rw [p.cong (g := fun i => z * (1-a i)) (fun _ => mul_comm _ _), p.scale, p.sub, p.const]
    ring

theorem joint (p : Law I) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (hu : ∀ i, a i ≤ 1) (n H : ℕ) (x : Fin H → I) :
    ((p.iid n).iid H).E (fun t => ∏ h, (answer p a ha hu (List.ofFn (t h))).mass (x h)) =
      ((p.tilt a ha).iid H).mass x := by
  rw [Law.iid, Law.pi_prod (fun _ : Fin H => p.iid n)
    (fun h xs => (answer p a ha hu (List.ofFn xs)).mass (x h)), Law.iid_mass]
  exact prod_congr rfl fun _ _ => one_output _ _ _ _ _ _

end Race

end Tile
end

/-! ## 6. Overflow, distinct requests and the union of races -/

open Finset Real
noncomputable section
namespace Tile

namespace Race
variable {I : Type} [Fintype I] [DecidableEq I]

def bit (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

def hit (G R : Finset I) : ℝ := if Disjoint G R then 0 else 1

theorem hit_nn (G R : Finset I) : 0 ≤ hit G R := by
  unfold hit
  split <;> norm_num

theorem recurrence (p : Law I) (B G : Finset I) (hd : Disjoint G B) (n : ℕ) :
    (p.iid (n+1)).E (fun x => hit G (requests B (List.ofFn x))) =
      p.E (bit G) + (1-p.E (bit B)-p.E (bit G)) *
        (p.iid n).E (fun x => hit G (requests B (List.ofFn x))) := by
  have h (i : I) (xs : List I) : hit G (requests B (i :: xs)) =
      bit G i + (1-bit B i-bit G i) * hit G (requests B xs) := by
    by_cases hB : i ∈ B
    · have hG : i ∉ G := fun h => disjoint_left.mp hd h hB
      simp [requests, hB, bit, hG, hit]
    · by_cases hG : i ∈ G <;>
        simp [requests, hB, bit, hG, hit, disjoint_insert_right]
  rw [step p n (fun xs => hit G (requests B xs))]
  simp only [h, Law.add, Law.const, Law.scale]
  rw [p.cong (f := fun i => (1-bit B i-bit G i) *
      (p.iid n).E (fun x => hit G (requests B (List.ofFn x))))
      (g := fun i => (p.iid n).E (fun x => hit G (requests B (List.ofFn x))) *
        (1-bit B i-bit G i)) (fun _ => mul_comm _ _),
    p.scale, p.sub, p.sub, p.const, mul_comm _ (1 - _ - _)]

theorem tape_price (p : Law I) (B G : Finset I) (hd : Disjoint G B)
    (hb : 0 < p.E (bit B)) (n : ℕ) :
    (p.iid n).E (fun x => hit G (requests B (List.ofFn x))) ≤
      p.E (bit G) / (p.E (bit B) + p.E (bit G)) + (1-p.E (bit B))^n := by
  let b := p.E (bit B)
  let g := p.E (bit G)
  have hg : 0 ≤ g := sum_nonneg fun i _ => mul_nonneg (p.nn i) (by
    unfold bit; split <;> norm_num)
  have ht : b + g ≤ 1 := by
    rw [show b+g = p.E (fun i => bit B i + bit G i) by rw [p.add]]
    refine (p.mono (g := fun _ => 1) fun i => ?_).trans (p.const _).le
    by_cases hi : i ∈ G
    · simp [bit, hi, disjoint_left.mp hd hi]
    · simp [bit, hi]; split <;> norm_num
  have hb' : 0 < b := hb
  have hs := add_pos_of_pos_of_nonneg hb' hg
  induction n with
  | zero =>
    have h1 : (p.iid 0).E (fun x => hit G (requests B (List.ofFn x))) ≤ 1 := by
      refine ((p.iid 0).mono (g := fun _ => 1) fun _ => ?_).trans ((p.iid 0).const _).le
      unfold hit
      split <;> norm_num
    rw [pow_zero]
    exact h1.trans (le_add_of_nonneg_left (div_nonneg hg hs.le))
  | succ n ih =>
    rw [recurrence p B G hd, pow_succ]
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih
      (show 0 ≤ 1-b-g by rw [sub_sub]; exact sub_nonneg.mpr ht)) g).trans ?_
    have he : (b+g)*(g/(b+g)) = g := mul_div_cancel₀ _ hs.ne'
    have hz : 0 ≤ 1-b := sub_nonneg.mpr ((le_add_of_nonneg_right hg).trans ht)
    change g + (1-b-g) * (g/(b+g) + (1-b)^n) ≤ g/(b+g) + (1-b)^n*(1-b)
    nlinarith only [he, mul_nonneg hg (pow_nonneg hz n)]

def batch {H n : ℕ} (B : Finset I) (t : Fin H → Fin n → I) :=
  univ.biUnion fun h => requests B (List.ofFn (t h))

theorem batch_price (p : Law I) (B G : Finset I) (hd : Disjoint G B)
    (hb : 0 < p.E (bit B)) (n H : ℕ) :
    ((p.iid n).iid H).E (fun t => hit G (batch B t)) ≤
      H * (p.E (bit G) / (p.E (bit B) + p.E (bit G)) + (1-p.E (bit B))^n) := by
  have h (t : Fin H → Fin n → I) : hit G (batch B t) ≤
      ∑ h, hit G (requests B (List.ofFn (t h))) := by
    by_cases h0 : Disjoint G (batch B t)
    · rw [hit, if_pos h0]
      exact sum_nonneg fun _ _ => hit_nn _ _
    rw [hit, if_neg h0]
    obtain ⟨i, hi, hm⟩ := not_disjoint_iff.mp h0
    obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hm
    refine le_trans ?_ (single_le_sum (fun k _ => hit_nn G
      (requests B (List.ofFn (t k)))) hj)
    rw [hit, if_neg (not_disjoint_iff.mpr ⟨i, hi, hj'⟩)]
  refine (((p.iid n).iid H).mono h).trans ?_
  rw [((p.iid n).iid H).sumE univ (fun (h : Fin H) (t : Fin H → Fin n → I) => hit G (requests B (List.ofFn (t h))))]
  have he (j : Fin H) := Law.marginal (fun _ : Fin H => p.iid n) j
    (fun x => hit G (requests B (List.ofFn x)))
  rw [Law.iid]
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (tape_price p B G hd hb n) (by positivity)

theorem finite_cap (p : Law I) (B : Finset I) (hb : 0 < p.E (bit B))
    {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, (1-p.E (bit B))^n < δ :=
  exists_pow_lt_of_lt_one hδ (by linarith)

end Race

end Tile
end

/-! ## 7. Fractional powers and page weights -/

open Finset Real
noncomputable section
namespace Tile

namespace Price
variable {I J : Type} [Fintype I] [Fintype J]

/-- The slack between these two public prices pays for exhausting a tape. -/
theorem gap {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    u/(b+u) < min 1 (u/b) := by
  exact lt_min ((div_lt_one (by positivity)).mpr (by linarith))
    (div_lt_div_of_pos_left hu hb (by linarith))

theorem unit_pow {a l : ℝ} (ha : 0 < a) (hu : a ≤ 1) (hl : l ≤ 1) :
    a ≤ a ^ l := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ha hu hl

theorem public_bound {b u w l : ℝ} (hb : 0 < b) (hu : 0 < u) (hw : 0 < w)
    (hl : 0 ≤ l) (hl' : l ≤ 1) :
    min 1 (u/b) ≤ (w/(b+w))^l * (1 + (u/w)^l) := by
  have hp := add_pos hb hw
  have ha := div_pos hw hp
  have hc := div_pos hu hp
  rw [mul_add, mul_one, ← Real.mul_rpow ha.le (div_pos hu hw).le,
    show w/(b+w) * (u/w) = u/(b+w) by field_simp; ring]
  have h1 := unit_pow ha ((div_le_one hp).mpr (by linarith)) hl'
  rcases le_total (u/(b+w)) 1 with h|h
  · refine le_trans ?_ (add_le_add h1 (unit_pow hc h hl'))
    rw [← add_div, le_div_iff hp, mul_add]
    have h2 := (le_div_iff hb).mp (min_le_right 1 (u/b))
    have h3 := mul_le_of_le_one_left hw.le (min_le_left 1 (u/b))
    linarith only [h2, h3]
  · have h2 := Real.rpow_le_rpow_of_exponent_le h hl
    rw [Real.rpow_zero] at h2
    exact (min_le_left _ _).trans (h2.trans (le_add_of_nonneg_left (ha.le.trans h1)))

theorem subadd (S : Finset I) (hs : S.Nonempty) (f : I → ℝ) (hf : ∀ i, 0 < f i)
    {l : ℝ} (hl : l ≤ 1) :
    (∑ i ∈ S, f i)^l ≤ ∑ i ∈ S, (f i)^l := by
  let z := ∑ i ∈ S, f i
  have hz : 0 < z := sum_pos (fun i _ => hf i) hs
  have h (i) (hi : i ∈ S) : f i / z ≤ (f i)^l / z^l := by
    rw [← Real.div_rpow (hf i).le hz.le]
    exact unit_pow (div_pos (hf i) hz) ((div_le_one hz).mpr
      (single_le_sum (f := f) (fun j _ => (hf j).le) hi)) hl
  have hh := sum_le_sum h
  rw [← sum_div, ← sum_div, div_self hz.ne'] at hh
  exact (one_le_div (Real.rpow_pos_of_pos hz _)).mp hh

theorem jensen_sum (S : Finset I) (hs : S.Nonempty) (f : I → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    ∑ i ∈ S, (f i)^l ≤ (S.card : ℝ)^(1-l) * (∑ i ∈ S, f i)^l := by
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hw : ∑ _i ∈ S, (S.card:ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_self hn.ne']
  have h := (Real.concaveOn_rpow hl hl').le_map_sum
    (fun _ _ => (inv_pos.mpr hn).le) hw (p := f) hf
  simp only [smul_eq_mul, ← mul_sum, ← div_eq_inv_mul] at h
  rw [← sum_div, ← sum_div, div_le_iff hn, Real.div_rpow (sum_nonneg hf) hn.le] at h
  refine h.trans_eq ?_
  rw [Real.rpow_sub hn, Real.rpow_one]
  ring

theorem factor (S : Finset I) (hs : S.Nonempty) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (q : Law J) (U : J → I → ℝ) (hu : ∀ j i, 0 < U j i)
    {l R : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hr : 0 ≤ R)
    (hm : ∀ i ∈ S, q.E (fun j => (U j i / w i)^l) ≤ R) :
    q.E (fun j => ((∑ i ∈ S, U j i) / ∑ i ∈ S, w i)^l) ≤
      (S.card:ℝ)^(1-l) * R := by
  let W := ∑ i ∈ S, w i
  have hp : 0 < W := sum_pos (fun i _ => hw i) hs
  have h (j : J) : ((∑ i ∈ S, U j i) / W)^l ≤
      ∑ i ∈ S, (w i / W)^l * (U j i / w i)^l := by
    rw [sum_div]
    refine (subadd S hs (fun i => U j i / W) (fun i => div_pos (hu j i) hp) hl').trans_eq ?_
    refine sum_congr rfl fun i _ => ?_
    rw [← Real.mul_rpow (div_pos (hw i) hp).le (div_pos (hu j i) (hw i)).le,
      show w i / W * (U j i / w i) = U j i / W by have := hw i; field_simp; ring]
  refine (q.mono h).trans ?_
  rw [q.sumE S (fun i j => (w i / W)^l * (U j i / w i)^l)]
  have hj := jensen_sum S hs (fun i => w i / W) (fun i _ => (div_pos (hw i) hp).le) hl hl'
  rw [← sum_div, div_self hp.ne', Real.one_rpow, mul_one] at hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj hr)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [q.scale]
  exact mul_le_mul_of_nonneg_left (hm i hi) (Real.rpow_nonneg (div_pos (hw i) hp).le _)

end Price

end Tile
end

/-! ## 8. Public choice of a common cap -/

open Finset Real
noncomputable section
namespace Tile

open Race
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq I]

def weights {w : I → ℝ} (hw : ∀ i, 0 < w i) : Law I :=
  Law.norm w (fun i => (hw i).le) (sum_pos (fun i _ => hw i) univ_nonempty)

theorem subset_mass {u : I → ℝ} (hu : ∀ i, 0 < u i) (S : Finset I) :
    (weights hu).E (bit S) = (∑ i ∈ S, u i) / ∑ i, u i := by
  simp [weights, Law.norm, Law.E, bit, mul_ite, ← sum_div, ← sum_filter]

theorem subset_pos {u : I → ℝ} (hu : ∀ i, 0 < u i) (S : Finset I) (hs : S.Nonempty) :
    0 < (weights hu).E (bit S) := by
  rw [subset_mass]
  exact div_pos (sum_pos (fun i _ => hu i) hs) (sum_pos (fun i _ => hu i) univ_nonempty)

/-- The same integer cap serves every nonempty page. Only proposal weights
and anchor membership occur in its specification. -/
def Pays (p : Law I) (B : Finset I) (n : ℕ) :=
  ∀ S : Finset I, S.Nonempty →
    p.E (bit S)/(p.E (bit B)+p.E (bit S)) + (1-p.E (bit B))^n ≤
      min 1 (p.E (bit S)/p.E (bit B))

theorem cap_exists {u : I → ℝ} (hu : ∀ i, 0 < u i)
    (B : Finset I) (hb : B.Nonempty) : ∃ n, Pays (weights hu) B n := by
  let p := weights hu
  let d := fun S => min 1 (p.E (bit S)/p.E (bit B)) -
    p.E (bit S)/(p.E (bit B)+p.E (bit S))
  let family := (univ : Finset (Finset I)).filter Finset.Nonempty
  obtain ⟨T, ht, hmin⟩ := exists_min_image family d
    ⟨B, mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  have hp := subset_pos hu B hb
  have hd : 0 < d T := sub_pos.mpr (Price.gap hp (subset_pos hu T (mem_filter.mp ht).2))
  obtain ⟨n, hn⟩ := finite_cap p B hp hd
  refine ⟨n, fun S hs => ?_⟩
  rw [add_comm, ← le_sub_iff_add_le]
  exact hn.le.trans (hmin S (mem_filter.mpr ⟨mem_univ _, hs⟩))

def cap {u : I → ℝ} (hu : ∀ i, 0 < u i)
    (B : Finset I) (hb : B.Nonempty) := (cap_exists hu B hb).choose

def readProb {u : I → ℝ} (hu : ∀ i, 0 < u i)
    (B : Finset I) (hb : B.Nonempty) (H : ℕ) (S : Finset I) :=
  (((weights hu).iid (cap hu B hb)).iid H).E (fun t => hit S (batch B t))

theorem page_bound (B S : Finset I) (hb : B.Nonempty) (hs : S.Nonempty)
    (hd : Disjoint S B) (H : ℕ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (q : Law J) (U : J → I → ℝ) (hu : ∀ j i, 0 < U j i)
    (anch : ∀ j i, i ∈ B → U j i = w i)
    {l R : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hr : 0 ≤ R)
    (hm : ∀ i ∈ S, q.E (fun j => (U j i / w i)^l) ≤ R) :
    q.E (fun j => readProb (hu j) B hb H S) ≤
      H * (((∑ i ∈ S, w i)/((∑ i ∈ B, w i)+(∑ i ∈ S, w i)))^l *
        (1 + (S.card:ℝ)^(1-l)*R)) := by
  let W := ∑ i ∈ S, w i
  let A := ∑ i ∈ B, w i
  have hw' : 0 < W := sum_pos (fun i _ => hw i) hs
  have ha : 0 < A := sum_pos (fun i _ => hw i) hb
  have h (j) : readProb (hu j) B hb H S ≤
      H * ((W/(A+W))^l * (1 + ((∑ i ∈ S, U j i)/W)^l)) := by
    refine (batch_price (weights (hu j)) B S hd (subset_pos (hu j) B hb)
      (cap (hu j) B hb) H).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine ((cap_exists (hu j) B hb).choose_spec S hs).trans ?_
    rw [subset_mass, subset_mass, div_div_div_cancel_right _
      (sum_pos (fun i _ => hu j i) univ_nonempty).ne', sum_congr (s₁ := B) rfl (anch j)]
    exact Price.public_bound ha (sum_pos (fun i _ => hu j i) hs) hw' hl hl'
  refine (q.mono h).trans ?_
  rw [q.scale, q.scale, q.add, q.const]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (Price.factor S hs w hw q U hu hl hl' hr hm) _)
    (Real.rpow_nonneg (div_nonneg hw'.le (add_pos ha hw').le) _)) (by positivity)

theorem same_tilt {u w : I → ℝ} (hu : ∀ i, 0 < u i) (hw : ∀ i, 0 < w i)
    {a D : I → ℝ} (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < D i)
    (h : ∀ i, u i * a i = w i * D i) :
    (weights hu).tilt a ha = (weights hw).tilt D hd := by
  have hz (w f : I → ℝ) (hw : ∀ i, 0 < w i) (hf : ∀ i, 0 < f i) (i : I) :
      ((weights hw).tilt f hf).mass i = (w i * f i) / ∑ k, w k * f k := by
    have hp := sum_pos (s := univ) (fun i _ => hw i) univ_nonempty
    simp only [Law.tilt, weights, Law.norm, div_mul_eq_mul_div, ← sum_div]
    rw [div_div_div_cancel_right _ hp.ne']
  have he : ((weights hu).tilt a ha).mass = ((weights hw).tilt D hd).mass := by
    funext i
    rw [hz u a hu ha, hz w D hw hd, h i, sum_congr rfl (fun i _ => h i)]
  generalize (weights hu).tilt a ha = p at *
  generalize (weights hw).tilt D hd = q at *
  cases p
  cases q
  simp_all only [Law.mk.injEq]

end Tile
end

/-! ## 9. Uniform anchors without a symmetry assumption on weights -/

open Finset Real
noncomputable section
namespace Tile

namespace Anchor
variable {G : Type} [Fintype G] [DecidableEq G]

def sets (G : Type) [Fintype G] (k : ℕ) := powersetCard k (univ : Finset G)

theorem point (k : ℕ) (f : Finset G → G → ℝ) :
    ∑ B ∈ sets G k, ∑ g ∈ univ \ B, f (insert g B) g =
      ∑ T ∈ sets G (k+1), ∑ g ∈ T, f T g := by
  rw [sum_sigma' (σ := fun _ => G), sum_sigma' (σ := fun _ => G)]
  refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩)
    (fun y _ => ⟨y.1.erase y.2, y.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨B, g⟩ hx
    simp only [sets, mem_sigma, mem_powersetCard, subset_univ, mem_sdiff,
      mem_univ, true_and] at hx
    simp [sets, hx.2, hx.1]
  · rintro ⟨T, g⟩ hy
    simp only [sets, mem_sigma, mem_powersetCard, subset_univ, true_and] at hy
    simp [sets, card_erase_of_mem hy.2, hy.1]
  · rintro ⟨B, g⟩ hx
    have h : g ∉ B := (mem_sdiff.mp (mem_sigma.mp hx).2).2
    simp [h]
  · rintro ⟨T, g⟩ hy
    have h : g ∈ T := (mem_sigma.mp hy).2
    simp [insert_erase h]

def share (W : G → ℝ) (B : Finset G) (g : G) :=
  W g / ((∑ j ∈ B, W j) + W g)

theorem total (k : ℕ) (W : G → ℝ) (hw : ∀ g, 0 < W g) :
    ∑ B ∈ sets G k, ∑ g ∈ univ \ B, share W B g =
      ∑ B ∈ sets G k, ∑ _g ∈ univ \ B, 1 / ((k:ℝ)+1) := by
  let f := fun T g => W g / ∑ j ∈ T, W j
  have h : ∑ B ∈ sets G k, ∑ g ∈ univ \ B, share W B g =
      ∑ B ∈ sets G k, ∑ g ∈ univ \ B, f (insert g B) g := by
    refine sum_congr rfl fun B _ => sum_congr rfl fun g hg => ?_
    dsimp [share, f]
    rw [sum_insert (mem_sdiff.mp hg).2, add_comm]
  rw [h, point, point k (fun _ _ => 1 / ((k:ℝ)+1))]
  refine sum_congr rfl fun T ht => ?_
  have hc := (mem_powersetCard.mp ht).2
  have hp : 0 < ∑ j ∈ T, W j := sum_pos (fun j _ => hw j)
    (card_pos.mp (by rw [hc]; exact Nat.succ_pos _))
  dsimp [f]
  rw [← sum_div, div_self hp.ne', sum_const, hc, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_div_cancel₀ _ (by positivity)]

theorem price {k : ℕ} (hk : k < Fintype.card G) (W : G → ℝ) (hw : ∀ g, 0 < W g)
    {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    ∑ B ∈ sets G k, ∑ g ∈ univ \ B, (share W B g)^l ≤
      ((sets G k).card:ℝ) * (Fintype.card G:ℝ) / ((k:ℝ)+1)^l := by
  let S : Finset (Σ _ : Finset G, G) := (sets G k).sigma (fun B => univ \ B)
  let f := fun x : (Σ _ : Finset G, G) => share W x.1 x.2
  have hcard : (S.card:ℝ) = ((sets G k).card:ℝ) * ((Fintype.card G:ℝ) - k) := by
    have h (B : Finset G) (hb : B ∈ sets G k) :
        (univ \ B).card = Fintype.card G - k := by
      rw [card_sdiff (subset_univ B), card_univ, (mem_powersetCard.mp hb).2]
    have hh : S.card = (sets G k).card * (Fintype.card G - k) := by
      dsimp [S]
      rw [card_sigma, sum_congr rfl h, sum_const, smul_eq_mul]
    rw [hh, Nat.cast_mul, Nat.cast_sub hk.le]
  have hp : 0 < ((sets G k).card:ℝ) := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by rw [card_univ]; exact hk.le))
  have hn : 0 < (S.card:ℝ) := by
    rw [hcard]
    exact mul_pos hp (sub_pos.mpr (by exact_mod_cast hk))
  have hs : S.Nonempty := card_pos.mp (by exact_mod_cast hn)
  have ht : ∑ x ∈ S, f x = (S.card:ℝ) / ((k:ℝ)+1) := by
    have h := total k W hw
    rw [sum_sigma' (σ := fun _ => G), sum_sigma' (σ := fun _ => G), sum_const,
      nsmul_eq_mul, mul_one_div] at h
    exact h
  have hf (x) (_ : x ∈ S) : 0 ≤ f x := div_nonneg (hw _).le
    (add_nonneg (sum_nonneg fun i _ => (hw i).le) (hw _).le)
  rw [sum_sigma' (σ := fun _ => G)]
  refine (Price.jensen_sum S hs f hf hl hl').trans ?_
  rw [ht, Real.div_rpow hn.le (by positivity), ← mul_div_assoc, ← Real.rpow_add hn,
    sub_add_cancel, Real.rpow_one, hcard]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp.le) (by positivity)

end Anchor

end Tile
end

/-! ## 10. Exact output of a shared-plan sampler -/

open Finset Real
noncomputable section
namespace Tile

open Race

/-- A plan may correlate errors arbitrarily. The always known rows include
every anchor. The noise is an analysis variable, not a public input. -/
structure Scheme (I J : Type) [Fintype I] [Fintype J] (H : ℕ) (v e : ℝ) where
  w : I → ℝ
  hw : ∀ i, 0 < w i
  B : Finset I
  hb : B.Nonempty
  q : Law J
  N : J → I → ℝ
  zero : ∀ j i, i ∈ B → N j i = 0
  mg : ∀ i t, q.E (fun j => exp (t * N j i)) ≤ exp (t^2*v/2)

namespace Scheme
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq I]
  {H : ℕ} {v e : ℝ} (s : Scheme I J H v e)

def U (j : J) (i : I) :=
  if i ∈ s.B then s.w i else s.w i * exp (s.N j i + beta H v e)

theorem up (j : J) (i : I) : 0 < s.U j i := by
  unfold U
  split
  · exact s.hw i
  · exact mul_pos (s.hw i) (exp_pos _)

def accept (j : J) (i : I) := min (s.w i) (s.U j i) / s.U j i

theorem ap (j : J) (i : I) : 0 < s.accept j i :=
  div_pos (lt_min (s.hw i) (s.up j i)) (s.up j i)

theorem au (j : J) (i : I) : s.accept j i ≤ 1 :=
  (div_le_one (s.up j i)).mpr (min_le_right _ _)

theorem fixed (j : J) (i : I) (hi : i ∈ s.B) : s.accept j i = 1 := by
  simp [accept, U, hi, (s.hw i).ne']

theorem beta_nn (hh : 1 ≤ H) (hv : 0 < v) (he : 0 < e) (he' : e ≤ 1) :
    0 ≤ beta H v e := by
  have ht := Real.log_nonneg ((one_le_div he).mpr he')
  unfold beta
  positivity

theorem thinning (hb : 0 ≤ beta H v e) (j : J) :
    (weights (s.up j)).tilt (s.accept j) (s.ap j) =
      (weights s.hw).tilt (fun i => clip (beta H v e) (s.N j i))
        (fun _ => clip_pos _ _) := by
  apply same_tilt
  intro i
  rw [accept, mul_div_cancel₀ _ (s.up j i).ne']
  by_cases hi : i ∈ s.B
  · simp [U, hi, clip, s.zero j i hi, min_eq_left (Real.one_le_exp hb)]
  · rw [U, if_neg hi, clip, mul_min_of_nonneg _ _ (s.hw i).le, mul_one]

def fast (j : J) :=
  ((weights (s.up j)).iid (cap (s.up j) s.B s.hb)).iid H

def draw (j : J) (t : Fin H → Fin (cap (s.up j) s.B s.hb) → I) (x : Fin H → I) :=
  ∏ h, (answer (weights (s.up j)) (s.accept j) (s.ap j) (s.au j)
    (List.ofFn (t h))).mass (x h)

def clipped :=
  s.q.mix fun j => ((weights s.hw).tilt
    (fun i => clip (beta H v e) (s.N j i)) (fun _ => clip_pos _ _)).iid H

theorem fast_mass (hb : 0 ≤ beta H v e) (x : Fin H → I) :
    s.q.E (fun j => (s.fast j).E (fun t => s.draw j t x)) = s.clipped.mass x := by
  apply s.q.cong
  intro j
  exact (joint (weights (s.up j)) (s.accept j) (s.ap j) (s.au j) _ H x).trans
    (by rw [s.thinning hb j])

/-- Correction is a normalized law on ordered tuples. The slow branch can
compute it by finite enumeration after reading all addresses. -/
theorem exact_output (hh : 1 ≤ H) (hv : 0 < v) (he : 0 < e) (he' : e ≤ 1) :
    ∃ slow : Law (Fin H → I), ∀ x,
      1/(1+e) * s.q.E (fun j => (s.fast j).E (fun t => s.draw j t x)) +
        e/(1+e) * slow.mass x = ((weights s.hw).iid H).mass x := by
  have mg (i : I) := s.mg i (-(H:ℝ))
  simp only [neg_sq] at mg
  have hq : ∀ x, s.clipped.mass x ≤ (1+e) * ((weights s.hw).iid H).mass x :=
    averaged_bound hh he (weights s.hw) s.q s.N mg
  refine ⟨Law.repair _ _ he hq, fun x => ?_⟩
  rw [s.fast_mass (beta_nn hh hv he he') x]
  exact Law.exact_repair _ _ he hq x

def price (S : Finset I) := s.q.E fun j => readProb (s.up j) s.B s.hb H S

theorem quote (S : Finset I) (hs : S.Nonempty) (hd : Disjoint S s.B)
    {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    s.price S ≤ H * (((∑ i ∈ S, s.w i)/((∑ i ∈ s.B, s.w i)+(∑ i ∈ S, s.w i)))^l *
      (1 + (S.card:ℝ)^(1-l) * exp (l*beta H v e + l^2*v/2))) := by
  apply page_bound s.B S s.hb hs hd H s.w s.hw s.q s.U s.up
    (fun j i hi => if_pos hi) hl hl' (exp_pos _).le
  intro i hi
  have hi' := disjoint_left.mp hd hi
  have h (j) : (s.U j i / s.w i)^l = exp (l*beta H v e) * exp (l*s.N j i) := by
    rw [U, if_neg hi', mul_div_cancel_left₀ _ (s.hw i).ne', ← exp_mul, ← exp_add]
    ring_nf
  rw [s.q.cong h, s.q.scale, exp_add]
  exact mul_le_mul_of_nonneg_left (s.mg i l) (exp_pos _).le

end Scheme

end Tile
end

/-! ## 11. Physical table, tapes and address sets -/

open Finset Real
noncomputable section
namespace Tile

open Race

structure Table (G R C : Type) where
  offset : G × R → ℝ
  u : G → C → ℝ
  x : G × R → C → ℝ
  nn : ∀ g c, 0 ≤ u g c
  enclosure : ∀ i c, |x i c| ≤ u i.1 c

namespace Table
variable {G R C : Type} [Fintype G] [Fintype R] [Fintype C]
    [DecidableEq G] [DecidableEq R] [DecidableEq C]
    [Nonempty G] [Nonempty R] [Nonempty C]
    (T : Table G R C) (B : Finset G) {v : ℝ}

def rows (R : Type) [Fintype R] (B : Finset G) : Finset (G × R) := B ×ˢ univ
def page (R : Type) [Fintype R] (g : G) := rows R {g}

theorem rows_ne (R : Type) [Fintype R] [Nonempty R] (h : B.Nonempty) :
    (rows R B).Nonempty := h.product univ_nonempty

theorem page_ne (R : Type) [Fintype R] [Nonempty R] (g : G) :
    (page R g).Nonempty := rows_ne _ _ (singleton_nonempty _)

theorem outside (R : Type) [Fintype R] {g : G} (h : g ∈ univ \ B) :
    Disjoint (page R g) (rows R B) := by
  rw [disjoint_left]
  rintro ⟨a,r⟩
  simp [page, rows]
  exact fun ha => ha ▸ (mem_sdiff.mp h).2

def w (i : G × R) := exp (T.offset i + ∑ j, T.x i j)
theorem wp (i : G × R) : 0 < T.w i := exp_pos _

def W (g : G) := ∑ i ∈ page R g, T.w i
theorem Wp (g : G) : 0 < T.W g := sum_pos (fun i _ => T.wp i) (page_ne R g)

theorem anchors : ∑ i ∈ rows R B, T.w i = ∑ g ∈ B, T.W g := by
  simp [rows, W, page, sum_product]

abbrev Tape (v : ℝ) := ∀ g, Fin (Probe.count (T.u g) v) → C

def plans (v : ℝ) : Law (T.Tape v) :=
  Law.pi fun g => (Probe.col (T.nn g)).iid (Probe.count (T.u g) v)

def err (t : T.Tape v) (i : G × R) :=
  if i.1 ∈ B then 0
  else Probe.estimate (T.u i.1) (T.x i) v (t i.1) - (∑ j, T.x i j)

theorem moments (hv : 0 < v) (i : G × R) (a : ℝ) :
    (T.plans v).E (fun t => exp (a * T.err B t i)) ≤ exp (a^2*v/2) := by
  by_cases hi : i.1 ∈ B
  · simp only [err, if_pos hi, mul_zero, exp_zero, Law.const]
    exact Real.one_le_exp (by positivity)
  · simp only [err, if_neg hi]
    rw [plans, Law.marginal (fun g => (Probe.col (T.nn g)).iid (Probe.count (T.u g) v))
      i.1 (fun t => exp (a * (Probe.estimate (T.u i.1) (T.x i) v t - ∑ j, T.x i j)))]
    exact Probe.noise (T.nn i.1) (T.x i) (T.enclosure i) hv a

def sampler (h : B.Nonempty) (vpos : 0 < v) (e : ℝ) (H : ℕ) :
    Scheme (G × R) (T.Tape v) H v e where
  w := T.w
  hw := T.wp
  B := rows R B
  hb := rows_ne B R h
  q := T.plans v
  N := T.err B
  zero := fun _ _ hi => if_pos (mem_product.mp hi).1
  mg := T.moments B vpos

def first (t : T.Tape v) :=
  (B ×ˢ (univ : Finset C)) ∪ univ.biUnion fun g =>
    univ.image fun l => (g, t g l)

def second (C : Type) [Fintype C] (r : Finset (G × R)) :=
  ((univ \ B).filter fun g => ¬ Disjoint (page R g) r) ×ˢ (univ : Finset C)

theorem visible (t : T.Tape v) (i : G × R) (c : C) (hi : i ∈ rows R B) :
    (i.1,c) ∈ T.first B t := mem_union_left _ (mem_product.mpr
      ⟨(mem_product.mp hi).1, mem_univ _⟩)

theorem lookup (r : Finset (G × R)) (i : G × R) (c : C)
    (hr : i ∈ r) (hi : i ∉ rows R B) : (i.1,c) ∈ second B C r := by
  have hg : i.1 ∉ B := fun h => hi (mem_product.mpr ⟨h, mem_univ _⟩)
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hg⟩,
    not_disjoint_iff.mpr ⟨i, mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩, hr⟩⟩,
    mem_univ _⟩

/- Explicit public formula for the proposal weights. -/
theorem plan_formula (hb : B.Nonempty) (hv : 0 < v) (e : ℝ) (H : ℕ) (t : T.Tape v) (i : G × R) :
    (T.sampler B hb hv e H).U t i =
    if i.1 ∈ B then T.w i
    else exp (T.offset i + Probe.estimate (T.u i.1) (T.x i) v (t i.1) + beta H v e) := by
  by_cases hi : i.1 ∈ B
  · simp [Scheme.U, sampler, rows, hi]
  · simp [Scheme.U, sampler, rows, hi, w, err, ← exp_add]
    ring_nf

theorem probed (t : T.Tape v) (g : G) (l : Fin (Probe.count (T.u g) v)) :
    (g, t g l) ∈ T.first B t :=
  mem_union_right _ (mem_biUnion.mpr ⟨g, mem_univ _, mem_image_of_mem _ (mem_univ l)⟩)

def probes (v : ℝ) := ∑ g, (Probe.count (T.u g) v:ℝ)

theorem address_price (t : T.Tape v) (r : Finset (G × R)) :
    ((T.first B t ∪ second B C r).card:ℝ) ≤
      T.probes v + B.card * (Fintype.card C:ℝ) +
      (Fintype.card C:ℝ) * ∑ g ∈ univ \ B, hit (page R g) r := by
  have hf : (T.first B t).card ≤ B.card * Fintype.card C +
      ∑ g, Probe.count (T.u g) v := by
    unfold first
    refine (card_union_le _ _).trans (Nat.add_le_add (by rw [card_product, card_univ]) ?_)
    refine card_biUnion_le.trans (sum_le_sum fun g _ => ?_)
    exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  have hs : ((second B C r).card:ℝ) =
      (Fintype.card C:ℝ) * ∑ g ∈ univ \ B, hit (page R g) r := by
    rw [second, card_product, card_univ, Nat.cast_mul, mul_comm]
    congr 1
    rw [← sum_boole]
    simp [hit, ite_not]
  have h := (card_union_le (T.first B t) (second B C r)).trans (Nat.add_le_add_right hf _)
  apply Nat.cast_le (α := ℝ) |>.mpr at h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, hs] at h
  rw [add_comm (T.probes v)]
  exact h

end Table

end Tile
end

/-! ## 12. Expected distinct reads -/

open Finset Real
noncomputable section
namespace Tile

open Race
namespace Table
variable {G R C : Type} [Fintype G] [Fintype R] [Fintype C]
    [DecidableEq G] [DecidableEq R] [DecidableEq C]
    [Nonempty G] [Nonempty R] [Nonempty C]
    (T : Table G R C) (B : Finset G) {v : ℝ}

def fastCost (h : B.Nonempty) (hv : 0 < v) (e : ℝ) (H : ℕ) : ℝ :=
  let s := T.sampler B h hv e H
  s.q.E fun j => (s.fast j).E fun t =>
    ((T.first B j ∪ second B C (batch (rows R B) t)).card:ℝ)

def conditionalCost (hv : 0 < v) (e : ℝ) (H : ℕ) :=
  if h : B.Nonempty then
    1/(1+e) * T.fastCost B h hv e H + e/(1+e) * (Fintype.card G * (Fintype.card C:ℝ))
  else Fintype.card G * (Fintype.card C:ℝ)

def cost (hv : 0 < v) (e : ℝ) (H k : ℕ) :=
  (∑ A ∈ Anchor.sets G k, T.conditionalCost A hv e H) / (Anchor.sets G k).card

def raceFactor (H s : ℕ) (l v e : ℝ) :=
  (H:ℝ) * (1 + (s:ℝ)^(1-l) * exp (l*beta H v e + l^2*v/2))

theorem fast_price (hb : B.Nonempty) (hv : 0 < v) (e : ℝ) (H : ℕ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    T.fastCost B hb hv e H ≤
      T.probes v + B.card * (Fintype.card C:ℝ) +
      Fintype.card C * (raceFactor H (Fintype.card R) l v e *
        ∑ g ∈ univ \ B, (Anchor.share T.W B g)^l) := by
  let s := T.sampler B hb hv e H
  let d := (Fintype.card C:ℝ)
  let c := T.probes v + B.card * d
  have h (j : T.Tape v) :
      (s.fast j).E (fun t => ((T.first B j ∪ second B C (batch (rows R B) t)).card:ℝ)) ≤
        c + d * ∑ g ∈ univ \ B, readProb (s.up j) s.B s.hb H (page R g) := by
    refine ((s.fast j).mono (fun t => T.address_price B j (batch (rows R B) t))).trans_eq ?_
    rw [Law.add, Law.const, Law.scale, (s.fast j).sumE (univ \ B)
      (fun g t => hit (page R g) (batch (rows R B) t))]
    rfl
  refine (s.q.mono h).trans ?_
  rw [Law.add, Law.const, Law.scale, s.q.sumE (univ \ B)
    (fun g j => readProb (s.up j) s.B s.hb H (page R g))]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (Fintype.card C))
  rw [mul_sum]
  apply sum_le_sum
  intro g hg
  have hh := s.quote (page R g) (page_ne R g) (outside B R hg) hl hl'
  have hc : (page R g).card = Fintype.card R := by
    simp [page, rows, card_product]
  rw [hc] at hh
  refine hh.trans_eq ?_
  dsimp only [s, sampler, raceFactor, Anchor.share, W]
  rw [T.anchors B]
  simp only [W]
  ring

theorem cap_price (hv : 0 < v) {e : ℝ} (he : 0 < e) (H : ℕ) :
    T.conditionalCost B hv e H ≤ Fintype.card G * (Fintype.card C:ℝ) := by
  unfold conditionalCost
  split
  · rename_i h
    let s := T.sampler B h hv e H
    let z := Fintype.card G * (Fintype.card C:ℝ)
    have hf : T.fastCost B h hv e H ≤ z := by
      refine (s.q.mono (g := fun _ => z) fun j => ?_).trans (s.q.const _).le
      refine ((s.fast j).mono (g := fun _ => z) fun t => ?_).trans ((s.fast j).const _).le
      dsimp only [z]
      rw [← Nat.cast_mul, ← Fintype.card_prod]
      exact_mod_cast Finset.card_le_univ _
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hf (by positivity)) _).trans_eq ?_
    rw [← add_mul, ← add_div, div_self (by positivity), one_mul]
  · exact le_rfl

def rhs (P d k : ℕ) (e probe race l : ℝ) :=
  probe + (P:ℝ)*d * ((k:ℝ)/P + e/(1+e) + race/((k:ℝ)+1)^l)

/-- Finite worst-table upper bound. The cost on the left is the uniform
anchor average of the expected cardinality of the union of both batches. -/
theorem finite_upper (hv : 0 < v) {e : ℝ} (he : 0 < e) (H : ℕ)
    {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) {k : ℕ} (hk : 0 < k) (hk' : k < Fintype.card G) :
    T.cost hv e H k ≤ min (Fintype.card G * (Fintype.card C:ℝ))
      (rhs (Fintype.card G) (Fintype.card C) k e (T.probes v)
        (raceFactor H (Fintype.card R) l v e) l) := by
  let A := Anchor.sets G k
  let P := (Fintype.card G:ℝ)
  let d := (Fintype.card C:ℝ)
  let r := raceFactor H (Fintype.card R) l v e
  let c := T.probes v + k*d + e/(1+e)*(P*d)
  have hp : 0 < P := by dsimp only [P]; exact_mod_cast Fintype.card_pos (α := G)
  have hr : 0 ≤ r := by dsimp [r, raceFactor]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have ha : 0 < (A.card:ℝ) := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by rw [card_univ]; exact hk'.le))
  unfold cost
  apply le_min
  · rw [div_le_iff ha]
    refine (sum_le_sum (s := A) fun B _ => T.cap_price B hv he H).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [div_le_iff ha]

  have h (B : Finset G) (hB : B ∈ A) :
      T.conditionalCost B hv e H ≤
        c + d*r*(∑ g ∈ univ \ B, (Anchor.share T.W B g)^l) := by
    have hc : B.card = k := (mem_powersetCard.mp hB).2
    have hb : B.Nonempty := card_pos.mp (hc.symm ▸ hk)
    have hf := T.fast_price B hb hv e H hl hl'
    rw [hc] at hf
    have hn : 0 ≤ T.fastCost B hb hv e H := by
      dsimp only [fastCost, Law.E]
      exact sum_nonneg fun j _ => mul_nonneg (Law.nn _ _) (sum_nonneg fun t _ =>
        mul_nonneg (Law.nn _ _) (Nat.cast_nonneg _))
    rw [conditionalCost, dif_pos hb]
    have h1 : 1/(1+e) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    refine (add_le_add_right ((mul_le_of_le_one_left hn h1).trans hf) _).trans_eq ?_
    dsimp only [c, d, P, r]
    ring
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (Anchor.price hk' T.W T.Wp hl hl')
    (mul_nonneg hd hr)) _).trans_eq ?_
  change (A.card:ℝ)*c + d*r*((A.card:ℝ)*P/((k:ℝ)+1)^l) =
    (T.probes v + P*d*((k:ℝ)/P + e/(1+e) + r/((k:ℝ)+1)^l))*A.card
  dsimp only [c]
  field_simp
  ring

end Table

end Tile
end

/-! ## 13. Two-round legality and finite theorem -/

open Finset Real
noncomputable section
namespace Tile

open Race
namespace Table
variable {G R C : Type} [Fintype G] [Fintype R] [Fintype C]
    [DecidableEq G] [DecidableEq R] [DecidableEq C]
    [Nonempty G] [Nonempty R] [Nonempty C]
    (T : Table G R C) (B : Finset G) {v : ℝ}

/-- No dependence of the proposal weights on unobserved replies. The public
tape law uses the radii, fixed across the two completions. -/
theorem observable (hb : B.Nonempty) (hv : 0 < v) (e : ℝ) (H : ℕ)
    (x : G × R → C → ℝ) (hx : ∀ i j, |x i j| ≤ T.u i.1 j)
    (t : T.Tape v) (same : ∀ i j, (i.1,j) ∈ T.first B t → T.x i j = x i j) :
    (T.sampler B hb hv e H).U t =
      (({T with x := x, enclosure := hx}).sampler B hb hv e H).U t := by
  funext i
  rw [plan_formula, plan_formula]
  split
  · rename_i hi
    have h : T.x i = x i := funext fun j =>
      same i j (T.visible B t i j (mem_product.mpr ⟨hi, mem_univ _⟩))
    simp [w, h]
  · have h : Probe.estimate (T.u i.1) (T.x i) v (t i.1) =
        Probe.estimate (T.u i.1) (x i) v (t i.1) := by
      apply Probe.local_estimate
      intro j hj
      obtain ⟨l, _, rfl⟩ := mem_image.mp hj
      exact same i _ (T.probed B t i.1 l)
    simp only [h]

/-- The physical second batch supplies every non-anchor acceptance ratio
that a tape can use, even on the empty-suffix fallback. -/
theorem batch_local (hb : B.Nonempty) (hv : 0 < v) (e : ℝ) (H : ℕ)
    (j : T.Tape v) (n : ℕ) (t : Fin H → Fin n → G × R)
    (x : G × R → C → ℝ)
    (same : ∀ i c, (i.1,c) ∈ T.first B j ∪ second B C (batch (rows R B) t) →
      T.x i c = x i c)
    (z : Fin H → G × R) :
    let s := T.sampler B hb hv e H
    let p := weights (s.up j)
    let a := fun i => min (exp (T.offset i + ∑ c, x i c)) (s.U j i) / s.U j i
    ∀ (ha : ∀ i, 0 < a i) (hu : ∀ i, a i ≤ 1),
    (∏ h, (answer p (s.accept j) (s.ap j) (s.au j) (List.ofFn (t h))).mass (z h)) =
    (∏ h, (answer p a ha hu (List.ofFn (t h))).mass (z h)) := by
  intro s p a ha hu
  have ht (i : G × R) (h : ∀ c, (i.1,c) ∈
      T.first B j ∪ second B C (batch (rows R B) t)) : s.accept j i = a i := by
    have he : T.x i = x i := funext fun c => same i c (h c)
    change min (T.w i) _ / _ = _
    rw [w, he]
  have hf (i : G × R) (hi : i ∈ rows R B) : s.accept j i = 1 ∧ a i = 1 := by
    have he := ht i fun c => mem_union_left _ (T.visible B j i c hi)
    exact ⟨s.fixed j i hi, he.symm.trans (s.fixed j i hi)⟩
  refine prod_congr rfl fun h _ => local_answer p _ _ _ _ ha hu _ hf _ ?_ (z h)
  intro i hi
  by_cases hB : i ∈ rows R B
  · exact (hf i hB).1.trans (hf i hB).2.symm
  exact ht i fun c => mem_union_right _ (lookup B (batch (rows R B) t) i c
    (mem_biUnion.mpr ⟨h, mem_univ _, hi⟩) hB)

theorem two_round (hv : 0 < v) {e : ℝ} (he : 0 < e) (he' : e ≤ 1)
    {H : ℕ} (hh : 1 ≤ H) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    {k : ℕ} (hk : 0 < k) (hk' : k < Fintype.card G) :
    (∀ A ∈ Anchor.sets G k, ∀ h : A.Nonempty,
      let s := T.sampler A h hv e H
      ∃ slow : Law (Fin H → G × R), ∀ x,
        1/(1+e) * s.q.E (fun j => (s.fast j).E (fun t => s.draw j t x)) +
          e/(1+e) * slow.mass x = ((weights T.wp).iid H).mass x) ∧
    T.cost hv e H k ≤ min (Fintype.card G * (Fintype.card C:ℝ))
      (rhs (Fintype.card G) (Fintype.card C) k e (T.probes v)
        (raceFactor H (Fintype.card R) l v e) l) :=
  ⟨fun A _ h => (T.sampler A h hv e H).exact_output hh hv he he',
    T.finite_upper hv he H hl hl' hk hk'⟩

end Table

end Tile
end

/-! ## 14. Uniform optimization over varying widths -/

open Finset Real
noncomputable section
namespace Tile

namespace Dual
/-! A square completion for both optimizations. The scalar H is real here.
No statistical testing premise is encoded by these algebraic results. -/

def width (H r : ℝ) := min r (1/(H+1))
def root (H x : ℝ) := (√(H+(H+1)*x)+√x)/(1+x)
def constant (H r : ℝ) := (root H (width H r))^2/2
def margin (H r c l : ℝ) := l*(1+r)-r - l*(H+l)/(2*c)

theorem formula (H r : ℝ) :
    constant H r = (√(H+(H+1)*width H r)+√(width H r))^2 /
      (2*(1+width H r)^2) := by
  rw [constant, root, div_pow, div_div, mul_comm _ (2:ℝ)]

structure Opt (H r q z : ℝ) : Prop where
  pos : 0 < q
  nn : 0 ≤ z
  fits : z^2 ≤ r
  eqn : q^2*(1+z^2) = H + 2*q*z
  unit : q*z ≤ 1
  edge : q*z = 1 ∨ z^2 = r

theorem optimum {H r : ℝ} (hh : 1 ≤ H) (hr : 0 ≤ r) :
    Opt H r (root H (width H r)) (√(width H r)) := by
  let x := width H r
  have hx : 0 ≤ x := le_min hr (by positivity)
  have hu : x*(H+1) ≤ 1 := (le_div_iff (by positivity)).mp (min_le_right _ _)
  let z := √x
  let b := √(H+(H+1)*x)
  have hz : 0 ≤ z := sqrt_nonneg _
  have hb : 0 < b := sqrt_pos.mpr (by positivity)
  have ez : z^2 = x := Real.sq_sqrt hx
  have eb : b^2 = H+(H+1)*x := Real.sq_sqrt (by positivity)
  have hp : 0 < 1+x := by positivity
  have h1 : (b*z)^2 = x*(H+(H+1)*x) := by rw [mul_pow, ez, eb, mul_comm]
  have h2 : b*z ≤ 1 := by
    have h3 : x*(H+(H+1)*x) ≤ 1 :=
      calc
        _ ≤ x*(H+1) := mul_le_mul_of_nonneg_left (by linarith) hx
        _ ≤ 1 := hu
    nlinarith only [h1, h3]

  change Opt H r ((b+z)/(1+x)) z
  refine ⟨by positivity, hz, ez.le.trans (min_le_left _ _), ?_, ?_, ?_⟩
  · rw [ez, div_pow, sq (1+x), ← div_div, div_mul_cancel₀ _ hp.ne']
    field_simp
    nlinarith only [eb, ez]
  · rw [div_mul_eq_mul_div, div_le_iff hp]
    nlinarith only [ez, h2]
  · rcases le_total r (1/(H+1)) with hr'|hr'
    · exact Or.inr (ez.trans (min_eq_left hr'))
    left
    have h3 : x*(H+1) = 1 := by
      rw [show x = 1/(H+1) from min_eq_right hr', div_mul_cancel₀ _ (by positivity)]
    have h4 : b*z = 1 := by
      rw [mul_comm (H+1) x, h3, h3] at h1
      nlinarith only [h1, mul_nonneg hb.le hz]
    rw [div_mul_eq_mul_div, div_eq_iff hp.ne']
    nlinarith only [ez, h4]

variable {H r q z : ℝ}

theorem Opt.cap (o : Opt H r q z) : q^2 ≤ H+1 := by
  nlinarith only [o.eqn, sq_nonneg (1-q*z)]

theorem Opt.identity (o : Opt H r q z) (l : ℝ) (edge : l = 1 ∨ z^2 = r) :
    q^2*(l*(1+r)-r) = l*(H+l) - (l-q*z)^2 := by
  have he : l*(1+r)-r = l*(1+z^2)-z^2 := by
    rcases edge with h | h
    · rw [h]; ring
    · rw [h]
  rw [he]
  nlinarith only [congrArg (fun u => l*u) o.eqn]

/-- A single floor on the power parameter works for arbitrary varying width,
including a single row. It yields a uniform, strictly positive exponent. -/
theorem Opt.slack (o : Opt H r q z) (hh : 1 ≤ H) {η : ℝ} (hp : 0 < η) (hu : η < 1) :
    let l := max (q*z) η
    let c := (q^2/2)/(1-η)
    0 < l ∧ l ≤ 1 ∧ η^3/(H+1) ≤ margin H r c l := by
  intro l c
  have hq := o.pos
  have hx := o.nn
  have h1 : η ≤ l := le_max_right _ _
  have h2 : l ≤ 1 := max_le o.unit hu.le
  have he : l = 1 ∨ z^2 = r := by
    rcases o.edge with h|h
    · exact Or.inl (le_antisymm h2 (h ▸ (show q*z ≤ l from le_max_left _ _)))
    exact Or.inr h
  have hs : (l-q*z)^2 ≤ η^2 := by
    rcases le_total (q*z) η with h|h
    · dsimp [l]; rw [max_eq_right h]
      nlinarith [mul_nonneg hq.le hx]
    · dsimp [l]; rw [max_eq_left h, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity
  have eq : q^2 * margin H r c l = η*l*(H+l) - (l-q*z)^2 := by
    rw [margin, mul_sub, o.identity l he]
    have h : q^2 * (l*(H+l)/(2*c)) = (1-η)*l*(H+l) := by
      dsimp [c]
      field_simp
      ring
    rw [h]
    ring
  refine ⟨hp.trans_le h1, h2, ?_⟩
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hp.le) (add_le_add hh h1)
    (by positivity) (by have := hp.trans_le h1; positivity)
  refine (div_le_div_of_nonneg_left (pow_pos hp 3).le (pow_pos hq 2) o.cap).trans ?_
  rw [div_le_iff (pow_pos hq 2), mul_comm, eq]
  nlinarith only [hs, h3]

end Dual

end Tile
end

/-! ## 15. Lower-side witnesses and weak duality -/

open Finset Real
noncomputable section
namespace Tile

namespace Dual
variable {H r q z : ℝ}

/-- Exact lower-side witness. At smaller c both tests are strict, except
that the zero-width mixture is exactly the reference. -/
theorem Opt.split (o : Opt H r q z) (hh : 1 ≤ H) {c : ℝ} (hc : c < q^2/2) :
    ∃ x a t : ℝ, 0 ≤ x ∧ x ≤ r ∧ 1+x < a ∧ 0 ≤ t ∧ t ≤ a ∧
      (c*t^2/2 < x ∨ (x = 0 ∧ t = 0)) ∧ c*(a-t)^2/2 < H*(a-1-x) := by
  have hq := o.pos
  have hz := o.nn
  let t := 2*z/q
  let a := t + 2*H/q^2
  have he : a-1-z^2 = H/q^2 := by
    dsimp [a,t]
    field_simp
    nlinarith only [congrArg (fun u => q^3*u) o.eqn]
  have h1 : 0 < a-1-z^2 := he.symm ▸ (show 0 < H/q^2 by positivity)
  have h2 : t < a := lt_add_of_pos_right _ (by positivity)
  refine ⟨z^2, a, t, sq_nonneg _, o.fits, by linarith, by dsimp [t]; positivity, h2.le, ?_, ?_⟩
  · rcases hz.eq_or_lt with h|h
    · exact Or.inr (by simp [t, ← h])
    left
    have ht : 0 < t := by dsimp [t]; positivity
    refine (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hc (pow_pos ht 2))
      (by norm_num : (0:ℝ) < 2)).trans_eq ?_
    dsimp [t]
    field_simp
    ring
  · refine (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hc (pow_pos (sub_pos.mpr h2) 2))
      (by norm_num : (0:ℝ) < 2)).trans_eq ?_
    rw [he, show a-t = 2*H/q^2 by dsimp [a]; ring]
    field_simp
    ring

/-- A feasible lower test precludes a strictly positive upper exponent
at the same price. This is weak duality for the two scalar problems. -/
theorem incompatible {c x a t l : ℝ} (hc : 0 < c) (hh : 0 < H)
    (hx : x ≤ r) (hl : 0 ≤ l) (hu : l ≤ 1) (ht : c*t^2/2 ≤ x)
    (ha : c*(a-t)^2/2 ≤ H*(a-1-x)) : margin H r c l ≤ 0 := by
  have h1 : 1+x ≤ t + H/(2*c) := by
    have m : 0 < 2*c*H := by positivity
    apply le_of_mul_le_mul_left _ m
    rw [mul_add _ t, show 2*c*H*(H/(2*c)) = H^2 by field_simp; ring]
    nlinarith only [sq_nonneg (c*(a-t)-H), mul_le_mul_of_nonneg_left ha hc.le]
  have h2 : l*t-x ≤ l^2/(2*c) := by
    rw [le_div_iff (by positivity)]
    nlinarith only [sq_nonneg (c*t-l), mul_le_mul_of_nonneg_left ht hc.le]
  have h3 : l*(1+r)-r ≤ l*(1+x)-x := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)]
  rw [margin, sub_nonpos, show l*(H+l)/(2*c) = l*(H/(2*c)) + l^2/(2*c) by ring]
  linarith only [h3, h2, mul_le_mul_of_nonneg_left h1 hl]

end Dual

end Tile
end

/-! ## 16. Race exponent -/

open Finset Real
noncomputable section
namespace Tile

namespace Asymptotic
open Dual Table

def rate (H η : ℝ) := η^3/(H+1)
def extra (H η L ρ : ℝ) :=
  exp (-L + log (1/ρ)) + 2*ρ + 2*H*exp (-rate H η*L + 5*log (1/ρ))

theorem exponent {P s K ρ c l δ : ℝ} {H : ℕ}
    (hP : 1 < P) (hs : 1 ≤ s) (hk : P*ρ^2 ≤ K)
    (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hl : 0 < l) (hl' : l ≤ 1) (hh : 1 ≤ (H:ℝ))
    (hm : δ ≤ margin H (log s / log P) c l) :
    (s^(1-l) * exp (l * beta H (log P/c) (ρ^2) + l^2*(log P/c)/2)) /
      K^l / ρ ≤ exp (-δ*log P + 5*log (1/ρ)) := by
  have hp := zero_lt_one.trans hP
  have hK := lt_of_lt_of_le (mul_pos hp (pow_pos hr 2)) hk
  have hL := Real.log_pos hP
  let D := log (1/ρ)
  have hd : 0 ≤ D := Real.log_nonneg ((one_le_div hr).mpr hr')
  have hlog : log (1/ρ^2) = 2*D := by
    dsimp [D]
    rw [show 1/ρ^2 = (1/ρ)^2 by rw [div_pow, one_pow], Real.log_pow]
    norm_num
  have hK' : log P - 2*D ≤ log K := by
    have h := Real.log_le_log (mul_pos hp (pow_pos hr 2)) hk
    rw [Real.log_mul hp.ne' (pow_pos hr 2).ne', Real.log_pow] at h
    dsimp [D]
    rw [Real.log_div one_ne_zero hr.ne', log_one]
    push_cast at h
    linarith only [h]
  have ht : l * (2*D/(H:ℝ)) ≤ 2*D := by
    exact (mul_le_of_le_one_left (by positivity) hl').trans
      (div_le_self (by positivity) hh)
  have hβ : l * beta H (log P/c) (ρ^2) + l^2*(log P/c)/2 =
      l*(H+l)/(2*c) * log P + l*(2*D/(H:ℝ)) := by
    rw [beta, hlog]
    ring
  have hm' := mul_le_mul_of_nonneg_right hm hL.le
  rw [margin, sub_mul, sub_mul, mul_assoc l, add_mul, div_mul_cancel₀ _ hL.ne'] at hm'
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hs), Real.rpow_def_of_pos hK, ← exp_add, ← exp_sub,
    ← mul_one_div _ ρ,
    show 1/ρ = exp D from (Real.exp_log (div_pos one_pos hr)).symm, ← exp_add, Real.exp_le_exp, hβ, Real.log_exp]
  change log s * (1-l) + _ - log K*l + D ≤ -δ*log P + 5*D
  linarith only [ht, hm', mul_le_mul_of_nonneg_right hK' hl.le,
    mul_le_of_le_one_left hd hl']

theorem race {P ρ c l δ : ℝ} {H k s : ℕ}
    (hP : 1 < P) (hs : 1 ≤ (s:ℝ)) (hk : P*ρ^2 ≤ (k:ℝ)+1)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hc : 0 < c)
    (hl : 0 < l) (hl' : l ≤ 1) (hh : 1 ≤ (H:ℝ))
    (hm : δ ≤ margin H (log s / log P) c l) :
    raceFactor H s l (log P/c) (ρ^2) / ((k:ℝ)+1)^l / ρ ≤
      2*H*exp (-δ*log P + 5*log (1/ρ)) := by
  have h := exponent hP hs hk hr hr' hl hl' hh hm
  let X := (s:ℝ)^(1-l) * exp (l * beta H (log P/c) (ρ^2) + l^2*(log P/c)/2)
  have hv := div_pos (Real.log_pos hP) hc
  have hb := Scheme.beta_nn (H := H) (by exact_mod_cast hh) hv (pow_pos hr 2)
    (pow_le_one 2 hr.le hr')
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hs (sub_nonneg.mpr hl')) (Real.one_le_exp (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  change (H:ℝ)*(1+X)/((k:ℝ)+1)^l/ρ ≤ 2*H*(X/((k:ℝ)+1)^l/ρ)
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hr.le
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg H : 0 ≤ (H:ℝ))]

end Asymptotic

end Tile
end

/-! ## 17. Normalized finite guarantee -/

open Finset Real
noncomputable section
namespace Tile

namespace Asymptotic
open Dual Table

theorem normalize {P d k : ℕ} {ρ c l S m R H η : ℝ}
    (hP : 1 < (P:ℝ)) (hs : 0 < S) (hr : 0 < ρ) (he : S = ρ*(P*d))
    (hm : m ≤ c*S+P) (hk : (k:ℝ) ≤ P*ρ^2+1)
    (hR : R / ((k:ℝ)+1)^l / ρ ≤ 2*H*exp (-rate H η*log P + 5*log (1/ρ))) :
    rhs P d k (ρ^2) m R l / S ≤ c + P/S + extra H η (log P) ρ := by
  have hp := zero_lt_one.trans hP
  have hk' := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hk hp.le) hr.le
  have h1 : (P*ρ^2+1)/(P:ℝ)/ρ = ρ + exp (-log P + log (1/ρ)) := by
    rw [exp_add, exp_neg, exp_log hp, exp_log (by positivity)]
    field_simp
    ring
  rw [h1] at hk'
  have h2 : ρ^2/(1+ρ^2)/ρ ≤ ρ := by
    rw [div_le_iff hr, div_le_iff (by positivity)]
    nlinarith only [sq_nonneg (ρ^2)]
  have h3 := div_le_div_of_nonneg_right hm hs.le
  rw [add_div, mul_div_cancel_right₀ _ hs.ne'] at h3

  have h4 (x : ℝ) : (P:ℝ)*d * x / S = x / ρ := by
    rw [div_eq_div_iff hs.ne' hr.ne', he]
    ring
  rw [rhs, add_div, h4, add_div, add_div _ _ ρ, extra]
  linarith only [hR, h3, h2, hk']

theorem size {P : ℕ} {ρ : ℝ} (hP : 1 < (P:ℝ)) (hr : 0 < ρ) (hr' : ρ ≤ 1/2) :
    0 < ⌈P*ρ^2⌉₊ ∧ ⌈P*ρ^2⌉₊ < P := by
  have hp : 0 < (P:ℝ) := by linarith
  have h2 : 2 ≤ (P:ℝ) := by
    have h : 1 < P := by exact_mod_cast hP
    exact_mod_cast (show 2 ≤ P from h)
  have h3 : ρ^2 ≤ 1/4 := by nlinarith
  constructor
  · exact Nat.ceil_pos.mpr (by positivity)
  · have h := (Nat.ceil_lt_add_one (show 0 ≤ (P:ℝ)*ρ^2 by positivity)).trans
      (show (P:ℝ)*ρ^2+1 < P by nlinarith only [h2, mul_le_mul_of_nonneg_left h3 hp.le])
    exact_mod_cast h

end Asymptotic

open Asymptotic Dual
namespace Table
variable {G R C : Type} [Fintype G] [Fintype R] [Fintype C]
    [DecidableEq G] [DecidableEq R] [DecidableEq C]
    [Nonempty G] [Nonempty R] [Nonempty C]
    (T : Table G R C) (B : Finset G) {v : ℝ}

def work (L : ℝ) := (∑ g, (Probe.total (T.u g))^2) / L

theorem rounding {L c : ℝ} (hl : 0 < L) (hc : 0 < c) :
    T.probes (L/c) ≤ c*T.work L + Fintype.card G := by
  have h (g) : (Probe.count (T.u g) (L/c):ℝ) ≤ c*((Probe.total (T.u g))^2/L)+1 := by
    unfold Probe.count
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans_eq ?_
    rw [div_div_eq_mul_div]
    ring
  refine (sum_le_sum (s := univ) (fun g _ => h g)).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ,
    nsmul_eq_mul, mul_one, work]

/-- Uniform bound before taking limits. The proof exhibits a probe scale
and a legal anchor count on each instance. -/
theorem uniform_upper {H : ℕ} (hh : 1 ≤ H)
    {η : ℝ} (heta : 0 < η) (heta' : η < 1)
    (hP : 1 < (Fintype.card G:ℝ))
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1/2)
    (he : T.work (log (Fintype.card G)) = ρ * (Fintype.card G * (Fintype.card C:ℝ))) :
    let L := log (Fintype.card G)
    let r := log (Fintype.card R) / L
    ∃ (v : ℝ) (hv : 0 < v) (k : ℕ), 0 < k ∧ k < Fintype.card G ∧
      ∀ (x : G × R → C → ℝ) (hx : ∀ i j, |x i j| ≤ T.u i.1 j),
      ({T with x := x, enclosure := hx}).cost hv (ρ^2) H k / T.work L ≤
        constant H r / (1-η) + Fintype.card G / T.work L + extra H η L ρ := by
  intro L r
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hs : 1 ≤ (Fintype.card R:ℝ) := by exact_mod_cast
    (show 1 ≤ Fintype.card R from Fintype.card_pos)
  have hL : 0 < L := Real.log_pos hP
  have hr0 : 0 ≤ r := div_nonneg (Real.log_nonneg hs) hL.le
  let q := root H (width H r)
  let z := √(width H r)
  let c := constant H r / (1-η)
  have opt : Opt H r q z := optimum hH hr0
  have hc : 0 < c := div_pos (div_pos (pow_pos opt.pos 2) (by norm_num)) (sub_pos.mpr heta')
  obtain ⟨hl, hu, hm⟩ := opt.slack hH heta heta'
  obtain ⟨hk, hk'⟩ := size hP hr hr'
  have hS : 0 < T.work L := by
    dsimp only [L]
    rw [he]
    exact mul_pos hr (mul_pos (zero_lt_one.trans hP) (by exact_mod_cast (Fintype.card_pos (α := C))))
  refine ⟨L/c, div_pos hL hc, _, hk, hk', ?_⟩
  intro x hx
  have hp := ({T with x := x, enclosure := hx}).finite_upper (div_pos hL hc) (pow_pos hr 2) H hl.le hu hk hk'
  refine (div_le_div_of_nonneg_right (hp.trans (min_le_right _ _)) hS.le).trans ?_
  apply normalize hP hS hr he (T.rounding hL hc) (Nat.ceil_lt_add_one (by positivity)).le
  exact race hP hs ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
    hr (by linarith) hc hl hu hH hm

end Table

end Tile
end

/-! ## 18. Asymptotic upper bound -/

open Finset Real
noncomputable section
namespace Tile

open Filter Asymptotic Dual
open scoped Topology

namespace Table
variable {G R C : Type} [Fintype G] [Fintype R] [Fintype C]
    [DecidableEq G] [DecidableEq R] [DecidableEq C]
    [Nonempty G] [Nonempty R] [Nonempty C]
    (T : Table G R C) (B : Finset G) {v : ℝ}

theorem squeeze {L V : ℝ} (hl : 0 < L) (ha : ∀ g, L ≤ Probe.total (T.u g))
    (hv : ∀ g, ∑ j, T.u g j ^ 2 ≤ V) :
    Fintype.card G * L ≤ T.work L ∧
      T.work L ≤ V/L * (Fintype.card G * (Fintype.card C:ℝ)) := by
  rw [work]
  constructor
  · rw [le_div_iff hl]
    have h := sum_le_sum (s := univ) (fun g _ => pow_le_pow_left hl.le (ha g) 2)
    rw [sum_const, card_univ, nsmul_eq_mul] at h
    exact le_trans (by ring_nf; exact le_rfl) h
  · have h (g : G) : Probe.total (T.u g)^2 ≤ V*(Fintype.card C:ℝ) := by
      have h0 := sum_mul_sq_le_sq_mul_sq univ (T.u g) (fun _ => 1)
      simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (hv g) (by positivity))
    have hh := sum_le_sum (s := univ) (fun g _ => h g)
    rw [sum_const, card_univ, nsmul_eq_mul] at hh
    refine (div_le_div_of_nonneg_right hh hl.le).trans_eq ?_
    ring

end Table

namespace Asymptotic

def remainder (H η L V D : ℝ) :=
  L⁻¹ + (exp (-L+D) + 2*(V/L) + 2*H*exp (-rate H η*L + 5*D))

theorem vanishes {L V D : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n => V n / L n) atTop (𝓝 0))
    (hd : Tendsto (fun n => D n / L n) atTop (𝓝 0))
    {H η : ℝ} (hh : 0 < H) (hp : 0 < η) :
    Tendsto (fun n => remainder H η (L n) (V n) (D n)) atTop (𝓝 0) := by
  have h (a b : ℝ) (ha : 0 < a) :
      Tendsto (fun n => exp (-a * L n + b*D n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => -a + b*(D n/L n)) atTop (𝓝 (-a)) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := -a)).add (hd.const_mul b)
    apply Real.tendsto_exp_atBot.comp
    refine (h0.neg_mul_atTop (neg_lt_zero.mpr ha) hL).congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    rw [add_mul, mul_assoc b, div_mul_cancel₀ _ hn.ne']
  have h1 := h 1 1 one_pos
  have h2 := h (rate H η) 5 (by unfold rate; positivity)
  simpa only [remainder, Pi.inv_apply, neg_one_mul, one_mul, mul_zero, add_zero] using
    hL.inv_tendsto_atTop.add ((h1.add (hv.const_mul 2)).add (h2.const_mul (2*H)))

/-- A bound uniform over public radii and all hidden completions. Dimensions
may vary with the sequence. Only a common upper bound on the log ratio is needed. -/
def Guarantee (H : ℕ) (ε L V D : ℝ) : Prop :=
  ∀ {G R C : Type} [Fintype G] [Fintype R] [Fintype C]
    [DecidableEq G] [DecidableEq R] [DecidableEq C]
    [Nonempty G] [Nonempty R] [Nonempty C] (T : Table G R C),
    L = log (Fintype.card G) →
    (∀ g, L ≤ Probe.total (T.u g)) →
    (∀ g, ∑ j, T.u g j^2 ≤ V) →
    let ρ := T.work L / (Fintype.card G * (Fintype.card C:ℝ))
    log (1/ρ) ≤ D →
    ∃ (v : ℝ) (hv : 0 < v) (k : ℕ),
      0 < k ∧ k < Fintype.card G ∧ 0 < ρ^2 ∧ ρ^2 < 1 ∧
      ∀ (x : G × R → C → ℝ) (hx : ∀ i j, |x i j| ≤ T.u i.1 j),
      ({T with x := x, enclosure := hx}).cost hv (ρ^2) H k / T.work L ≤
        constant H (log (Fintype.card R) / L) + ε

theorem asymptotic_upper {L V D : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hv : Tendsto (fun n => V n / L n) atTop (𝓝 0))
    (hd : Tendsto (fun n => D n / L n) atTop (𝓝 0))
    {H : ℕ} (hh : 1 ≤ H) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Guarantee H ε (L n) (V n) (D n) := by
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have h0 := zero_lt_one.trans_le hH
  let η := ε / ((H:ℝ)+1+ε)
  have hp : 0 < η := by dsimp [η]; positivity
  have hu : η < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ht := vanishes hL hv hd h0 hp
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    hv.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    ht.eventually (gt_mem_nhds (half_pos he))] with n hn hn' hrem
  intro G R C _ _ _ _ _ _ _ _ _ T hlog ha hv' ρ hD
  let P := (Fintype.card G:ℝ)
  let d := (Fintype.card C:ℝ)
  have hP : 0 < P := Nat.cast_pos.mpr Fintype.card_pos
  have hC : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hP' : 1 < P := (Real.log_pos_iff hP).mp (hlog ▸ hn)
  obtain ⟨lo, hi⟩ := T.squeeze hn ha hv'
  have hS := lt_of_lt_of_le (mul_pos hP hn) lo
  have hr : 0 < ρ := div_pos hS (mul_pos hP hC)
  have hb : ρ ≤ V n / L n := (div_le_iff (mul_pos hP hC)).mpr hi
  have hr' : ρ ≤ 1/2 := hb.trans hn'.le
  have hE : T.work (log P) = ρ*(P*d) := by
    rw [← show L n = log P from hlog]
    exact (div_mul_cancel₀ _ (mul_pos hP hC).ne').symm
  have h := T.uniform_upper hh hp hu hP' hr hr' hE
  dsimp only at h
  rw [← hlog] at h
  obtain ⟨v, hv0, k, hk, hk', hcost⟩ := h
  refine ⟨v, hv0, k, hk, hk', pow_pos hr 2, by nlinarith, fun x hx => (hcost x hx).trans ?_⟩
  let r := log (Fintype.card R) / L n
  have hs : 1 ≤ (Fintype.card R:ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card R from Fintype.card_pos)
  have hopt := optimum hH (show 0 ≤ r from div_nonneg (log_nonneg hs) hn.le)
  have h1 : constant H r / (1-η) ≤ constant H r + ε/2 := by
    have heq : 1-η = ((H:ℝ)+1)/(H+1+ε) := by dsimp [η]; field_simp
    rw [heq, div_div_eq_mul_div, div_le_iff (by positivity), constant]
    nlinarith only [mul_le_mul_of_nonneg_right hopt.cap he.le]
  have h2 : P / T.work (L n) ≤ (L n)⁻¹ := by
    rw [← one_div, div_le_div_iff hS hn, one_mul]
    exact lo
  have h3 : extra H η (L n) ρ ≤
      exp (-L n + D n) + 2*(V n/L n) + 2*H*exp (-rate H η*L n + 5*D n) := by
    unfold extra
    exact add_le_add (add_le_add (exp_le_exp.mpr (add_le_add_left hD _))
      (mul_le_mul_of_nonneg_left hb (by norm_num)))
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (add_le_add_left (mul_le_mul_of_nonneg_left hD (by norm_num)) _)) (by positivity))
  change constant H r / (1-η) + P / T.work (L n) + extra H η (L n) ρ ≤ constant H r + ε
  change remainder H η (L n) (V n) (D n) < ε/2 at hrem
  unfold remainder at hrem
  linarith only [h1,h2,h3,hrem]

end Asymptotic

end Tile
end

/-! ## 19. A counterexample to repairing each realized plan -/

open Finset Real
noncomputable section
namespace Tile

namespace Counterexample

/-! Two equal-weight rows on separate pages. The anchor is row true. The
other page can report an extreme but positive-probability probe plan. -/
def u (_ : Bool) := (4 : ℝ)
def x (j : Bool) : ℝ := if j then 4 else -4
theorem nn (j) : 0 ≤ u j := by norm_num [u]
theorem enclosed (j) : |x j| ≤ u j := by cases j <;> norm_num [x,u]

def tape : Fin (Probe.count u 1) → Bool := fun _ => false
def Q := (Probe.col nn).iid (Probe.count u 1)
def p := weights (w := fun _ : Bool => 1) (fun _ => one_pos)
def noise (r : Fin (Probe.count u 1) → Bool) (i : Bool) :=
  if i then 0 else Probe.estimate u x 1 r - ∑ j, x j

def D (i : Bool) := clip (beta 1 1 (1/4)) (noise tape i)
def fast := p.tilt D (fun _ => clip_pos _ _)

/-- A fixed-plan residual can be strictly negative despite the model's
probe law and a valid moment bound. Averaging in (3) is essential. -/
theorem negative :
    0 < Q.mass tape ∧
    (∀ t, Q.E (fun r => exp (t * noise r false)) ≤ exp (t^2*1/2)) ∧
    (1+1/4)*p.mass true - fast.mass true < 0 := by
  have hu : Probe.total u = 8 := by norm_num [Probe.total, u, Fintype.sum_bool]
  have hp : 0 < Probe.total u := by rw [hu]; norm_num
  have hc : 0 < (Probe.col nn).mass false := by
    rw [Probe.col, dif_pos hp]
    exact div_pos (by norm_num [u]) hp
  refine ⟨by rw [Q, Law.iid_mass]; exact prod_pos (fun _ _ => hc), fun t => Probe.noise nn x enclosed one_pos t, ?_⟩
  have hm : Probe.count u 1 = 64 := by
    rw [Probe.count, hu]
    norm_num
  have hn : noise tape false = -8 := by
    simp only [noise, Bool.false_eq_true, if_false, Probe.estimate, tape,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm, Probe.term, hu]
    norm_num [x, u, Fintype.sum_bool]
  have ha : D true = 1 := by
    have hb := Scheme.beta_nn (H := 1) le_rfl (v := 1) one_pos
      (e := 1/4) (by norm_num) (by norm_num)
    change min 1 (exp (0 + beta 1 1 (1/4))) = 1
    rw [zero_add, min_eq_left (one_le_exp hb)]
  have hb : D false < 1/2 := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [hn, show -8 + beta 1 1 (1/4) = log 4 - 15/2 by norm_num [beta]; ring,
      exp_sub, exp_log (by norm_num), div_lt_iff (exp_pos _)]
    linarith only [Real.add_one_le_exp (15/2)]
  have hd : 0 < D false := clip_pos _ _
  have pm (i : Bool) : p.mass i = 1/2 := by
    norm_num [p, weights, Law.norm, Fintype.sum_bool]
  simp only [fast, Law.tilt, Law.norm, Fintype.sum_bool, pm, ha]
  rw [sub_neg, lt_div_iff (by positivity)]
  linarith

end Counterexample

end Tile
end

/-! ## 20. Truncated mixtures and tests -/

open Finset Real
noncomputable section
namespace Tile

namespace Testing

/-! A finite inequality for (7) and the two changes of measure. One test F
is common to all hidden indices. The exceptional sets may depend on the index. -/
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def cut (B x : ℝ) := if x ≤ B then x else 0
def tail (B x : ℝ) := if x ≤ B then 0 else x

theorem cut_le {x : ℝ} (hx : 0 ≤ x) (B : ℝ) : cut B x ≤ x := by
  unfold cut
  split <;> first | exact hx | exact le_rfl

theorem cut_nn {x : ℝ} (hx : 0 ≤ x) (B : ℝ) : 0 ≤ cut B x := by
  unfold cut
  split <;> first | exact hx | exact le_rfl

theorem cut_add (B x : ℝ) : cut B x + tail B x = x := by
  unfold cut tail
  split <;> simp

def discarded (p : Law I) (q : Law J) (T : J → I → ℝ) (B : ℝ) :=
  q.E fun j => p.E fun i => tail B (T j i)

def mixture (q : Law J) (T : J → I → ℝ) (B : ℝ) (i : I) :=
  q.E fun j => cut B (T j i)

theorem mean (p : Law I) (q : Law J) (T : J → I → ℝ) (B : ℝ)
    (ht : ∀ j, p.E (T j) = 1) :
    p.E (mixture q T B) + discarded p q T B = 1 := by
  unfold mixture discarded
  rw [p.swap q (fun i j => cut B (T j i)), ← q.add]
  simp only [← Law.add, cut_add, ht, Law.const]

theorem second (p : Law I) (q : Law J) (T : J → I → ℝ) {B w : ℝ}
    (hb : 0 ≤ B) (hw : ∀ j, q.mass j ≤ w)
    (hn : ∀ j i, 0 ≤ T j i) (ht : ∀ j, p.E (T j) = 1)
    (pair : ∀ j k, j ≠ k → p.E (fun i => T j i * T k i) ≤ 1) :
    p.E (fun i => (mixture q T B i)^2) ≤ 1+B*w := by
  let Z := mixture q T B
  have cross (j k : J) :
      p.E (fun i => cut B (T j i) * cut B (T k i)) ≤
        1 + B * (if k = j then 1 else 0) := by
    by_cases he : j = k
    · subst k
      simp only [if_true, mul_one]
      have h (i) : cut B (T j i) * cut B (T j i) ≤ B * T j i := by
        have hc : cut B (T j i) ≤ B := by unfold cut; split <;> assumption
        exact mul_le_mul hc (cut_le (hn j i) B) (cut_nn (hn j i) B) hb
      refine (p.mono h).trans ?_
      rw [p.scale, ht, mul_one]
      exact le_add_of_nonneg_left zero_le_one
    · rw [if_neg (Ne.symm he), mul_zero, add_zero]
      exact (p.mono fun i => mul_le_mul (cut_le (hn j i) B) (cut_le (hn k i) B)
        (cut_nn (hn k i) B) (hn j i)).trans (pair j k he)
  have row (j : J) : p.E (fun i => cut B (T j i) * Z i) ≤ 1+B*w := by
    have h (i) : cut B (T j i) * Z i =
        q.E (fun k => cut B (T j i) * cut B (T k i)) := (q.scale _ _).symm
    rw [p.cong h, p.swap q (fun i k => cut B (T j i) * cut B (T k i))]
    refine (q.mono (cross j)).trans ?_
    have hh : q.E (fun k => if k = j then 1 else 0) = q.mass j := by
      simp [Law.E]
    rw [q.add, q.const, q.scale, hh]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hw j) hb) _
  have h (i) : (mixture q T B i)^2 = q.E (fun j => cut B (T j i) * Z i) := by
    rw [sq, q.cong (g := fun j => Z i * cut B (T j i)) (fun _ => mul_comm _ _), q.scale]
    rfl
  rw [p.cong h, p.swap q (fun i j => cut B (T j i) * Z i)]
  exact (q.mono row).trans (q.const _).le

def transferTail (p : Law I) (q : Law J) (T A : J → I → ℝ) (K : ℝ) :=
  q.E fun j => p.E fun i => tail (K*A j i) (T j i)

theorem transfer (p : Law I) (q : Law J) (T A : J → I → ℝ) (F : I → ℝ)
    {B w K δ : ℝ} (hb : 0 ≤ B) (hw : ∀ j, q.mass j ≤ w)
    (hn : ∀ j i, 0 ≤ T j i) (ht : ∀ j, p.E (T j) = 1)
    (pair : ∀ j k, j ≠ k → p.E (fun i => T j i * T k i) ≤ 1)
    (ha : ∀ j i, 0 ≤ A j i) (hk : 0 ≤ K) (hd : 0 < δ)
    (hf : ∀ i, 0 ≤ F i) (hu : ∀ i, F i ≤ 1) :
    p.E F ≤ K * q.E (fun j => p.E (fun i => A j i * F i)) + transferTail p q T A K +
      δ + (B*w + 2*discarded p q T B) / δ := by
  let Z := mixture q T B
  have h1 : p.E (fun i => (1-Z i)^2) ≤ B*w + 2*discarded p q T B := by
    have h (i) : (1-Z i)^2 = 1-2*Z i + Z i^2 := by ring
    rw [p.cong h, p.add, p.sub, p.const, p.scale]
    have hm := mean p q T B ht
    have hs := second p q T hb hw hn ht pair
    dsimp only [Z]
    linarith only [hm, hs]
  have h2 : p.E (fun i => Z i * F i) ≤
      K * q.E (fun j => p.E (fun i => A j i * F i)) + transferTail p q T A K := by
    have h (i) : Z i * F i = q.E (fun j => cut B (T j i) * F i) := by
      rw [q.cong (g := fun j => F i * cut B (T j i)) (fun _ => mul_comm _ _), q.scale]
      exact mul_comm _ _
    rw [p.cong h, p.swap q (fun i j => cut B (T j i) * F i), transferTail,
      ← q.scale, ← q.add]
    apply q.mono
    intro j
    rw [← p.scale, ← p.add]
    apply p.mono
    intro i
    refine (mul_le_mul_of_nonneg_right (cut_le (hn j i) B) (hf i)).trans ?_
    rw [← mul_assoc, tail]
    split
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_right (by assumption) (hf i)
    · exact (mul_le_of_le_one_right (hn j i) (hu i)).trans
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hk (ha j i)) (hf i)))
  have h3 (i) : F i ≤ Z i * F i + δ + δ⁻¹ * (1-Z i)^2 := by
    rw [← div_eq_inv_mul, ← sub_le_iff_le_add', le_div_iff hd]
    by_cases h : Z i ≤ 1
    · have h4 := mul_le_mul_of_nonneg_left (hu i) (sub_nonneg.mpr h)
      nlinarith only [mul_le_mul_of_nonneg_right h4 hd.le, sq_nonneg (1-Z i-δ),
        sq_nonneg (1-Z i), sq_nonneg δ]
    · have h4 := mul_le_mul_of_nonneg_right (not_le.mp h).le (hf i)
      nlinarith only [mul_le_mul_of_nonneg_right h4 hd.le, sq_nonneg δ, sq_nonneg (1-Z i)]
  refine (p.mono h3).trans ?_
  rw [p.add, p.add, p.const, p.scale, ← div_eq_inv_mul]
  exact add_le_add (add_le_add_right h2 _) (div_le_div_of_nonneg_right h1 hd.le)

end Testing

end Tile
end

/-! ## 21. Sharp control of the binary likelihood -/

open Finset Real
noncomputable section
namespace Tile

namespace Signs
open Testing

def bias (x : ℝ) (h : |x| < 1) : Law Bool where
  mass s := (1 + if s then x else -x)/2
  nn s := by
    have := abs_lt.mp h
    cases s <;> simp <;> linarith
  total := by simp [Fintype.sum_bool]; ring

def fair := bias 0 (by norm_num)

def kl (x y : ℝ) :=
  (1+x)/2 * (log (1+x) - log (1+y)) + (1-x)/2 * (log (1-x) - log (1-y))

theorem kl_bound {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hm : M < 1) :
    kl x y ≤ (x-y)^2 / (2*(1-M^2)) := by
  let f := fun z => (x-z)^2/(2*(1-M^2)) - kl x z
  let g := fun z => (z-x)*((1-M^2)⁻¹ - (1-z^2)⁻¹)
  have hn := (abs_nonneg x).trans hx
  have hp : 0 < 1-M^2 := by nlinarith
  have fx : f x = 0 := by simp [f, kl]
  have deriv (z) (hz : |z| ≤ M) : HasDerivAt f (g z) z := by
    have h := abs_lt.mp (hz.trans_lt hm)
    have h1 : 0 < 1+z := by linarith
    have h2 : 0 < 1-z := by linarith
    have d := hasDerivAt_id' z
    have d1 := (((d.const_sub x).pow 2).div_const (2*(1-M^2)))
    have d2 := ((((d.const_add 1).log h1.ne').const_sub
      (log (1+x))).const_mul ((1+x)/2))
    have d3 := ((((d.const_sub 1).log h2.ne').const_sub
      (log (1-x))).const_mul ((1-x)/2))
    convert d1.sub (d2.add d3) using 1
    dsimp [g]
    rw [show 1-z^2 = (1+z)*(1-z) by ring]
    field_simp
    ring
  have mono (z) (hz : |z| ≤ M) : 0 ≤ (1-M^2)⁻¹ - (1-z^2)⁻¹ := by
    have h : z^2 ≤ M^2 := by simpa using pow_le_pow_left (abs_nonneg _) hz 2
    simpa only [one_div, sub_nonneg] using
      (one_div_le_one_div_of_le hp (sub_le_sub_left h (1:ℝ)))
  have ax := abs_le.mp hx
  have ay := abs_le.mp hy
  rw [← sub_nonneg]
  change 0 ≤ f y
  rcases lt_trichotomy x y with h|h|h
  · have hh (z) (hz : z ∈ Set.Icc x y) : |z| ≤ M :=
      abs_le.mpr ⟨ax.1.trans hz.1, hz.2.trans ay.2⟩
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z h => (deriv z (hh z h)).continuousAt.continuousWithinAt)
      (fun z h => deriv z (hh z (Set.Ioo_subset_Icc_self h)))
    have hz' : 0 ≤ g z := mul_nonneg (sub_nonneg.mpr hz.1.le)
      (mono z (hh z (Set.Ioo_subset_Icc_self hz)))
    rw [he, fx, sub_zero, le_div_iff (sub_pos.mpr h), zero_mul] at hz'
    exact hz'
  · rw [← h, fx]
  · have hh (z) (hz : z ∈ Set.Icc y x) : |z| ≤ M :=
      abs_le.mpr ⟨ay.1.trans hz.1, hz.2.trans ax.2⟩
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z h => (deriv z (hh z h)).continuousAt.continuousWithinAt)
      (fun z h => deriv z (hh z (Set.Ioo_subset_Icc_self h)))
    have hz' : g z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.2.le)
      (mono z (hh z (Set.Ioo_subset_Icc_self hz)))
    rw [he, fx, div_le_iff (sub_pos.mpr h), zero_mul] at hz'
    exact sub_nonpos.mp hz'

def factor (x : ℝ) (s : Bool) := 1 + if s then x else -x
def score (x y : ℝ) (s : Bool) := log (factor x s) - log (factor y s)

theorem fp {x : ℝ} (h : |x| < 1) (s) : 0 < factor x s := by
  have := abs_lt.mp h
  cases s <;> simp [factor] <;> linarith

theorem center {x : ℝ} (h : |x| < 1) (y : ℝ) :
    (bias x h).E (score x y) = kl x y := by
  simp [Law.E, bias, score, factor, kl, Fintype.sum_bool, sub_eq_add_neg]

theorem range {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hm : M < 1) (s) :
    |score x y s| ≤ |x-y|/(1-M) := by
  have h (a b : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) :
      score a b s ≤ |a-b|/(1-M) := by
    have h1 := fp (ha.trans_lt hm) s
    have h2 := fp (hb.trans_lt hm) s
    have h3 : 1-M ≤ factor b s := by
      have := abs_le.mp hb
      cases s <;> simp [factor] <;> linarith
    have h4 : factor a s - factor b s ≤ |a-b| := by
      cases s <;> simp [factor] <;> linarith [le_abs_self (a-b), neg_le_abs (a-b)]
    rw [score, ← log_div h1.ne' h2.ne']
    refine (log_le_sub_one_of_pos (div_pos h1 h2)).trans ?_
    rw [div_sub_one h2.ne']
    exact (div_le_div_of_nonneg_right h4 h2.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (sub_pos.mpr hm) h3)
  have h' := h y x hy hx
  rw [abs_sub_comm, score, ← neg_sub] at h'
  exact abs_le.mpr ⟨neg_le.mp h', h x y hx hy⟩

end Signs

end Tile
end

/-! ## 22. Product likelihoods and exponential tails -/

open Finset Real
noncomputable section
namespace Tile

namespace Signs
open Testing

def likelihood (x : ℝ) {m : ℕ} (r : Fin m → Bool) := ∏ j, factor x (r j)

theorem likelihood_pos {x : ℝ} (hx : |x| < 1) {m : ℕ} (r : Fin m → Bool) :
    0 < likelihood x r := prod_pos fun _ _ => fp hx _

theorem reweight {x : ℝ} (hx : |x| < 1) {m : ℕ} (f : (Fin m → Bool) → ℝ) :
    (fair.iid m).E (fun r => likelihood x r * f r) = ((bias x hx).iid m).E f := by
  unfold Law.E
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, Law.iid_mass, Law.iid_mass, likelihood, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  simp [fair, bias, factor]
  ring

theorem expectation {x : ℝ} (hx : |x| < 1) (m : ℕ) :
    (fair.iid m).E (likelihood x) = 1 := by
  simpa using reweight hx (m := m) (fun _ => 1)

theorem ratio {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    {m : ℕ} (r : Fin m → Bool) :
    likelihood x r / likelihood y r = exp (∑ j, score x y (r j)) := by
  rw [exp_sum, likelihood, likelihood, ← prod_div_distrib]
  exact prod_congr rfl fun j _ => by
    rw [score, exp_sub, exp_log (fp hx _), exp_log (fp hy _)]

def drift (x y M t : ℝ) :=
  t*((x-y)^2/(2*(1-M^2))) + t^2 * (|x-y|/(1-M))^2/2

/-- Explicit tail control in the retained experiment, with the case y = 0
also bounding the loss on discarding large likelihoods before hiding J. -/
theorem likelihood_tail {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hm : M < 1) (m : ℕ) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (fair.iid m).E (fun r => tail (exp b * likelihood y r) (likelihood x r)) ≤
      exp (-t*b + m * drift x y M t) := by
  have hx' := hx.trans_lt hm
  have hy' := hy.trans_lt hm
  let p := bias x hx'
  let f := fun s => exp (t * score x y s)
  have h1 : p.E f ≤ exp (drift x y M t) := by
    let μ := p.E (score x y)
    have eq (s) : f s = exp (t*μ) * exp (t*(score x y s - μ)) := by
      rw [← exp_add]
      dsimp [f]
      ring_nf
    rw [p.cong eq, p.scale, drift, exp_add]
    have hm' : μ ≤ (x-y)^2/(2*(1-M^2)) :=
      (center hx' y).le.trans (kl_bound hx hy hm)
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm' ht))
      (p.mgf (score x y) (range hx hy hm) t)
      (p.pos (fun _ => exp_pos _)).le (exp_pos _).le
  have h2 (r : Fin m → Bool) :
      tail (exp b * likelihood y r) (likelihood x r) ≤
        likelihood x r * (exp (-t*b) * ∏ j, f (r j)) := by
    have hxr := likelihood_pos hx' r
    have hyr := likelihood_pos hy' r
    unfold tail
    split
    · positivity
    · rename_i h
      have h3 := (lt_div_iff hyr).mpr (not_le.mp h)
      rw [ratio hx' hy', exp_lt_exp] at h3
      apply le_mul_of_one_le_right hxr.le
      dsimp only [f]
      rw [← exp_sum, ← mul_sum, ← exp_add, one_le_exp_iff]
      nlinarith only [mul_le_mul_of_nonneg_left h3.le ht]
  refine ((fair.iid m).mono h2).trans ?_
  rw [reweight hx' (fun r : Fin m → Bool => exp (-t*b) * ∏ j, f (r j)), Law.scale,
    Law.iid, Law.pi_prod (fun _ : Fin m => p) (fun _ => f), prod_const,
    card_univ, Fintype.card_fin, exp_add, exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left (p.pos (f := f) (fun _ => exp_pos _)).le h1 _) (exp_pos _).le

end Signs

end Tile
end

/-! ## 23. The finite hidden-index experiment -/

open Finset Real
noncomputable section
namespace Tile

namespace Signs
open Testing
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

theorem pair (p : Law I) (f : I → ℝ) (hf : p.E f = 1) {j k : J} (h : j ≠ k) :
    (Law.pi fun _ : J => p).E (fun r => f (r j) * f (r k)) = 1 := by
  let g := fun (i : J) (a : I) =>
    (if j = i then f a else 1) * (if k = i then f a else 1)
  have eq (r : J → I) : f (r j) * f (r k) = ∏ i, g i (r i) := by
    dsimp [g]
    rw [prod_mul_distrib, Fintype.prod_ite_eq j (fun i => f (r i)),
      Fintype.prod_ite_eq k (fun i => f (r i))]
  rw [Law.cong _ eq, Law.pi_prod (fun _ : J => p) g]
  refine prod_eq_one fun i _ => ?_
  by_cases h1 : j = i
  · subst i; simp [g, Ne.symm h, hf]
  by_cases h2 : k = i
  · subst i; simp [g, h, hf]
  simp [g, h1, h2]

def refLaw (J : Type) [Fintype J] [DecidableEq J] (m : ℕ) :=
  Law.pi fun _ : J => fair.iid m

/-- The input F is an arbitrary randomized test of the observed sign
vectors. Its value must not use the latent index. -/
theorem finite_test (q : Law J) {w : ℝ} (hw : ∀ j, q.mass j ≤ w)
    (m : ℕ) (F : (J → Fin m → Bool) → ℝ) (hf : ∀ r, 0 ≤ F r) (hu : ∀ r, F r ≤ 1)
    {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hm : M < 1)
    (b d : ℝ) {t u δ : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ u) (hd : 0 < δ) :
    (refLaw J m).E F ≤
      exp d * q.E (fun j => (refLaw J m).E (fun r => likelihood y (r j) * F r)) +
      exp (-u*d + m*drift x y M u) + δ +
      (exp b * w + 2*exp (-t*b + m*drift x 0 M t))/δ := by
  let T := fun (j : J) (r : J → Fin m → Bool) => likelihood x (r j)
  let A := fun (j : J) (r : J → Fin m → Bool) => likelihood y (r j)
  let p := refLaw J m
  have hx' := hx.trans_lt hm
  have hy' := hy.trans_lt hm
  have h1 (j) : p.E (T j) = 1 :=
    (Law.marginal (fun _ : J => fair.iid m) j (likelihood x)).trans (expectation hx' m)
  have h2 (j k : J) (h : j ≠ k) : p.E (fun r => T j r * T k r) ≤ 1 :=
    (pair (fair.iid m) (likelihood x) (expectation hx' m) h).le
  have h3 : transferTail p q T A (exp d) ≤ exp (-u*d + m*drift x y M u) := by
    refine (q.mono (g := fun _ => exp (-u*d + m*drift x y M u)) fun j => ?_).trans
      (q.const _).le
    exact (Law.marginal (fun _ : J => fair.iid m) j
      (fun s => tail (exp d * likelihood y s) (likelihood x s))).le.trans
        (likelihood_tail hx hy hm m d ht')
  have h4 : discarded p q T (exp b) ≤ exp (-t*b + m*drift x 0 M t) := by
    refine (q.mono (g := fun _ => exp (-t*b + m*drift x 0 M t)) fun j => ?_).trans
      (q.const _).le
    refine (Law.marginal (fun _ : J => fair.iid m) j
      (fun s => tail (exp b) (likelihood x s))).le.trans ?_
    have h0 : |(0:ℝ)| ≤ M := by rw [abs_zero]; exact (abs_nonneg _).trans hx
    have eq (s : Fin m → Bool) : likelihood 0 s = 1 := by simp [likelihood, factor]
    simpa only [eq, mul_one] using likelihood_tail hx h0 hm m b ht
  refine (transfer p q T A F (exp_pos b).le hw
    (fun _ _ => (likelihood_pos hx' _).le) h1 h2
    (fun _ _ => (likelihood_pos hy' _).le) (exp_pos d).le hd hf hu).trans ?_
  exact add_le_add (add_le_add_right (add_le_add_left h3 _) _)
    (div_le_div_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left h4 (by norm_num)) _) hd.le)

end Signs

end Tile
end

/-! ## 24. Decay at the quadratic threshold -/

open Finset Real
noncomputable section
namespace Tile

namespace Signs
open Filter
open scoped Topology

def coeff (x y M t : ℝ) :=
  (x-y)^2 * ((2*(1-M^2))⁻¹ + t/(2*(1-M)^2))

theorem scale (x y M t q : ℝ) :
    drift (x*q) (y*q) M t = q^2*t*coeff x y M t := by
  rw [drift, coeff, div_pow, sq_abs, ← sub_mul, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Removes both Taylor remainders from (7). Only the upper tail is
needed. m may be an arbitrary deterministic rounding below the budget. -/
theorem decay {L M q : ℕ → ℝ} {m : ℕ → ℕ}
    (hL : Tendsto L atTop atTop) (hm : Tendsto M atTop (𝓝 0))
    {c x y b : ℝ} (_hc : 0 ≤ c) (hb : c*(x-y)^2/2 < b)
    (budget : ∀ᶠ n in atTop, (m n:ℝ)*(q n)^2 ≤ c*L n) :
    ∃ t : ℝ, 0 < t ∧ Tendsto
      (fun n => exp (-t*(b*L n) + (m n:ℝ)*drift (x*q n) (y*q n) (M n) t))
        atTop (𝓝 0) := by
  have h0 : c*coeff x y 0 0 < b := by
    simp only [coeff, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, mul_one,
      zero_div, add_zero]
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact hb
  have h1 : Continuous (fun t => c*coeff x y 0 t) := by
    unfold coeff
    exact continuous_const.mul (continuous_const.mul
      (continuous_const.add (continuous_id.div_const _)))
  obtain ⟨t, ht, ht'⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))).and
    ((h1.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
      (gt_mem_nhds h0))).exists
  change 0 < t at ht
  change c*coeff x y 0 t < b at ht'
  have h2 : Tendsto (fun n => coeff x y (M n) t) atTop (𝓝 (coeff x y 0 t)) := by
    have u := (tendsto_const_nhds (x := (1:ℝ))).sub (hm.pow 2)
    have v := ((tendsto_const_nhds (x := (1:ℝ))).sub hm).pow 2
    exact (((u.const_mul 2).inv₀ (by norm_num)).add
      (tendsto_const_nhds.div (v.const_mul 2) (by norm_num))).const_mul _
  have h3 := ((tendsto_const_nhds (x := -t*b)).add
    (h2.const_mul (c*t))).neg_mul_atTop
      (show -t*b+c*t*coeff x y 0 t < 0 by
        nlinarith only [mul_lt_mul_of_pos_left ht' ht]) hL
  refine ⟨t, ht, Real.tendsto_exp_atBot.comp ?_⟩
  refine tendsto_atBot_mono' _ ?_ h3
  filter_upwards [budget, hm.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0)),
    hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n h hn hn'
  change -1 < M n at hn
  change M n < 1 at hn'
  have hp : 0 < 1-(M n)^2 := by nlinarith
  have hh : 0 ≤ coeff x y (M n) t := by unfold coeff; positivity
  rw [scale]
  nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg ht.le hh)]

end Signs

end Tile
end

/-! ## 25. Limit of the hidden-index test -/

open Finset Real
noncomputable section
namespace Tile

namespace Signs
open Filter Testing
open scoped Topology

/-- At zero shift the first change of measure is unnecessary. -/
theorem unshifted {J : Type} [Fintype J] [DecidableEq J] (q : Law J)
    (m : ℕ) (F : (J → Fin m → Bool) → ℝ) (hf : ∀ r, 0 ≤ F r) (hu : ∀ r, F r ≤ 1)
    {y M : ℝ} (hy : |y| ≤ M) (hm : M < 1)
    (d : ℝ) {u : ℝ} (ht : 0 ≤ u) :
    (refLaw J m).E F ≤
      exp d * q.E (fun j => (refLaw J m).E (fun r => likelihood y (r j) * F r)) +
      exp (-u*d + m*drift 0 y M u) := by
  let p := refLaw J m
  let E := exp (-u*d + m*drift 0 y M u)
  have h (j : J) : p.E F ≤ exp d * p.E (fun r => likelihood y (r j)*F r) + E := by
    have h0 : |(0:ℝ)| ≤ M := by rw [abs_zero]; exact (abs_nonneg _).trans hy
    have he : p.E (fun r => tail (exp d * likelihood y (r j)) (likelihood 0 (r j))) ≤ E :=
      (Law.marginal (fun _ : J => fair.iid m) j
        (fun s => tail (exp d * likelihood y s) (likelihood 0 s))).le.trans
          (likelihood_tail h0 hy hm m d ht)
    refine le_trans ?_ (add_le_add_left he _)
    rw [← p.scale, ← p.add]
    apply p.mono
    intro r
    have e : likelihood 0 (r j) = 1 := by simp [likelihood, factor]
    have hp := likelihood_pos (hy.trans_lt hm) (r j)
    rw [tail, e, ← mul_assoc]
    split
    · rw [add_zero]
      exact le_mul_of_one_le_left (hf r) (by assumption)
    · exact (hu r).trans (le_add_of_nonneg_left (by have := hf r; positivity))
  have hq := q.mono h
  rw [q.const, q.add, q.scale, q.const] at hq
  exact hq

/-- The sign-test limit conditional on the shifted test being rare.
Both the number of classes and the observation budget may vary. -/
theorem test_limit {L M q : ℕ → ℝ} {m h : ℕ → ℕ}
    (J : ∀ n, Law (Fin (h n)))
    (F : ∀ n, (Fin (h n) → Fin (m n) → Bool) → ℝ)
    (hf : ∀ n r, 0 ≤ F n r) (hu : ∀ n r, F n r ≤ 1)
    (hL : Tendsto L atTop atTop) (hm : Tendsto M atTop (𝓝 0))
    {c t a x y : ℝ} (hc : 0 ≤ c) (hx : c*t^2/2 < x ∨ t = 0)
    (hy : c*(t-a)^2/2 < y)
    (budget : ∀ᶠ n in atTop, (m n:ℝ)*(q n)^2 ≤ c*L n)
    (shifts : ∀ᶠ n in atTop, |t*q n| ≤ M n ∧ |a*q n| ≤ M n)
    (weights : ∀ᶠ n in atTop, ∀ j, (J n).mass j ≤ exp (-x*L n))
    (rare : ∀ᶠ n in atTop,
      (J n).E (fun j => (refLaw (Fin (h n)) (m n)).E (fun r =>
        likelihood (a*q n) (r j) * F n r)) ≤ exp (-y*L n)) :
    Tendsto (fun n => (refLaw (Fin (h n)) (m n)).E (F n)) atTop (𝓝 0) := by
  obtain ⟨d, hd, hd'⟩ := exists_between hy
  obtain ⟨u, hu0, h2⟩ := decay hL hm hc hd budget
  have dec (b x : ℝ) (hb : b < x) :
      Tendsto (fun n => exp (b*L n)*exp (-x*L n)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_atBot.comp
      ((tendsto_const_nhds (x := b-x)).neg_mul_atTop (sub_neg.mpr hb) hL)
    exact h0.congr fun n => by simp [sub_mul, sub_eq_add_neg, add_mul, exp_add]
  have h3 := (dec d y hd').add h2
  have h4 := hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  rw [Metric.tendsto_nhds]
  intro ε he
  have hn (n) : 0 ≤ (refLaw (Fin (h n)) (m n)).E (F n) :=
    sum_nonneg fun i _ => mul_nonneg (Law.nn _ _) (hf n i)
  rcases hx with hx|hx
  · obtain ⟨b, hb, hb'⟩ := exists_between hx
    obtain ⟨z, hz, h1⟩ := decay hL hm hc (x := t) (y := 0)
      (b := b) (by simpa using hb) budget
    have hl := (h3.add (tendsto_const_nhds (x := ε/2))).add
      (((dec b x hb').add (h1.const_mul 2)).div_const (ε/2))
    have le := hl.eventually (gt_mem_nhds (by simp; linarith : 0+0+ε/2 +
      (0+2*(0:ℝ))/(ε/2) < ε))
    filter_upwards [le, h4, shifts, weights, rare] with n hle hm' hs hw hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn n)]
    have hf' := finite_test (J n) hw (m n) (F n) (hf n) (hu n) hs.1 hs.2
      hm' (b*L n) (d*L n) hz.le hu0.le (half_pos he)
    simp only [zero_mul] at hle
    exact lt_of_le_of_lt (hf'.trans (add_le_add_right (add_le_add_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hr (exp_pos _).le) _) _) _)) hle
  · subst t
    simp only [zero_mul] at h3
    filter_upwards [h3.eventually (gt_mem_nhds (by simpa using he : (0:ℝ)+0 < ε)),
      h4, shifts, rare] with n hle hm' hs hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn n)]
    have hf' := unshifted (J n) (m n) (F n) (hf n) (hu n) hs.2 hm' (d*L n) hu0.le
    exact lt_of_le_of_lt (hf'.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hr (exp_pos _).le) _)) hle

end Signs

end Tile
end

/-! ## 26. Distinguished-class miss bound -/

open Finset Real
noncomputable section
namespace Tile

namespace Miss
variable {I J K C : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype C]

/-- A centered sum of independent, possibly non-identically distributed
columns, including degenerate columns. -/
theorem independent [DecidableEq C] (p : C → Law I) (x : C → I → ℝ)
    {u : C → ℝ} (hx : ∀ c i, |x c i| ≤ u c) {V : ℝ}
    (hv : ∑ c, (u c)^2 ≤ V) (t : ℝ) :
    (Law.pi p).E (fun r => exp (t * ∑ c, (x c (r c) - (p c).E (x c)))) ≤
      exp (t^2*V/2) := by
  have h (r : C → I) : exp (t * ∑ c, (x c (r c) - (p c).E (x c))) =
      ∏ c, exp (t * (x c (r c) - (p c).E (x c))) := by rw [mul_sum, exp_sum]
  rw [Law.cong _ h, Law.pi_prod p (fun c i => exp (t*(x c i - (p c).E (x c))))]
  refine (prod_le_prod (fun c _ => ((p c).pos (fun _ => exp_pos _)).le)
    (fun c _ => (p c).mgf (x c) (hx c) t)).trans ?_
  rw [← exp_sum, ← sum_div, ← mul_sum]
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (by norm_num))

theorem powers [Nonempty K] {H : ℕ} (hh : 1 ≤ H) (f : K → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ k, f k)^H ≤ (Fintype.card K:ℝ)^H *
      ((Fintype.card K:ℝ)⁻¹ * ∑ k, f k^H) := by
  have hp : 0 < (Fintype.card K:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : ∑ _k : K, (Fintype.card K:ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← div_eq_mul_inv, div_self hp.ne']
  have h := (convexOn_rpow (show 1 ≤ (H:ℝ) by exact_mod_cast hh)).map_sum_le
    (fun _ _ => (inv_pos.mpr hp).le) hw (p := f) (fun k _ => hf k)
  simp only [smul_eq_mul, ← mul_sum, Real.rpow_natCast] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (pow_pos hp H).le)
  rw [← mul_pow, ← mul_assoc, ← div_eq_mul_inv, div_self hp.ne', one_mul]

/-- Equation (6) with arbitrary dependence among outside scores. X denotes
the distinguished centered fluctuation, Y the outside centered fluctuations.
The shift aL and offset differences enter through b. -/
theorem outside [Nonempty K] {H : ℕ} (hh : 1 ≤ H) (p : Law I) (q : Law J)
    (X : I → ℝ) (Y : K → J → ℝ) (b : K → ℝ) {V D : ℝ}
    (hx : p.E (fun i => exp (-(H:ℝ) * X i)) ≤ exp ((H:ℝ)^2*V/2))
    (hy : ∀ k, q.E (fun j => exp ((H:ℝ) * Y k j)) ≤ exp ((H:ℝ)^2*V/2))
    (hb : ∀ k, b k ≤ D) :
    p.E (fun i => q.E (fun j => (∑ k, exp (b k + Y k j - X i))^H)) ≤
      ((Fintype.card K:ℝ) * exp (D + H*V))^H := by
  let f := fun k i j => exp (b k + Y k j - X i)
  let n := (Fintype.card K:ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have h (k) : p.E (fun i => q.E (fun j => (f k i j)^H)) ≤ exp (D+H*V)^H := by
    have eq (i j) : (f k i j)^H =
        exp ((H:ℝ)*b k) * (exp (-(H:ℝ)*X i) * exp ((H:ℝ)*Y k j)) := by
      dsimp only [f]
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    simp only [eq, Law.scale]
    let a := q.E (fun j => exp ((H:ℝ)*Y k j))
    rw [p.cong (f := fun i => exp (-(H:ℝ)*X i) * a)
      (g := fun i => a * exp (-(H:ℝ)*X i)) (fun _ => mul_comm _ _), p.scale]
    have h1 := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb k) (Nat.cast_nonneg H))
    have h2 := mul_le_mul (hy k) hx (p.pos (fun _ => exp_pos _)).le (exp_pos _).le
    refine (mul_le_mul h1 h2 (mul_nonneg (q.pos (fun _ => exp_pos _)).le
      (p.pos (fun _ => exp_pos _)).le) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, ← exp_add, ← exp_nat_mul]
    ring_nf
  have hj (i j) := powers hh (fun k => f k i j) (fun _ => (exp_pos _).le)
  refine (p.mono (fun i => q.mono (hj i))).trans ?_
  have eqs (i : I) := q.sumE univ (fun k j => (f k i j)^H)
  simp only [Law.scale, eqs]
  rw [p.sumE univ (fun k i => q.E (fun j => (f k i j)^H)), mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hn H).le
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun k _ => h k)
    (inv_pos.mpr hn).le).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']

end Miss

end Tile
end

#print axioms Tile.Law.mgf
#print axioms Tile.Probe.noise
#print axioms Tile.Law.inv_bound
#print axioms Tile.averaged_bound
#print axioms Tile.Law.exact_repair
#print axioms Tile.Race.local_answer
#print axioms Tile.Race.joint
#print axioms Tile.Race.batch_price
#print axioms Tile.cap_exists
#print axioms Tile.page_bound
#print axioms Tile.Anchor.total
#print axioms Tile.Anchor.price
#print axioms Tile.Scheme.exact_output
#print axioms Tile.Table.observable
#print axioms Tile.Table.batch_local
#print axioms Tile.Table.address_price
#print axioms Tile.Table.two_round
#print axioms Tile.Dual.optimum
#print axioms Tile.Dual.Opt.slack
#print axioms Tile.Dual.Opt.split
#print axioms Tile.Dual.incompatible
#print axioms Tile.Table.uniform_upper
#print axioms Tile.Asymptotic.asymptotic_upper
#print axioms Tile.Counterexample.negative
#print axioms Tile.Testing.transfer
#print axioms Tile.Signs.kl_bound
#print axioms Tile.Signs.likelihood_tail
#print axioms Tile.Signs.finite_test
#print axioms Tile.Signs.decay
#print axioms Tile.Signs.test_limit
#print axioms Tile.Miss.independent
#print axioms Tile.Miss.outside
