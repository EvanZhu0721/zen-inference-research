import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite weighted lower bounds for direction calls through delivery.
The sign score already includes the hidden bit, even on unread transcripts.
All logarithms inside Lean are natural logarithms.
-/

noncomputable section
open Finset Real
open scoped BigOperators
namespace UNPaidCorr

variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]

/-- A sign encoded by a bit. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

def coin (m : ℝ) (b : Bool) : ℝ := (1 + signVal b * m) / 2

def law (m : I → ℝ) (x : I → Bool) : ℝ := ∏ i, coin (m i) (x i)

lemma coin_mass (m : ℝ) : ∑ b, coin m b = 1 := by
  simp [Fintype.sum_bool, coin, signVal]
  ring

lemma coin_mean (m : ℝ) : ∑ b, coin m b * signVal b = m := by
  simp [Fintype.sum_bool, coin, signVal]
  ring

lemma product_test (m : I → ℝ) (f : I → Bool → ℝ) :
    ∑ x, law m x * ∏ i, f i (x i) = ∏ i, ∑ b, coin (m i) b * f i b := by
  classical
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => (prod_mul_distrib).symm

lemma law_mass (m : I → ℝ) : ∑ x, law m x = 1 := by
  simpa only [mul_one, prod_const_one, coin_mass] using product_test m (fun _ _ => 1)

lemma law_mean (m : I → ℝ) (i : I) :
    ∑ x, law m x * signVal (x i) = m i := by
  classical
  let f := fun j : I => fun b => if j = i then signVal b else (1 : ℝ)
  have he : ∀ j, (∑ b, coin (m j) b * f j b) = if j = i then m j else 1 := by
    intro j
    by_cases h : j = i <;> simp [f, h, coin, signVal] <;> ring
  have h := product_test m f
  simp_rw [he] at h
  simpa [f] using h

lemma law_pair (m : I → ℝ) {i j : I} (hne : i ≠ j) :
    ∑ x, law m x * (signVal (x i) * signVal (x j)) = m i * m j := by
  classical
  let f := fun l : I => fun b => (if l = i then signVal b else 1) *
    (if l = j then signVal b else 1)
  have he : ∀ l, (∑ b, coin (m l) b * f l b) =
      (if l = i then m l else 1) * (if l = j then m l else 1) := by
    intro l
    by_cases hi : l = i
    · subst l
      simp [f, hne, coin, signVal]
      ring
    · by_cases hj : l = j <;> simp [f, hi, hj, hne.symm, coin, signVal] <;> ring
  have h := product_test m f
  simp_rw [he] at h
  simpa only [f, prod_mul_distrib, prod_ite_eq', mem_univ, if_true] using h

/-- Equality of mixtures is tested against arbitrary functions of the whole score vector. -/
lemma mixture_test (w : T → ℝ) (m : T → I → ℝ) (v : I → ℝ)
    (hex : ∀ x, ∑ t, w t * law (m t) x = law v x) (f : (I → Bool) → ℝ) :
    ∑ t, w t * (∑ x, law (m t) x * f x) = ∑ x, law v x * f x := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← sum_mul, hex]

/-- `m t i` is the conditional mean of the signed output coordinate θ aᵢ Yᵢ.
The unread condition equates the two one-coordinate submasses. -/
structure Delivery (I T : Type*) [Fintype I] [Fintype T] [DecidableEq I] (c : ℝ) where
  w : T → ℝ
  m : T → I → ℝ
  paid : T → Bool
  nonneg : ∀ t, 0 ≤ w t
  exactLaw : ∀ x, ∑ t, w t * law (m t) x = law (fun _ => c) x
  unread : ∀ i, (∑ t, if paid t then 0 else w t * coin (m t i) true) =
    ∑ t, if paid t then 0 else w t * coin (m t i) false

variable {c : ℝ}

def Delivery.p (e : Delivery I T c) := ∑ t, if e.paid t then e.w t else 0

def Delivery.energy (e : Delivery I T c) := ∑ t, e.w t * ∑ i, e.m t i ^ 2

lemma Delivery.mass (e : Delivery I T c) : ∑ t, e.w t = 1 := by
  simpa only [mul_one, law_mass] using mixture_test e.w e.m _ e.exactLaw (fun _ => 1)

lemma Delivery.mean (e : Delivery I T c) (i : I) : ∑ t, e.w t * e.m t i = c := by
  simpa only [law_mean] using
    mixture_test e.w e.m _ e.exactLaw (fun x => signVal (x i))

lemma Delivery.cross (e : Delivery I T c) {i j : I} (h : i ≠ j) :
    ∑ t, e.w t * (e.m t i * e.m t j) = c ^ 2 := by
  simpa only [law_pair _ h, sq] using
    mixture_test e.w e.m _ e.exactLaw (fun x => signVal (x i) * signVal (x j))

lemma Delivery.paid_mean (e : Delivery I T c) (i : I) :
    ∑ t, (if e.paid t then e.w t else 0) * e.m t i = c := by
  have h := sub_eq_zero.mpr (e.unread i)
  rw [← sum_sub_distrib] at h
  calc
    _ = (∑ t, e.w t * e.m t i) - 0 := by
      conv_rhs => rw [← h, ← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      cases hp : e.paid t <;> simp [coin, signVal, hp]
      ring
    _ = c := by rw [e.mean, sub_zero]


/-- Cauchy with a subprobability weight. The total mass may vanish. -/
lemma weighted_square (w f : T → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (∑ t, w t * f t) ^ 2 ≤ (∑ t, w t) * ∑ t, w t * f t ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun t => √(w t)) (fun t => √(w t) * f t)
  simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hw _)] using h

/-- Only off-diagonal moments have to pass unchanged through the posterior. -/
lemma Delivery.second (e : Delivery I T c) :
    ∑ t, e.w t * (∑ i, e.m t i) ^ 2 =
      e.energy + Fintype.card I * ((Fintype.card I : ℝ) - 1) * c ^ 2 := by
  have row (i : I) : ∑ t, e.w t * (e.m t i * ∑ j, e.m t j) =
      (∑ t, e.w t * e.m t i ^ 2) + ((Fintype.card I : ℝ) - 1) * c ^ 2 := by
    simp_rw [mul_sum]
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    simp only [← sq]
    congr 1
    calc
      _ = ∑ _j ∈ univ.erase i, c ^ 2 :=
        sum_congr rfl fun j hj => e.cross (ne_of_mem_erase hj).symm
      _ = _ := by
        have hi : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
        simp [card_erase_of_mem, Nat.cast_sub hi]
  unfold energy
  simp_rw [sq (∑ i, e.m _ i), sum_mul, mul_sum]
  rw [sum_comm]
  simp_rw [← mul_sum, row]
  rw [sum_add_distrib, sum_comm]
  simp [mul_assoc, mul_sum]

theorem Delivery.correlation (e : Delivery I T c) :
    ((Fintype.card I : ℝ) * c) ^ 2 ≤
      e.p * (e.energy + Fintype.card I * ((Fintype.card I : ℝ) - 1) * c ^ 2) := by
  let u := fun t => if e.paid t then e.w t else 0
  have hu (t : T) : 0 ≤ u t := by dsimp only [u]; split <;> simp [e.nonneg]
  have mean : (∑ t, u t * ∑ i, e.m t i) = Fintype.card I * c := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp only [u, e.paid_mean, sum_const, card_univ, nsmul_eq_mul]
  rw [← e.second, ← mean]
  refine (weighted_square u _ hu).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sum_nonneg fun t _ => hu t))
  dsimp only [u]
  split <;> simp [e.nonneg]


/-! A finite adaptive experiment. A node can randomize freely or request a
fresh sign. The state records latent means before including θ and the word. -/

def update (l m : ℝ) (b : Bool) := (m + signVal b * l) / (1 + signVal b * (l * m))

lemma coin_nonneg {m : ℝ} (hm : m ^ 2 ≤ 1) (b : Bool) : 0 ≤ coin m b := by
  cases b <;> simp [coin, signVal] <;> nlinarith [sq_nonneg (m - 1), sq_nonneg (m + 1)]

lemma update_bounded {l m : ℝ} (hl : l ^ 2 ≤ 1) (hm : m ^ 2 ≤ 1) (b : Bool) :
    update l m b ^ 2 ≤ 1 := by
  unfold update
  rw [div_pow]
  by_cases h : 1 + signVal b * (l * m) = 0
  · simp [h]
  rw [div_le_iff (sq_pos_of_ne_zero h), one_mul]
  have h' := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hm)
  cases b <;> simp [signVal] <;> nlinarith only [h']

/-- A joint-mass identity for a single query. It also holds when the outcome
has zero predictive mass, so it requires no convention for conditioning there. -/
lemma coin_update {l m : ℝ} (hl : l ^ 2 ≤ 1) (hm : m ^ 2 ≤ 1) (a b : Bool) :
    coin m a * coin (l * signVal a) b = coin (l*m) b * coin (update l m b) a := by
  have ht : (m + signVal b*l)^2 ≤ (1 + signVal b*(l*m))^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hm)
    cases b <;> simp [signVal] <;> nlinarith only [h]
  have h : (1 + signVal b*(l*m)) * update l m b = m + signVal b*l := by
    by_cases hz : 1 + signVal b*(l*m) = 0
    · rw [hz, zero_mul]
      rw [hz] at ht
      nlinarith only [ht]
    exact mul_div_cancel₀ _ hz
  unfold coin
  cases a <;> simp only [signVal, if_true, Bool.false_eq_true, if_false] at * <;> linarith only [h]

theorem posterior_update {l : ℝ} (a : I → ℝ) (i : I) (x : I → Bool) (b : Bool)
    (hl : l^2 ≤ 1) (ha : a i ^ 2 ≤ 1) :
    law a x * coin (l * signVal (x i)) b = coin (l*a i) b *
      law (Function.update a i (update l (a i) b)) x := by
  have hrest : (∏ j ∈ univ.erase i, coin (Function.update a i (update l (a i) b) j) (x j)) =
      ∏ j ∈ univ.erase i, coin (a j) (x j) :=
    prod_congr rfl fun j hj => by rw [Function.update_noteq (ne_of_mem_erase hj)]
  unfold law
  rw [← mul_prod_erase _ _ (mem_univ i)]
  conv_rhs => rhs; rw [← mul_prod_erase _ _ (mem_univ i), hrest, Function.update_same]
  rw [mul_right_comm, coin_update hl ha, mul_assoc]

lemma query_energy {l m : ℝ} (hl : l ^ 2 ≤ 1) (hm : m ^ 2 ≤ 1) :
    coin (l*m) true * update l m true ^ 2 + coin (l*m) false * update l m false ^ 2
      ≤ m ^ 2 + l ^ 2 := by
  have hprod : (l*m)^2 ≤ m^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hl
  rcases hm.eq_or_lt with he | hlt
  · have h (b : Bool) := mul_le_of_le_one_right (coin_nonneg (hprod.trans hm) b)
      (update_bounded hl hm b)
    have hmass := coin_mass (l*m)
    rw [Fintype.sum_bool] at hmass
    linarith [h true, h false, sq_nonneg l]
  have hden : 0 < 1 - (l*m)^2 := sub_pos.mpr (hprod.trans_lt hlt)
  have hp : 1 + l*m ≠ 0 := by nlinarith
  have hn : 1 - l*m ≠ 0 := by nlinarith
  have key :
      (coin (l*m) true * update l m true ^ 2 + coin (l*m) false * update l m false ^ 2
        - m^2) * (1 - (l*m)^2) = l^2 * (1-m^2)^2 := by
    simp only [coin, update, signVal, if_true, Bool.false_eq_true, if_false,
      one_mul, neg_one_mul, ← sub_eq_add_neg]
    field_simp
    ring
  have hsmall : (1 - m^2)^2 ≤ 1 - (l*m)^2 := by
    nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm)]
  apply (mul_le_mul_right hden).mp
  linarith only [key, mul_le_mul_of_nonneg_left hsmall (sq_nonneg l)]


def blend (p : ℝ) (u v : T → ℝ) : T → ℝ := fun t => p * u t + (1-p) * v t

/-- A bounded binary experiment. Output signs may flip any posterior coordinate
at delivery, preserving its square. Both continuation trees may query again. -/
inductive Trace [DecidableEq T] (m : T → I → ℝ) (l : ℝ) :
    (I → ℝ) → (T → ℝ) → ℝ → Prop where
  | finish (a : I → ℝ) (t : T) (h : ∀ i, m t i ^ 2 = a i ^ 2) :
      Trace m l a (fun u => if u = t then 1 else 0) 0
  | fork {a u v x y} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
      (left : Trace m l a u x) (right : Trace m l a v y) :
      Trace m l a (blend p u v) (p*x + (1-p)*y)
  | ask {a : I → ℝ} {u v x y} (i : I)
      (left : Trace m l (Function.update a i (update l (a i) true)) u x)
      (right : Trace m l (Function.update a i (update l (a i) false)) v y) :
      Trace m l a (blend (coin (l*a i) true) u v)
        (1 + coin (l*a i) true*x + coin (l*a i) false*y)

lemma blend_sum (p : ℝ) (u v f : T → ℝ) :
    ∑ t, blend p u v t * f t =
      p * (∑ t, u t * f t) + (1-p) * (∑ t, v t * f t) := by
  simp only [blend, add_mul, sum_add_distrib, mul_sum, mul_assoc]

lemma replace_energy (a : I → ℝ) (i : I) (z : ℝ) :
    ∑ j, (Function.update a i z j)^2 = (∑ j, a j ^ 2) - a i ^ 2 + z ^ 2 := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => a j ^ 2) (mem_univ i)]
  rw [Function.update_same, add_sub_cancel_left, add_comm]
  exact congrArg (· + z ^ 2) (sum_congr rfl fun j hj => by
    rw [Function.update_noteq (ne_of_mem_erase hj)])

lemma Trace.energy_bound [DecidableEq T] {m : T → I → ℝ} {a : I → ℝ} {w : T → ℝ}
    {l D : ℝ} (tr : Trace m l a w D) (hl : l ^ 2 ≤ 1) (ha : ∀ i, a i ^ 2 ≤ 1) :
    ∑ t, w t * (∑ i, m t i ^ 2) ≤ (∑ i, a i ^ 2) + l ^ 2 * D := by
  induction tr with
  | finish a t h => simp [h]
  | fork p hp hp' _ _ ih jh =>
    rw [blend_sum]
    linarith only [mul_le_mul_of_nonneg_left (ih ha) hp,
      mul_le_mul_of_nonneg_left (jh ha) (sub_nonneg.mpr hp')]
  | @ask a u v x y i _ _ ih jh =>
    have hb (b : Bool) (j : I) :
        Function.update a i (update l (a i) b) j ^ 2 ≤ 1 := by
      by_cases h : j = i
      · subst j
        rw [Function.update_same]
        exact update_bounded hl (ha i) b
      rw [Function.update_noteq h]
      exact ha j
    have hc (b : Bool) : 0 ≤ coin (l*a i) b := by
      apply coin_nonneg
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) hl).trans (ha i)
    have h1 := ih (hb true)
    have h2 := jh (hb false)
    rw [replace_energy] at h1 h2
    have hmass := coin_mass (l*a i)
    rw [Fintype.sum_bool] at hmass
    rw [blend_sum, show 1 - coin (l*a i) true = coin (l*a i) false by linarith only [hmass]]
    linarith only [mul_le_mul_of_nonneg_left h1 (hc true),
      mul_le_mul_of_nonneg_left h2 (hc false), query_energy hl (ha i),
      congrArg (fun z => z * ((∑ j, a j ^ 2) - a i ^ 2)) hmass]


lemma correlation_algebra {n r s l p D E : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hs : 0 < s) (hl : 0 < l) (hp : 0 ≤ p) (hscale : n * c ^ 2 = (r*s)^2 * l^2)
    (hc : (n*c)^2 ≤ p * (E + n*(n-1)*c^2)) (he : E ≤ l^2 * D) :
    0 < p ∧ n * (r*s)^2 * (1/p - 1 + 1/n) ≤ D := by
  have h : n * (r*s)^2 * l^2 ≤ p * (l^2 * D + (n-1)*(r*s)^2*l^2) := by
    calc
      _ = n * (n * c^2) := by rw [hscale]; ring
      _ = (n*c)^2 := by ring
      _ ≤ _ := hc
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hp
        rw [mul_assoc (n-1), ← hscale]
        linarith only [he]
  have hpos : 0 < p := by
    by_contra! hneg
    rw [le_antisymm hneg hp, zero_mul] at h
    exact (not_lt.mpr h) (by positivity)
  refine ⟨hpos, ?_⟩
  apply (mul_le_mul_right (show 0 < p*l^2 by positivity)).mp
  calc
    _ = n*(r*s)^2*l^2 - p*((n-1)*(r*s)^2*l^2) := by field_simp; ring
    _ ≤ _ := by linarith only [h]

/-- Equation (3) for arbitrary finite transcript weights and a certified tree.
Here r² = n d². No positivity of the read probability is assumed. -/
theorem paid_correlation [DecidableEq T] {d r s l D : ℝ}
    (e : Delivery I T (d*s*l)) (tr : Trace e.m l (fun _ => 0) e.w D)
    (hn : 0 < (Fintype.card I : ℝ)) (hr : 0 < r)
    (hrd : r^2 = Fintype.card I * d^2) (hs : 0 < s) (hl : 0 < l) (hu : l ≤ 1) :
    0 < e.p ∧ (Fintype.card I : ℝ) * (r*s)^2 *
      (1/e.p - 1 + 1/(Fintype.card I : ℝ)) ≤ D := by
  apply correlation_algebra hn hr hs hl _ _ e.correlation
  · simpa [Delivery.energy] using tr.energy_bound (by nlinarith) (by simp)
  · exact sum_nonneg fun t _ => by split <;> simp [e.nonneg]
  · rw [mul_pow r, hrd]
    ring


/-! The product overlap bound, using the fair word as reference. -/

def likelihood (c : ℝ) (x : I → Bool) := ∏ i, (1 + signVal (x i) * c)

lemma density (x : I → Bool) :
    law (fun _ => c) x = law (fun _ => 0) x * likelihood c x := by
  unfold likelihood law
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold coin
  ring

lemma fair_nonneg (x : I → Bool) : 0 ≤ law (fun _ => 0) x :=
  prod_nonneg fun _ _ => coin_nonneg (by norm_num) _

lemma likelihood_second (I : Type*) [Fintype I] [DecidableEq I] (c : ℝ) :
    ∑ x : I → Bool, law (fun _ => 0) x * likelihood c x ^ 2 = (1+c^2)^Fintype.card I := by
  have h : (∑ b, coin 0 b * (1 + signVal b * c)^2) = 1+c^2 := by
    simp [coin, signVal]
    ring
  unfold likelihood
  simp_rw [← prod_pow]
  rw [product_test (fun _ => 0) (fun _ b => (1 + signVal b * c)^2)]
  simp only [h, prod_const, card_univ]

lemma exp_linear {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : exp x ≤ 1 + 4*x := by
  have hhalf : exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg, ← one_div, le_div_iff (exp_pos _)] at h
    linarith
  have hx4 : exp x ≤ 4 := calc
    _ ≤ exp (1/2 + 1/2) := exp_le_exp.mpr (by linarith)
    _ ≤ 4 := by rw [Real.exp_add]; nlinarith [exp_pos (1/2)]
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, ← one_div, le_div_iff (exp_pos _)] at h
  nlinarith

lemma product_l1 (I : Type*) [Fintype I] [DecidableEq I] {u : ℝ}
    (hc : (Fintype.card I : ℝ) * c^2 = u^2) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∑ x : I → Bool, |law (fun _ => c) x - law (fun _ => 0) x| ≤ 2*u := by
  let q := fun x : I → Bool => law (fun _ => 0) x
  have he : ∑ x : I → Bool, q x * likelihood c x = 1 := by
    simpa only [density (c := c)] using law_mass (fun _ : I => c)
  have hq : ∑ x, q x = 1 := law_mass _
  have hpow : (1+c^2)^Fintype.card I ≤ 1 + 4*u^2 := calc
    _ ≤ exp (c^2) ^ Fintype.card I :=
      pow_le_pow_left (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _
    _ ≤ _ := by rw [← Real.exp_nat_mul, hc]; exact exp_linear (sq_nonneg _) (by nlinarith)
  have hw := weighted_square q (fun x => |likelihood c x - 1|) fair_nonneg
  have hv (x : I → Bool) : q x * |likelihood c x - 1| ^ 2 =
      q x * likelihood c x ^ 2 - 2 * (q x * likelihood c x) + q x := by
    rw [sq_abs]
    ring
  simp_rw [hv, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq, he] at hw
  have h2 : ∑ x, q x * likelihood c x ^ 2 = (1+c^2)^Fintype.card I := likelihood_second I c
  rw [h2] at hw
  have hsub (x : I → Bool) : |law (fun _ => c) x - law (fun _ => 0) x| =
      q x * |likelihood c x - 1| := by
    rw [density (c := c), ← mul_sub_one, abs_mul, abs_of_nonneg (fair_nonneg x)]
  simp_rw [hsub]
  nlinarith

/-- Total variation of the two product endpoints in coordinates aᵢYᵢ. -/
def price (I : Type*) [Fintype I] [DecidableEq I] (c : ℝ) : ℝ :=
  (∑ x : I → Bool, |law (fun _ => c) x - law (fun _ => -c) x|) / 2

lemma price_overlap (I : Type*) [Fintype I] [DecidableEq I] (c : ℝ) :
    price I c = 1 - ∑ x, min (law (fun _ : I => c) x) (law (fun _ => -c) x) := by
  have h (p q : ℝ) : |p-q| = p + q - 2*min p q := by
    rcases le_total p q with he | he
    · rw [abs_of_nonpos (sub_nonpos.mpr he), min_eq_left he]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr he), min_eq_right he]
    ring
  unfold price
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, law_mass]
  ring

theorem price_upper (I : Type*) [Fintype I] [DecidableEq I] {u : ℝ}
    (hc : (Fintype.card I : ℝ) * c^2 = u^2) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    price I c ≤ 2*u := by
  unfold price
  have h := product_l1 I hc hu hu'
  have h' := product_l1 I (c := -c) (by rw [neg_sq, hc]) hu hu'
  apply (div_le_iff (by norm_num : (0:ℝ) < 2)).mpr
  have hsum := add_le_add h h'
  rw [← sum_add_distrib] at hsum
  rw [mul_two]
  refine le_trans (sum_le_sum fun x _ => ?_) hsum
  rw [abs_sub_comm (law (fun _ => -c) x)]
  exact abs_sub_le _ _ _


/-- One implementation instance on the sign family. T can change with the test.
D dominates the expected number of requests in the tree. -/
def Test (I : Type*) [Fintype I] [DecidableEq I] (d s l τ D : ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (e : Delivery I T (d*s*l)) (x : ℝ),
    Trace e.m l (fun _ => 0) e.w x ∧ x ≤ D ∧ e.p ≤ price I (d*s*l) + τ

/-- Testing is required only within the given conditional variance ceiling. -/
def Cover (I : Type*) [Fintype I] [DecidableEq I] (d b τ D : ℝ) : Prop :=
  ∀ s l : ℝ, 0 < s → s ≤ 1 → 0 < l → l ≤ 1 → s^2*(1-l^2) ≤ b → Test I d s l τ D

structure Scale (I : Type*) [Fintype I] (d r : ℝ) : Prop where
  size : 0 < (Fintype.card I : ℝ)
  pos : 0 < r
  small : r ≤ 1
  relation : r^2 = Fintype.card I * d^2

variable {d r s l b τ D : ℝ}

lemma Test.bound (h : Test I d s l τ D) (sc : Scale I d r)
    (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ p : ℝ, 0 < p ∧ p ≤ τ + 2*r*s*l ∧
      (Fintype.card I : ℝ) * (r*s)^2 * (1/p - 1 + 1/(Fintype.card I : ℝ)) ≤ D := by
  obtain ⟨T, f, dec, e, x, tr, hx, hp⟩ := h
  obtain ⟨pos, hD⟩ := paid_correlation e tr sc.size sc.pos sc.relation hs hl hl'
  refine ⟨e.p, pos, hp.trans ?_, hD.trans hx⟩
  have hr := sc.pos
  have hu : r*s*l ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hl').trans
      ((mul_le_of_le_one_right hr.le hs').trans sc.small)
  have hscale : (Fintype.card I : ℝ) * (d*s*l)^2 = (r*s*l)^2 := by
    rw [mul_pow (r*s), mul_pow r, sc.relation]
    ring
  linarith only [price_upper I hscale (by positivity) hu]

def amplitude (r δ : ℝ) := min 1 (δ / (4*r))

lemma amplitude_split {δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    0 < amplitude r δ ∧ amplitude r δ ≤ 1 ∧
    r * amplitude r δ = min r (δ/4) ∧ min r δ / 4 ≤ r * amplitude r δ := by
  have h : r * amplitude r δ = min r (δ/4) := by
    unfold amplitude
    rw [mul_min_of_nonneg _ _ hr.le, mul_one, show r * (δ/(4*r)) = δ/4 by field_simp; ring]
  refine ⟨lt_min (by norm_num) (by positivity), min_le_left _ _, h, ?_⟩
  rw [h]
  exact le_min (by linarith [min_le_left r δ]) (by linarith [min_le_right r δ])

lemma deterministic_algebra {n δ p : ℝ} (hn : 0 < n) (hτ : 0 ≤ τ)
    (hδ : 0 < δ) (he : δ + τ = 1) (hr : 0 < r) (hp : 0 < p)
    (hmax : p ≤ τ + 2*r*amplitude r δ*1) :
    n*δ*(min r δ)^2 / (min r δ + τ) / 64 ≤
      n*(r*amplitude r δ)^2*(1/p - 1 + 1/n) := by
  obtain ⟨_, _, hmin, hlow⟩ := amplitude_split hr hδ
  have hsmall : p ≤ τ + δ/2 := by linarith [min_le_right r (δ/4)]
  have hupper : p ≤ 2*(min r δ + τ) := by
    have h : min r (δ/4) ≤ min r δ := min_le_min le_rfl (by linarith)
    linarith
  have hprice : δ / (4*(min r δ + τ)) ≤ 1/p - 1 + 1/n := by
    calc
      _ ≤ (δ/2) / p := by
        rw [div_le_div_iff (by positivity) hp]
        nlinarith only [mul_le_mul_of_nonneg_left hupper hδ.le]
      _ ≤ (1-p)/p := div_le_div_of_nonneg_right (by linarith) hp.le
      _ ≤ _ := by rw [sub_div, div_self hp.ne']; linarith [one_div_pos.mpr hn]
  have hsq := pow_le_pow_left (by positivity : 0 ≤ min r δ / 4) hlow 2
  calc
    _ = n*(min r δ/4)^2 * (δ / (4*(min r δ+τ))) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsq hn.le) hprice
      (by positivity) (by positivity)

theorem deterministic_term (sc : Scale I d r) (cov : Cover I d b τ D)
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) (ht : τ < 1) :
    (Fintype.card I : ℝ) * (1-τ) * min r (1-τ) ^ 2 / (min r (1-τ) + τ) / 64 ≤ D := by
  have hd := sub_pos.mpr ht
  obtain ⟨hs, hu, _, _⟩ := amplitude_split sc.pos hd
  have h := cov _ 1 hs hu (by norm_num) le_rfl (by simpa using hb)
  obtain ⟨p, hp, hmax, hD⟩ := h.bound sc hs hu (by norm_num) le_rfl
  exact (deterministic_algebra sc.size hτ hd (by ring) sc.pos hp hmax).trans hD


/-- Elementary right-limit lemma, so the proof never uses a test at bias zero. -/
lemma small_bias {A B C : ℝ} (h : ∀ l : ℝ, 0 < l → l ≤ 1 → A ≤ B + C*l) : A ≤ B := by
  by_contra! hlt
  by_cases hc : C ≤ 0
  · linarith [h 1 (by norm_num) le_rfl]
  have hc' : 0 < C := lt_of_not_ge hc
  have hgap : 0 < A-B := sub_pos.mpr hlt
  let l := min 1 ((A-B)/(2*C))
  have hl : 0 < l := lt_min (by norm_num) (by positivity)
  have hu : l ≤ (A-B)/(2*C) := min_le_right _ _
  rw [le_div_iff (by positivity)] at hu
  linarith only [h l hl (min_le_left _ _), hu, hgap]

lemma noise_algebra {K C n : ℝ} (hK : 0 ≤ K) (ht : 0 < τ)
    (h : ∀ l : ℝ, 0 < l → l ≤ 1 → ∃ p : ℝ,
      0 < p ∧ p ≤ τ + C*l ∧ K*(1/p - 1 + 1/n) ≤ D) :
    K * (1/τ - 1 + 1/n) ≤ D := by
  let B := D + K - K/n
  have he (p : ℝ) : K * (1/p - 1 + 1/n) = K/p + D - B := by dsimp [B]; ring
  rw [he]
  suffices hlim : K ≤ B*τ by linarith only [(div_le_iff ht).mpr hlim]
  apply small_bias (C := B*C)
  intro l hl hu
  obtain ⟨p, hp, hp', hD⟩ := h l hl hu
  rw [he] at hD
  have hB : K/p ≤ B := by linarith only [hD]
  have hpos : 0 ≤ B := (div_nonneg hK hp.le).trans hB
  calc
    K ≤ B * p := (div_le_iff hp).mp hB
    _ ≤ B * (τ + C*l) := mul_le_mul_of_nonneg_left hp' hpos
    _ = _ := by ring

theorem noise_term (sc : Scale I d r) (cov : Cover I d b τ D)
    (hb : 0 < b) (hb' : b ≤ 1) (ht : 0 < τ) :
    (Fintype.card I : ℝ) * r^2 * b * (1/τ - 1 + 1/(Fintype.card I : ℝ)) ≤ D := by
  have hs := Real.sqrt_pos.mpr hb
  have hu : √b ≤ 1 := by nlinarith [Real.sq_sqrt hb.le]
  apply noise_algebra (C := 2*r*√b) (by positivity) ht
  intro l hl hl'
  have hv : (√b)^2*(1-l^2) ≤ b := by
    rw [Real.sq_sqrt hb.le]
    exact mul_le_of_le_one_right hb.le (by nlinarith)
  have h := (cov _ _ hs hu hl hl' hv).bound sc hs hu hl hl'
  rw [mul_pow, Real.sq_sqrt hb.le, ← mul_assoc] at h
  exact h


/-! Randomly changing k depths. A uniform injection J ↪ I orders the k
selected coordinates. This ordering has no cost in the bound. -/

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma slot_uniform (j : J) (v : I → ℝ) :
    (Fintype.card I : ℝ) * (∑ f : J ↪ I, v (f j)) =
      (Fintype.card (J ↪ I) : ℝ) * ∑ i, v i := by
  let count := fun i => ∑ f : J ↪ I, if f j = i then (1:ℝ) else 0
  have same (i i' : I) : count i = count i' := by
    let e := Equiv.swap i i'
    apply Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl J) e)
    intro f
    have h : e (f j) = i' ↔ f j = i := by
      rw [← show e i = i' from Equiv.swap_apply_left i i', e.apply_eq_iff_eq]
    change (if f j = i then (1:ℝ) else 0) = if e (f j) = i' then 1 else 0
    simp only [h]
  have total (i : I) : (Fintype.card I : ℝ) * count i = Fintype.card (J ↪ I) := by
    calc
      _ = ∑ _ : I, count i := by simp
      _ = ∑ a, count a := sum_congr rfl fun a _ => same i a
      _ = _ := by dsimp only [count]; rw [sum_comm]; simp
  have decomp : (∑ f : J ↪ I, v (f j)) = ∑ i, count i * v i := by
    dsimp only [count]
    simp_rw [sum_mul]
    rw [sum_comm (s := (univ : Finset I))]
    simp
  rw [decomp, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← mul_assoc, total]

def hits (N : T → I → ℕ) (t : T) (f : J ↪ I) := ∑ j, N t (f j)

lemma total_hits (J : Type*) [Fintype J] [DecidableEq J] (w : T → ℝ) (N : T → I → ℕ)
    (hn : 0 < (Fintype.card I : ℝ)) :
    (∑ f : J ↪ I, ∑ t, w t * (hits N t f : ℝ)) =
      Fintype.card (J ↪ I) * ((Fintype.card J : ℝ) / Fintype.card I) *
        ∑ t, w t * ∑ i, (N t i : ℝ) := by
  have one (t : T) : ∑ f : J ↪ I, (hits N t f : ℝ) =
      Fintype.card (J ↪ I) * ((Fintype.card J : ℝ) / Fintype.card I) * ∑ i, (N t i : ℝ) := by
    simp only [hits, Nat.cast_sum]
    rw [sum_comm]
    apply (mul_right_inj' hn.ne').mp
    rw [mul_sum]
    simp_rw [slot_uniform (v := fun i => (N t i : ℝ)), sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun t _ => by rw [← mul_sum, one]; ring


/-- The supporting line at M, in units of calls. -/
lemma survival_tangent (M : ℝ) (h : ℕ) :
    exp (-M * log 2) * (1 + (M - h)*log 2) ≤ (1/2 : ℝ)^h := by
  calc
    _ ≤ exp (-M * log 2) * exp ((M - h)*log 2) :=
      mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _) (exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, show -M * log 2 + (M - h) * log 2 = -(h * log 2) by ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
        one_div, inv_pow]

lemma survival_average (J : Type*) [Fintype J] [DecidableEq J]
    (w : T → ℝ) (N : T → I → ℕ) {q M : ℝ} (hw : ∀ t, 0 ≤ w t)
    (hq : ∑ t, w t = q)
    (hm : (∑ f : J ↪ I, ∑ t, w t * (hits N t f : ℝ)) ≤
      (Fintype.card (J ↪ I) : ℝ) * (q*M)) :
    Fintype.card (J ↪ I) * (q * exp (-M * log 2)) ≤
      ∑ f : J ↪ I, ∑ t, w t * (1/2 : ℝ)^hits N t f := by
  have hlin (f : J ↪ I) :
      exp (-M*log 2) * (q + (q*M - ∑ t, w t * (hits N t f : ℝ))*log 2) ≤
        ∑ t, w t * (1/2 : ℝ)^hits N t f := by
    rw [← hq]
    simp only [sum_mul, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun t _ => ?_
    convert mul_le_mul_of_nonneg_left (survival_tangent M (hits N t f)) (hw t) using 1
    ring
  refine le_trans ?_ (sum_le_sum fun f _ => hlin f)
  rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_sub_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hpos := mul_nonneg (sub_nonneg.mpr hm)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  linarith only [mul_nonneg (exp_pos (-M * log 2)).le hpos]

/-- Jensen on ordered subsets and old transcripts simultaneously.
Weights may be restricted to the event of a paid word in the band. -/
theorem random_depth_bound (J : Type*) [Fintype J] [DecidableEq J]
    (w : T → ℝ) (N : T → I → ℕ) (hw : ∀ t, 0 ≤ w t) {q : ℝ}
    (hmass : ∑ t, w t = q) (hq : 0 < q) (hn : 0 < (Fintype.card I : ℝ))
    (hk : Fintype.card J ≤ Fintype.card I)
    (hwork : (∑ t, w t * ∑ i, (N t i : ℝ)) ≤ D)
    (hcap : ∀ f : J ↪ I, (∑ t, w t * (1/2 : ℝ)^hits N t f) ≤
      2 ^ Fintype.card J * τ) :
    q * exp (-((Fintype.card J : ℝ) * D / (Fintype.card I * q)) * log 2)
      ≤ 2 ^ Fintype.card J * τ := by
  let M := (Fintype.card J : ℝ) * D / (Fintype.card I * q)
  have hne := Function.Embedding.nonempty_of_card_le hk
  have hF : 0 < (Fintype.card (J ↪ I) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcost : (∑ f : J ↪ I, ∑ t, w t * (hits N t f : ℝ)) ≤
      Fintype.card (J ↪ I) * (q*M) := by
    rw [total_hits J w N hn]
    refine (mul_le_mul_of_nonneg_left hwork (by positivity)).trans ?_
    dsimp only [M]
    apply le_of_eq
    field_simp
    ring
  have h := (survival_average J w N hw hmass hcost).trans
    (sum_le_sum fun f _ => hcap f)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  exact (mul_le_mul_left hF).mp h


/-! The comparison tables use the true changed means, d(1/64 + z/4). -/

def walk (y : I → Bool) := ∑ i, signVal (y i)
def band (y : I → Bool) : Prop :=
  √(Fintype.card I : ℝ)/2 ≤ walk y ∧ walk y ≤ 4*√(Fintype.card I : ℝ)

def odds (x : ℝ) := log (1+x) - log (1-x)

lemma odds_neg (x : ℝ) : odds (-x) = -odds x := by
  simp [odds, sub_eq_add_neg, add_comm]

lemma odds_bounds {x : ℝ} (hp : 0 ≤ x) (hu : x ≤ 1/2) :
    3*x/2 ≤ odds x ∧ odds x ≤ 4*x := by
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1-x := by linarith
  have hlog (y : ℝ) (hy : 0 < y) : y⁻¹ - 1 ≥ -log y := by
    simpa using Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  have h1 : (1+x)⁻¹ ≤ 1-x/2 := by
    rw [← one_div, div_le_iff ha]
    nlinarith
  have h2 : (1-x)⁻¹ ≤ 1+2*x := by
    rw [← one_div, div_le_iff hb]
    nlinarith
  unfold odds
  constructor
  · linarith only [h1, hlog _ ha, Real.log_le_sub_one_of_pos hb]
  · linarith only [h2, hlog _ hb, Real.log_le_sub_one_of_pos ha, hp]

lemma endpoint_log (v : I → ℝ) (y : I → Bool)
    (hv : ∀ i, -1 < v i ∧ v i < 1) :
    0 < law v y ∧ 0 < law (-v) y ∧
    log (law v y) - log (law (-v) y) = ∑ i, odds (signVal (y i) * v i) := by
  have hp (i : I) : 0 < 1 + signVal (y i) * v i ∧ 0 < 1 - signVal (y i) * v i := by
    cases y i <;> simp [signVal] <;> constructor <;> linarith [hv i]
  have ha (i : I) : 0 < coin (v i) (y i) := half_pos (hp i).1
  have hb (i : I) : 0 < coin ((-v) i) (y i) := by
    simpa [coin, sub_eq_add_neg] using half_pos (hp i).2
  refine ⟨prod_pos fun i _ => ha i, prod_pos fun i _ => hb i, ?_⟩
  unfold law
  rw [log_prod _ _ (fun i _ => (ha i).ne'), log_prod _ _ (fun i _ => (hb i).ne'),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [coin, Pi.neg_apply, mul_neg, ← sub_eq_add_neg, odds]
  rw [log_div (hp i).1.ne' (by norm_num), log_div (hp i).2.ne' (by norm_num)]
  ring

lemma constant_odds (c : ℝ) (y : I → Bool) :
    ∑ i, odds (signVal (y i) * c) = walk y * odds c := by
  unfold walk
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  cases y i <;> simp [signVal, odds_neg]

def changed (d : ℝ) (f : J ↪ I) (z : J → Bool) :=
  Function.extend f (fun j => d * (1/64 + signVal (z j)/4)) (fun _ => d/64)

def align (f : J ↪ I) (y : I → Bool) := fun j => !(y (f j))

lemma changed_valid (hd : 0 < d) (hu : d ≤ 1/2) (f : J ↪ I) (z : J → Bool) (i : I) :
    -1 < changed d f z i ∧ changed d f z i < 1 := by
  unfold changed
  by_cases h : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := h
    rw [f.injective.extend_apply]
    cases z j <;> norm_num [signVal] <;> constructor <;> linarith
  rw [Function.extend_apply' _ _ i h]
  constructor <;> linarith

lemma aligned_loss (hd : 0 < d) (hu : d ≤ 1/2) (f : J ↪ I) (y : I → Bool) (j : J) :
    odds (signVal (y (f j)) * changed d f (align f y) (f j)) ≤
      odds (signVal (y (f j)) * (d/64)) - d/4 := by
  unfold changed align
  rw [f.injective.extend_apply]
  have h := odds_bounds (x := d/64) (by linarith) (by linarith)
  cases y (f j) <;> norm_num [signVal, odds_neg]
  · linarith [odds_bounds (x := d * (17/64)) (by linarith) (by linarith)]
  · linarith [odds_bounds (x := d * (15/64)) (by linarith) (by linarith)]


theorem reverse_endpoint (hd : 0 < d) (hu : d ≤ 1/2)
    (hk : √(Fintype.card I : ℝ) ≤ Fintype.card J) (f : J ↪ I) (y : I → Bool)
    (hy : band y) :
    law (changed d f (align f y)) y ≤ law (-(changed d f (align f y))) y := by
  obtain ⟨hp, hm, he⟩ := endpoint_log _ y (changed_valid hd hu f (align f y))
  rw [← log_le_log_iff hp hm, ← sub_nonpos, he]
  let A := fun i => odds (signVal (y i) * changed d f (align f y) i)
  let B := fun i => odds (signVal (y i) * (d/64))
  have hdiff : ∑ i, (A i - B i) ≤ -(Fintype.card J : ℝ) * (d/4) := by
    rw [← sum_sdiff (subset_univ (univ.map f)), sum_map]
    have hz : (∑ i ∈ univ \ univ.map f, (A i - B i)) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hn : ¬∃ j, f j = i := by simpa using (mem_sdiff.mp hi).2
      dsimp only [A, B, changed]
      rw [Function.extend_apply' _ _ i hn, sub_self]
    rw [hz, zero_add]
    calc
      _ ≤ ∑ _ : J, -(d/4) := sum_le_sum fun j _ => by
        dsimp only [A, B]
        linarith only [aligned_loss hd hu f y j]
      _ = _ := by simp
  rw [sum_sub_distrib, show (∑ i, B i) = walk y * odds (d/64) from constant_odds _ _] at hdiff
  have h := odds_bounds (x := d/64) (by linarith) (by linarith)
  have hit : walk y * odds (d/64) ≤ 4*(Fintype.card J : ℝ) * (4*(d/64)) :=
    mul_le_mul (hy.2.trans (by linarith)) h.2 (by linarith) (by positivity)
  change (∑ i, A i) ≤ 0
  linarith only [hdiff, hit]


/-- Conditional probability of replaying all old replies for a fixed tape.
Only direction calls appear in this list, including the ones after the read. -/
def replay (f : J ↪ I) : List I → ℝ
  | [] => 1
  | i :: is => (if i ∈ univ.map f then 1/2 else 1) * replay f is

lemma replay_power (f : J ↪ I) (calls : List I) :
    replay f calls = (1/2 : ℝ) ^ (∑ j, calls.count (f j)) := by
  induction calls with
  | nil => simp [replay]
  | cons i is ih =>
    simp only [replay, ih, List.count_cons, sum_add_distrib, pow_add]
    rw [mul_comm]
    by_cases hi : i ∈ univ.map f
    · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      simp [hi, f.injective.eq_iff]
    · have hn (j : J) : f j ≠ i := fun he => hi (mem_map.mpr ⟨j, mem_univ _, he⟩)
      simp [hi, hn]

lemma all_calls (calls : List I) : ∑ i : I, (calls.count i : ℝ) = calls.length := by
  induction calls with
  | nil => simp
  | cons i is ih => simp [List.count_cons, sum_add_distrib, ih]

/-- A common unread sublaw and the exact per-table overlap budget. -/
structure Common (v : I → ℝ) (τ : ℝ) where
  free : (I → Bool) → ℝ
  nonneg : ∀ y, 0 ≤ free y
  plus : ∀ y, free y ≤ law v y
  minus : ∀ y, free y ≤ law (-v) y
  budget : 1 - ∑ y, free y ≤ 1 - (∑ y, min (law v y) (law (-v) y)) + τ

/-- Output-resolved domination for unchanged replies, before restricting orientations. -/
def Retains (w : T → ℝ) (Y : T → I → Bool) (calls : T → List I)
    (f : J ↪ I) {v : I → ℝ} (a : Common v τ) : Prop :=
  ∀ y, (∑ t, if Y t = y then w t * replay f (calls t) else 0) ≤ law v y - a.free y

/-- Fix the old transcript and tape. Follow its call list only up to the
first changed reply. The other continuation may use an arbitrary paid sublaw.
The unchanged branch recurses, so the list may come from an adaptive rule. -/
inductive Coupled (f : J ↪ I) (y : I → Bool) :
    List I → ((I → Bool) → ℝ) → Prop where
  | done : Coupled f y [] (fun x => if y = x then 1 else 0)
  | same {i L P} (hi : i ∉ univ.map f) (next : Coupled f y L P) :
      Coupled f y (i :: L) P
  | toss {i L P} (hi : i ∈ univ.map f) (next : Coupled f y L P)
      (Q : (I → Bool) → ℝ) (nonneg : ∀ x, 0 ≤ Q x) (mass : ∑ x, Q x ≤ 1) :
      Coupled f y (i :: L) (fun x => (P x + Q x)/2)

lemma Coupled.lower {f : J ↪ I} {y : I → Bool} {L : List I} {P : (I → Bool) → ℝ}
    (h : Coupled f y L P) (x : I → Bool) :
    (if y = x then replay f L else 0) ≤ P x := by
  induction h with
  | done => simp [replay]
  | same hi _ ih => simpa [replay, hi] using ih
  | toss hi _ Q hQ _ ih =>
    simp only [replay, if_pos hi]
    by_cases he : y = x <;> simp only [he, if_true, if_false] at ih ⊢ <;>
      linarith only [ih, hQ x]

/-- A common tape couples the old run to a comparison run. Restricting to
old paid band tapes gives a submeasure of the new paid plus output. -/
def Paired (w : T → ℝ) (Y : T → I → Bool) (calls : T → List I)
    (f : J ↪ I) {v : I → ℝ} (a : Common v τ) : Prop :=
  ∃ P : T → (I → Bool) → ℝ, (∀ t, Coupled f (Y t) (calls t) (P t)) ∧
    ∀ y, (∑ t, w t * P t y) ≤ law v y - a.free y

lemma Paired.retains {w : T → ℝ} {Y : T → I → Bool} {calls : T → List I}
    {f : J ↪ I} {v : I → ℝ} {a : Common v τ} (pair : Paired w Y calls f a)
    (hw : ∀ t, 0 ≤ w t) : Retains w Y calls f a := by
  obtain ⟨P, hp, hm⟩ := pair
  intro y
  refine le_trans (sum_le_sum fun t _ => ?_) (hm y)
  simpa only [mul_ite, mul_zero] using mul_le_mul_of_nonneg_left ((hp t).lower y) (hw t)

lemma orientation_cap (hd : 0 < d) (hu : d ≤ 1/2)
    (hk : √(Fintype.card I : ℝ) ≤ Fintype.card J)
    (w : T → ℝ) (Y : T → I → Bool) (calls : T → List I)
    (hy : ∀ t, band (Y t)) (f : J ↪ I) (z : J → Bool)
    (a : Common (changed d f z) τ) (ha : Retains w Y calls f a) :
    (∑ t, if align f (Y t) = z then w t * replay f (calls t) else 0) ≤ τ := by
  let v := changed d f z
  let u := fun t => if align f (Y t) = z then w t * replay f (calls t) else 0
  have one (y : I → Bool) : (∑ t, if Y t = y then u t else 0) ≤
      min (law v y) (law (-v) y) - a.free y := by
    by_cases h : band y ∧ align f y = z
    · have hr : law v y ≤ law (-v) y := by
        dsimp only [v]
        rw [← h.2]
        exact reverse_endpoint hd hu hk f y h.1
      rw [min_eq_left hr]
      refine le_trans (sum_le_sum fun t _ => ?_) (ha y)
      by_cases he : Y t = y <;> simp [he, u, h.2]
    · have hz (t : T) : (if Y t = y then u t else 0) = 0 := by
        by_cases he : Y t = y
        · subst y
          have hne : align f (Y t) ≠ z := fun he => h ⟨hy t, he⟩
          simp [u, hne]
        simp [he]
      simp_rw [hz, sum_const_zero]
      exact sub_nonneg.mpr (le_min (a.plus y) (a.minus y))
  have h := sum_le_sum (s := univ) fun y _ => one y
  rw [sum_comm, sum_sub_distrib] at h
  simp only [sum_ite_eq, mem_univ, if_true] at h
  refine h.trans ?_
  dsimp only [v]
  linarith only [a.budget]

lemma subset_cap (hd : 0 < d) (hu : d ≤ 1/2)
    (hk : √(Fintype.card I : ℝ) ≤ Fintype.card J)
    (w : T → ℝ) (Y : T → I → Bool) (calls : T → List I)
    (hy : ∀ t, band (Y t)) (f : J ↪ I)
    (alts : ∀ z, ∃ a : Common (changed d f z) τ, Retains w Y calls f a) :
    (∑ t, w t * (1/2 : ℝ) ^ hits (fun t i => (calls t).count i) t f) ≤
      2 ^ Fintype.card J * τ := by
  have cap (z : J → Bool) :
      (∑ t, if align f (Y t) = z then w t * replay f (calls t) else 0) ≤ τ := by
    obtain ⟨a, ha⟩ := alts z
    exact orientation_cap hd hu hk w Y calls hy f z a ha
  have h := sum_le_sum (s := univ) fun z _ => cap z
  rw [sum_comm] at h
  simpa only [sum_ite_eq, mem_univ, if_true, replay_power, hits, sum_const, card_univ,
    nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using h


/-! Fair-word moments and a polynomial lower certificate for the band. -/

def fair (f : (I → Bool) → ℝ) := ∑ y, law (fun _ => 0) y * f y

def flip (p : I → Prop) [DecidablePred p] (y : I → Bool) :=
  fun i => if p i then !(y i) else y i

lemma fair_flip (p : I → Prop) [DecidablePred p] (f : (I → Bool) → ℝ) :
    fair f = fair (fun y => f (flip p y)) := by
  have invol : Function.Involutive (flip p) := by
    intro y
    funext i
    by_cases h : p i <;> simp [flip, h]
  symm
  apply Fintype.sum_equiv (invol.toPerm)
  intro y
  simp [Function.Involutive.toPerm, law, coin]

lemma flip_sum (p : I → Prop) [DecidablePred p] (f g : (I → Bool) → ℝ)
    (h : ∀ y, f y + f (flip p y) = 2*g y) : fair f = fair g := by
  apply (mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)).mp
  rw [two_mul]
  conv_lhs => rhs; rw [fair_flip p f]
  unfold fair
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun y _ => by rw [← mul_add, h]; ring

lemma fair_linear (f g : (I → Bool) → ℝ) (a b c : ℝ) :
    fair (fun y => a*f y + b*g y + c) = a*fair f + b*fair g + c := by
  have h := law_mass (fun _ : I => 0)
  calc
    _ = a*fair f + b*fair g + c * (∑ y, law (fun _ : I => 0) y) := by
      unfold fair
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    _ = _ := by rw [h, mul_one]

def partialWalk (S : Finset I) (y : I → Bool) := ∑ i ∈ S, signVal (y i)

lemma walk_moments (S : Finset I) :
    fair (fun y => partialWalk S y ^ 2) = S.card ∧
    fair (fun y => partialWalk S y ^ 4) = 3*(S.card : ℝ)^2 - 2*S.card := by
  induction S using Finset.induction_on with
  | empty => simp [partialWalk, fair]
  | @insert i S hi ih =>
    let p := fun j => j = i
    have hold (y : I → Bool) : partialWalk S (flip p y) = partialWalk S y := by
      refine sum_congr rfl fun j hj => ?_
      have h : j ≠ i := fun he => hi (he ▸ hj)
      simp [flip, p, h]
    have hpair (y : I → Bool) :
        partialWalk (insert i S) y = signVal (y i) + partialWalk S y ∧
        partialWalk (insert i S) (flip p y) = -signVal (y i) + partialWalk S y := by
      have h (z : I → Bool) : partialWalk (insert i S) z =
          signVal (z i) + partialWalk S z := sum_insert hi
      rw [h, h, hold]
      cases hy : y i <;> simp [flip, p, hy, signVal]
    let f := fun y => partialWalk S y ^ 2
    let g := fun y => partialWalk S y ^ 4
    rw [card_insert_of_not_mem hi, Nat.cast_add, Nat.cast_one]
    constructor
    · rw [flip_sum p _ (fun y => 1*f y + 0*g y + 1), fair_linear]
      · dsimp only [f]
        rw [ih.1]
        ring
      intro y
      rw [(hpair y).1, (hpair y).2]
      cases y i <;> norm_num [f, signVal] <;> ring
    · rw [flip_sum p _ (fun y => 6*f y + 1*g y + 1), fair_linear]
      · dsimp only [f, g]
        rw [ih.1, ih.2]
        ring
      intro y
      rw [(hpair y).1, (hpair y).2]
      cases y i <;> norm_num [f, signVal] <;> ring


instance bandDecidable (y : I → Bool) : Decidable (band y) := by
  unfold band
  infer_instance

def mark (y : I → Bool) : ℝ := if band y then 1 else 0

lemma band_certificate (y : I → Bool) :
    let n : ℝ := Fintype.card I
    8*n*walk y^2 - walk y^4 - 2*n^2 ≤
      16*n^2 * (mark y + mark (flip (fun _ => True) y)) := by
  let n : ℝ := Fintype.card I
  let z := flip (fun _ => True) y
  have hz : walk z = -walk y := by
    unfold walk
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases hy : y i <;> simp [z, flip, signVal, hy]
  have hn : 0 ≤ n := Nat.cast_nonneg _
  change 8*n*walk y^2 - walk y^4 - 2*n^2 ≤ 16*n^2 * (mark y + mark z)
  have key : 8*n*walk y^2 - walk y^4 - 2*n^2 ≤ 16*n^2 := by
    nlinarith [sq_nonneg (walk y^2 - 4*n)]
  by_cases h : band y ∨ band z
  · refine key.trans (le_mul_of_one_le_right (by positivity) ?_)
    rcases h with h | h <;> simp only [mark, if_pos h] <;> split <;> norm_num
  rw [not_or] at h
  rw [mark, mark, if_neg h.1, if_neg h.2, add_zero, mul_zero]
  have hs := Real.sq_sqrt hn
  have hs' := Real.sqrt_nonneg n
  by_cases hu : 16*n ≤ walk y^2
  · nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (walk y))]
  have hmid : -4*√n ≤ walk y ∧ walk y ≤ 4*√n := by
    constructor
    · by_contra! hneg
      nlinarith [mul_nonneg (show 0 ≤ -walk y - 4*√n by linarith)
        (show 0 ≤ -walk y + 4*√n by linarith)]
    · by_contra! hpos
      nlinarith [mul_nonneg (show 0 ≤ walk y - 4*√n by linarith)
        (show 0 ≤ walk y + 4*√n by linarith)]
  have h1 : walk y < √n/2 := lt_of_not_ge fun he => h.1 ⟨he, hmid.2⟩
  have h2 : -walk y < √n/2 := lt_of_not_ge fun he =>
    h.2 ⟨by rw [hz]; exact he, by rw [hz]; exact neg_le.mp (by rw [neg_mul] at hmid; exact hmid.1)⟩
  have hsmall : 4*walk y^2 ≤ n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2.le)]
  nlinarith [mul_le_mul_of_nonneg_left hsmall hn, sq_nonneg (walk y^2)]

theorem fair_band (I : Type*) [Fintype I] [DecidableEq I]
    (hn : 0 < (Fintype.card I : ℝ)) :
    3/32 ≤ fair (mark (I := I)) := by
  let n := (Fintype.card I : ℝ)
  have h : fair (fun y : I → Bool => 8*n*walk y^2 + (-1)*walk y^4 + -(2*n^2)) ≤
      fair (fun y : I → Bool => 16*n^2 * mark y +
        16*n^2 * mark (flip (fun _ => True) y) + 0) := by
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (fair_nonneg _)
    simpa only [mul_add, neg_one_mul, add_zero, sub_eq_add_neg] using band_certificate y
  rw [fair_linear (fun y => walk y^2) (fun y => walk y^4), fair_linear mark
    (fun y => mark (flip (fun _ => True) y)), ← fair_flip (fun _ => True) mark] at h
  have hW : fair (fun y : I → Bool => walk y ^ 2) = n ∧
      fair (fun y : I → Bool => walk y ^ 4) = 3*n^2 - 2*n := walk_moments univ
  rw [hW.1, hW.2] at h
  apply (mul_le_mul_left (show 0 < n^2 from sq_pos_of_pos hn)).mp
  have hpos : 0 < n := hn
  linarith only [h, hpos]


lemma paired_law (c : ℝ) (y : I → Bool) :
    law (fun _ => c) y * law (-(fun _ => c)) y =
    law (fun _ => 0) y ^ 2 * (1-c^2)^Fintype.card I := by
  have h : (1-c^2)^Fintype.card I = ∏ _ : I, (1-c^2) := by simp
  unfold law
  rw [h, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases y i <;> simp [coin, signVal] <;> ring

lemma gap_algebra {P M Q : ℝ} (hp : 0 < P) (hm : 0 < M) (hq : 0 ≤ Q)
    (hr : 0 < r) (hlo : 3*r/256 ≤ log P - log M) (hhi : log P - log M ≤ 1/4)
    (hprod : 3/4*Q^2 ≤ P*M) : Q*r/128 ≤ P - M := by
  have he := Real.add_one_le_exp (-(log P - log M))
  rw [neg_sub, Real.exp_sub, Real.exp_log hm, Real.exp_log hp, le_div_iff hp] at he
  have h1 : 3/4*P ≤ M := by nlinarith
  have h2 : 2/3*Q ≤ M := by
    have h3 : 9/16*Q^2 ≤ M^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right h1 hm.le, hprod]
    nlinarith [sq_nonneg (M - 2/3*Q), mul_nonneg hm.le hq]
  have hx := Real.add_one_le_exp (log P - log M)
  rw [Real.exp_sub, Real.exp_log hm, Real.exp_log hp, le_div_iff hm] at hx
  have hh := mul_le_mul hlo h2 (by positivity) (by linarith)
  linarith only [hh, hx]

lemma band_gap (hd : 0 < d) (hu : d ≤ 1/2)
    (hr : 0 < r) (hr' : r ≤ 1) (he : r = d*√(Fintype.card I : ℝ))
    (y : I → Bool) (hy : band y) :
    law (fun _ => 0) y * r / 128 ≤ law (fun _ => d/64) y - law (-(fun _ => d/64)) y := by
  obtain ⟨hp, hm, hl⟩ := endpoint_log (fun _ => d/64) y (by intro; dsimp; constructor <;> linarith)
  rw [constant_odds] at hl
  have h := odds_bounds (x := d/64) (by linarith) (by linarith)
  apply gap_algebra hp hm (fair_nonneg _) hr
  · rw [hl, he]
    have hb := mul_le_mul hy.1 h.1 (by positivity) (by
      exact le_trans (by positivity) hy.1)
    linarith only [hb]
  · rw [hl]
    have hb := mul_le_mul hy.2 h.2 (by linarith) (by positivity)
    linarith only [hb, hr', he]
  · rw [paired_law, mul_comm (3/4 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hprod : (Fintype.card I : ℝ)*d^2 = r^2 := by
      rw [he, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hb := one_add_mul_le_pow (a := -((d/64)^2)) (by nlinarith) (Fintype.card I)
    rw [sub_eq_add_neg]
    refine le_trans ?_ hb
    nlinarith only [hprod, show r^2 ≤ 1 by nlinarith]


/-- w enumerates precisely the old paid plus transcripts whose outputs lie
in the band. The mass below is unconditional. -/
structure BandRun (I T : Type*) [Fintype I] [Fintype T] [DecidableEq I]
    (d τ D : ℝ) where
  old : Common (fun _ : I => d/64) τ
  w : T → ℝ
  Y : T → I → Bool
  calls : T → List I
  nonneg : ∀ t, 0 ≤ w t
  inside : ∀ t, band (Y t)
  paid : ∀ y, band y →
    (∑ t, if Y t = y then w t else 0) = law (fun _ => d/64) y - old.free y
  work : ∑ t, w t * (calls t).length ≤ D

def BandRun.q (a : BandRun I T d τ D) := ∑ t, a.w t

theorem paid_band (a : BandRun I T d τ D) (hd : 0 < d) (hu : d ≤ 1/2)
    (hn : 0 < (Fintype.card I : ℝ)) (hr : 0 < r) (hr' : r ≤ 1)
    (he : r = d*√(Fintype.card I : ℝ)) : r/2048 ≤ a.q := by
  have one (y : I → Bool) :
      law (fun _ => 0) y * mark y * (r/128) ≤ ∑ t, if a.Y t = y then a.w t else 0 := by
    by_cases hy : band y
    · rw [mark, if_pos hy, mul_one, a.paid y hy]
      linarith only [band_gap hd hu hr hr' he y hy, a.old.minus y]
    rw [mark, if_neg hy, mul_zero, zero_mul]
    exact sum_nonneg fun t _ => by split <;> simp [a.nonneg]
  have h := sum_le_sum (s := univ) fun y _ => one y
  rw [← sum_mul, sum_comm] at h
  simp only [sum_ite_eq, mem_univ, if_true] at h
  have h' : fair (mark (I := I)) * (r/128) ≤ a.q := h
  linarith only [h', mul_le_mul_of_nonneg_right (fair_band I hn) hr.le, hr]


/-- k comparison depths, with no variance promise on the comparison tables. -/
def BandRun.comparisons (a : BandRun I T d τ D) (k : ℕ) : Prop :=
  ∀ (f : Fin k ↪ I) (z : Fin k → Bool),
    ∃ alt : Common (changed d f z) τ, Paired a.w a.Y a.calls f alt

theorem changed_depths (a : BandRun I T d τ D) (hd : 0 < d) (hu : d ≤ 1/2)
    (hn : 0 < (Fintype.card I : ℝ)) (hr : 0 < r) (hr' : r ≤ 1)
    (he : r = d*√(Fintype.card I : ℝ)) {k : ℕ}
    (hk : √(Fintype.card I : ℝ) ≤ (k : ℝ)) (hk' : k ≤ Fintype.card I)
    (test : a.comparisons k) :
    r/2048 ≤ a.q ∧ 0 < τ ∧
    a.q * exp (-(k * D / (Fintype.card I * a.q)) * log 2) ≤ 2^k * τ := by
  have hq := paid_band a hd hu hn hr hr' he
  have hq' : 0 < a.q := by linarith
  have hJ : √(Fintype.card I : ℝ) ≤ Fintype.card (Fin k) := by simpa using hk
  have retained (f : Fin k ↪ I) (z : Fin k → Bool) :
      ∃ alt : Common (changed d f z) τ, Retains a.w a.Y a.calls f alt := by
    obtain ⟨alt, pair⟩ := test f z
    exact ⟨alt, pair.retains a.nonneg⟩
  have h := random_depth_bound (Fin k) a.w (fun t i => (a.calls t).count i) a.nonneg
    rfl hq' hn (by simpa using hk') (D := D) (by simpa only [all_calls] using a.work)
    (fun f => subset_cap hd hu hJ a.w a.Y a.calls a.inside f (retained f))
  rw [Fintype.card_fin] at h
  refine ⟨hq, ?_, h⟩
  by_contra! hτ
  exact (not_lt.mpr (h.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hτ)))
    (mul_pos hq' (exp_pos _))

lemma logarithmic_cost {q n : ℝ} {k : ℕ} (hq : 0 < q) (ht : 0 < τ)
    (h : q * exp (-(k*D/(n*q)) * log 2) ≤ 2^k * τ) :
    log (q/τ) ≤ ((k : ℝ) + k*D/(n*q)) * log 2 := by
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_mul hq.ne' (exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) ht.ne', Real.log_pow] at hh
  rw [Real.log_div hq.ne' ht.ne']
  linarith only [hh]


/-! First requests. Runs with no call at i have the same output sublaw
in either single-depth perturbation of the zero table. -/

structure ZeroRun (I T : Type*) [Fintype I] [Fintype T] [DecidableEq I] (d D : ℝ) where
  w : T → ℝ
  Y : T → I → Bool
  calls : T → List I
  nonneg : ∀ t, 0 ≤ w t
  mass : ∑ t, w t = 1
  work : ∑ t, w t * (calls t).length ≤ D
  silent : ∀ i b, (∑ t, if (calls t).count i = 0 ∧ Y t i = b then w t else 0) ≤
    min (coin d b) (coin (-d) b)

theorem first_calls (a : ZeroRun I T d D) : (Fintype.card I : ℝ)*d ≤ D := by
  have one (i : I) : d ≤ ∑ t, a.w t * ((a.calls t).count i : ℝ) := by
    have h := add_le_add ((a.silent i true).trans (min_le_right _ _))
      ((a.silent i false).trans (min_le_left _ _))
    rw [← sum_add_distrib] at h
    have hs : 1 - (∑ t, a.w t * ((a.calls t).count i : ℝ)) ≤
        coin (-d) true + coin d false := by
      refine le_trans ?_ h
      rw [← a.mass, ← sum_sub_distrib]
      refine sum_le_sum fun t _ => ?_
      by_cases hz : (a.calls t).count i = 0
      · cases hy : a.Y t i <;> simp [hz, hy]
      simp only [hz, false_and, if_false, add_zero, sub_nonpos]
      exact le_mul_of_one_le_right (a.nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)
    norm_num [coin, signVal] at hs
    linarith only [hs]
  have h := sum_le_sum (s := univ) fun i _ => one i
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at h
  simp_rw [← mul_sum, all_calls] at h
  exact h.trans a.work


/-! Extracting the logarithmic rate without an unspecified threshold. -/

lemma log_compare {x n k q : ℝ} (hn : 0 < n) (hx : 1 ≤ x) (hs : x^2 = n)
    (hr : 0 < r) (ht : 0 < τ) (htr : τ ≤ r) (hD : 0 ≤ D)
    (hq : r/2048 ≤ q) (hk : 0 ≤ k) (hk' : k ≤ 2*x)
    (h : log (q/τ) ≤ (k + k*D/(n*q))*log 2) :
    x*r*log (1 + r/τ) ≤ 14*n*r + 4096*D := by
  have hq' : 0 < q := by linarith
  have hratio : 1 + r/τ ≤ 2^12*(q/τ) := by
    field_simp
    rw [div_le_div_right ht]
    linarith
  have hl := log_le_log (by positivity) hratio
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  have hlog : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlin : log (1+r/τ) ≤ 14*x + k*D/(n*q) := by
    have hb := mul_le_of_le_one_right (by positivity : 0 ≤ k + k*D/(n*q)) hlog
    norm_num at hl
    linarith only [hl, h, hlog, hb, hk', hx]
  have hm : x*r*(k*D/(n*q)) ≤ 4096*D := by
    rw [← mul_div_assoc, div_le_iff (by positivity)]
    calc
      _ ≤ x*r*(2*x*D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk' hD) (by positivity)
      _ = 2*n*D*r := by rw [← hs]; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ n*D by positivity)]
  refine (mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ x*r)).trans ?_
  rw [mul_add]
  exact add_le_add (by rw [← hs]; apply le_of_eq; ring) hm

lemma moderate_slack {n : ℝ} (hn : 0 < n) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : 0 < τ) (htr : τ ≤ r) (ht' : τ ≤ 1/2)
    (hdet : n*(1-τ)*min r (1-τ)^2 / (min r (1-τ) + τ) / 64 ≤ D) :
    n*r ≤ 1024*D := by
  let g := min r (1-τ)
  have hg : r/2 ≤ g := le_min (by linarith) (by linarith)
  have hg' : g + τ ≤ 2*r := by dsimp [g]; linarith [min_le_left r (1-τ)]
  have hgpos : 0 < g := by linarith
  have hs := mul_le_mul (show 1/2 ≤ 1-τ by linarith)
    (pow_le_pow_left (by positivity : 0 ≤ r/2) hg 2) (sq_nonneg _) (by linarith)
  have h : n*r/1024 ≤ n*(1-τ)*g^2/(g+τ)/64 := by
    rw [div_right_comm, le_div_iff (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs hn.le,
      mul_le_mul_of_nonneg_left hg' (show 0 ≤ n*r by positivity)]
  linarith only [h.trans hdet]


lemma sqrt_size (n : ℕ) (hn : 0 < (n : ℝ)) :
    1 ≤ √(n : ℝ) ∧ ⌈√(n : ℝ)⌉₊ ≤ n ∧ (⌈√(n : ℝ)⌉₊ : ℝ) ≤ 2*√(n : ℝ) := by
  have hn' : 0 < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn')
  have hs := Real.sq_sqrt hn.le
  have hpos := Real.sqrt_nonneg (n : ℝ)
  have h : 1 ≤ √(n : ℝ) := by nlinarith
  exact ⟨h, Nat.ceil_le.mpr (by nlinarith), by linarith [Nat.ceil_lt_add_one hpos]⟩

lemma log_all {n x q : ℝ} {k : ℕ} (hn : 0 < n) (hx : 1 ≤ x) (hs : x^2 = n)
    (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 < τ)
    (hfirst : x*r ≤ D)
    (hdet : τ < 1 → n*(1-τ)*min r (1-τ)^2 / (min r (1-τ) + τ) / 64 ≤ D)
    (hq : r/2048 ≤ q) (hk : (k : ℝ) ≤ 2*x)
    (h : q * exp (-(k*D/(n*q)) * log 2) ≤ 2^k * τ) :
    x*r*log (1+r/τ) ≤ 18432*D := by
  have hD : 0 ≤ D := (by positivity : 0 ≤ x*r).trans hfirst
  by_cases hu : τ ≤ r ∧ τ ≤ 1/2
  · have hnD := moderate_slack hn hr hr' ht hu.1 hu.2 (hdet (by linarith [hu.2]))
    have hq' : 0 < q := by linarith
    have hl := log_compare hn hx hs hr ht hu.1 hD hq (Nat.cast_nonneg _) hk
      (logarithmic_cost hq' ht h)
    linarith only [hl, hnD]
  · have hr2 : r/τ ≤ 2 := by
      rw [div_le_iff ht]
      by_contra! hneg
      exact hu ⟨by linarith, by linarith⟩
    have hl : log (1+r/τ) ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+r/τ)]
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ x*r), hfirst, hD]


/-- The direction part of (1), with the positive part of the remaining slack. -/
def rate (n d r b τ : ℝ) : ℝ :=
  let δ := max (1-τ) 0
  let g := min r δ
  n*d + √n*r*log (1+r/τ) + n*δ*(g^2/(g+τ) + b*r^2/τ)

lemma remaining_cost {n : ℝ} (hn : 0 < n) (ht : 0 < τ) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hdet : τ < 1 → n*(1-τ)*min r (1-τ)^2 / (min r (1-τ) + τ) / 64 ≤ D)
    (hnoise : 0 < b → n*r^2*b*(1/τ - 1 + 1/n) ≤ D) :
    let δ := max (1-τ) 0
    let g := min r δ
    n*δ*(g^2/(g+τ) + b*r^2/τ) ≤ 65*D := by
  by_cases h : τ < 1
  · dsimp only
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    have hcost : n*(1-τ)*(b*r^2/τ) ≤ D := by
      rcases hb.eq_or_lt with hz | hp
      · simpa [← hz] using hD
      calc
        _ = n*r^2*b*(1/τ - 1) := by field_simp; ring
        _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity)) (by positivity)) (hnoise hp)
    rw [mul_add, ← mul_div_assoc]
    linarith only [hcost, hdet h]
  · simp only [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), mul_zero, zero_mul]
    positivity

/-- A quantitative version of the full lower bound in §2. The zero table,
the old band and the sign tests can have completely different transcript spaces. -/
theorem direction_lower_bound {U : Type*} [Fintype U] (zero : ZeroRun I U d D)
    (a : BandRun I T d τ D) (test : a.comparisons ⌈√(Fintype.card I : ℝ)⌉₊)
    (cov : Cover I d b τ D) (hn : 0 < (Fintype.card I : ℝ))
    (hd : 0 < d) (hu : d ≤ 1/2) (he : r = d*√(Fintype.card I : ℝ))
    (hr' : r ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 0 < τ) :
    rate (Fintype.card I) d r b τ ≤ 18498*D := by
  have hr : 0 < r := by rw [he]; positivity
  have hs := Real.sq_sqrt hn.le
  have sc : Scale I d r := ⟨hn, hr, hr', by rw [he, mul_pow, hs, mul_comm]⟩
  obtain ⟨hx, hkn, hkx⟩ := sqrt_size _ hn
  obtain ⟨hq, _, hexp⟩ :=
    changed_depths a hd hu hn hr hr' he (Nat.le_ceil _) hkn test
  have hd0 := first_calls zero
  have hD : 0 ≤ D := (by positivity : 0 ≤ Fintype.card I*d).trans hd0
  have hfirst : √(Fintype.card I : ℝ)*r ≤ D := by
    rw [he, mul_left_comm, ← sq, hs, mul_comm]
    exact hd0
  have hdet := deterministic_term sc cov hb ht.le
  have hlog := log_all hn hx hs hr hr' ht hfirst hdet hq hkx hexp
  have hrem := remaining_cost hn ht hb hD hdet (fun hp => noise_term sc cov hp hb' ht)
  unfold rate
  dsimp only at hrem ⊢
  linarith only [hd0, hlog, hrem]

#print axioms Delivery.mass
#print axioms posterior_update
#print axioms price_overlap
#print axioms Paired.retains
#print axioms Delivery.correlation
#print axioms Trace.energy_bound
#print axioms paid_correlation
#print axioms price_upper
#print axioms deterministic_term
#print axioms noise_term
#print axioms fair_band
#print axioms paid_band
#print axioms reverse_endpoint
#print axioms random_depth_bound
#print axioms changed_depths
#print axioms first_calls
#print axioms log_all
#print axioms direction_lower_bound
end UNPaidCorr
