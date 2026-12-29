import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A one-batch lower bound for softmax sampling

The plan is a random *set* of page-column pairs. All of its replies arrive
together. Independent signs are used only to test the reader, never as a
prior on admissible inputs. We charge the tail by orthogonal projection.
-/

open Finset Real
noncomputable section
namespace OneRound

variable {G J R : Type} [Fintype G] [Fintype J] [Fintype R]
  [DecidableEq G] [DecidableEq J]

def bit (b : Bool) : ℝ := if b then 1 else -1

def flipAt (j : J) (x : J → Bool) : J → Bool :=
  fun i => if i = j then !(x i) else x i

@[simp] lemma flip_twice (j : J) (x : J → Bool) : flipAt j (flipAt j x) = x := by
  funext i
  by_cases h : i = j <;> simp [flipAt, h]

@[simp] lemma bit_flip (j : J) (x : J → Bool) :
    bit (flipAt j x j) = - bit (x j) := by
  cases h : x j <;> simp [flipAt, bit, h]

lemma bit_sq (b : Bool) : bit b ^ 2 = 1 := by cases b <;> norm_num [bit]

def avg (f : (J → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (J → Bool)

lemma avg_const (c : ℝ) : avg (J := J) (fun _ => c) = c := by
  have h : (Fintype.card (J → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [avg, sum_const, card_univ, nsmul_eq_mul]
  exact (div_eq_iff h).2 (mul_comm _ _)

lemma avg_add (f g : (J → Bool) → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_sub (f g : (J → Bool) → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

lemma avg_mul (a : ℝ) (f : (J → Bool) → ℝ) :
    avg (fun x => a * f x) = a * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_sum {I : Type} (B : Finset I) (f : I → (J → Bool) → ℝ) :
    avg (fun x => ∑ i ∈ B, f i x) = ∑ i ∈ B, avg (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

lemma avg_le {f g : (J → Bool) → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma avg_flip (j : J) (f : (J → Bool) → ℝ) :
    avg (fun x => f (flipAt j x)) = avg f := by
  let e : Equiv.Perm (J → Bool) := ⟨flipAt j, flipAt j, flip_twice j, flip_twice j⟩
  unfold avg
  rw [← Equiv.sum_comp e f]
  rfl

def corr (f : (J → Bool) → ℝ) (j : J) := avg (fun x => bit (x j) * f x)

lemma twice_corr (f : (J → Bool) → ℝ) (j : J) :
    2 * corr f j = avg (fun x => bit (x j) * (f x - f (flipAt j x))) := by
  have h := avg_flip j (fun x => bit (x j) * f x)
  simp only [bit_flip, neg_mul] at h
  rw [show (fun x => bit (x j) * (f x - f (flipAt j x))) =
      (fun x => bit (x j) * f x + -(bit (x j) * f (flipAt j x))) by funext x; ring,
      avg_add, h]
  unfold corr
  ring

def noise (B : Finset J) (t : J → ℝ) (x : J → Bool) := ∑ j ∈ B, t j * bit (x j)

lemma cross (B : Finset J) (t : J → ℝ) (f : (J → Bool) → ℝ) :
    avg (fun x => noise B t x * f x) = ∑ j ∈ B, t j * corr f j := by
  unfold noise
  simp only [sum_mul, mul_assoc]
  rw [avg_sum B (fun j x => t j * (bit (x j) * f x))]
  simp only [avg_mul, corr]

lemma noise_corr (B : Finset J) (t : J → ℝ) {j : J} (hj : j ∈ B) :
    corr (noise B t) j = t j := by
  have h := twice_corr (noise B t) j
  have d (x : J → Bool) :
      bit (x j) * (noise B t x - noise B t (flipAt j x)) = 2 * t j := by
    unfold noise
    rw [← sum_erase_add _ _ hj, ← sum_erase_add B (fun i => t i * bit (flipAt j x i)) hj,
      bit_flip]
    have he : ∑ i ∈ B.erase j, t i * bit (flipAt j x i) =
              ∑ i ∈ B.erase j, t i * bit (x i) :=
      sum_congr rfl fun i hi => by simp [flipAt, (mem_erase.mp hi).1]
    rw [he]
    linear_combination 2 * t j * bit_sq (x j)
  simp only [d, avg_const] at h
  linarith

lemma second_moment (B : Finset J) (t : J → ℝ) :
    avg (fun x => noise B t x ^ 2) = ∑ j ∈ B, t j ^ 2 := by
  simp only [sq]
  rw [cross]
  exact sum_congr rfl fun i hi => by rw [noise_corr _ _ hi]

/- A distribution of plans and a conditional probability for the event
"first output on page g". Even an arbitrary private tape can be integrated
out conditional on the finite plan. Zero-probability plans are immaterial. -/
abbrev Plan (G J : Type) := Finset (G × J)
abbrev Table (G J R : Type) := G → J → R → ℝ

def replies (X : Table G J R) (S : Plan G J) : S → R → ℝ :=
  fun a => X a.val.1 a.val.2

structure Reader (G J R : Type) [Fintype G] [Fintype J] [DecidableEq G] [DecidableEq J] where
  mass : Plan G J → ℝ
  nonneg : ∀ S, 0 ≤ mass S
  total : ∑ S, mass S = 1
  event : (S : Plan G J) → (S → R → ℝ) → G → ℝ
  prob : ∀ S y g, event S y g ∈ Set.Icc (0 : ℝ) 1

variable (D : Reader G J R)

def answer (g : G) (X : Table G J R) :=
  ∑ S, D.mass S * D.event S (replies X S) g

def readProb (g : G) (j : J) := ∑ S, if (g,j) ∈ S then D.mass S else 0

def cost := ∑ S, D.mass S * S.card

lemma read_nonneg (g : G) (j : J) : 0 ≤ readProb D g j :=
  sum_nonneg fun S _ => by split <;> simp [D.nonneg]

theorem cost_eq : cost D = ∑ g, ∑ j, readProb D g j := by
  unfold cost readProb
  rw [← Fintype.sum_prod_type (f := fun a : G × J =>
    ∑ S, if a ∈ S then D.mass S else 0), sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  simp [mul_comm]

lemma same_replies {X Y : Table G J R} {g : G} {j : J}
    (h : ∀ a b, (a,b) ≠ (g,j) → X a b = Y a b)
    {S : Plan G J} (hn : (g,j) ∉ S) : replies X S = replies Y S := by
  funext a
  exact h _ _ (fun he => hn (he ▸ a.property : (g,j) ∈ S))

lemma one_change {X Y : Table G J R} {g : G} {j : J}
    (h : ∀ a b, (a,b) ≠ (g,j) → X a b = Y a b) :
    answer D g X - answer D g Y ≤ readProb D g j := by
  unfold answer readProb
  rw [← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  split
  · rw [← mul_sub]
    exact mul_le_of_le_one_right (D.nonneg S)
      (sub_le_self _ (D.prob S _ g).1 |>.trans (D.prob S _ g).2)
  · rename_i hn
    rw [same_replies h hn, sub_self]

/-- Projection onto a weighted sum of independent signs, in dual form. -/
lemma square_test (B : Finset J) (t : J → ℝ) (f : (J → Bool) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    2 * a * (∑ j ∈ B, t j * corr f j) ≤ a^2 + ∑ j ∈ B, t j^2 := by
  have h (x : J → Bool) :
      2 * a * (noise B t x * f x) ≤ a^2 + noise B t x ^ 2 := by
    have hb := mul_nonneg (hf x).1 (sub_nonneg.mpr (hf x).2)
    nlinarith [sq_nonneg (a * f x - noise B t x), mul_nonneg (sq_nonneg a) hb]
  have he := avg_le h
  rw [avg_mul, cross, avg_add, avg_const, second_moment] at he
  exact he

/-- The same plan law must pay for every test. No independence of reads. -/
theorem projection (g : G) (X : (J → Bool) → Table G J R)
    (B : Finset J) (t : J → ℝ)
    (locality : ∀ j ∈ B, ∀ x a b, (a,b) ≠ (g,j) → X x a b = X (flipAt j x) a b) :
    (∑ j ∈ B, t j * corr (fun x => answer D g (X x)) j)^2 ≤
    ∑ j ∈ B, readProb D g j * t j^2 := by
  let f := fun S x => D.event S (replies (X x) S) g
  let a := ∑ j ∈ B, t j * corr (fun x => answer D g (X x)) j
  let v := fun (S : Plan G J) j => if (g,j) ∈ S then t j else 0
  have hmiss (S : Plan G J) (j : J) (hj : j ∈ B) (hn : (g,j) ∉ S) :
      corr (f S) j = 0 := by
    have he (x) : f S x = f S (flipAt j x) := by
      dsimp only [f]
      rw [same_replies (locality j hj x) hn]
    have hz : (fun x => bit (x j) * (f S x - f S (flipAt j x))) = fun _ => (0:ℝ) := by
      funext x
      rw [he x, sub_self, mul_zero]
    have h := twice_corr (f S) j
    rw [hz, avg_const] at h
    linarith
  have ha : ∑ S, D.mass S * (∑ j ∈ B, v S j * corr (f S) j) = a := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hc : corr (fun x => answer D g (X x)) j = ∑ S, D.mass S * corr (f S) j := by
      unfold corr answer
      simp only [mul_sum]
      rw [avg_sum univ (fun S x => bit (x j) * (D.mass S * f S x))]
      refine sum_congr rfl fun S _ => ?_
      rw [← avg_mul]
      exact congrArg avg (by funext x; ring)
    rw [hc, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    by_cases h : (g,j) ∈ S
    · simp only [v, if_pos h]
      ring
    · simp [hmiss S j hj h]
  have hb : ∑ S, D.mass S * (∑ j ∈ B, v S j^2) =
      ∑ j ∈ B, readProb D g j * t j^2 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [readProb, sum_mul]
    exact sum_congr rfl fun S _ => by by_cases h : (g,j) ∈ S <;> simp [v, h]
  have h := sum_le_sum (s := univ) fun S _ =>
    mul_le_mul_of_nonneg_left
      (square_test B (v S) (f S) (fun x => D.prob S _ g) a) (D.nonneg S)
  simp only [mul_add, sum_add_distrib, ← sum_mul, D.total, one_mul] at h
  simp only [mul_left_comm (D.mass _) (2*a) _, ← mul_sum, ha, hb] at h
  change a^2 ≤ _
  nlinarith

/- A logistic comparison. Only one of the two scores has to be close to v.
This matters when a large column is flipped. -/
def share (w z : ℝ) := exp z / (exp z + w)
def near (v w : ℝ) := exp (v - 3) ≤ w ∧ w ≤ exp (v + 3)
def margin : ℝ := 1 / (1 + exp 6)
def kappa : ℝ := margin^2 / 8

lemma margin_pos : 0 < margin := by unfold margin; positivity
lemma kappa_pos : 0 < kappa := by unfold kappa margin; positivity

lemma kappa_le_one : kappa ≤ 1 := by
  have h : margin ≤ 1 := by
    unfold margin
    exact (div_le_iff (by positivity : 0 < 1 + exp 6)).mpr (by linarith [exp_pos 6])
  unfold kappa
  nlinarith [margin_pos]

lemma share_gap {v w x y t : ℝ} (hw : near v w)
    (hy : v - 3 ≤ y) (hx : x ≤ v + 3)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hxy : 2*t ≤ y-x) :
    4 * kappa * t ≤ share w y - share w x := by
  have hp := (exp_pos _).trans_le hw.1
  have hm : margin ≤ share w y := by
    have hb : w ≤ exp y * exp 6 := by
      rw [← exp_add]
      exact hw.2.trans (exp_le_exp.mpr (by linarith))
    unfold margin share
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith
  have hn : margin ≤ 1 - share w x := by
    have hb : exp x ≤ w * exp 6 := calc
      _ ≤ exp (v - 3 + 6) := exp_le_exp.mpr (by linarith)
      _ = exp (v - 3) * exp 6 := exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hw.1 (exp_pos _).le
    unfold margin share
    rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity),
        div_le_iff (by positivity)]
    linarith
  have hl : t / 2 ≤ 1 - exp (-(y-x)) := by
    rw [exp_neg, ← one_div, le_sub_comm, div_le_iff (exp_pos _)]
    have hu : 1 + 2*t ≤ exp (y-x) := by linarith [add_one_le_exp (y-x)]
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 - t/2 by linarith)]
  calc
    4 * kappa * t = margin * margin * (t / 2) := by unfold kappa; ring
    _ ≤ share w y * (1 - share w x) * (1 - exp (-(y-x))) :=
      mul_le_mul (mul_le_mul hm hn margin_pos.le (margin_pos.le.trans hm)) hl
        (by positivity) (mul_nonneg (margin_pos.le.trans hm) (margin_pos.le.trans hn))
    _ = _ := by
      unfold share
      rw [neg_sub, exp_sub]
      field_simp
      ring

lemma share_mono {w : ℝ} (hw : 0 < w) : Monotone (share w) := by
  intro x y h
  unfold share
  rw [div_le_div_iff (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) hw.le]

/-- A bounded-variance block has a first-order coefficient at every column.
Use 4 - Z² as a signed minorant of the good event, avoiding a tail lemma. -/
theorem corr_lower {v w : ℝ} (hw : near v w) (B : Finset J) (u : J → ℝ)
    (z : (J → Bool) → ℝ) (hz : ∀ x, |z x - v| ≤ 1 + |noise B u x|)
    (hW : ∑ j ∈ B, u j ^ 2 ≤ 2) {j : J} (hu : 0 ≤ u j) (hu' : u j ≤ 1)
    (hd : ∀ x, z x - z (flipAt j x) = 2 * u j * bit (x j)) :
    kappa * u j ≤ corr (fun x => share w (z x)) j := by
  have hp := (exp_pos _).trans_le hw.1
  have bound (x : J → Bool) :
      kappa * u j * (4 - noise B u x ^ 2) ≤
      bit (x j) * (share w (z x) - share w (z (flipAt j x))) := by
    have ht := mul_nonneg kappa_pos.le hu
    have he := hd x
    by_cases hb : |noise B u x| ≤ 2
    · obtain ⟨hl, hr⟩ := abs_le.mp ((hz x).trans (show 1 + |noise B u x| ≤ 3 by linarith))
      refine le_trans (b := 4 * kappa * u j)
        (by nlinarith [mul_nonneg ht (sq_nonneg (noise B u x))]) ?_
      cases h : x j <;> simp [h, bit] at he ⊢
      · linarith [share_gap (y := z (flipAt j x)) (x := z x) hw
          (by linarith) (by linarith) hu hu' (by linarith)]
      · exact share_gap hw (by linarith) (by linarith) hu hu' (by linarith)
    · have hneg : 4 - noise B u x ^ 2 ≤ 0 := by
        nlinarith [sq_abs (noise B u x)]
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos ht hneg) ?_
      cases h : x j <;> simp [bit, h] at he ⊢
      · linarith [share_mono hp (show z x ≤ z (flipAt j x) by linarith)]
      · exact share_mono hp (by linarith)
  have h := avg_le bound
  rw [avg_mul, avg_sub, avg_const, second_moment, ← twice_corr (fun x => share w (z x))] at h
  nlinarith [mul_le_mul_of_nonneg_left hW (mul_nonneg kappa_pos.le hu)]

/-- Minimize over sets of columns kept in the tail. -/
def price (u : J → ℝ) (B : Finset J) :=
  ((univ \ B).card : ℝ) + (∑ j ∈ B, u j)^2

def K (u : J → ℝ) :=
  price u (exists_min_image univ (price u) univ_nonempty).choose

lemma K_le (u : J → ℝ) (B : Finset J) : K u ≤ price u B :=
  (exists_min_image univ (price u) univ_nonempty).choose_spec.2 B (mem_univ B)

lemma K_le_d (u : J → ℝ) : K u ≤ Fintype.card J := by
  simpa [price] using K_le u ∅

lemma K_le_total_sq (u : J → ℝ) : K u ≤ (∑ j, u j)^2 := by
  simpa [price] using K_le u univ

/-- Lower comparison with total mass, including zero variance. -/
theorem total_sq_le (u : J → ℝ) {V : ℝ} (hV : ∑ j, u j ^ 2 ≤ V) :
    (∑ j, u j)^2 ≤ (1+V) * K u := by
  suffices ∀ B : Finset J, (∑ j, u j)^2 ≤ (1+V) * price u B from this _
  intro B
  let A := univ \ B
  have hv : 0 ≤ V := le_trans (sum_nonneg fun _ _ => sq_nonneg _) hV
  have hc : (∑ j ∈ A, u j)^2 ≤ A.card * V := by
    have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) u
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
    exact cs.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => sq_nonneg (u i)).trans hV)
      (by positivity))
  rw [← sum_sdiff (f := u) (subset_univ B)]
  change ((∑ j ∈ A, u j) + ∑ j ∈ B, u j)^2 ≤ (1+V) * (A.card + (∑ j ∈ B, u j)^2)
  generalize (∑ j ∈ A, u j) = a at *
  generalize (∑ j ∈ B, u j) = b
  have hm : (0:ℝ) ≤ A.card := by positivity
  rcases hm.eq_or_lt with he | hp
  · rw [← he] at hc ⊢
    have : a = 0 := by nlinarith
    rw [this]
    nlinarith [mul_nonneg hv (sq_nonneg b)]
  apply le_of_mul_le_mul_left _ hp
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (A.card : ℝ) + b^2 by positivity),
    sq_nonneg (a*b - (A.card : ℝ))]

/-- The cheap columns form one bounded-variance tail. If a subset first
reached variance one, testing it with weights u would already cost too much. -/
theorem tail_cut (u q : J → ℝ) (hu : ∀ j, 0 ≤ u j) (hq : ∀ j, 0 ≤ q j)
    (large : ∀ j, 1 ≤ u j → 4*kappa ≤ q j)
    (test : ∀ B : Finset J, (∀ j ∈ B, u j < 1) → (∑ j ∈ B, u j^2) ≤ 2 →
      ∀ t : J → ℝ, (∀ j, 0 ≤ t j) →
        (kappa * ∑ j ∈ B, t j * u j)^2 ≤ ∑ j ∈ B, q j * t j^2) :
    kappa^2 * K u ≤ 2 * ∑ j, q j := by
  let B := univ.filter fun j => q j < kappa^2 / 2
  have small (j) (hj : j ∈ B) : u j < 1 := by
    have he := (mem_filter.mp hj).2
    by_contra! h
    nlinarith [large j h, kappa_pos, kappa_le_one]
  have variance (A : Finset J) (ha : A ⊆ B) : (∑ j ∈ A, u j ^ 2) ≤ 1 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert j A hj ih =>
      have hb : A ⊆ B := (subset_insert _ _).trans ha
      have hs := small j (ha (mem_insert_self _ _))
      have h2 : ∑ i ∈ insert j A, u i^2 ≤ 2 := by
        rw [sum_insert hj]
        nlinarith [ih hb, hu j]
      have h := test _ (fun i hi => small _ (ha hi)) h2 u hu
      have he : ∑ i ∈ insert j A, q i * u i^2 ≤
          kappa^2 / 2 * ∑ i ∈ insert j A, u i^2 := by
        rw [mul_sum]
        exact sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (mem_filter.mp (ha hi)).2.le (sq_nonneg _)
      simp only [← sq] at h
      have hl := h.trans he
      rw [mul_pow] at hl
      by_contra! hgt
      have hk : 0 < kappa^2 := sq_pos_of_pos kappa_pos
      apply (not_lt_of_ge hl)
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_lt_mul_of_pos_left (by nlinarith) hk
  have htail := test B small (by linarith [variance B (Subset.refl B)])
    (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul, one_pow, mul_one, mul_pow] at htail
  have hhead : ((univ \ B).card : ℝ) * (kappa^2/2) ≤ ∑ j ∈ univ \ B, q j := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    exact le_of_not_gt fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine (mul_le_mul_of_nonneg_left (K_le u B) (sq_nonneg _)).trans ?_
  have hqB := sum_nonneg (s := B) (fun i _ => hq i)
  rw [← sum_sdiff (f := q) (subset_univ B)]
  unfold price
  linarith

/-- Balance any finite set by choosing the next sign against the sum. -/
lemma balance (A : Finset J) (u : J → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ j ∈ A, 0 ≤ u j ∧ u j ≤ b) : ∃ x, |noise A u x| ≤ b := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simpa [noise]⟩
  | @insert j A hj ih =>
    obtain ⟨x, hx⟩ := ih (fun i hi => hu _ (mem_insert_of_mem hi))
    obtain ⟨hl, hr⟩ := abs_le.mp hx
    obtain ⟨hu0, hub⟩ := hu j (mem_insert_self j A)
    let y := fun i => if i = j then decide (noise A u x ≤ 0) else x i
    refine ⟨y, ?_⟩
    have he : noise A u y = noise A u x :=
      sum_congr rfl fun i hi => by
        have hn : i ≠ j := by rintro rfl; contradiction
        simp [y, hn]
    rw [show noise (insert j A) u y = u j * bit (y j) + noise A u y from sum_insert hj, he]
    by_cases h : noise A u x ≤ 0 <;> simp [y, bit, h, abs_le] <;> constructor <;> linarith

def big (u : J → ℝ) := univ.filter fun j => 1 ≤ u j

def vary (B : Finset J) (b x : J → Bool) := fun i => if i ∈ B then x i else b i

lemma noise_diff (u : J → ℝ) (x : J → Bool) (j : J) :
    noise univ u x - noise univ u (flipAt j x) = 2 * u j * bit (x j) := by
  unfold noise
  rw [← sum_erase_add _ _ (mem_univ j),
      ← sum_erase_add univ (fun i => u i * bit (flipAt j x i)) (mem_univ j), bit_flip]
  have he : ∑ i ∈ univ.erase j, u i * bit (flipAt j x i) =
            ∑ i ∈ univ.erase j, u i * bit (x i) :=
    sum_congr rfl fun i hi => by simp [flipAt, (mem_erase.mp hi).1]
  rw [he]
  ring

/-- Hold the large signs fixed. Rebalance the unused small columns for
each test separately. The bound is uniform in the varying columns. -/
lemma fill (u : J → ℝ) (hu : ∀ j, 0 ≤ u j) (a : J → Bool)
    (B : Finset J) (hs : ∀ j ∈ B, u j < 1) :
    ∃ b, ∀ x, |noise univ u (vary B b x) - noise (big u) u a| ≤ 1 + |noise B u x| := by
  let C := univ \ (big u ∪ B)
  obtain ⟨y, hy⟩ := balance C u zero_le_one (fun i hi => ⟨hu i, by
    have hn := (mem_sdiff.mp hi).2
    simp only [mem_union, big, mem_filter, mem_univ, true_and, not_or, not_le] at hn
    exact hn.1.le⟩)
  let b := fun i => if i ∈ big u then a i else y i
  refine ⟨b, fun x => ?_⟩
  have hd : Disjoint (big u) B := disjoint_left.mpr fun i hi hi' =>
    (hs i hi').not_le (mem_filter.mp hi).2
  have he : noise univ u (vary B b x) =
      noise C u y + (noise (big u) u a + noise B u x) := by
    unfold noise
    rw [← sum_sdiff (f := fun i => u i * bit (vary B b x i)) (subset_univ (big u ∪ B)),
        sum_union hd]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hn := (mem_sdiff.mp hi).2
      rw [mem_union, not_or] at hn
      simp [vary, b, hn.1, hn.2]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [vary, b, hi, disjoint_left.mp hd hi]
    · exact sum_congr rfl fun i hi => by simp [vary, hi]
  rw [he, show noise C u y + (noise (big u) u a + noise B u x) - noise (big u) u a =
    noise C u y + noise B u x by ring]
  exact (abs_add _ _).trans (add_le_add_right hy _)

lemma fill_empty (u : J → ℝ) (hu : ∀ j, 0 ≤ u j) (a : J → Bool) :
    ∃ b, |noise univ u b - noise (big u) u a| ≤ 1 := by
  obtain ⟨b,h⟩ := fill u hu a ∅ (by simp)
  exact ⟨b, by simpa [vary, noise] using h b⟩

/-- The local theorem. X embeds the tested page into a fixed environment.
The global theorem below constructs X, the comparison mass w and center v. -/
theorem page_lower (g : G) (u : J → ℝ) (hu : ∀ j, 0 ≤ u j)
    (c : ℝ) (a : J → Bool) (w : ℝ) (hw : near (c + noise (big u) u a) w)
    (X : (J → Bool) → Table G J R)
    (hloc : ∀ j x r i, (r,i) ≠ (g,j) → X x r i = X (flipAt j x) r i)
    (exactX : ∀ x, answer D g (X x) = share w (c + noise univ u x)) :
    kappa^2 * K u ≤ 2 * ∑ j, readProb D g j := by
  apply tail_cut u _ hu (read_nonneg D g)
  · intro j hj
    obtain ⟨b,hb⟩ := fill_empty u hu a
    obtain ⟨hl,hr⟩ := abs_le.mp hb
    have he := noise_diff u b j
    have hf := one_change D (hloc j b)
    have hf' := one_change D (fun r i hn => (hloc j b r i hn).symm)
    rw [exactX, exactX] at hf hf'
    cases h : b j <;> simp [bit, h] at he
    · have hgap := share_gap (x := c + noise univ u b) (y := c + noise univ u (flipAt j b))
        hw (by linarith) (by linarith) zero_le_one le_rfl (by linarith)
      linarith
    · have hgap := share_gap (y := c + noise univ u b) (x := c + noise univ u (flipAt j b))
        hw (by linarith) (by linarith) zero_le_one le_rfl (by linarith)
      linarith
  intro B hs hW t ht
  obtain ⟨b,hb⟩ := fill u hu a B hs
  let z := fun x => c + noise univ u (vary B b x)
  have he (j) (hj : j ∈ B) (x) : vary B b (flipAt j x) = flipAt j (vary B b x) := by
    funext i
    by_cases hi : i = j <;> simp [vary, flipAt, hi, hj]
  have h := projection D g (fun x => X (vary B b x)) B t (by
    intro j hj x
    simp only [he j hj]
    exact hloc j _)
  simp only [exactX] at h
  refine le_trans (pow_le_pow_left
    (mul_nonneg kappa_pos.le (sum_nonneg fun i _ => mul_nonneg (ht i) (hu i))) ?_ 2) h
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (ht j)
  apply corr_lower hw B u z _ hW (hu j) (hs _ hj).le
  · intro x
    dsimp only [z]
    rw [he j hj, add_sub_add_left_eq_sub, noise_diff]
    simp [vary, hj]
  · intro x
    dsimp only [z]
    rw [add_sub_add_left_eq_sub]
    exact hb x

/-- Public row offsets and a table of per-column contributions. -/
def weight (b : G → R → ℝ) (X : Table G J R) (g : G) (i : R) :=
  exp (b g i + ∑ j, X g j i)

def pageMass (b : G → R → ℝ) (X : Table G J R) (g : G) :=
  ∑ i, weight b X g i

def target (b : G → R → ℝ) (X : Table G J R) (g : G) :=
  pageMass b X g / ∑ r, pageMass b X r

def Endpoint (u : G → J → ℝ) (X : Table G J R) :=
  ∀ g j i, X g j i = u g j ∨ X g j i = -u g j

def Exact (u : G → J → ℝ) (b : G → R → ℝ) :=
  ∀ X, Endpoint u X → ∀ g, answer D g X = target b X g

def offset (b : G → R → ℝ) (g : G) := log (∑ i, exp (b g i))

def tied (u : G → J → ℝ) (x : G → J → Bool) : Table G J R :=
  fun g j _ => u g j * bit (x g j)

lemma tied_endpoint (u : G → J → ℝ) (x : G → J → Bool) :
    Endpoint u (tied (R := R) u x) := by
  intro g j i
  cases h : x g j <;> simp [tied, h, bit]

variable [Nonempty R]

lemma offset_pos (b : G → R → ℝ) (g : G) : 0 < ∑ i, exp (b g i) :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma tied_mass (b : G → R → ℝ) (u : G → J → ℝ) (x : G → J → Bool) (g : G) :
    pageMass b (tied u x) g = exp (offset b g + noise univ (u g) (x g)) := by
  rw [exp_add, offset, exp_log (offset_pos b g), sum_mul]
  exact sum_congr rfl fun i _ => exp_add _ _

lemma offset_bounds (b : G → R → ℝ) (lo hi : ℝ)
    (hb : ∀ g i, lo ≤ b g i ∧ b g i ≤ hi) (g : G) :
    log (Fintype.card R) + lo ≤ offset b g ∧ offset b g ≤ log (Fintype.card R) + hi := by
  have hr : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  constructor <;> rw [← exp_le_exp, exp_add, exp_log hr, offset, exp_log (offset_pos b g)]
  · simpa using sum_le_sum (s := univ) fun i _ => exp_le_exp.mpr (hb g i).1
  · simpa using sum_le_sum (s := univ) fun i _ => exp_le_exp.mpr (hb g i).2

/-- Freezing all other signs gives precisely the local experiment. -/
lemma frozen_lower (u : G → J → ℝ) (b : G → R → ℝ) (h : Exact D u b)
    (hu : ∀ g j, 0 ≤ u g j) (a y : G → J → Bool) (g : G)
    (hw : near (offset b g + noise (big (u g)) (u g) (a g))
      (∑ r ∈ univ.erase g, exp (offset b r + noise univ (u r) (y r)))) :
    kappa^2 * K (u g) ≤ 2 * ∑ j, readProb D g j := by
  let e := fun (x : J → Bool) (r : G) => if r = g then x else y r
  apply page_lower D g (u g) (hu g) (offset b g) (a g) _ hw (fun x => tied u (e x))
  · intro j x r i hn
    funext row
    by_cases hr : r = g
    · have hi : i ≠ j := by rintro rfl; exact hn (by rw [hr])
      simp [tied, e, hr, flipAt, hi]
    · simp [tied, e, hr]
  intro x
  rw [h _ (tied_endpoint u _), target, ← sum_erase_add _ _ (mem_univ g)]
  have he : (∑ r ∈ univ.erase g, pageMass b (tied u (e x)) r) =
      ∑ r ∈ univ.erase g, exp (offset b r + noise univ (u r) (y r)) :=
    sum_congr rfl fun r hr => by rw [tied_mass]; simp [e, (mem_erase.mp hr).1]
  rw [he, tied_mass, add_comm (∑ r ∈ univ.erase g, _)]
  simp [e, share]

/-- A second page in the same unit interval supplies the comparison.
Other pages sit at the lower endpoints. -/
lemma competitor (u : G → J → ℝ) (c v : G → ℝ)
    (hu : ∀ g j, 0 ≤ u g j) (a : G → J → Bool)
    (hv : ∀ r, v r = c r + noise (big (u r)) (u r) (a r))
    (g t : G) (ht : t ≠ g) (hclose : |v t - v g| ≤ 1)
    (low : ∀ r, c r - (∑ j, u r j) ≤ v g - log (Fintype.card G)) :
    ∃ y : G → J → Bool, near (v g)
      (∑ r ∈ univ.erase g, exp (c r + noise univ (u r) (y r))) := by
  obtain ⟨b, hb⟩ := fill_empty (u t) (hu t) (a t)
  let y := fun (r : G) => if r = t then b else fun _ => false
  let W := fun r => exp (c r + noise univ (u r) (y r))
  let A := (univ.erase g).erase t
  have ht' : t ∈ univ.erase g := mem_erase.mpr ⟨ht, mem_univ _⟩
  have hy : y t = b := if_pos rfl
  have h1 : exp (v g - 2) ≤ W t ∧ W t ≤ exp (v g + 2) := by
    obtain ⟨hl, hr⟩ := abs_le.mp hclose
    obtain ⟨hlo, hhi⟩ := abs_le.mp hb
    dsimp only [W]
    rw [hy, exp_le_exp, exp_le_exp]
    constructor <;> linarith [hv t]
  have h2 : (∑ r ∈ A, W r) ≤ exp (v g) := by
    have hG : (0:ℝ) < Fintype.card G := by
      haveI : Nonempty G := ⟨g⟩
      exact_mod_cast Fintype.card_pos
    calc
      _ ≤ ∑ _r ∈ A, exp (v g - log (Fintype.card G)) := by
        refine sum_le_sum fun r hr => exp_le_exp.mpr ?_
        simpa [noise, y, (mem_erase.mp hr).1, bit, sub_eq_add_neg] using low r
      _ ≤ ∑ _r : G, exp (v g - log (Fintype.card G)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => (exp_pos _).le
      _ = exp (v g) := by
        rw [sum_const, card_univ, nsmul_eq_mul, exp_sub, exp_log hG, mul_div_cancel₀ _ hG.ne']
  refine ⟨y, ?_⟩
  change near (v g) (∑ r ∈ univ.erase g, W r)
  rw [← sum_erase_add _ _ ht']
  change near (v g) ((∑ r ∈ A, W r) + W t)
  have h3 : exp (v g + 2) * 2 ≤ exp (v g + 3) := by
    rw [show v g + 3 = v g + 2 + 1 by ring, exp_add (v g + 2)]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le
  constructor
  · have h0 : 0 ≤ ∑ r ∈ A, W r := sum_nonneg fun _ _ => (exp_pos _).le
    linarith [exp_le_exp.mpr (show v g - 3 ≤ v g - 2 by linarith)]
  · linarith [exp_le_exp.mpr (show v g ≤ v g + 2 by linarith)]

/-- At most one uncharged page per unit interval. -/
lemma packing (v : G → ℝ) (l d : ℝ) (hd : 0 ≤ d)
    (hv : ∀ r, l ≤ v r ∧ v r ≤ l + d) (B : Finset G)
    (sep : ∀ g ∈ B, ∀ t, t ≠ g → ¬ |v t - v g| ≤ 1) :
    (B.card : ℝ) ≤ d + 1 := by
  let index := fun g => ⌊v g - l⌋₊
  have hc : B.card ≤ (range (⌊d⌋₊ + 1)).card := by
    apply card_le_card_of_injOn index
    · intro a _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [hv a])))
    intro g hg t _ h
    by_contra hne
    apply sep g hg t (Ne.symm hne)
    change ⌊v g - l⌋₊ = ⌊v t - l⌋₊ at h
    have he := Nat.floor_le (sub_nonneg.mpr (hv g).1)
    have he' := Nat.lt_floor_add_one (v g - l)
    rw [h] at he he'
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le (sub_nonneg.mpr (hv t).1), Nat.lt_floor_add_one (v t - l)]
  rw [card_range] at hc
  exact (show (B.card : ℝ) ≤ (⌊d⌋₊ : ℝ) + 1 by exact_mod_cast hc).trans
    (add_le_add_right (Nat.floor_le hd) _)

/-- A finite regime. V and Δ may be upper bounds. The same public data
are used for every table, with no condition on the shape of the lists. -/
structure Regime (u : G → J → ℝ) (b : G → R → ℝ) (V Δ : ℝ) : Prop where
  nonneg : ∀ g j, 0 ≤ u g j
  variance : ∀ g, ∑ j, u g j ^ 2 ≤ V
  spread : ∃ lo, ∀ g i, lo ≤ b g i ∧ b g i ≤ lo + Δ
  V0 : 0 ≤ V
  Δ0 : 0 ≤ Δ
  total : ∀ g, log (Fintype.card G) + Δ + V ≤ ∑ j, u g j

/-- Finite lower bound with an explicit additive loss for isolated pages. -/
theorem finite_lower (u : G → J → ℝ) (b : G → R → ℝ) {V Δ : ℝ}
    (p : Regime u b V Δ) (h : Exact D u b) :
    kappa^2 * (∑ g, K (u g)) ≤ 2 * cost D +
      kappa^2 * ((Δ + 2*V + 1) * Fintype.card J) := by
  obtain ⟨lo, hb⟩ := p.spread
  have hbnd := offset_bounds b lo (lo + Δ) hb
  have ha (g) : ∃ x, |noise (big (u g)) (u g) x| ≤ V := by
    refine balance _ _ p.V0 fun j hj => ⟨p.nonneg _ _, ?_⟩
    have hj1 := (mem_filter.mp hj).2
    have hj2 := (single_le_sum (f := fun i => u g i^2) (fun i _ => sq_nonneg _) (mem_univ j)).trans
      (p.variance g)
    nlinarith
  choose a ha using ha
  let v := fun g => offset b g + noise (big (u g)) (u g) (a g)
  let l := log (Fintype.card R) + lo - V
  have hv (g) : l ≤ v g ∧ v g ≤ l + (Δ + 2*V) := by
    dsimp only [l,v]
    constructor <;> linarith [hbnd g, abs_le.mp (ha g)]
  let bad := univ.filter fun g => 2 * (∑ j, readProb D g j) < kappa^2 * K (u g)
  have hbad : (bad.card : ℝ) ≤ Δ + 2*V + 1 := by
    apply packing v l _ (by linarith [p.V0,p.Δ0]) hv
    intro g hg t ht he
    have low (r) : offset b r - (∑ j, u r j) ≤ v g - log (Fintype.card G) := by
      have hv' := (hv g).1
      dsimp only [l] at hv'
      linarith [p.total r, hbnd r]
    obtain ⟨y,hy⟩ := competitor u (offset b) v p.nonneg a (fun _ => rfl) g t ht he low
    exact (mem_filter.mp hg).2.not_le (frozen_lower D u b h p.nonneg a y g hy)
  have hc (g) : kappa^2 * K (u g) ≤ 2 * (∑ j, readProb D g j) +
      (if g ∈ bad then kappa^2 * Fintype.card J else 0) := by
    split
    · have h0 := sum_nonneg (s := univ) fun j _ => read_nonneg D g j
      linarith [mul_le_mul_of_nonneg_left (K_le_d (u g)) (sq_nonneg kappa)]
    · rename_i hn
      rw [add_zero]
      exact le_of_not_gt fun he => hn (mem_filter.mpr ⟨mem_univ _, he⟩)
  have H := sum_le_sum (s := univ) fun g _ => hc g
  rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum, ← cost_eq, sum_const,
      nsmul_eq_mul, show univ.filter (· ∈ bad) = bad by ext; simp] at H
  refine H.trans (add_le_add le_rfl ?_)
  have hx := mul_le_mul_of_nonneg_right hbad
    (show 0 ≤ kappa^2 * (Fintype.card J : ℝ) by positivity)
  linarith

/-- Explicit thresholds implied eventually by core (1). -/
def scale (u : G → J → ℝ) := (∑ g, (∑ j, u g j)^2) / log (Fintype.card G)

structure Window (u : G → J → ℝ) (b : G → R → ℝ) (V Δ : ℝ) : Prop where
  toRegime : Regime u b V Δ
  many : 128 ≤ log (Fintype.card G)
  short : V + Δ ≤ log (Fintype.card G) / 2
  positive : 0 < scale u
  thin : log ((Fintype.card G : ℝ) * Fintype.card J / scale u) ≤ log (Fintype.card G) / 2

lemma absorption {L P d S V Δ : ℝ} (hP : exp L = P) (hd : 0 ≤ d) (hs : 0 < S)
    (hδ : 0 ≤ Δ) (hl : 128 ≤ L) (hl' : V + Δ ≤ L / 2)
    (ht : log (P * d / S) ≤ L / 2) :
    2 * (Δ + 2*V + 1) * d ≤ S := by
  have h0 : 0 < P := hP ▸ exp_pos L
  rcases hd.eq_or_lt with he | hp
  · rw [← he, mul_zero]; exact hs.le
  have h := exp_le_exp.mpr ht
  rw [exp_log (by positivity), div_le_iff hs, ← hP,
      show exp L = exp (L/2) * exp (L/2) by rw [← exp_add]; ring_nf, mul_assoc] at h
  have hd' := le_of_mul_le_mul_left h (exp_pos (L/2))
  have he : (1 + L/4)^2 ≤ exp (L/2) := by
    rw [show exp (L/2) = exp (L/4) ^ 2 by rw [sq, ← exp_add]; ring_nf]
    exact pow_le_pow_left (by linarith) (by linarith [add_one_le_exp (L/4)]) _
  have hg : 2 * (Δ + 2*V + 1) ≤ exp (L/2) := by
    nlinarith [mul_nonneg (show 0 ≤ L - 128 by linarith) (show 0 ≤ L by linarith)]
  exact (mul_le_mul_of_nonneg_right hg hd).trans hd'

lemma scale_le_K (u : G → J → ℝ) (b : G → R → ℝ) {V Δ : ℝ} (p : Window u b V Δ) :
    scale u ≤ ∑ g, K (u g) := by
  have hl : 0 < log (Fintype.card G) := by linarith [p.many]
  have hl' : 1 + V ≤ log (Fintype.card G) := by linarith [p.many, p.short, p.toRegime.Δ0]
  unfold scale
  rw [div_le_iff hl, sum_mul]
  refine sum_le_sum fun g _ => ?_
  have h := total_sq_le _ (p.toRegime.variance g)
  have hk : 0 ≤ K (u g) := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h)
    (by linarith [p.toRegime.V0])
  rw [mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right hl' hk)

/-- Uniform constant independent of all page and column shapes. -/
theorem core_lower (u : G → J → ℝ) (b : G → R → ℝ) {V Δ : ℝ}
    (p : Window u b V Δ) (h : Exact D u b) :
    (kappa^2 / 4) * (∑ g, K (u g)) ≤ cost D := by
  have hp : (0:ℝ) < Fintype.card G := by
    by_contra! hn
    have he := le_antisymm hn (Nat.cast_nonneg _)
    have hl := p.many
    rw [he, log_zero] at hl
    norm_num at hl
  have h1 := (absorption (exp_log hp) (Nat.cast_nonneg _) p.positive p.toRegime.Δ0
    p.many p.short p.thin).trans (scale_le_K u b p)
  have h2 := finite_lower D u b p.toRegime h
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg kappa)]

/- An actual ordered-tuple sampler. H is a finite index type with a
distinguished position. Take Fin (h+1) and 0 for a nonempty tuple. -/
variable {H : Type} [Fintype H] [DecidableEq H]

abbrev Output (G R H : Type) := H → G × R

structure Batch (G J R H : Type) [Fintype G] [Fintype J] [Fintype R] [Fintype H]
    [DecidableEq G] [DecidableEq J] [DecidableEq H] where
  mass : Plan G J → ℝ
  nonneg : ∀ S, 0 ≤ mass S
  total : ∑ S, mass S = 1
  kernel : (S : Plan G J) → (S → R → ℝ) → Output G R H → ℝ
  positive : ∀ S y x, 0 ≤ kernel S y x
  normalized : ∀ S y, ∑ x, kernel S y x = 1

def rowProb (b : G → R → ℝ) (X : Table G J R) (a : G × R) :=
  weight b X a.1 a.2 / ∑ g, pageMass b X g

def iid (b : G → R → ℝ) (X : Table G J R) (x : Output G R H) :=
  ∏ h, rowProb b X (x h)

variable [Nonempty G]

lemma mass_pos (b : G → R → ℝ) (X : Table G J R) : 0 < ∑ g, pageMass b X g :=
  sum_pos (fun _ _ => sum_pos (fun _ _ => exp_pos _) univ_nonempty) univ_nonempty

lemma row_total (b : G → R → ℝ) (X : Table G J R) : ∑ a, rowProb b X a = 1 := by
  unfold rowProb
  rw [← sum_div, Fintype.sum_prod_type]
  exact div_self (mass_pos b X).ne'

lemma iid_total (b : G → R → ℝ) (X : Table G J R) :
    ∑ x : Output G R H, iid b X x = 1 := by
  unfold iid
  rw [← Fintype.prod_sum (fun (_ : H) => rowProb b X)]
  simp only [row_total, prod_const_one]

lemma iid_marginal (b : G → R → ℝ) (X : Table G J R) (h : H) (g : G) :
    (∑ x : Output G R H, if (x h).1 = g then iid b X x else 0) = target b X g := by
  let f := fun (i : H) (a : G × R) =>
    (if i = h then (if a.1 = g then (1:ℝ) else 0) else 1) * rowProb b X a
  have hf (x : Output G R H) :
      (if (x h).1 = g then iid b X x else 0) = ∏ i, f i (x i) := by
    simp only [f, prod_mul_distrib, prod_ite_eq', mem_univ, if_true, iid]
    split <;> simp
  rw [sum_congr rfl (fun x _ => hf x), ← Fintype.prod_sum f]
  have hg (i : H) : ∑ a, f i a = if i = h then target b X g else 1 := by
    by_cases hi : i = h
    · rw [Fintype.sum_prod_type]
      simp [f, hi, target, rowProb, pageMass, ← sum_div]
    · simp only [f, if_neg hi, one_mul, row_total]
  simp [hg]

variable (M : Batch G J R H)

def Batch.expected := ∑ S, M.mass S * S.card

def Correct (A : Set (Table G J R)) (b : G → R → ℝ) :=
  ∀ X ∈ A, ∀ x, (∑ S, M.mass S * M.kernel S (replies X S) x) = iid b X x

def first (h : H) : Reader G J R where
  mass := M.mass
  nonneg := M.nonneg
  total := M.total
  event S y g := ∑ x, if (x h).1 = g then M.kernel S y x else 0
  prob S y g := by
    constructor
    · exact sum_nonneg fun x _ => by split <;> simp [M.positive]
    · rw [← M.normalized S y]
      exact sum_le_sum fun x _ => by split <;> simp [M.positive]

theorem first_exact (h : H) (A : Set (Table G J R)) (u : G → J → ℝ) (b : G → R → ℝ)
    (ha : ∀ X, Endpoint u X → X ∈ A) (hm : Correct M A b) : Exact (first M h) u b := by
  intro X hx g
  rw [← iid_marginal b X h g]
  simp only [answer, first, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : (x h).1 = g
  · simp only [if_pos he, hm X (ha X hx) x]
  · simp [he]

def costs (H : Type) [Fintype H] [DecidableEq H] (A : Set (Table G J R)) (b : G → R → ℝ) :
    Set ℝ := {c | ∃ M : Batch G J R H, Correct M A b ∧ M.expected = c}

def optimum (H : Type) [Fintype H] [DecidableEq H] (A : Set (Table G J R)) (b : G → R → ℝ) :=
  sInf (costs H A b)

lemma costs_bounded (A : Set (Table G J R)) (b : G → R → ℝ) :
    BddBelow (costs H A b) := by
  refine ⟨0, ?_⟩
  rintro c ⟨N, _, rfl⟩
  exact sum_nonneg fun S _ => mul_nonneg (N.nonneg S) (Nat.cast_nonneg _)

/-- Read a deterministic set and fill omitted cells by zero. -/
def restore (S : Plan G J) (y : S → R → ℝ) : Table G J R :=
  fun g j => if h : (g,j) ∈ S then y ⟨(g,j),h⟩ else fun _ => 0

def deterministic (H : Type) [Fintype H] [DecidableEq H] (T : Plan G J) (b : G → R → ℝ) :
    Batch G J R H where
  mass S := if S = T then 1 else 0
  nonneg S := by by_cases hh : S = T <;> simp [hh]
  total := by simp
  kernel S y := iid b (restore S y)
  positive S y x := prod_nonneg (fun _ _ => div_nonneg (exp_pos _).le (mass_pos _ _).le)
  normalized S y := iid_total b (restore S y)

theorem deterministic_cost (T : Plan G J) (b : G → R → ℝ) (A : Set (Table G J R))
    (h : ∀ X ∈ A, ∀ g j, (g,j) ∉ T → ∀ i, X g j i = 0) :
    (T.card : ℝ) ∈ costs H A b := by
  refine ⟨deterministic H T b, ?_, ?_⟩
  · intro X hx x
    have he : restore T (replies X T) = X := by
      funext g j i
      by_cases ht : (g,j) ∈ T
      · simp [restore, replies, ht]
      · simp [restore, ht, h X hx g j ht i]
    simp [deterministic, he]
  · simp [Batch.expected, deterministic]

/-- M₁ is the infimum over plans with exact tuple law on the admissible set.
The expected number of distinct addresses is input-independent. -/
theorem minimax_lower (h : H) (A : Set (Table G J R)) (u : G → J → ℝ)
    (b : G → R → ℝ) {V Δ : ℝ} (p : Window u b V Δ)
    (ha : ∀ X, Endpoint u X → X ∈ A) :
    (kappa^2 / 4) * (∑ g, K (u g)) ≤ optimum H A b := by
  apply le_csInf
  · exact ⟨_, deterministic_cost univ b A (by simp)⟩
  rintro c ⟨N,hN,rfl⟩
  exact core_lower (first N h) u b p (first_exact N h A u b ha hN)

/-- Taking the smallest radii minimizes the sum at fixed tail length. -/
lemma exchange (u : J → ℝ) (T B : Finset J) (hc : T.card = B.card)
    (hs : ∀ i ∈ T, ∀ j ∉ T, u i ≤ u j) :
    ∑ i ∈ T, u i ≤ ∑ j ∈ B, u j := by
  rw [← sum_inter_add_sum_diff T B, ← sum_inter_add_sum_diff B T, inter_comm B T]
  apply add_le_add le_rfl
  by_cases h : (T \ B).Nonempty
  · obtain ⟨k, hk, hm⟩ := exists_max_image _ u h
    calc
      _ ≤ ∑ _i ∈ T \ B, u k := sum_le_sum hm
      _ = ∑ _i ∈ B \ T, u k := by rw [sum_const, sum_const, card_sdiff_comm hc]
      _ ≤ _ := sum_le_sum fun j hj => hs _ (mem_sdiff.mp hk).1 j (mem_sdiff.mp hj).2
  · have ht := not_nonempty_iff_eq_empty.mp h
    have hb : B \ T = ∅ := card_eq_zero.mp (by rw [← card_sdiff_comm hc, ht, card_empty])
    simp [ht,hb]

def suffix (d k : ℕ) := univ.filter (fun i : Fin d => k ≤ i.val)

lemma head_length {d k : ℕ} (h : k ≤ d) : (univ \ suffix d k).card = k := by
  rw [← card_range k]
  apply card_bij (fun i _ => i.val)
  · intro i hi
    simpa [suffix] using hi
  · exact fun _ _ _ _ he => Fin.ext he
  · intro b hb
    have h' := mem_range.mp hb
    exact ⟨⟨b,h'.trans_le h⟩, by simp [suffix,h'],rfl⟩

/-- Exact equality with the sorted-prefix formula, including ties, k=0 and k=d. -/
theorem sorted_K {d : ℕ} (u : Fin d → ℝ) (hu : ∀ i, 0 ≤ u i) (hs : Antitone u) :
    IsLeast (Set.range fun k : Fin (d+1) => (k.val : ℝ) +
      (∑ j ∈ suffix d k.val, u j)^2) (K u) := by
  have hp (k : Fin (d+1)) : price u (suffix d k.val) =
      (k.val : ℝ) + (∑ j ∈ suffix d k.val, u j)^2 := by
    rw [price, head_length (Nat.le_of_lt_succ k.isLt)]
  constructor
  · let B := (exists_min_image univ (price u) univ_nonempty).choose
    let k : Fin (d+1) := ⟨(univ \ B).card, Nat.lt_succ_of_le (by
      simpa using card_le_univ (univ \ B))⟩
    refine ⟨k, (hp k).symm.trans ?_⟩
    apply le_antisymm _ (K_le u _)
    have hc : (suffix d k.val).card = B.card := by
      have h := card_sdiff_add_card_eq_card (subset_univ (suffix d k.val))
      rw [head_length (Nat.le_of_lt_succ k.isLt)] at h
      exact Nat.add_left_cancel (h.trans (card_sdiff_add_card_eq_card (subset_univ B)).symm)
    have he := exchange u _ _ hc (by
      intro i hi j hj
      simp only [suffix, mem_filter, mem_univ, true_and, not_le] at hi hj
      exact hs (show j.val ≤ i.val from (hj.trans_le hi).le))
    change price u _ ≤ price u B
    rw [price, price, head_length (Nat.le_of_lt_succ k.isLt)]
    exact add_le_add le_rfl (pow_le_pow_left (sum_nonneg fun i _ => hu i) he _)
  · rintro _ ⟨k,rfl⟩
    exact (K_le u _).trans_eq (hp k)

open Filter Topology

/-- Core (1), with page, row and column types allowed to change at every n.
The lower constant and the threshold index are uniform over nonempty outputs. -/
theorem asymptotic_lower
    {P F I : ℕ → Type} [∀ n, Fintype (P n)] [∀ n, Fintype (F n)] [∀ n, Fintype (I n)]
    [∀ n, Nonempty (P n)] [∀ n, Nonempty (I n)]
    [∀ n, DecidableEq (P n)] [∀ n, DecidableEq (F n)]
    (u : ∀ n, P n → F n → ℝ) (b : ∀ n, P n → I n → ℝ)
    (V Δ : ℕ → ℝ)
    (hu : ∀ n g j, 0 ≤ u n g j) (hv : ∀ n g, ∑ j, u n g j ^ 2 ≤ V n)
    (hb : ∀ n, ∃ lo, ∀ g i, lo ≤ b n g i ∧ b n g i ≤ lo + Δ n)
    (hP : Tendsto (fun n => (Fintype.card (P n) : ℝ)) atTop atTop)
    (hA : ∀ c : ℝ, ∀ᶠ n in atTop, ∀ g, c * log (Fintype.card (P n)) ≤ ∑ j, u n g j)
    (hV : Tendsto (fun n => (V n + Δ n) / log (Fintype.card (P n))) atTop (𝓝 0))
    (hS : Tendsto (fun n => log ((Fintype.card (P n) : ℝ) * Fintype.card (F n) /
        scale (u n)) / log (Fintype.card (P n))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ (H : Type) [Fintype H] [DecidableEq H] (_h : H)
      (A : Set (Table (P n) (F n) (I n))), (∀ X, Endpoint (u n) X → X ∈ A) →
        (kappa^2 / 4) * (∑ g, K (u n g)) ≤ optimum H A (b n) := by
  have hL : ∀ᶠ n in atTop, 128 ≤ log (Fintype.card (P n)) :=
    (tendsto_log_atTop.comp hP).eventually (eventually_ge_atTop _)
  have hhalf {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
      ∀ᶠ n in atTop, f n < 1/2 := hf.eventually (gt_mem_nhds (by norm_num))
  refine (((hL.and (hA 2)).and (hhalf hV)).and (hhalf hS)).mono ?_
  rintro n ⟨⟨⟨hl,ha⟩,hv'⟩,hs⟩ H _ _ h A he
  have hl0 : 0 < log (Fintype.card (P n)) := by linarith
  have hshort := (div_lt_iff hl0).mp hv'
  have hthin := (div_lt_iff hl0).mp hs
  obtain ⟨g⟩ := (inferInstance : Nonempty (P n))
  obtain ⟨i⟩ := (inferInstance : Nonempty (I n))
  have hv0 := (sum_nonneg (fun _ _ => sq_nonneg _)).trans (hv n g)
  have hd0 : 0 ≤ Δ n := by
    obtain ⟨lo,hh⟩ := hb n
    linarith [hh g i]
  have hp : 0 < scale (u n) := by
    apply div_pos _ hl0
    exact sum_pos (fun r _ => sq_pos_of_pos (by linarith [ha r])) univ_nonempty
  have reg : Regime (u n) (b n) (V n) (Δ n) :=
    ⟨hu n, hv n, hb n, hv0, hd0, fun r => by linarith [ha r]⟩
  exact minimax_lower h A (u n) (b n) (V := V n) (Δ := Δ n)
    ⟨reg,hl,by linarith,hp,by linarith⟩ he

/- Upper bounds. For a shape class that includes sparse profiles and spikes,
reading the positive support already matches the lower bound. -/
def active (u : J → ℝ) := univ.filter fun j => 0 < u j

def Enclosed (u : G → J → ℝ) (A : Set (Table G J R)) :=
  ∀ X ∈ A, ∀ g j i, |X g j i| ≤ u g j

theorem support_upper (H : Type) [Fintype H] [DecidableEq H]
    (A : Set (Table G J R)) (u : G → J → ℝ) (b : G → R → ℝ) (he : Enclosed u A) :
    optimum H A b ≤ ∑ g, ((active (u g)).card : ℝ) := by
  let T := univ.filter fun a : G × J => 0 < u a.1 a.2
  have hT : (T.card : ℝ) ∈ costs H A b := by
    apply deterministic_cost
    intro X hX g j hn i
    have hp : u g j ≤ 0 := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact abs_nonpos_iff.mp ((he X hX g j i).trans hp)
  have hc : (T.card : ℝ) = ∑ g, ((active (u g)).card : ℝ) := by
    dsimp only [T]
    rw [← sum_boole]
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun g _ => by simp only [sum_boole, active]
  rw [← hc]
  exact csInf_le (costs_bounded A b) hT

lemma K_mono {u v : J → ℝ} (hu : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ v i) :
    K u ≤ K v := by
  suffices ∀ B : Finset J, K u ≤ price v B from this _
  intro B
  refine (K_le u B).trans (add_le_add le_rfl ?_)
  exact pow_le_pow_left (sum_nonneg fun i _ => hu i) (sum_le_sum fun i _ => h i) _

/-- A block of m columns of radius at least t contributes at least
m · (m t²)/(1 + m t²) to K, even if other radii are much larger. -/
lemma block_lower (u : J → ℝ) (hu : ∀ i, 0 ≤ u i) (B : Finset J)
    (t : ℝ) (ht : 0 ≤ t) (hb : ∀ i ∈ B, t ≤ u i) :
    (B.card : ℝ) * (B.card * t^2) ≤ (1 + B.card * t^2) * K u := by
  let v := fun j => if j ∈ B then t else 0
  have h0 (i) : 0 ≤ v i := by dsimp only [v]; split <;> simp [ht]
  have hk : K v ≤ K u := K_mono h0 (by
    intro i
    by_cases hi : i ∈ B
    · simpa only [v, if_pos hi] using hb i hi
    · simpa only [v, if_neg hi] using hu i)
  have h1 : ∑ i, v i = B.card * t := by
    dsimp only [v]
    rw [← sum_filter]
    simp
  have h2 : ∑ i, v i^2 = B.card * t^2 := by
    simp only [v, ite_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [← sum_filter]
    simp
  have hc := total_sq_le v h2.le
  rw [h1] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1 + B.card * t^2))
  linarith

/-- Dense enough at one scale on each page. Both C and β are uniform.
Zero columns need no addresses. A zero page satisfies the first disjunct. -/
def Thick (C β : ℝ) (u : J → ℝ) :=
  active u = ∅ ∨ ∃ (B : Finset J) (t : ℝ), 0 ≤ t ∧ (∀ i ∈ B, t ≤ u i) ∧
    (active u).card ≤ C * (B.card : ℝ) ∧ β ≤ B.card * t^2

lemma K_nonneg (u : J → ℝ) : 0 ≤ K u := by
  unfold K price
  positivity

theorem thick_upper (H : Type) [Fintype H] [DecidableEq H]
    (A : Set (Table G J R)) (u : G → J → ℝ) (b : G → R → ℝ)
    (he : Enclosed u A) (hu : ∀ g j, 0 ≤ u g j)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hs : ∀ g, Thick C β (u g)) :
    optimum H A b ≤ C * ((1+β)/β) * ∑ g, K (u g) := by
  refine (support_upper H A u b he).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  rcases hs g with hz | ⟨B,t,ht,hb,hc,hr⟩
  · rw [hz,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (K_nonneg _)
  refine hc.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [div_mul_eq_mul_div, le_div_iff hβ]
  have he' := block_lower _ (hu g) B t ht hb
  let r := (B.card : ℝ) * t^2
  have hr' : β ≤ r := hr
  have he'' : (B.card : ℝ) * r ≤ (1+r)*K (u g) := he'
  apply le_of_mul_le_mul_left _ (hβ.trans_le hr')
  nlinarith [mul_le_mul_of_nonneg_left he'' hβ.le,
    mul_le_mul_of_nonneg_right hr' (K_nonneg (u g))]

/- A universal (weaker) finite upper bound. Choose the branch before any
reply. In the cheap branch sample the softmax with missing cells set to zero.
The other branch can compute both laws and pay the residual exactly. -/
def omitted (u : G → J → ℝ) (Q : Plan G J) (g : G) :=
  ∑ j, if (g,j) ∈ Q then 0 else u g j

def partialTable (Q : Plan G J) (X : Table G J R) := restore Q (replies X Q)

lemma omitted_bound (u : G → J → ℝ) (Q : Plan G J) (X : Table G J R)
    (hx : ∀ g j i, |X g j i| ≤ u g j) (g : G) (i : R) :
    |(∑ j, X g j i) - ∑ j, partialTable Q X g j i| ≤ omitted u Q g := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  by_cases h : (g,j) ∈ Q
  · simp [partialTable, restore, replies, h]
  · simpa [partialTable, restore, h] using hx g j i

lemma row_comparison (b : G → R → ℝ) (X Y : Table G J R) (τ : ℝ)
    (hc : ∀ g i, |(∑ j, X g j i) - ∑ j, Y g j i| ≤ τ) (a : G × R) :
    exp (-(2*τ)) * rowProb b Y a ≤ rowProb b X a := by
  have hw (g i) : weight b X g i ≤ exp τ * weight b Y g i ∧
      weight b Y g i ≤ exp τ * weight b X g i := by
    unfold weight
    rw [← exp_add, ← exp_add, exp_le_exp, exp_le_exp]
    constructor <;> linarith [abs_le.mp (hc g i)]
  have hs : ∑ g, pageMass b X g ≤ exp τ * ∑ g, pageMass b Y g := by
    simp only [pageMass, mul_sum]
    exact sum_le_sum fun g _ => sum_le_sum fun i _ => (hw g i).1
  unfold rowProb
  rw [← mul_div_assoc, div_le_div_iff (mass_pos _ _) (mass_pos _ _), mul_assoc]
  have hm := mul_le_mul (hw a.1 a.2).2 hs (mass_pos _ _).le
    (mul_nonneg (exp_pos _).le (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans ?_
  have he : exp (-(2*τ)) * exp τ * exp τ = 1 := by
    rw [← exp_add, ← exp_add, show -(2*τ) + τ + τ = 0 by ring, exp_zero]
  exact le_of_eq (by
    rw [show exp (-(2*τ)) * (exp τ * weight b X a.1 a.2 *
       (exp τ * ∑ g, pageMass b Y g)) =
       (exp (-(2*τ)) * exp τ * exp τ) * (weight b X a.1 a.2 * ∑ g, pageMass b Y g) by ring,
       he, one_mul])

def cheapMass (n : ℕ) (τ : ℝ) := exp ((n : ℝ) * (-(2*τ)))

lemma iid_comparison (u : G → J → ℝ) (b : G → R → ℝ) (Q : Plan G J)
    (X : Table G J R) (hx : ∀ g j i, |X g j i| ≤ u g j)
    {τ : ℝ} (ht : ∀ g, omitted u Q g ≤ τ) (x : Output G R H) :
    cheapMass (Fintype.card H) τ * iid b (partialTable Q X) x ≤ iid b X x := by
  have h (g i) := (omitted_bound u Q X hx g i).trans (ht g)
  have he := prod_le_prod (s := univ) (fun i _ => mul_nonneg (exp_pos _).le
    (div_nonneg (exp_pos _).le (mass_pos _ _).le))
    (fun i _ => row_comparison b X (partialTable Q X) τ h (x i))
  rw [prod_mul_distrib,prod_const,card_univ, ← exp_nat_mul] at he
  exact he

lemma iid_nonneg (b : G → R → ℝ) (X : Table G J R) (x : Output G R H) :
    0 ≤ iid b X x :=
  prod_nonneg fun _ _ => div_nonneg (exp_pos _).le (mass_pos b X).le

open Classical in
/-- A total kernel even for inconsistent replies. -/
def residual (b : G → R → ℝ) (Q : Plan G J) (X : Table G J R) (p : ℝ) (x : Output G R H) :=
  if ∀ y : Output G R H, p * iid b (partialTable Q X) y ≤ iid b X y
  then (iid b X x - p * iid b (partialTable Q X) x) / (1-p)
  else iid b X x

lemma residual_nonneg (b : G → R → ℝ) (Q : Plan G J) (X : Table G J R)
    {p : ℝ} (hp : p < 1) (x : Output G R H) : 0 ≤ residual b Q X p x := by
  unfold residual
  split
  · rename_i h
    exact div_nonneg (sub_nonneg.mpr (h x)) (sub_nonneg.mpr hp.le)
  · exact iid_nonneg _ _ _

lemma residual_total (b : G → R → ℝ) (Q : Plan G J) (X : Table G J R)
    {p : ℝ} (hp : p < 1) : ∑ x : Output G R H, residual b Q X p x = 1 := by
  classical
  by_cases h : ∀ y : Output G R H, p * iid b (partialTable Q X) y ≤ iid b X y
  · simp only [residual, if_pos h, ← sum_div, sum_sub_distrib, ← mul_sum, iid_total, mul_one]
    exact div_self (sub_pos.mpr hp).ne'
  · simp only [residual, if_neg h, iid_total]

/-- A mixture of two address sets. The conditional output uses only the
realized set and its replies. -/
def twoPlans (H : Type) [Fintype H] [DecidableEq H] (b : G → R → ℝ)
    (Q T : Plan G J) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) : Batch G J R H where
  mass S := (if S = Q then p else 0) + (if S = T then 1-p else 0)
  nonneg S := by
    apply add_nonneg
    · split <;> simp [hp]
    · split <;> simp [hp'.le]
  total := by simp [sum_add_distrib]
  kernel S y x := if S = T then residual b Q (restore S y) p x else iid b (restore S y) x
  positive S y x := by
    by_cases h : S = T
    · simpa only [if_pos h] using residual_nonneg b Q (restore S y) hp' x
    · simpa only [if_neg h] using iid_nonneg b (restore S y) x
  normalized S y := by
    by_cases h : S = T
    · simp only [if_pos h, residual_total b Q _ hp']
    · simp only [if_neg h, iid_total]

theorem mixture_upper (H : Type) [Fintype H] [DecidableEq H]
    (A : Set (Table G J R)) (b : G → R → ℝ)
    (Q T : Plan G J) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hT : ∀ X ∈ A, ∀ g j, (g,j) ∉ T → ∀ i, X g j i = 0)
    (hc : ∀ X ∈ A, ∀ x : Output G R H, p * iid b (partialTable Q X) x ≤ iid b X x) :
    optimum H A b ≤ p * Q.card + (1-p) * T.card := by
  apply csInf_le (costs_bounded A b)
  by_cases hqt : Q = T
  · rw [hqt, show p * T.card + (1-p) * T.card = (T.card : ℝ) by ring]
    exact deterministic_cost T b A hT
  refine ⟨twoPlans H b Q T hp hp', ?_, ?_⟩
  · intro X hx x
    have he : restore T (replies X T) = X := by
      funext g j i
      by_cases ht : (g,j) ∈ T
      · simp [restore, replies, ht]
      · simp [restore, ht, hT X hx g j ht i]
    have hr : (1-p) * residual b Q X p x =
        iid b X x - p * iid b (partialTable Q X) x := by
      rw [residual, if_pos (hc X hx), mul_div_cancel₀ _ (sub_pos.mpr hp').ne']
    simp only [twoPlans, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
      mem_univ, if_true, if_neg hqt, he, hr]
    unfold partialTable
    ring
  · simp [Batch.expected, twoPlans, add_mul, sum_add_distrib]

/-- General finite one-batch upper bound parameterized by a public head Q
and a bound τ on each omitted tail sum. It need not attain the K rate. -/
theorem tail_upper (H : Type) [Fintype H] [DecidableEq H] [Nonempty H]
    (A : Set (Table G J R)) (u : G → J → ℝ) (b : G → R → ℝ)
    (he : Enclosed u A) (Q : Plan G J) {τ : ℝ} (ht : 0 < τ)
    (ho : ∀ g, omitted u Q g ≤ τ) :
    optimum H A b ≤ cheapMass (Fintype.card H) τ * Q.card +
      (1 - cheapMass (Fintype.card H) τ) * (Fintype.card G * (Fintype.card J : ℝ)) := by
  have hh : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hp : cheapMass (Fintype.card H) τ < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hh (by linarith))
  have h := mixture_upper H A b Q univ (exp_pos _).le hp (by simp)
    (fun X hx x => iid_comparison u b Q X (he X hx) ho x)
  simpa only [card_univ, Fintype.card_prod, Nat.cast_mul] using h

/-- Even on two pages there is no single table attaining both separate
page maxima. This tests a tempting but invalid way to sum lower bounds. -/
theorem incompatible_maxima (u : Bool → J → ℝ) (b : Bool → R → ℝ)
    (h : 0 < (∑ j, u true j) + ∑ j, u false j) :
    ¬ ∃ X : Table Bool J R, ∀ Y, Endpoint u Y → ∀ g, target b Y g ≤ target b X g := by
  let pos : Bool → J → Bool := fun g _ => g
  let neg : Bool → J → Bool := fun g _ => !g
  let Y : Table Bool J R := tied u pos
  let Z : Table Bool J R := tied u neg
  have total (X : Table Bool J R) : target b X true + target b X false = 1 := by
    unfold target
    rw [← add_div, ← Fintype.sum_bool (pageMass b X)]
    exact div_self (mass_pos b X).ne'
  have hcross : pageMass b Z true * pageMass b Y false <
      pageMass b Y true * pageMass b Z false := by
    dsimp only [Y,Z]
    simp only [tied_mass, ← exp_add, exp_lt_exp]
    simp [noise,pos,neg,bit]
    linarith
  have hlt : target b Z true < target b Y true := by
    unfold target
    rw [div_lt_div_iff (mass_pos b Z) (mass_pos b Y), Fintype.sum_bool, Fintype.sum_bool]
    linarith
  rintro ⟨X, hx⟩
  have ht : target b Y true ≤ target b X true := hx _ (tied_endpoint u pos) true
  have hf : target b Z false ≤ target b X false := hx _ (tied_endpoint u neg) false
  linarith [total X,total Z]

/- Dependency audit for the reported results. -/
#print axioms incompatible_maxima
#print axioms projection
#print axioms corr_lower
#print axioms tail_cut
#print axioms page_lower
#print axioms total_sq_le
#print axioms sorted_K
#print axioms finite_lower
#print axioms core_lower
#print axioms first_exact
#print axioms minimax_lower
#print axioms asymptotic_lower
#print axioms support_upper
#print axioms thick_upper
#print axioms tail_upper

end OneRound
