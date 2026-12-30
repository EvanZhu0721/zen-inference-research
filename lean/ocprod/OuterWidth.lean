import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Width from an outer coefficient

All integrals here are finite sums. The first part only needs the values of
the two measures on individual block tests. The second part supplies these
values and the three integral estimates from a pointwise approximation.
-/

namespace OuterWidth

open Finset
noncomputable section

variable {m : ℕ} {C : Type*} [Fintype C]

/-- A block at its threshold is already expensive. -/
def expensive (D q : Fin m → ℕ) : Finset (Fin m) :=
  univ.filter fun j => D j ≤ q j

theorem expensive_cost (D q : Fin m → ℕ) :
    ∑ j ∈ expensive D q, D j ≤ ∑ j, q j := by
  calc
    _ ≤ ∑ j ∈ expensive D q, q j :=
      sum_le_sum fun _ hj => (mem_filter.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem uniform_cost (D : ℕ) (q : Fin m → ℕ) :
    (expensive (fun _ => D) q).card * D ≤ ∑ j, q j := by
  simpa only [sum_const, smul_eq_mul] using expensive_cost (fun _ => D) q

/-- A single product cylinder. No division by a block mass is needed. -/
theorem product_discount {B : ℝ} {D q : Fin m → ℕ} {η ν : Fin m → ℝ}
    (cheap : ∀ j, q j < D j → |η j| ≤ ν j)
    (costly : ∀ j, D j ≤ q j → |η j| ≤ B * ν j) :
    |∏ j, η j| ≤ B ^ (expensive D q).card * ∏ j, ν j := by
  rw [abs_prod]
  calc
    _ ≤ ∏ j, (if D j ≤ q j then B else 1) * ν j := by
      refine prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
      split
      · exact costly j ‹_›
      · rw [one_mul]
        exact cheap j (lt_of_not_ge ‹_›)
    _ = _ := by
      rw [prod_mul_distrib, ← prod_filter (fun j => D j ≤ q j) (fun _ => B), prod_const]
      rfl

/-- Integral of a conical sum, given the integrals of its block tests. -/
def weighted (w : C → ℝ) (v : C → Fin m → ℝ) : ℝ :=
  ∑ c, w c * ∏ j, v c j

/-- Only terms contributing positive comparison mass need a cap. -/
theorem weighted_discount {B : ℝ} {k : ℕ} {D : Fin m → ℕ} {q : C → Fin m → ℕ}
    {w : C → ℝ} {η ν : C → Fin m → ℝ}
    (hB : 1 ≤ B) (hw : ∀ c, 0 ≤ w c)
    (cheap : ∀ c j, q c j < D j → |η c j| ≤ ν c j)
    (costly : ∀ c j, D j ≤ q c j → |η c j| ≤ B * ν c j)
    (cap : ∀ c, 0 < w c * ∏ j, ν c j → (expensive D (q c)).card ≤ k) :
    |weighted w η| ≤ B ^ k * weighted w ν := by
  unfold weighted
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  have h := product_discount (cheap c) (costly c)
  have term : |w c * ∏ j, η c j| ≤ B ^ (expensive D (q c)).card * (w c * ∏ j, ν c j) := by
    rw [abs_mul, abs_of_nonneg (hw c), mul_left_comm (B ^ _)]
    exact mul_le_mul_of_nonneg_left h (hw c)
  have h0 : 0 ≤ w c * ∏ j, ν c j := by
    apply le_of_mul_le_mul_left _ (pow_pos (lt_of_lt_of_le zero_lt_one hB) (expensive D (q c)).card)
    rw [mul_zero]
    exact (abs_nonneg _).trans term
  refine term.trans ?_
  rcases h0.eq_or_lt with hz | hp
  · rw [← hz, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right hB (cap c hp)) hp.le

/-- With a common positive price, the budget gives a floor in the exponent. -/
theorem width_discount {D d : ℕ} {q : C → Fin m → ℕ}
    {w : C → ℝ} {η ν : C → Fin m → ℝ}
    (hD : 0 < D) (budget : ∀ c, ∑ j, q c j ≤ d) (hw : ∀ c, 0 ≤ w c)
    (cheap : ∀ c j, q c j < D → |η c j| ≤ ν c j)
    (costly : ∀ c j, D ≤ q c j → |η c j| ≤ 20 * ν c j) :
    |weighted w η| ≤ 20 ^ (d / D) * weighted w ν := by
  apply weighted_discount (D := fun _ => D) (by norm_num) hw cheap costly
  intro c _
  exact (Nat.le_div_iff_mul_le hD).mpr ((uniform_cost D (q c)).trans (budget c))

/-- At the proposed cutoff, even the first group of 18 pays for an
absolute error of 3/32. The case of no expensive block needs m > 0. -/
theorem power_gap {k : ℕ} (hm : 0 < m) (h : k * 18 ≤ m) :
    (20 : ℝ) ^ k + 3 / 32 < (13 / 11) ^ m := by
  cases k with
  | zero =>
    exact lt_of_lt_of_le (by norm_num : (20 : ℝ) ^ 0 + 3 / 32 < 13 / 11)
      (le_self_pow (by norm_num) hm.ne')
  | succ k =>
    have step : (20 : ℝ) + 3 / 32 < (13 / 11) ^ 18 := by norm_num
    calc
      _ ≤ (20 + 3 / 32 : ℝ) * 20 ^ k := by
        rw [pow_succ', add_mul]
        exact add_le_add_left (le_mul_of_one_le_right (by norm_num)
          (one_le_pow_of_one_le (by norm_num) k)) _
      _ < (13 / 11 : ℝ) ^ 18 * 20 ^ k :=
        mul_lt_mul_of_pos_right step (pow_pos (by norm_num) k)
      _ ≤ (13 / 11 : ℝ) ^ 18 * ((13 / 11) ^ 18) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left (by norm_num) (by norm_num) k)
          (pow_nonneg (by norm_num) _)
      _ = (13 / 11 : ℝ) ^ ((k + 1) * 18) := by
        rw [← pow_succ', ← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_right (by norm_num) h

/-- The scalar inequality in the text actually forces a denominator of 18.
Keep the additive error separate instead of lowering the base to 10/9. -/
theorem count_of_powers {k : ℕ} {ε : ℝ} (hm : 0 < m) (hε : ε ≤ (1 / 64 : ℝ) ^ m)
    (h : (13 / 11 : ℝ) ^ m ≤ (1 + ε) * 20 ^ k + ε * 3 ^ m) :
    m < k * 18 := by
  by_contra hsmall
  have gap := power_gap hm (le_of_not_gt hsmall)
  have h20 : (20 : ℝ) ^ k ≤ 3 ^ m :=
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3 / 32)).trans
      (gap.le.trans (pow_le_pow_left (by norm_num) (by norm_num) m))
  have err : (1 / 64 : ℝ) ^ m * 3 ^ m ≤ 3 / 64 := by
    rw [← mul_pow, show (1 / 64 : ℝ) * 3 = 3 / 64 by norm_num]
    exact pow_le_of_le_one (by norm_num) (by norm_num) hm.ne'
  apply gap.not_le
  calc
    _ ≤ _ := h
    _ = 20 ^ k + (ε * 20 ^ k + ε * 3 ^ m) := by ring
    _ ≤ (20 : ℝ) ^ k + (3 / 64 + 3 / 64) := by
      refine add_le_add_left (add_le_add ?_ ?_) _
      · exact (mul_le_mul hε h20 (pow_nonneg (by norm_num) k)
          (pow_nonneg (by norm_num) m)).trans err
      · exact (mul_le_mul_of_nonneg_right hε (pow_nonneg (by norm_num) m)).trans err
    _ = _ := by norm_num

/-- A family of scalar counterexamples to a denominator of 17, even at zero error.
This makes no assertion about realizability by Boolean functions. -/
theorem scalar_limit (k : ℕ) :
    let m := 17 * (k + 2) + 1
    17 * (k + 2) < m ∧ (13 / 11 : ℝ) ^ m ≤ 20 ^ (k + 2) := by
  refine ⟨Nat.lt_succ_self _, ?_⟩
  rw [show 17 * (k + 2) + 1 = 17 * k + 35 by ring, pow_add, pow_mul, pow_add]
  exact mul_le_mul (pow_le_pow_left (by norm_num) (by norm_num) k) (by norm_num)
    (by norm_num) (pow_nonneg (by norm_num) k)

/-- Cancel the positive comparison mass only after bounding the signed integral.
Here T, A and V denote the target under η, the approximant under η and
the approximant under ν, respectively. -/
theorem scalar_bound {T A V N ε : ℝ} {k : ℕ} (hN : 0 < N)
    (target : (13 / 11 * N) ^ m ≤ |T|)
    (error : |T - A| ≤ ε * (3 * N) ^ m)
    (average : V ≤ (1 + ε) * N ^ m)
    (discount : |A| ≤ 20 ^ k * V) :
    (13 / 11 : ℝ) ^ m ≤ (1 + ε) * 20 ^ k + ε * 3 ^ m := by
  apply le_of_mul_le_mul_right _ (pow_pos hN m)
  calc
    _ = (13 / 11 * N) ^ m := (mul_pow _ _ _).symm
    _ ≤ |T| := target
    _ = |A + (T - A)| := by rw [add_sub_cancel]
    _ ≤ |A| + |T - A| := abs_add_le _ _
    _ ≤ 20 ^ k * ((1 + ε) * N ^ m) + ε * (3 * N) ^ m :=
      add_le_add (discount.trans (mul_le_mul_of_nonneg_left average
        (pow_nonneg (by norm_num) k))) error
    _ = _ := by rw [mul_pow (3 : ℝ)]; ring

/-- A witness for heterogeneous thresholds. Both its weight and its
comparison integral are nonzero, so a redundant term cannot be the witness. -/
theorem exists_expensive {D : Fin m → ℕ} {q : C → Fin m → ℕ}
    {w : C → ℝ} {η ν : C → Fin m → ℝ} {T N ε : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hε : ε ≤ (1 / 64 : ℝ) ^ m)
    (hw : ∀ c, 0 ≤ w c)
    (cheap : ∀ c j, q c j < D j → |η c j| ≤ ν c j)
    (costly : ∀ c j, D j ≤ q c j → |η c j| ≤ 20 * ν c j)
    (target : (13 / 11 * N) ^ m ≤ |T|)
    (error : |T - weighted w η| ≤ ε * (3 * N) ^ m)
    (average : weighted w ν ≤ (1 + ε) * N ^ m) :
    ∃ c, 0 < w c * ∏ j, ν c j ∧ m < (expensive D (q c)).card * 18 := by
  by_contra h
  have cap : ∀ c, 0 < w c * ∏ j, ν c j → (expensive D (q c)).card ≤ m / 18 := by
    intro c hc
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 18)).mpr
      (le_of_not_gt fun hgt => h ⟨c, hc, hgt⟩)
  have discount := weighted_discount (by norm_num : (1 : ℝ) ≤ 20) hw cheap costly cap
  have forced := count_of_powers hm hε (scalar_bound hN target error average discount)
  exact forced.not_le (Nat.div_mul_le_self m 18)

/-- The integer bound counts whole blocks. The real inequality is the first
claim of (1), with no floor division in its statement. -/
theorem width_from_estimates {D d : ℕ} {q : C → Fin m → ℕ}
    {w : C → ℝ} {η ν : C → Fin m → ℝ} {T N ε : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hε : ε ≤ (1 / 64 : ℝ) ^ m)
    (budget : ∀ c, ∑ j, q c j ≤ d) (hw : ∀ c, 0 ≤ w c)
    (cheap : ∀ c j, q c j < D → |η c j| ≤ ν c j)
    (costly : ∀ c j, D ≤ q c j → |η c j| ≤ 20 * ν c j)
    (target : (13 / 11 * N) ^ m ≤ |T|)
    (error : |T - weighted w η| ≤ ε * (3 * N) ^ m)
    (average : weighted w ν ≤ (1 + ε) * N ^ m) :
    (m / 18 + 1) * D ≤ d ∧ (m : ℝ) * D / 30 ≤ d := by
  obtain ⟨c, _, hc⟩ := exists_expensive (D := fun _ => D) hm hN hε hw cheap costly
    target error average
  let k := (expensive (fun _ => D) (q c)).card
  have paid : k * D ≤ d := (uniform_cost D (q c)).trans (budget c)
  have blocks : m / 18 < k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 18)).mpr hc
  refine ⟨(Nat.mul_le_mul_right D blocks).trans paid, ?_⟩
  have hnat : m * D ≤ d * 30 := by
    calc
      _ ≤ (k * 18) * D := Nat.mul_le_mul_right D hc.le
      _ = (k * D) * 18 := by ring
      _ ≤ d * 30 := Nat.mul_le_mul paid (by decide)
  apply (div_le_iff (by norm_num : (0 : ℝ) < 30)).mpr
  exact_mod_cast hnat

/-! ## Finite signed measures and actual product cylinders -/

variable {X : Type*} [Fintype X]

def integral (μ g : X → ℝ) : ℝ := ∑ x, μ x * g x

def tensor (m : ℕ) (μ : X → ℝ) (x : Fin m → X) : ℝ := ∏ j, μ (x j)

def block (μ : X → ℝ) (P : X → Bool) : ℝ :=
  integral μ fun x => if P x then 1 else 0

def cylinder (P : Fin m → X → Bool) (x : Fin m → X) : ℝ :=
  if ∀ j, P j (x j) = true then 1 else 0

def conical (w : C → ℝ) (P : C → Fin m → X → Bool) (x : Fin m → X) : ℝ :=
  ∑ c, w c * cylinder (P c) x

theorem tensor_mass (m : ℕ) (μ : X → ℝ) :
    ∑ x, tensor m μ x = (∑ x, μ x) ^ m := by
  unfold tensor
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => X) (fun _ => μ)]
  simp

theorem cylinder_integral (μ : X → ℝ) (P : Fin m → X → Bool) :
    integral (tensor m μ) (cylinder P) = ∏ j, block μ (P j) := by
  unfold block integral tensor cylinder
  rw [Fintype.prod_sum (κ := fun _ : Fin m => X)
    (fun j x => μ x * (if P j x then 1 else 0))]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, prod_boole]
  simp

theorem conical_integral (μ : X → ℝ) (w : C → ℝ) (P : C → Fin m → X → Bool) :
    integral (tensor m μ) (conical w P) = weighted w (fun c j => block μ (P c j)) := by
  unfold conical integral weighted
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← cylinder_integral, integral, mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Uniform additive error under the signed tensor uses the full absolute mass. -/
theorem tensor_error {η : X → ℝ} {G g : (Fin m → X) → ℝ} {ε M : ℝ}
    (hε : 0 ≤ ε) (hη : ∑ x, |η x| ≤ M) (approx : ∀ x, |G x - g x| ≤ ε) :
    |integral (tensor m η) G - integral (tensor m η) g| ≤ ε * M ^ m := by
  unfold integral
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : Fin m → X, ε * tensor m (fun z => |η z|) x := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sub, abs_mul, mul_comm]
      unfold tensor
      rw [abs_prod]
      exact mul_le_mul_of_nonneg_right (approx x) (prod_nonneg fun _ _ => abs_nonneg _)
    _ = ε * (∑ x, |η x|) ^ m := by rw [← mul_sum, tensor_mass]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left (sum_nonneg fun _ _ => abs_nonneg _) hη m) hε

/-- Only the target needs an upper bound of one. -/
theorem tensor_average {ν : X → ℝ} {G g : (Fin m → X) → ℝ} {ε : ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hG : ∀ x, G x ≤ 1) (approx : ∀ x, |G x - g x| ≤ ε) :
    integral (tensor m ν) g ≤ (1 + ε) * (∑ x, ν x) ^ m := by
  rw [← tensor_mass, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h : g x ≤ 1 + ε := by
    calc
      _ ≤ ε + G x := sub_le_iff_le_add.mp (abs_sub_le_iff.mp (approx x)).2
      _ ≤ ε + 1 := add_le_add_left (hG x) _
      _ = _ := add_comm _ _
  rw [mul_comm (1 + ε)]
  exact mul_le_mul_of_nonneg_left h (prod_nonneg fun _ _ => hν _)

/-! ## Equation (2) on the restricted cube -/

/-- Signs in the inclusion-exclusion formula for the full monomial. -/
def cornerSign (b : Bool) : ℤ := if b then 1 else -1

def coefficient (F : (Fin m → Bool) → Bool) : ℤ :=
  ∑ z, (if F z then 1 else 0) * ∏ j, cornerSign (z j)

def composed (F : (Fin m → Bool) → Bool) (f : X → Bool) (x : Fin m → X) : ℝ :=
  if F (fun j => f (x j)) then 1 else 0

/-- For a zero-total signed measure, the two fibers have opposite masses. -/
theorem fiber_mass {η : X → ℝ} (hzero : ∑ x, η x = 0) (f : X → Bool) (b : Bool) :
    block η (fun x => f x == b) = (cornerSign b : ℝ) * block η f := by
  cases b with
  | true => simp [cornerSign]
  | false =>
    simp only [cornerSign, Bool.false_eq_true, if_false, Int.cast_neg, Int.cast_one, neg_one_mul]
    apply eq_neg_of_add_eq_zero_left
    unfold block integral
    rw [← sum_add_distrib]
    refine Eq.trans ?_ hzero
    refine sum_congr rfl fun x _ => ?_
    cases h : f x <;> simp [h]

/-- Expand the target by partitioning inputs according to their vector of inner bits. -/
theorem composed_partition (F : (Fin m → Bool) → Bool) (f : X → Bool) :
    composed F f = conical (fun z => if F z then 1 else 0)
      (fun z j x => f x == z j) := by
  funext x
  let y : Fin m → Bool := fun j => f (x j)
  have cell (z : Fin m → Bool) :
      cylinder (fun j t => f t == z j) x = (if y = z then 1 else 0) := by
    have heq : (∀ j, f (x j) = z j) ↔ y = z :=
      ⟨fun h => funext h, fun h j => congrFun h j⟩
    simp [cylinder, heq]
  unfold conical
  simp_rw [cell]
  simp [mul_ite, composed, y]

theorem coefficient_identity {η : X → ℝ} (hzero : ∑ x, η x = 0)
    (F : (Fin m → Bool) → Bool) (f : X → Bool) :
    integral (tensor m η) (composed F f) = (coefficient F : ℝ) * block η f ^ m := by
  rw [composed_partition, conical_integral]
  unfold coefficient weighted
  rw [Int.cast_sum, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [fiber_mass hzero f]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp [Int.cast_ite, Int.cast_prod, mul_assoc]

theorem coefficient_lower {η : X → ℝ} {N : ℝ} {F : (Fin m → Bool) → Bool} {f : X → Bool}
    (hN : 0 < N) (hzero : ∑ x, η x = 0) (hF : coefficient F ≠ 0)
    (side : 13 / 11 * N ≤ block η f) :
    (13 / 11 * N) ^ m ≤ |integral (tensor m η) (composed F f)| := by
  rw [coefficient_identity hzero, abs_mul, abs_pow]
  have h : (1 : ℝ) ≤ |(coefficient F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hF
  calc
    _ ≤ |block η f| ^ m := pow_le_pow_left (mul_nonneg (by norm_num) hN.le)
      (side.trans (le_abs_self _)) m
    _ ≤ _ := le_mul_of_one_le_left (pow_nonneg (abs_nonneg _) m) h

/-- Width of any given nonnegative cylinder representation on the full
Cartesian product of finite promises. The coefficient is for the already
restricted outer function. The block tests and their widths are supplied
together with the two local comparison inequalities. -/
theorem outer_width {D d : ℕ} {q : C → Fin m → ℕ} {w : C → ℝ}
    {P : C → Fin m → X → Bool} {F : (Fin m → Bool) → Bool} {f : X → Bool}
    {η ν : X → ℝ} {ε : ℝ}
    (hm : 0 < m) (hF : coefficient F ≠ 0)
    (hν : ∀ x, 0 ≤ ν x) (hN : 0 < ∑ x, ν x) (hzero : ∑ x, η x = 0)
    (side : 13 / 11 * (∑ x, ν x) ≤ block η f)
    (norm : ∑ x, |η x| ≤ 3 * ∑ x, ν x)
    (hw : ∀ c, 0 ≤ w c) (budget : ∀ c, ∑ j, q c j ≤ d)
    (cheap : ∀ c j, q c j < D → |block η (P c j)| ≤ block ν (P c j))
    (costly : ∀ c j, D ≤ q c j → |block η (P c j)| ≤ 20 * block ν (P c j))
    (he : 0 ≤ ε) (hε : ε ≤ (1 / 64 : ℝ) ^ m)
    (approx : ∀ x, |composed F f x - conical w P x| ≤ ε) :
    (m / 18 + 1) * D ≤ d ∧ (m : ℝ) * D / 30 ≤ d := by
  have hG : ∀ x, composed F f x ≤ 1 := by
    intro x
    unfold composed
    split <;> norm_num
  have error := tensor_error he norm approx
  have average := tensor_average hν hG approx
  rw [conical_integral] at error average
  exact width_from_estimates hm hN hε budget hw cheap costly
    (coefficient_lower hN hzero hF side) error average

end
end OuterWidth

#print axioms OuterWidth.product_discount
#print axioms OuterWidth.weighted_discount
#print axioms OuterWidth.width_discount
#print axioms OuterWidth.count_of_powers
#print axioms OuterWidth.scalar_limit
#print axioms OuterWidth.exists_expensive
#print axioms OuterWidth.width_from_estimates
#print axioms OuterWidth.coefficient_identity
#print axioms OuterWidth.outer_width
