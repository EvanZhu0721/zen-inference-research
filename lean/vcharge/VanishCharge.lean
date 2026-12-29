import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transferring excess in the vanishing-probability lower bound

All sums are finite. The first part is independent of the cube and of any LP.
`D` denotes the direct allowance, not a disagreement set. We use `max r 0`
for the positive part. The same slack may witness many local inequalities.
-/

open Finset
open Real (exp log)

namespace VanishCharge

variable {α : Type*}

/-- A nonnegative uniform remainder. The value is zero at zero slope. -/
noncomputable def remainder (n : ℕ) (A b : ℝ) : ℝ :=
  max (A * (log ((n : ℝ) * A / b) - 1)) 0

theorem remainder_nonneg (n : ℕ) (A b : ℝ) : 0 ≤ remainder n A b :=
  le_max_right _ _

/-- The exponential tangent pays the *total* bill for up to n uses.
Multiplying through by n avoids dividing a slack by zero. -/
theorem tangent {n : ℕ} {A b : ℝ} (hn : 0 < (n : ℝ)) (hA : 0 ≤ A)
    (hb : 0 < b) (a : ℝ) :
    (n : ℝ) * (A * a - remainder n A b) ≤ b * exp a := by
  rcases hA.eq_or_lt with h | h
  · subst A
    simpa [remainder] using (mul_pos hb (Real.exp_pos a)).le
  have hp := mul_pos hn h
  have ht := Real.add_one_le_exp (a - log ((n : ℝ) * A / b))
  rw [Real.exp_sub, Real.exp_log (div_pos hp hb), div_div_eq_mul_div] at ht
  have he := (le_div_iff hp).mp ht
  have hm : A * (log ((n : ℝ) * A / b) - 1) ≤ remainder n A b := le_max_left _ _
  linarith only [he, mul_le_mul_of_nonneg_left hm hn.le]

/-- A local alternative for each x. The witness z is not required to be unique
or distinct across different x. -/
def Local (G : Finset α) (K V D : α → ℝ) (T A b : ℝ) : Prop :=
  ∀ x ∈ G, max (V x - T) 0 ≤ D x ∨
    ∃ z ∈ G, ∃ a : ℝ, 0 ≤ a ∧ max (V x - T) 0 ≤ A * a ∧
      b * K x * exp a ≤ K z * max (T - V z) 0

/-- The unnormalized form retains the actual mass multiplier.
No sign condition on T or V is needed here. -/
theorem charge_mass {G : Finset α} {K V D : α → ℝ} {T A b : ℝ}
    (hK : ∀ x ∈ G, 0 ≤ K x) (hD : ∀ x ∈ G, 0 ≤ D x)
    (hA : 0 ≤ A) (hb : 0 < b) (h : Local G K V D T A b) :
    ∑ x ∈ G, K x * V x ≤ (∑ x ∈ G, K x) * (T + remainder G.card A b)
      + ∑ x ∈ G, K x * D x := by
  rcases G.eq_empty_or_nonempty with hg | hg
  · simp [hg]
  have hn : 0 < (G.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hg)
  let M := remainder G.card A b
  let slack := fun z => K z * max (T - V z) 0
  have hs : ∀ z ∈ G, 0 ≤ slack z :=
    fun z hz => mul_nonneg (hK z hz) (le_max_right _ _)
  -- Every excess above the local allowance gets at most 1 / |G| of all slack.
  have row (x : α) (hx : x ∈ G) :
      (G.card : ℝ) * (K x * (max (V x - T) 0 - D x - M)) ≤ ∑ z ∈ G, slack z := by
    have hk := hK x hx
    rcases h x hx with hd | ⟨z, hz, a, _, ha, hzpay⟩
    · have hm : 0 ≤ M := remainder_nonneg _ _ _
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hn.le
        (mul_nonpos_of_nonneg_of_nonpos hk (by linarith only [hd, hm]))) (sum_nonneg hs)
    · calc
        _ ≤ (G.card : ℝ) * (K x * (A * a - M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (by linarith only [ha, hD x hx]) hk) hn.le
        _ = K x * ((G.card : ℝ) * (A * a - M)) := mul_left_comm _ _ _
        _ ≤ K x * (b * exp a) := mul_le_mul_of_nonneg_left (tangent hn hA hb a) hk
        _ = b * K x * exp a := by ring
        _ ≤ slack z := hzpay
        _ ≤ _ := single_le_sum hs hz
  have total := sum_le_sum row
  rw [← mul_sum, sum_const, nsmul_eq_mul] at total
  have paid := le_of_mul_le_mul_left total hn
  have identity (x : α) :
      K x * (max (V x - T) 0 - D x - M) =
        K x * V x - K x * (T + M) - K x * D x + slack x := by
    dsimp [slack]
    rcases le_total (V x) T with hv | hv
    · rw [max_eq_right (sub_nonpos.mpr hv), max_eq_left (sub_nonneg.mpr hv)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hv), max_eq_right (sub_nonpos.mpr hv)]
      ring
  simp_rw [identity, sum_add_distrib, sum_sub_distrib, ← sum_mul] at paid
  change _ ≤ _ * (T + M) + _
  linarith only [paid]

/-- The component bound, including the empty set and subprobability case. -/
theorem charge {G : Finset α} {K V D : α → ℝ} {T A b : ℝ}
    (hK : ∀ x ∈ G, 0 ≤ K x) (hmass : ∑ x ∈ G, K x ≤ 1)
    (hD : ∀ x ∈ G, 0 ≤ D x) (hT : 0 ≤ T) (hA : 0 ≤ A) (hb : 0 < b)
    (h : Local G K V D T A b) :
    ∑ x ∈ G, K x * V x ≤ T + (∑ x ∈ G, K x * D x) + remainder G.card A b := by
  have hmul := mul_le_mul_of_nonneg_right hmass
    (add_nonneg hT (remainder_nonneg G.card A b))
  linarith only [hmul, charge_mass hK hD hA hb h]

/-! ## Tests of the hypotheses of the abstract inequality -/

/-- Without controlling D on the transfer branch, even two atoms defeat
every proposed additive constant, with both A and b fixed at one. -/
theorem negative_allowance (M : ℝ) :
    ∃ K V D : Bool → ℝ, (∀ x, 0 < K x) ∧ (∑ x, K x) = 1 ∧
      (∀ x, 0 ≤ V x) ∧ Local univ K V D (exp 1) 1 1 ∧
      exp 1 + (∑ x, K x * D x) + M < ∑ x, K x * V x := by
  let K := fun _ : Bool => (1 : ℝ) / 2
  let V := fun x : Bool => if x then exp 1 + 1 else 0
  let D := fun x : Bool => if x then -(exp 1 + 2 * M) else 0
  have he := Real.exp_pos 1
  refine ⟨K, V, D, fun _ => by norm_num [K], by norm_num [Fintype.sum_bool, K], ?_, ?_, ?_⟩
  · intro x
    cases x <;> simp [V]
    linarith
  · intro x _
    cases x
    · left
      simp [V, D, he.le]
    · right
      refine ⟨false, mem_univ _, 1, zero_le_one, ?_, ?_⟩
      · norm_num [V]
      · simp only [K, V, Bool.false_eq_true, if_false, sub_zero, max_eq_left he.le]
        exact le_of_eq (by ring)
  · simp only [Fintype.sum_bool, K, V, D, Bool.false_eq_true, if_false, if_true]
    linarith

/-- A zero exponential coefficient would let a single point pay itself. -/
theorem zero_rate (M : ℝ) :
    ∃ V : Unit → ℝ, (∀ x, 0 ≤ V x) ∧
      Local univ (fun _ => 1) V (fun _ => 0) 0 1 0 ∧ M < ∑ x, V x := by
  let v := max M 0 + 1
  have hv : 0 ≤ v := add_nonneg (le_max_right _ _) zero_le_one
  refine ⟨fun _ => v, fun _ => hv, ?_, ?_⟩
  · intro x hx
    right
    exact ⟨x, hx, v, hv, by simp [max_eq_left hv], by simp⟩
  · simpa using (show M < max M 0 + 1 by linarith only [le_max_left M (0 : ℝ)])

/-! ## From (3) to a local alternative -/

/-- Extract a positively weighted term from a row with too large a deficit.
The index type can include the level j as well as the destination z. -/
theorem large_term {ι : Type*} {E : Finset ι} {u q : ι → ℝ} {W H d : ℝ}
    (hu : ∀ i ∈ E, 0 ≤ u i) (hw : ∑ i ∈ E, u i ≤ W)
    (hH : 0 < H) (hbig : 2 * d < H)
    (hrow : H ≤ d + ∑ i ∈ E, u i * max (q i) 0) :
    ∃ i ∈ E, 0 < u i ∧ 0 < q i ∧ H ≤ 2 * W * q i := by
  have live : (E.filter fun i => 0 < u i).Nonempty := by
    by_contra hempty
    have hz (i : ι) (hi : i ∈ E) : u i = 0 := le_antisymm
      (le_of_not_gt fun hp => hempty ⟨i, mem_filter.mpr ⟨hi, hp⟩⟩) (hu i hi)
    have hzero : ∑ i ∈ E, u i * max (q i) 0 = 0 :=
      sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
    linarith only [hH, hbig, hrow, hzero]
  obtain ⟨i, hi, hmax⟩ := exists_max_image _ q live
  obtain ⟨hiE, hui⟩ := mem_filter.mp hi
  have hsum : ∑ j ∈ E, u j * max (q j) 0 ≤ W * max (q i) 0 := by
    calc
      _ ≤ ∑ j ∈ E, u j * max (q i) 0 := by
        apply sum_le_sum
        intro j hj
        rcases (hu j hj).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (max_le_max (hmax j (mem_filter.mpr ⟨hj, h⟩)) le_rfl) h.le
      _ = _ := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (le_max_right _ _)
  have hbound : H ≤ 2 * W * max (q i) 0 := by linarith only [hbig, hrow, hsum]
  have hq : 0 < q i := by
    by_contra h
    rw [max_eq_right (le_of_not_gt h), mul_zero] at hbound
    exact hH.not_le hbound
  rw [max_eq_left hq.le] at hbound
  exact ⟨i, hiE, hui, hq, hbound⟩

/-- The price gap and the likelihood ratio refer to the *same* pair.
Here l denotes the next log, so exp l is the current log. -/
theorem pay_pair {Kx Kz Vx Vz T W b l t : ℝ}
    (hk : 0 ≤ Kz) (hw : 0 ≤ W) (hb : 0 < b) (ht : 0 ≤ t)
    (hratio : Kx ≤ Kz * exp t)
    (hgap : 2 * W * l + b * exp l ≤ Vx - Vz)
    (hdef : Vx - T ≤ 2 * W * (l - t)) :
    b * Kx * exp (l - t) ≤ Kz * max (T - Vz) 0 := by
  have hslack : b * exp l ≤ T - Vz := by
    linarith only [hgap, hdef, mul_nonneg hw ht]
  calc
    _ ≤ b * (Kz * exp t) * exp (l - t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hb.le)
        (Real.exp_pos _).le
    _ = Kz * (b * (exp t * exp (l - t))) := by ring
    _ = Kz * (b * exp l) := by rw [← Real.exp_add, add_sub_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hslack.trans (le_max_left _ _)) hk

/-- A row of (3) uses a finite family of edges. Only positive weights and
strictly deficient edges need to satisfy the pair hypotheses. -/
theorem local_of_three {ι : Type*} {G : Finset α} {K V d : α → ℝ} {T W b : ℝ}
    (E : α → Finset ι) (z : α → ι → α) (u l t : α → ι → ℝ)
    (hK : ∀ x ∈ G, 0 ≤ K x) (hd : ∀ x ∈ G, 0 ≤ d x) (hw : 0 ≤ W) (hb : 0 < b)
    (hu : ∀ x ∈ G, ∀ i ∈ E x, 0 ≤ u x i)
    (hbudget : ∀ x ∈ G, ∑ i ∈ E x, u x i ≤ W)
    (hthree : ∀ x ∈ G, V x - T ≤ d x + ∑ i ∈ E x, u x i * max (l x i - t x i) 0)
    (hedge : ∀ x ∈ G, ∀ i ∈ E x, 0 < u x i → 0 < l x i - t x i →
      z x i ∈ G ∧ 0 ≤ t x i ∧ K x ≤ K (z x i) * exp (t x i) ∧
        2 * W * l x i + b * exp (l x i) ≤ V x - V (z x i)) :
    Local G K V (fun x => 2 * d x) T (2 * W) b := by
  intro x hx
  by_cases small : V x - T ≤ 2 * d x
  · exact Or.inl (max_le small (mul_nonneg (by norm_num) (hd x hx)))
  have big := lt_of_not_ge small
  have hp := lt_of_le_of_lt (mul_nonneg (by norm_num) (hd x hx)) big
  obtain ⟨i, hi, hui, ha, hdef⟩ :=
    large_term (q := fun i => l x i - t x i) (hu x hx) (hbudget x hx) hp big (hthree x hx)
  obtain ⟨hz, ht, hratio, hgap⟩ := hedge x hx i hi hui ha
  exact Or.inr ⟨z x i, hz, l x i - t x i, ha.le, by rw [max_eq_left hp.le]; exact hdef,
    pay_pair (hK _ hz) hw hb ht hratio hgap hdef⟩

/-! ## The component distribution in §1 -/

abbrev Cube (ι : Type*) := ι → Bool

section CubeLaw

variable {ι : Type*} [Fintype ι]

/-- Weighted disagreements t(D(x,z)). -/
noncomputable def distance (t : ι → ℝ) (x z : Cube ι) : ℝ :=
  ∑ i, if x i = z i then 0 else t i

theorem distance_nonneg {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (x z : Cube ι) :
    0 ≤ distance t x z := by
  apply sum_nonneg
  intro i _
  split
  · exact le_rfl
  · exact ht i

theorem distance_triangle {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (s x z : Cube ι) :
    distance t s z ≤ distance t s x + distance t x z := by
  unfold distance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : s i = x i
  · simp [h]
  by_cases h' : x i = z i
  · simp [← h']
  simp only [if_neg h, if_neg h']
  split <;> linarith only [ht i]

noncomputable def normalizer (t : ι → ℝ) : ℝ :=
  ∏ i, (1 + exp (-t i))

theorem normalizer_pos (t : ι → ℝ) : 0 < normalizer t :=
  prod_pos fun i _ => add_pos zero_lt_one (Real.exp_pos (-t i))

noncomputable def kernel (t : ι → ℝ) (s x : Cube ι) : ℝ :=
  exp (-distance t s x) / normalizer t

theorem kernel_pos (t : ι → ℝ) (s x : Cube ι) : 0 < kernel t s x :=
  div_pos (Real.exp_pos _) (normalizer_pos _)

theorem kernel_sum [DecidableEq ι] (t : ι → ℝ) (s : Cube ι) :
    ∑ x, kernel t s x = 1 := by
  let f (i : ι) (v : Bool) := exp (-(if s i = v then 0 else t i))
  have factor (x : Cube ι) : exp (-distance t s x) = ∏ i, f i (x i) := by
    rw [distance, ← sum_neg_distrib, Real.exp_sum]
  have bit (i : ι) : ∑ v, f i v = 1 + exp (-t i) := by
    rw [Fintype.sum_bool]
    dsimp [f]
    cases s i <;> simp [add_comm]
  simp_rw [kernel, factor, ← sum_div, ← Fintype.prod_sum f, bit]
  exact div_self (normalizer_pos t).ne'

theorem kernel_submass (t : ι → ℝ) (s : Cube ι) (G : Finset (Cube ι)) :
    ∑ x ∈ G, kernel t s x ≤ 1 := by
  classical
  exact (sum_le_univ_sum_of_nonneg fun x => (kernel_pos t s x).le).trans_eq
    (kernel_sum t s)

theorem kernel_ratio {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (s x z : Cube ι) :
    kernel t s x ≤ kernel t s z * exp (distance t x z) := by
  rw [kernel, kernel, div_mul_eq_mul_div, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (normalizer_pos t).le
  exact Real.exp_le_exp.mpr (by linarith only [distance_triangle ht s x z])

end CubeLaw

/-- §3's A. Lean's real log is zero at zero, as required for the empty bad set. -/
noncomputable def leak (B : Finset α) (K : α → ℝ) (ε : ℝ) : ℝ :=
  max (log ((∑ z ∈ B, K z) / ε)) 0

noncomputable def loss (B : Finset α) (K : α → ℝ) (ε : ℝ) (x : α) : ℝ :=
  leak B K ε - log (K x)

theorem loss_nonneg (B : Finset α) (K : α → ℝ) (ε : ℝ) (x : α)
    (hk : 0 ≤ K x) (hk1 : K x ≤ 1) : 0 ≤ loss B K ε x :=
  sub_nonneg.mpr ((Real.log_nonpos hk hk1).trans (le_max_right _ _))

/-- The bad-set inequality immediately preceding (3). -/
theorem bad_distance {B : Finset α} {K : α → ℝ} {ε t : ℝ} {x z : α}
    (hK : ∀ y, 0 < K y) (he : 0 < ε) (hz : z ∈ B)
    (hr : K x ≤ K z * exp t) :
    log (1 / ε) - loss B K ε x ≤ t := by
  have hzB : K z ≤ ∑ y ∈ B, K y := single_le_sum (fun y _ => (hK y).le) hz
  have hB := (hK z).trans_le hzB
  have h1 := Real.log_le_log (hK x) hr
  rw [Real.log_mul (hK z).ne' (Real.exp_pos t).ne', Real.log_exp] at h1
  have h2 : log ((∑ y ∈ B, K y) / ε) ≤ leak B K ε := le_max_left _ _
  rw [Real.log_div hB.ne' he.ne'] at h2
  rw [Real.log_div one_ne_zero he.ne', Real.log_one, loss]
  linarith only [h1, h2, Real.log_le_log (hK z) hzB]

/-! ## Deriving (3) from the dual capacity constraints -/

section Packing

variable {ι : Type*} [Fintype ι]

noncomputable def load (S : Finset (Cube ι)) (u : Cube ι → ℝ) (x : Cube ι)
    (i : ι) : ℝ :=
  ∑ z ∈ S, if x i = z i then 0 else u z

/-- Keep only the weights in the objectives. The bad and good sums are
charged jointly to the same coordinate capacities. -/
structure Feasible (G B : Finset (Cube ι)) (w : ι → ℝ) (u : Cube ι → Cube ι → ℝ) : Prop where
  weights : ∀ i, 0 ≤ w i
  nonneg : ∀ x ∈ G, ∀ z, 0 ≤ u x z
  diagonal : ∀ x ∈ G, u x x = 0
  capacity : ∀ x ∈ G, ∀ i, load B (u x) x i + load G (u x) x i ≤ w i

noncomputable def linear (w t : ι → ℝ) : ℝ := ∑ i, w i * t i

/-- The objective evaluated at the supplied packing. The level of each
good destination with positive weight is the corresponding next logarithm. -/
noncomputable def value (G B : Finset (Cube ι)) (u l : Cube ι → Cube ι → ℝ)
    (ε : ℝ) (x : Cube ι) : ℝ :=
  (∑ z ∈ B, u x z) * log (1 / ε) + ∑ z ∈ G, u x z * l x z

theorem load_identity (S : Finset (Cube ι)) (u : Cube ι → ℝ) (x : Cube ι) (t : ι → ℝ) :
    ∑ z ∈ S, u z * distance t x z = ∑ i, load S u x i * t i := by
  simp_rw [distance, mul_sum, load, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  split <;> simp

variable {G B : Finset (Cube ι)} {w t : ι → ℝ} {u : Cube ι → Cube ι → ℝ}
  {x : Cube ι} {ε : ℝ}

theorem capacity_cost (p : Feasible G B w u) (hx : x ∈ G) (ht : ∀ i, 0 ≤ t i) :
    (∑ z ∈ B, u x z * distance t x z) + (∑ z ∈ G, u x z * distance t x z) ≤
      linear w t := by
  rw [load_identity, load_identity, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (p.capacity x hx i) (ht i)

/-- Each off-diagonal column consumes at least one unit per unit of weight. -/
theorem capacity_mass (p : Feasible G B w u) (hx : x ∈ G) :
    (∑ z ∈ B, u x z) + (∑ z ∈ G, u x z) ≤ ∑ i, w i := by
  have unit (z : Cube ι) : u x z ≤ u x z * distance (fun _ => 1) x z := by
    by_cases he : x = z
    · subst z
      simp [p.diagonal x hx]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    apply le_mul_of_one_le_right (p.nonneg x hx z)
    have h := single_le_sum (s := (univ : Finset ι))
      (f := fun j => if x j = z j then (0 : ℝ) else 1)
      (fun j _ => by dsimp only; split <;> norm_num) (mem_univ i)
    simp only [if_neg hi] at h
    exact h
  have hc := capacity_cost (t := fun _ => 1) p hx (fun _ => zero_le_one)
  simp only [linear, mul_one] at hc
  exact (add_le_add (sum_le_sum fun z _ => unit z)
    (sum_le_sum fun z _ => unit z)).trans hc

/-- Exactly (3) for a fixed component and packing. Neither optimality nor a
price gap is used to obtain this inequality. -/
theorem three (p : Feasible G B w u) (hx : x ∈ G) (ht : ∀ i, 0 ≤ t i)
    (he : 0 < ε) (s : Cube ι) (l : Cube ι → Cube ι → ℝ) :
    value G B u l ε x - linear w t ≤
      (∑ z ∈ B, u x z) * loss B (kernel t s) ε x +
        ∑ z ∈ G, u x z * max (l x z - distance t x z) 0 := by
  have bad : (∑ z ∈ B, u x z) * log (1 / ε) ≤
      (∑ z ∈ B, u x z * distance t x z) +
        (∑ z ∈ B, u x z) * loss B (kernel t s) ε x := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mp (bad_distance (kernel_pos t s) he hz (kernel_ratio ht s x z)))
      (p.nonneg x hx z)
  have good : (∑ z ∈ G, u x z * l x z) ≤ (∑ z ∈ G, u x z * distance t x z) +
      ∑ z ∈ G, u x z * max (l x z - distance t x z) 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    rw [← mul_add, add_comm (distance t x z)]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_max_left _ _)) (p.nonneg x hx z)
  unfold value
  linarith only [bad, good, capacity_cost p hx ht]

/-- Separation of the prices on active good columns, uniform in the component. -/
def Separated (G : Finset (Cube ι)) (u l : Cube ι → Cube ι → ℝ)
    (V : Cube ι → ℝ) (W b : ℝ) : Prop :=
  ∀ x ∈ G, ∀ z ∈ G, 0 < u x z →
    2 * W * l x z + b * exp (l x z) ≤ V x - V z

/-- The component inequality in §3, with W = ∑ i, w i. -/
theorem component {b : ℝ} {l : Cube ι → Cube ι → ℝ}
    (p : Feasible G B w u) (he : 0 < ε) (hb : 0 < b)
    (hg : Separated G u l (value G B u l ε) (∑ i, w i) b)
    (ht : ∀ i, 0 ≤ t i) (s : Cube ι) :
    ∑ x ∈ G, kernel t s x * value G B u l ε x ≤
      linear w t + 2 * (∑ i, w i) * (∑ x ∈ G, kernel t s x * loss B (kernel t s) ε x) +
        remainder G.card (2 * ∑ i, w i) b := by
  let W := ∑ i, w i
  let K := kernel t s
  let d := loss B K ε
  have hk (x : Cube ι) : 0 ≤ K x := (kernel_pos t s x).le
  have hm : ∑ x ∈ G, K x ≤ 1 := kernel_submass t s G
  have hd (x : Cube ι) (hx : x ∈ G) : 0 ≤ d x :=
    loss_nonneg B K ε x (hk x) ((single_le_sum (fun y _ => hk y) hx).trans hm)
  have hw : 0 ≤ W := sum_nonneg fun i _ => p.weights i
  have hT : 0 ≤ linear w t := sum_nonneg fun i _ => mul_nonneg (p.weights i) (ht i)
  have hloc : Local G K (value G B u l ε) (fun x => 2 * (W * d x))
      (linear w t) (2 * W) b := by
    apply local_of_three (fun _ => G) (fun _ z => z) u l (distance t)
      (fun x _ => hk x) (fun x hx => mul_nonneg hw (hd x hx)) hw hb
      (fun x hx z _ => p.nonneg x hx z)
    · intro x hx
      have hB : 0 ≤ ∑ z ∈ B, u x z := sum_nonneg fun z _ => p.nonneg x hx z
      exact (le_add_of_nonneg_left hB).trans (capacity_mass p hx)
    · intro x hx
      have hG : 0 ≤ ∑ z ∈ G, u x z := sum_nonneg fun z _ => p.nonneg x hx z
      have hB := (le_add_of_nonneg_right hG).trans (capacity_mass p hx)
      exact (three p hx ht he s l).trans
        (add_le_add (mul_le_mul_of_nonneg_right hB (hd x hx)) le_rfl)
    · intro x hx z hz hu _
      exact ⟨hz, distance_nonneg ht x z, kernel_ratio ht s x z, hg x hx z hz hu⟩
  have bound := charge (fun x _ => hk x) hm
    (fun x hx => mul_nonneg (by norm_num) (mul_nonneg hw (hd x hx))) hT
      (mul_nonneg (by norm_num) hw) hb hloc
  have pull : (∑ x ∈ G, K x * (2 * (W * d x))) = 2 * W * ∑ x ∈ G, K x * d x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  rw [pull] at bound
  exact bound

end Packing

/-! ## Why one b works for all components as ε decreases -/

open Filter Topology

/-- The logarithms in (1). We only use asymptotic claims at ε → 0 from above. -/
noncomputable def scale (ε : ℝ) : ℕ → ℝ
  | 0 => log (1 / ε)
  | j + 1 => log (scale ε j)

theorem scale_top (j : ℕ) : Tendsto (fun ε => scale ε j) (𝓝[>] 0) atTop := by
  induction j with
  | zero =>
    simpa only [Function.comp_def, scale, one_div, Real.log_inv] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsWithin_zero_right)
  | succ j ih => exact Real.tendsto_log_atTop.comp ih

theorem next_small (j : ℕ) :
    Tendsto (fun ε => scale ε (j+1) / scale ε j) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h.comp (scale_top j)

theorem later_small {j k : ℕ} (hk : j < k) :
    Tendsto (fun ε => scale ε k / scale ε j) (𝓝[>] 0) (𝓝 0) := by
  induction k, hk using Nat.le_induction with
  | base => exact next_small j
  | succ k _ ih =>
    have h := (next_small k).mul ih
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [(scale_top k).eventually_gt_atTop 0] with ε he
    rw [← mul_div_assoc, div_mul_cancel₀ _ he.ne']

noncomputable def expansion (r : ℕ) (c : ℕ → ℝ) (ε : ℝ) : ℝ :=
  ∑ k ∈ range (r+1), c k * scale ε k

/-- At the first differing coefficient all later scales disappear after division.
This holds for arbitrary finite real coefficient lists. -/
theorem first_difference {j r : ℕ} {c d : ℕ → ℝ}
    (hj : j ≤ r) (htie : ∀ k < j, c k = d k) :
    Tendsto (fun ε => (expansion r c ε - expansion r d ε) / scale ε j)
      (𝓝[>] 0) (𝓝 (c j - d j)) := by
  let f := fun (k : ℕ) (ε : ℝ) => (c k - d k) * (scale ε k / scale ε j)
  let a := fun k => if k = j then c k - d k else 0
  have term (k : ℕ) (_ : k ∈ range (r+1)) : Tendsto (f k) (𝓝[>] 0) (𝓝 (a k)) := by
    rcases lt_trichotomy k j with h | h | h
    · simp only [f, a, htie k h, sub_self, zero_mul, ite_self]
      exact tendsto_const_nhds
    · subst k
      simp only [a, if_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [(scale_top j).eventually_gt_atTop 0] with ε he
      simp [f, div_self he.ne']
    · simpa only [a, f, if_neg h.ne', mul_zero] using (later_small h).const_mul (c k - d k)
  have ht := tendsto_finset_sum (range (r+1)) term
  have hsum : ∑ k ∈ range (r+1), a k = c j - d j := by
    simp [a, sum_ite_eq', mem_range, Nat.lt_succ_of_le hj]
  rw [hsum] at ht
  simpa only [expansion, ← sum_sub_distrib, sum_div, ← sub_mul, mul_div_assoc, f] using ht

/-- A strict leading gap beats both the next logarithm and a fixed fraction b
of the current logarithm. -/
theorem eventual_gap {j r : ℕ} {c d : ℕ → ℝ} {b : ℝ} (W : ℝ)
    (hj : j ≤ r) (htie : ∀ k < j, c k = d k) (hgap : b < c j - d j) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * W * scale ε (j+1) + b * exp (scale ε (j+1)) ≤
      expansion r c ε - expansion r d ε := by
  have ht := (first_difference hj htie).sub ((next_small j).const_mul (2 * W))
  rw [mul_zero, sub_zero] at ht
  filter_upwards [ht.eventually (lt_mem_nhds hgap),
    (scale_top j).eventually_gt_atTop 0] with ε h he
  change b < (_ - _) / scale ε j - 2 * W * (scale ε (j+1) / scale ε j) at h
  rw [← mul_div_assoc, ← sub_div] at h
  have hp := (lt_div_iff he).mp h
  rw [show exp (scale ε (j+1)) = scale ε j from Real.exp_log he]
  linarith only [hp]

section Levels

variable {ι : Type*} [Fintype ι]

/-- A good destination z has stage j if it first loses to x at j.
Only values on edges with positive packing weight matter. -/
noncomputable def levels (stage : Cube ι → Cube ι → ℕ) (ε : ℝ) (x z : Cube ι) : ℝ :=
  scale ε (stage x z + 1)

/-- Coefficients of (1) computed from a fixed packing, with no further optimization. -/
noncomputable def coeff (G B : Finset (Cube ι)) (u : Cube ι → Cube ι → ℝ)
    (stage : Cube ι → Cube ι → ℕ) (x : Cube ι) : ℕ → ℝ
  | 0 => ∑ z ∈ B, u x z
  | j + 1 => ∑ z ∈ G, if stage x z = j then u x z else 0

/-- This finite, ε-independent check expresses the D_j support condition of §2. -/
def Ranked (G B : Finset (Cube ι)) (u : Cube ι → Cube ι → ℝ)
    (stage : Cube ι → Cube ι → ℕ) (r : ℕ) : Prop :=
  ∀ x ∈ G, ∀ z ∈ G, 0 < u x z → stage x z < r ∧
    (∀ k < stage x z, coeff G B u stage x k = coeff G B u stage z k) ∧
    coeff G B u stage z (stage x z) < coeff G B u stage x (stage x z)

variable {G B : Finset (Cube ι)} {w : ι → ℝ} {u : Cube ι → Cube ι → ℝ}
  {stage : Cube ι → Cube ι → ℕ} {r : ℕ}

theorem value_expansion (p : Feasible G B w u) (hr : Ranked G B u stage r)
    {x : Cube ι} (hx : x ∈ G) (ε : ℝ) :
    value G B u (levels stage ε) ε x = expansion r (coeff G B u stage x) ε := by
  rw [value, expansion, sum_range_succ', add_comm]
  congr 1
  simp only [coeff, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [sum_ite_eq]
  rcases (p.nonneg x hx z).eq_or_lt with h | h
  · simp [← h]
  · rw [if_pos (mem_range.mpr (hr x hx z hz h).1)]
    rfl

/-- A positive lower margin for finitely many strict inequalities.
The empty family imposes no restriction. -/
theorem uniform_margin (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 < f x) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ S, b < f x := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, zero_lt_one, by simp [h]⟩
  obtain ⟨y, hy, hmin⟩ := exists_min_image S f h
  exact ⟨f y / 2, half_pos (hf y hy), fun x hx =>
    (half_lt_self (hf y hy)).trans_le (hmin x hx)⟩

/-- Uniformity precedes the choice of center, thresholds and ε. -/
theorem eventual_separation (p : Feasible G B w u) (hr : Ranked G B u stage r) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Separated G u (levels stage ε) (value G B u (levels stage ε) ε) (∑ i, w i) b := by
  let S := (G ×ˢ G).filter fun e => 0 < u e.1 e.2
  let c := coeff G B u stage
  let gap := fun e : Cube ι × Cube ι =>
    c e.1 (stage e.1 e.2) - c e.2 (stage e.1 e.2)
  have positive (e) (he : e ∈ S) : 0 < gap e := by
    obtain ⟨hm, hu⟩ := mem_filter.mp he
    obtain ⟨hx, hz⟩ := mem_product.mp hm
    exact sub_pos.mpr (hr _ hx _ hz hu).2.2
  obtain ⟨b, hb, margin⟩ := uniform_margin S gap positive
  refine ⟨b, hb, ?_⟩
  let Q := fun (e : Cube ι × Cube ι) (ε : ℝ) =>
    2 * (∑ i, w i) * levels stage ε e.1 e.2 + b * exp (levels stage ε e.1 e.2) ≤
      expansion r (c e.1) ε - expansion r (c e.2) ε
  have allPairs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e ∈ S, Q e ε := by
    apply (eventually_all_finite (p := Q) S.finite_toSet).mpr
    intro e he
    obtain ⟨hm, hu⟩ := mem_filter.mp he
    obtain ⟨hx, hz⟩ := mem_product.mp hm
    obtain ⟨hj, htie, _⟩ := hr _ hx _ hz hu
    exact eventual_gap (∑ i, w i) hj.le htie (margin e he)
  filter_upwards [allPairs] with ε h
  intro x hx z hz hu
  rw [value_expansion p hr hx, value_expansion p hr hz]
  exact h (x,z) (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hz⟩, hu⟩)

end Levels

/-! ## The bounded errors in the last paragraph of §3 -/

/-- Elementary finite entropy inequality, in nats. -/
theorem entropy_bound [Fintype α] [Nonempty α] {K : α → ℝ}
    (hK : ∀ x, 0 < K x) (hm : ∑ x, K x = 1) :
    ∑ x, K x * (-log (K x)) ≤ log (Fintype.card α) := by
  let n : ℝ := Fintype.card α
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have step (x : α) : K x * (-log (K x)) ≤ 1 / n - K x + K x * log n := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hn) (hK x))
    rw [Real.log_div (one_div_pos.mpr hn).ne' (hK x).ne',
      Real.log_div one_ne_zero hn.ne', Real.log_one] at hlog
    have h := mul_le_mul_of_nonneg_left hlog (hK x).le
    rw [mul_sub (K x) (_ / _) 1, mul_div_cancel₀ _ (hK x).ne'] at h
    linarith only [h]
  have hsum : (∑ _ : α, 1 / n) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hn.ne'
  refine (sum_le_sum fun x _ => step x).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, hsum, hm, ← sum_mul, hm, sub_self, zero_add, one_mul]

/-- Includes B empty and puts no lower bound on any target mass. -/
theorem mean_loss [Fintype α] [Nonempty α] {K : α → ℝ} {ε : ℝ}
    (hK : ∀ x, 0 < K x) (hm : ∑ x, K x = 1) (he : 0 < ε) (G B : Finset α) :
    ∑ x ∈ G, K x * loss B K ε x ≤ (∑ z ∈ B, K z) / ε + log (Fintype.card α) := by
  have hn (x : α) : 0 ≤ K x * loss B K ε x := by
    have hx : K x ≤ 1 := (single_le_sum (fun y _ => (hK y).le) (mem_univ x)).trans_eq hm
    exact mul_nonneg (hK x).le (loss_nonneg B K ε x (hK x).le hx)
  have hl : leak B K ε ≤ (∑ z ∈ B, K z) / ε := by
    have hb := div_nonneg (sum_nonneg (s := B) fun z _ => (hK z).le) he.le
    apply max_le _ hb
    rcases hb.eq_or_lt with h | h
    · rw [← h, Real.log_zero]
    · exact (Real.log_le_sub_one_of_pos h).trans (sub_le_self _ zero_le_one)
  refine (sum_le_univ_sum_of_nonneg hn).trans ?_
  simp_rw [loss, sub_eq_add_neg, mul_add, sum_add_distrib]
  rw [← sum_mul, hm, one_mul]
  exact add_le_add hl (entropy_bound hK hm)

/-- The scalar error for changing the linear cost to the threshold cost.
The estimate also holds at t = 0. -/
theorem tanh_error (t : ℝ) :
    t ≤ t * Real.tanh (t/2) + 2 / exp 1 := by
  have hp := Real.exp_pos t
  have hd : 0 < exp t + 1 := add_pos hp zero_lt_one
  have ht : Real.tanh (t/2) = (exp t - 1) / (exp t + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    apply (div_eq_div_iff (half_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))).ne' hd.ne').mpr
    have h : exp t * exp (-(t / 2)) = exp (t/2) := by
      rw [← Real.exp_add, show t + -(t / 2) = t / 2 by ring]
    linarith only [h]
  have h := Real.add_one_le_exp (t - 1)
  rw [sub_add_cancel, Real.exp_sub] at h
  have h' := (le_div_iff (Real.exp_pos 1)).mp h
  rw [ht, ← mul_div_assoc, ← sub_le_iff_le_add', sub_div' _ _ _ hd.ne']
  apply (div_le_div_iff hd (Real.exp_pos 1)).mpr
  linarith only [h']

section Costs

variable {ι : Type*} [Fintype ι]

noncomputable def cost (w t : ι → ℝ) : ℝ :=
  ∑ i, w i * t i * Real.tanh (t i / 2)

theorem linear_le_cost {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (t : ι → ℝ) :
    linear w t ≤ cost w t + (∑ i, w i) * (2 / exp 1) := by
  rw [linear, cost, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (tanh_error (t i)) (hw i)

/-- Mean component bound for a summable discrete mixture. The leakage term is
charged only on the aggregate bad mass. No component-wise leakage cap is used. -/
theorem mix {σ : Type*} {G B : Finset α} {K : σ → α → ℝ} {q c : σ → ℝ}
    {V ρ : α → ℝ} {m C A R ε : ℝ}
    (hq : ∀ j, 0 ≤ q j) (hm : HasSum q m)
    (hc : HasSum (fun j => q j * c j) C)
    (hlaw : ∀ x, HasSum (fun j => q j * K j x) (ρ x))
    (h : ∀ j, ∑ x ∈ G, K j x * V x ≤ c j + A * ((∑ z ∈ B, K j z) / ε) + R) :
    ∑ x ∈ G, ρ x * V x ≤ C + A * ((∑ z ∈ B, ρ z) / ε) + m * R := by
  have lhs : HasSum (fun j => ∑ x ∈ G, q j * K j x * V x) (∑ x ∈ G, ρ x * V x) :=
    hasSum_sum fun x _ => (hlaw x).mul_right (V x)
  have bad : HasSum (fun j => ∑ z ∈ B, q j * K j z) (∑ z ∈ B, ρ z) :=
    hasSum_sum fun z _ => hlaw z
  refine hasSum_le ?_ lhs ((hc.add ((bad.div_const ε).mul_left A)).add (hm.mul_right R))
  intro j
  have hmul := mul_le_mul_of_nonneg_left (h j) (hq j)
  simp only [mul_assoc, ← mul_sum, mul_div_assoc]
  simpa only [mul_add, mul_left_comm (q j) A] using hmul

/-- Uniform part of the error per unit mixture mass. -/
noncomputable def overhead (n g : ℕ) (W b : ℝ) : ℝ :=
  W * (2 / exp 1) + 2 * W * (n * log 2) + remainder g (2 * W) b

theorem overhead_nonneg (n g : ℕ) {W : ℝ} (hw : 0 ≤ W) (b : ℝ) :
    0 ≤ overhead n g W b := by
  have h2 : 0 ≤ (2 : ℝ) := by norm_num
  exact add_nonneg (add_nonneg (mul_nonneg hw (div_nonneg h2 (Real.exp_pos _).le))
    (mul_nonneg (mul_nonneg h2 hw) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by norm_num))))) (remainder_nonneg _ _ _)

variable {G B : Finset (Cube ι)} {w : ι → ℝ} {u : Cube ι → Cube ι → ℝ}
  {l : Cube ι → Cube ι → ℝ} {ε b : ℝ}

/-- A pointwise version using the true cost C. -/
theorem cost_bound (p : Feasible G B w u) (he : 0 < ε) (hb : 0 < b)
    (hg : Separated G u l (value G B u l ε) (∑ i, w i) b)
    {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (s : Cube ι) :
    ∑ x ∈ G, kernel t s x * value G B u l ε x ≤
      cost w t + 2 * (∑ i, w i) * ((∑ z ∈ B, kernel t s z) / ε) +
        overhead (Fintype.card ι) G.card (∑ i, w i) b := by
  classical
  have hd := mean_loss (kernel_pos t s) (kernel_sum t s) he G B
  have hcard : log (Fintype.card (Cube ι)) = Fintype.card ι * log 2 := by
    change log (Fintype.card (ι → Bool)) = _
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hcard] at hd
  have hw : 0 ≤ 2 * ∑ i, w i :=
    mul_nonneg (by norm_num) (sum_nonneg fun i _ => p.weights i)
  unfold overhead
  linarith only [component p he hb hg ht s, linear_le_cost p.weights t,
    mul_le_mul_of_nonneg_left hd hw]

/-- The lower-bound direction of §3 for submixtures with finite total cost.
The same positive b and bounded error work for every sufficiently small ε,
including when the mixture and its law vary with ε. -/
theorem mixture_lower_bound {stage : Cube ι → Cube ι → ℕ} {r : ℕ}
    (p : Feasible G B w u) (hr : Ranked G B u stage r) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (σ : Type*) (q : σ → ℝ) (s : σ → Cube ι) (t : σ → ι → ℝ)
        (ρ : Cube ι → ℝ) (m C δ : ℝ),
      (∀ j, 0 ≤ q j) → HasSum q m → m ≤ 1 → (∀ j i, 0 ≤ t j i) →
      HasSum (fun j => q j * cost w (t j)) C →
      (∀ x, HasSum (fun j => q j * kernel (t j) (s j) x) (ρ x)) →
      (∑ z ∈ B, ρ z) ≤ δ * ε →
      ∑ x ∈ G, ρ x * expansion r (coeff G B u stage x) ε ≤
        C + 2 * (∑ i, w i) * δ + overhead (Fintype.card ι) G.card (∑ i, w i) b := by
  obtain ⟨b, hb, hg⟩ := eventual_separation p hr
  refine ⟨b, hb, ?_⟩
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [he, hg] with ε hepos hgap
  intro σ q s t ρ m C δ hq hm hm1 ht hc hρ hB
  have result := mix (K := fun j => kernel (t j) (s j)) (c := fun j => cost w (t j))
    hq hm hc hρ (fun j => cost_bound p hepos hb hgap (ht j) (s j))
  have hw : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => p.weights i
  calc
    _ = ∑ x ∈ G, ρ x * value G B u (levels stage ε) ε x := by
      apply sum_congr rfl
      intro x hx
      rw [value_expansion p hr hx]
    _ ≤ _ := result
    _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((div_le_iff hepos).mpr hB) (mul_nonneg (by norm_num) hw)))
        (mul_le_of_le_one_left (overhead_nonneg _ _ hw b) hm1)

end Costs
#print axioms charge
#print axioms charge_mass
#print axioms local_of_three
#print axioms three
#print axioms component
#print axioms eventual_separation
#print axioms negative_allowance
#print axioms zero_rate
#print axioms mean_loss
#print axioms linear_le_cost
#print axioms mixture_lower_bound
end VanishCharge
