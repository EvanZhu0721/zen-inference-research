import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One marked cell at a rational price

Ranks start at zero. An order maps a physical slot to its rank. All expectations
below average over the reader's random choices with the mark held fixed.
-/

noncomputable section
namespace SlotMean

open Finset
open scoped BigOperators

/-- The rank of the mark is `i`. In the last position the reader infers it. -/
def tested {M : ℕ} (i : Fin M) : Finset (Fin M) :=
  if i.val + 1 < M then Iic i else Iio i

def probes {M : ℕ} (i : Fin M) : ℕ := (tested i).card

theorem mem_tested {M : ℕ} (i j : Fin M) :
    j ∈ tested i ↔ j ≤ i ∧ j.val + 1 < M := by
  unfold tested
  split <;> simp only [mem_Iic, mem_Iio] <;> omega

/-- A second one-mark header consistent with every answer must have the same mark. -/
theorem identifies {M : ℕ} {i i' : Fin M}
    (agree : ∀ j ∈ tested i, j = i ↔ j = i') : i = i' := by
  by_cases h : i.val + 1 < M
  · exact (agree i ((mem_tested i i).mpr ⟨le_rfl, h⟩)).mp rfl
  · by_contra hn
    have mem : i' ∈ tested i := (mem_tested i i').mpr (by omega)
    exact hn ((agree i' mem).mpr rfl).symm

theorem probes_eq {M : ℕ} (i : Fin M) :
    probes i = min (i.val + 1) (M - 1) := by
  unfold probes tested
  split <;> simp only [Fin.card_Iic, Fin.card_Iio] <;> omega

/-- Average of the first `n` positive integers, extended algebraically at zero. -/
def A (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2

def U (M : ℕ) : ℝ := A M - 1 / (M : ℝ)

theorem sum_ranks (n : ℕ) :
    ∑ i : Fin n, ((i.val : ℝ) + 1) = (n : ℝ) * A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, ih, Nat.cast_succ, A]
    ring

/-- The sum over ranks is integral even when the mean is fractional. -/
theorem sum_probes {M : ℕ} (hm : 0 < M) :
    ∑ i : Fin M, (probes i : ℝ) = (M : ℝ) * U M := by
  obtain _ | n := M
  · omega
  have step (i : Fin n) : (probes i.castSucc : ℝ) = (i.val : ℝ) + 1 := by
    rw [probes_eq, min_eq_left (by simp; omega), Fin.coe_castSucc]
    push_cast
    rfl
  have last : probes (Fin.last n) = n := by simp [probes_eq]
  rw [Fin.sum_univ_castSucc]
  simp only [step, sum_ranks, last]
  have hp : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [U, mul_sub, mul_div_cancel₀ _ hp]
  simp only [A, Nat.cast_succ]
  ring

theorem integral_U {M : ℕ} (hm : 0 < M) :
    (M : ℝ) * U M = ((∑ i : Fin M, probes i : ℕ) : ℝ) := by
  rw [← sum_probes hm, Nat.cast_sum]

/-! ## Locating the last affordable multiple and splitting the surplus -/

def budget (h : ℕ) (w : ℝ) : ℝ := 2 * (w - 2 * (h : ℝ)) - 1

def slots (h D : ℕ) (w : ℝ) : ℕ := D * ⌊budget h w / (D : ℝ)⌋₊

/-- The interval endpoints characterize the largest multiple, including ties. -/
structure Located (h D : ℕ) (w : ℝ) (M : ℕ) : Prop where
  divisible : D ∣ M
  below : (M : ℝ) ≤ budget h w
  next : budget h w < (M : ℝ) + (D : ℝ)

variable {h D M r k l : ℕ} {w : ℝ}

theorem locate (hd : 0 < D) (hb : 0 ≤ budget h w) :
    Located h D w (slots h D w) := by
  have d : 0 < (D : ℝ) := by exact_mod_cast hd
  refine ⟨dvd_mul_right _ _, ?_, ?_⟩
  · rw [slots, Nat.cast_mul, mul_comm]
    exact (le_div_iff d).mp (Nat.floor_le (div_nonneg hb d.le))
  · have b := (div_lt_iff d).mp (Nat.lt_floor_add_one (budget h w / (D : ℝ)))
    rw [slots, Nat.cast_mul, mul_comm]
    simpa only [add_mul, one_mul] using b

theorem Located.greatest (loc : Located h D w M) {m : ℕ} (hm : D ∣ m)
    (hb : (m : ℝ) ≤ budget h w) : m ≤ M := by
  have lt : m < M + D := by exact_mod_cast (hb.trans_lt loc.next)
  obtain ⟨a, ha⟩ := loc.divisible
  obtain ⟨b, hb'⟩ := hm
  rw [hb', ha, ← Nat.mul_succ] at lt
  rw [hb', ha]
  exact Nat.mul_le_mul_left D (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left lt))

/-- A uniform sufficient threshold. The construction itself only needs `M ≥ 4`. -/
theorem Located.large (loc : Located h D w M)
    (hw : (D : ℝ) + 3 ≤ budget h w) : 4 ≤ M := by
  have lt : (3 : ℝ) < (M : ℝ) := by linarith [loc.next]
  exact_mod_cast lt

theorem Located.integral_price (loc : Located h D w M)
    (grid : ∃ z : ℤ, (D : ℝ) * w = z) : ∃ a : ℕ, (M : ℝ) * w = a := by
  obtain ⟨z, hz⟩ := grid
  obtain ⟨t, ht⟩ := loc.divisible
  have hw : 0 ≤ w := by
    have hb := loc.below
    unfold budget at hb
    linarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) M]
  have hz' : 0 ≤ z := by
    have hz0 : 0 ≤ (z : ℝ) := hz ▸ mul_nonneg (Nat.cast_nonneg D) hw
    exact_mod_cast hz0
  refine ⟨t * z.toNat, ?_⟩
  rw [ht, Nat.cast_mul, Nat.cast_mul, mul_comm (D : ℝ), mul_assoc, hz,
    ← Int.cast_natCast (R := ℝ) z.toNat, Int.toNat_of_nonneg hz']

def surplus (h M : ℕ) (w : ℝ) : ℝ := w - U M - 2 * (h : ℝ)

theorem Located.surplus_bounds (loc : Located h D w M) :
    1 / (M : ℝ) ≤ surplus h M w ∧
    surplus h M w < (D : ℝ) / 2 + 1 / (M : ℝ) := by
  have b := loc.below
  have t := loc.next
  unfold budget at b t
  unfold surplus U A
  constructor <;> linarith

theorem integral_surplus (loc : Located h D w M) (hm : 0 < M)
    (grid : ∃ z : ℤ, (D : ℝ) * w = z) :
    ∃ N : ℕ, 1 ≤ N ∧ (M : ℝ) * surplus h M w = N := by
  obtain ⟨a, ha⟩ := loc.integral_price grid
  let b := (∑ i : Fin M, probes i) + M * (2 * h)
  have eq : (M : ℝ) * surplus h M w = (a : ℝ) - (b : ℝ) := by
    dsimp [b, surplus]
    rw [mul_sub, mul_sub, ha, integral_U hm, Nat.cast_add, Nat.cast_mul]
    push_cast
    ring
  have m : 0 < (M : ℝ) := by exact_mod_cast hm
  have lb := mul_le_mul_of_nonneg_left loc.surplus_bounds.1 m.le
  rw [mul_div_cancel₀ _ m.ne', eq] at lb
  have le : b ≤ a := by
    exact_mod_cast (show (b : ℝ) ≤ (a : ℝ) by linarith)
  rw [← Nat.cast_sub le] at lb eq
  exact ⟨a - b, by exact_mod_cast lb, eq⟩

/-- Integer shares split by Euclidean division. The bound on `r` is sharpened
below using integrality, not by rounding the real-valued tariff. -/
structure Shares (h M : ℕ) (w : ℝ) (r k : ℕ) : Prop where
  remainder : k < M
  price : surplus h M w = (r : ℝ) + (k : ℝ) / (M : ℝ)

theorem split_surplus (loc : Located h D w M) (hm : 0 < M)
    (grid : ∃ z : ℤ, (D : ℝ) * w = z) : ∃ r k, Shares h M w r k := by
  obtain ⟨N, _, he⟩ := integral_surplus loc hm grid
  refine ⟨N / M, N % M, Nat.mod_lt _ hm, ?_⟩
  have nz : (M : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ nz
  rw [he, mul_add, mul_div_cancel₀ _ nz, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]

theorem Shares.integer_eq (s : Shares h M w r k) :
    (M : ℝ) * surplus h M w = ((M * r + k : ℕ) : ℝ) := by
  have hm : 0 < M := Nat.zero_lt_of_lt s.remainder
  rw [s.price, mul_add, mul_div_cancel₀ _ (by positivity), Nat.cast_add, Nat.cast_mul]

theorem Shares.unique (s : Shares h M w r k) {r' k' : ℕ} (s' : Shares h M w r' k') :
    r = r' ∧ k = k' := by
  have eq : M * r + k = M * r' + k' := Nat.cast_inj.mp (s.integer_eq.symm.trans s'.integer_eq)
  have impossible (a b x y : ℕ) (lt : a < b) (small : x < M)
      (he : M * a + x = M * b + y) : False := by
    have le := Nat.mul_le_mul_left M (show a + 1 ≤ b from lt)
    rw [Nat.mul_succ] at le
    omega
  have er : r = r' := le_antisymm
    (le_of_not_gt fun lt => impossible _ _ _ _ lt s'.remainder eq.symm)
    (le_of_not_gt fun lt => impossible _ _ _ _ lt s.remainder eq)
  exact ⟨er, Nat.add_left_cancel (er ▸ eq : M * r' + k = M * r' + k')⟩

theorem Shares.bounds (s : Shares h M w r k) (loc : Located h D w M)
    (hm : 4 ≤ M) : 2 * r ≤ D ∧ r ≤ D := by
  have m : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
  have mpos : (0 : ℝ) < (M : ℝ) := by linarith
  have inv : 1 / (M : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff mpos]
    linarith
  have u := loc.surplus_bounds.2
  rw [s.price] at u
  have lt : (2 : ℝ) * r < (D : ℝ) + 1 := by
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) mpos.le]
  have nlt : 2 * r < D + 1 := by exact_mod_cast lt
  omega

/-! ## Random orders and fixed-slot means -/

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

theorem avg_const (α : Type) [Fintype α] [Nonempty α] (c : ℝ) :
    avg (fun _ : α => c) = c := by
  have nz : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c nz

theorem avg_add_const {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ) :
    avg (fun x => f x + c) = avg f + c := by
  unfold avg
  rw [sum_add_distrib, add_div]
  exact congrArg (_ + ·) (avg_const α c)

/-- A fixed argument of a uniformly chosen permutation has uniform image.
Precomposition by a transposition gives a bijection of the sample space. -/
theorem avg_perm {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) (a : α) :
    avg (fun σ : Equiv.Perm α => f (σ a)) = avg f := by
  letI : Nonempty α := ⟨a⟩
  have ca : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have cp : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have same (b : α) :
      (∑ σ : Equiv.Perm α, f (σ b)) = ∑ σ : Equiv.Perm α, f (σ a) := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b))
    intro σ
    change f (σ b) = f ((σ * Equiv.swap a b) a)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have eq : (∑ _ : α, ∑ σ : Equiv.Perm α, f (σ a)) =
      ∑ _ : Equiv.Perm α, ∑ b, f b := by
    calc
      _ = ∑ b : α, ∑ σ : Equiv.Perm α, f (σ b) :=
        sum_congr rfl fun b _ => (same b).symm
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun σ _ => Equiv.sum_comp σ f
  simp only [sum_const, card_univ, nsmul_eq_mul] at eq
  unfold avg
  rw [div_eq_div_iff cp ca, mul_comm, mul_comm _ (Fintype.card (Equiv.Perm α) : ℝ)]
  exact eq

abbrev Slot (k l : ℕ) := Fin k ⊕ Fin l
abbrev Order (k l : ℕ) := Slot k l ≃ Fin (k + l)

/-- The first block consists of the `k` slots with one extra share. -/
def priority (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) : Order k l :=
  (Equiv.sumCongr σ τ).trans finSumFinEquiv

def uniform (σ : Equiv.Perm (Fin (k + l))) : Order k l :=
  finSumFinEquiv.trans σ

/-- Two independent uniform permutations in the priority branch. -/
def blockAvg (f : Order k l → ℝ) : ℝ :=
  avg fun σ => avg fun τ => f (priority σ τ)

def mix (p : ℝ) (f : Order k l → ℝ) : ℝ :=
  (1 - p) * avg (fun σ => f (uniform σ)) + p * blockAvg f

def header (x : Slot k l) (e : Order k l) : ℝ := (probes (e x) : ℝ)

theorem uniform_mean (x : Slot k l) :
    avg (fun σ => header x (uniform σ)) = U (k + l) := by
  have hm := (finSumFinEquiv x).isLt
  have hp : 0 < k + l := by omega
  change avg (fun σ : Equiv.Perm (Fin (k + l)) =>
    (probes (σ (finSumFinEquiv x)) : ℝ)) = _
  rw [avg_perm (fun i : Fin (k + l) => (probes i : ℝ))]
  unfold avg
  rw [sum_probes hp, Fintype.card_fin, mul_div_cancel_left₀ _ (by positivity)]

def early (k l : ℕ) (i : Fin k) : ℝ :=
  (probes (i.castAdd l) : ℝ)

def late (k l : ℕ) (i : Fin l) : ℝ :=
  (probes (i.natAdd k) : ℝ)

theorem early_sum (hl : 0 < l) : ∑ i : Fin k, early k l i = (k : ℝ) * A k := by
  rw [← sum_ranks]
  apply sum_congr rfl
  intro i _
  have val : (i.castAdd l).val = i.val := rfl
  rw [early, probes_eq, val, min_eq_left (by omega), Nat.cast_add, Nat.cast_one]

theorem priority_left (hl : 0 < l) (i : Fin k) :
    blockAvg (header (Sum.inl i : Slot k l)) = A k := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  change avg (fun σ : Equiv.Perm (Fin k) =>
    avg (fun _ : Equiv.Perm (Fin l) => early k l (σ i))) = _
  simp only [avg_const, avg_perm]
  unfold avg
  rw [early_sum hl, Fintype.card_fin, mul_div_cancel_left₀ _ (by positivity)]

theorem priority_right (i : Fin l) :
    blockAvg (header (Sum.inr i : Slot k l)) = avg (late k l) := by
  change avg (fun _ : Equiv.Perm (Fin k) =>
    avg (fun τ : Equiv.Perm (Fin l) => late k l (τ i))) = _
  rw [avg_const, avg_perm]

/-- Conservation of the total search bill includes the lost last probe.
In particular the late block cannot be treated as an uncapped rank interval. -/
theorem priority_total (k : ℕ) (hl : 0 < l) :
    (k : ℝ) * A k + (l : ℝ) * avg (late k l) = ((k + l : ℕ) : ℝ) * U (k + l) := by
  have nz : (l : ℝ) ≠ 0 := by positivity
  rw [← early_sum hl, avg, Fintype.card_fin, mul_div_cancel₀ _ nz,
    ← sum_probes (by omega : 0 < k + l)]
  rw [← Equiv.sum_comp (finSumFinEquiv : Slot k l ≃ Fin (k + l))
    (fun i => (probes i : ℝ)), Fintype.sum_sum_type]
  rfl

/-! ## Balancing the two means -/

/-- Required mean for an ordinary mark. A distinguished mark needs one less. -/
def ordinary (M k : ℕ) : ℝ := U M + (k : ℝ) / (M : ℝ)

def bias (M k : ℕ) : ℝ :=
  if k = 0 then 0 else (1 - (k : ℝ) / (M : ℝ)) / (U M - A k)

theorem margin (hm : 0 < M) (k : ℕ) :
    (M : ℝ) * (ordinary M k - 1 - A k) =
      ((M : ℝ) - k) * ((M : ℝ) / 2 - 1) - 1 := by
  have nz : (M : ℝ) ≠ 0 := by positivity
  unfold ordinary U A
  rw [mul_sub, mul_sub, mul_add, mul_sub, mul_div_cancel₀ _ nz, mul_div_cancel₀ _ nz]
  ring

theorem interpolation_bounds (hm : 4 ≤ M) (hk : k < M) :
    A k ≤ ordinary M k - 1 ∧ ordinary M k - 1 < U M := by
  have m : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
  have mp : (0 : ℝ) < (M : ℝ) := by linarith
  have d : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ mp
    rw [margin (by omega)]
    have prod := mul_le_mul (show (1 : ℝ) ≤ (M : ℝ) - k by linarith)
      (show (1 : ℝ) ≤ (M : ℝ) / 2 - 1 by linarith) (by norm_num) (by linarith)
    linarith
  · have frac : (k : ℝ) / M < 1 := (div_lt_one mp).mpr (by linarith)
    unfold ordinary
    linarith

theorem bias_valid (hm : 4 ≤ M) (hk : k < M) :
    0 ≤ bias M k ∧ bias M k ≤ 1 := by
  by_cases h0 : k = 0
  · simp [bias, h0]
  obtain ⟨low, high⟩ := interpolation_bounds hm hk
  have pos : 0 < U M - A k := by linarith
  unfold ordinary at low high
  rw [bias, if_neg h0]
  exact ⟨div_nonneg (by linarith) pos.le, (div_le_one pos).mpr (by linarith)⟩

theorem interpolate (hm : 4 ≤ M) (hk : k < M) (hp : 0 < k) :
    (1 - bias M k) * U M + bias M k * A k = ordinary M k - 1 := by
  obtain ⟨low, high⟩ := interpolation_bounds hm hk
  have pos : 0 < U M - A k := by linarith
  have cancel : bias M k * (U M - A k) = 1 - (k : ℝ) / (M : ℝ) := by
    rw [bias, if_neg hp.ne', div_mul_cancel₀ _ pos.ne']
  unfold ordinary
  linarith

theorem distinguished_mean (hm : 4 ≤ k + l) (hl : 0 < l) (i : Fin k) :
    mix (bias (k + l) k) (header (Sum.inl i : Slot k l)) = ordinary (k + l) k - 1 := by
  rw [mix, uniform_mean, priority_left hl]
  exact interpolate hm (by omega) (Nat.zero_lt_of_lt i.isLt)

/-- Conservation for any two block means and any mixing coefficient. -/
theorem balance {p u a b t : ℝ} (hl : 0 < l)
    (base : (k : ℝ) * a + (l : ℝ) * b = ((k + l : ℕ) : ℝ) * u)
    (shift : t = u + (k : ℝ) / ((k + l : ℕ) : ℝ))
    (left : 0 < k → (1 - p) * u + p * a = t - 1) :
    (1 - p) * u + p * b = t := by
  have goalSum : (k : ℝ) * (t - 1) + (l : ℝ) * t = ((k + l : ℕ) : ℝ) * u := by
    have nz : ((k + l : ℕ) : ℝ) ≠ 0 := by positivity
    have aux : ((k + l : ℕ) : ℝ) * t = ((k + l : ℕ) : ℝ) * u + k := by
      rw [shift, mul_add, mul_div_cancel₀ _ nz]
    rw [Nat.cast_add] at aux ⊢
    linarith
  have first : (k : ℝ) * ((1 - p) * u + p * a) = (k : ℝ) * (t - 1) := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · simp [h0]
    · rw [left hp]
  have both : (k : ℝ) * ((1 - p) * u + p * a) + (l : ℝ) * ((1 - p) * u + p * b)
      = ((k + l : ℕ) : ℝ) * u := by
    calc
      _ = (1 - p) * (((k + l : ℕ) : ℝ) * u) + p * ((k : ℝ) * a + (l : ℝ) * b) := by
        rw [Nat.cast_add]
        ring
      _ = _ := by rw [base]; ring
  rw [first, ← goalSum, add_right_inj] at both
  exact mul_left_cancel₀ (by positivity : (l : ℝ) ≠ 0) both

theorem ordinary_mean (hm : 4 ≤ k + l) (i : Fin l) :
    mix (bias (k + l) k) (header (Sum.inr i : Slot k l)) = ordinary (k + l) k := by
  have hl : 0 < l := Nat.zero_lt_of_lt i.isLt
  rw [mix, uniform_mean, priority_right]
  exact balance hl (priority_total k hl) rfl (interpolate hm (by omega))

/-! ## Data widths and the total price at each placement -/

def extra : Slot k l → ℕ
  | .inl _ => 1
  | .inr _ => 0

def width (r : ℕ) (x : Slot k l) (g : Fin h) : ℕ :=
  2 + if g.val = 0 then r + extra x else 0

def dataBits (h r : ℕ) (x : Slot k l) : ℕ :=
  ∑ g : Fin h, width r x g

/-- One header per slot. Data of unmarked slots are also stored. -/
def wordBits (h r k l : ℕ) : ℕ :=
  ∑ x : Slot k l, (1 + dataBits h r x)

theorem width_bounds (r : ℕ) (x : Slot k l) (g : Fin h) :
    2 ≤ width r x g ∧ width r x g ≤ 2 + r + 1 := by
  cases x <;> simp only [width, extra] <;> split <;> omega

theorem data_eq (hh : 0 < h) (r : ℕ) (x : Slot k l) :
    dataBits h r x = 2 * h + r + extra x := by
  let first : Fin h := ⟨0, hh⟩
  have eq (g : Fin h) : g.val = 0 ↔ g = first := by rw [Fin.ext_iff]
  simp only [dataBits, width, eq, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, sum_ite_eq', mem_univ, if_true]
  ring

theorem word_eq (hh : 0 < h) (r k l : ℕ) :
    wordBits h r k l = (k + l) * (1 + 2 * h + r) + k := by
  rw [wordBits, Fintype.sum_sum_type]
  simp only [data_eq hh, extra, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem word_linear (hh : 0 < h) (hr : r ≤ D) (loc : Located h D w (k + l)) :
    (wordBits h r k l : ℝ) ≤ 2 * (2 + 2 * (h : ℝ) + D) * w := by
  have cap : wordBits h r k l ≤ (k + l) * (2 + 2 * h + D) := by
    rw [word_eq hh]
    calc
      _ ≤ (k + l) * (1 + 2 * h + D) + (k + l) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = _ := by ring
  have scale : ((k + l : ℕ) : ℝ) ≤ 2 * w := by
    have hb := loc.below
    unfold budget at hb
    linarith [Nat.cast_nonneg (α := ℝ) h]
  calc
    _ ≤ ((k + l : ℕ) : ℝ) * (2 + 2 * (h : ℝ) + D) := by exact_mod_cast cap
    _ ≤ (2 * w) * (2 + 2 * (h : ℝ) + D) :=
      mul_le_mul_of_nonneg_right scale (by positivity)
    _ = _ := by ring

/-- The data bill does not depend on the search order or the stored values. -/
def fullCost (h r : ℕ) (x : Slot k l) (e : Order k l) : ℝ :=
  header x e + (dataBits h r x : ℝ)

theorem mix_add_const (p : ℝ) (f : Order k l → ℝ) (c : ℝ) :
    mix p (fun e => f e + c) = mix p f + c := by
  simp only [mix, blockAvg, avg_add_const]
  ring

theorem slot_mean (hm : 4 ≤ k + l) (hl : 0 < l) (x : Slot k l) :
    mix (bias (k + l) k) (header x) = ordinary (k + l) k - (extra x : ℝ) := by
  cases x with
  | inl i => simpa only [extra, Nat.cast_one] using distinguished_mean hm hl i
  | inr i => simpa only [extra, Nat.cast_zero, sub_zero] using ordinary_mean (k := k) hm i

/-- One lottery works simultaneously for every possible fixed mark. -/
theorem fixed_price (hh : 0 < h) (hm : 4 ≤ k + l)
    (s : Shares h (k + l) w r k) (x : Slot k l) :
    mix (bias (k + l) k) (fullCost h r x) = w := by
  have hl : 0 < l := by have := s.remainder; omega
  unfold fullCost
  rw [mix_add_const, slot_mean hm hl, data_eq hh]
  push_cast
  have price := s.price
  unfold surplus at price
  unfold ordinary
  push_cast at price ⊢
  linarith

/-! ## Bit addresses and what a full transcript determines -/

abbrev DataAddr (h r : ℕ) (x : Slot k l) := Σ g : Fin h, Fin (width r x g)
abbrev Addr (h r k l : ℕ) := Slot k l ⊕ (Σ x : Slot k l, DataAddr h r x)
abbrev Word (h r k l : ℕ) := Addr h r k l → Bool

theorem address_count (h r k l : ℕ) : Fintype.card (Addr h r k l) = wordBits h r k l := by
  simp only [Addr, DataAddr, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    wordBits, dataBits, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]

theorem read_count (h r : ℕ) (x : Slot k l) (e : Order k l) :
    (Fintype.card (↥(tested (e x)) ⊕ DataAddr h r x) : ℝ) = fullCost h r x e := by
  simp only [DataAddr, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_coe, fullCost, header, probes, dataBits, Nat.cast_add]

def parity (b : Word h r k l) (x : Slot k l) (g : Fin h) : Bool :=
  decide ((∑ a : Fin (width r x g), if b (.inr ⟨x, g, a⟩) then (1 : ℕ) else 0) % 2 = 1)

/-- The only constraints on a word are its one-hot header and the marked parities. -/
def Legal (b : Word h r k l) (x : Slot k l) (name : Fin h → Bool) : Prop :=
  (∀ y, b (.inl y) = true ↔ y = x) ∧ ∀ g, parity b x g = name g

theorem represent (r : ℕ) (x : Slot k l) (name : Fin h → Bool) :
    ∃ b : Word h r k l, Legal b x name := by
  let b : Word h r k l
    | .inl y => decide (y = x)
    | .inr ⟨_, g, a⟩ => if a.val = 0 then name g else false
  refine ⟨b, fun y => by simp [b], ?_⟩
  intro g
  have hw := (width_bounds r x g).1
  let first : Fin (width r x g) := ⟨0, by omega⟩
  have eq (a : Fin (width r x g)) : a.val = 0 ↔ a = first := by rw [Fin.ext_iff]
  cases v : name g <;> simp [parity, b, v, eq]

/-- Agreement on the queried bits forces agreement on the name, even when the
last header was inferred. The unmarked data are never used. -/
theorem determines {b b' : Word h r k l} {x y : Slot k l} {name name' : Fin h → Bool}
    (e : Order k l) (hb : Legal b x name) (hb' : Legal b' y name')
    (heads : ∀ i ∈ tested (e x), b (.inl (e.symm i)) = b' (.inl (e.symm i)))
    (data : ∀ g a, b (.inr ⟨x, g, a⟩) = b' (.inr ⟨x, g, a⟩)) :
    x = y ∧ name = name' := by
  have same : x = y := by
    apply e.injective
    apply identifies
    intro i hi
    rw [← e.symm_apply_eq, ← e.symm_apply_eq, ← hb.1, ← hb'.1, heads i hi]
  subst y
  refine ⟨rfl, ?_⟩
  funext g
  rw [← hb.2 g, ← hb'.2 g]
  simp only [parity, data]

/-- The priority branch admits an exact lottery with integer ticket counts. -/
theorem bias_fraction (hm : 4 ≤ M) (hk : k < M) (hp : 0 < k) :
    0 < M * (M - k) - 2 ∧
    bias M k = ((2 * (M - k) : ℕ) : ℝ) / ((M * (M - k) - 2 : ℕ) : ℝ) := by
  have size : 4 ≤ M * (M - k) := hm.trans (Nat.le_mul_of_pos_right M (by omega))
  refine ⟨by omega, ?_⟩
  have nz : (M : ℝ) ≠ 0 := by positivity
  have scale : 2 * (M : ℝ) ≠ 0 := by positivity
  have num : ((2 * (M - k) : ℕ) : ℝ) =
      2 * (M : ℝ) * (1 - (k : ℝ) / (M : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hk.le, Nat.cast_ofNat, mul_assoc,
      mul_sub (M : ℝ) 1, mul_div_cancel₀ _ nz, mul_one]
  have den : ((M * (M - k) - 2 : ℕ) : ℝ) = 2 * (M : ℝ) * (U M - A k) := by
    rw [Nat.cast_sub (by omega : 2 ≤ M * (M - k)), Nat.cast_mul, Nat.cast_sub hk.le,
      Nat.cast_ofNat, U, mul_assoc, mul_sub (M : ℝ) (A M - _),
      mul_sub (M : ℝ) (A M), mul_div_cancel₀ _ nz]
    unfold A
    ring
  rw [num, den, mul_div_mul_left _ _ scale, bias, if_neg hp.ne']

/-! ## The probability law on actual orders -/

theorem avg_nonneg {α : Type} [Fintype α] {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ avg f :=
  div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

theorem avg_sum_mul {α β : Type} [Fintype α] [Fintype β]
    (f : α → β → ℝ) (g : β → ℝ) :
    (∑ b, avg (fun a => f a b) * g b) = avg (fun a => ∑ b, f a b * g b) := by
  simp only [avg, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm]

def mass (p : ℝ) (e : Order k l) : ℝ :=
  mix p (fun o => if o = e then 1 else 0)

theorem mass_expectation (p : ℝ) (f : Order k l → ℝ) :
    ∑ e, mass p e * f e = mix p f := by
  have collapse (o : Order k l) : ∑ e, (if o = e then (1 : ℝ) else 0) * f e = f o := by
    simp
  simp only [mass, mix, blockAvg, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
    avg_sum_mul, collapse]

theorem mass_law (k l : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    (∀ e : Order k l, 0 ≤ mass p e) ∧ (∑ e : Order k l, mass p e) = 1 := by
  constructor
  · intro e
    have ind (o : Order k l) : 0 ≤ if o = e then (1 : ℝ) else 0 := by split <;> norm_num
    unfold mass mix blockAvg
    apply add_nonneg
    · exact mul_nonneg (sub_nonneg.mpr hp.2) (avg_nonneg fun _ => ind _)
    · exact mul_nonneg hp.1 (avg_nonneg fun _ => avg_nonneg fun _ => ind _)
  · have one := mass_expectation p (fun _ : Order k l => 1)
    simpa only [mix, blockAvg, avg_const, mul_one, sub_add_cancel] using one

/-! ## End-to-end statements for the upper construction -/

/-- Use the actual last affordable multiple. This also covers prices below
the simple sufficient threshold whenever that multiple is at least four. -/
theorem construct (hh : 0 < h) (loc : Located h D w M) (hm : 4 ≤ M)
    (grid : ∃ z : ℤ, (D : ℝ) * w = z) :
    ∃ r k l : ℕ, M = k + l ∧ Shares h M w r k ∧ 2 * r ≤ D ∧
      (0 ≤ bias M k ∧ bias M k ≤ 1) ∧
      (∀ x : Slot k l, mix (bias M k) (fullCost h r x) = w) ∧
      wordBits h r k l = M * (1 + 2 * h + r) + k ∧
      (wordBits h r k l : ℝ) ≤ 2 * (2 + 2 * (h : ℝ) + D) * w := by
  obtain ⟨r, k, s⟩ := split_surplus loc (by omega) grid
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le s.remainder.le
  obtain ⟨hr, hr'⟩ := s.bounds loc hm
  exact ⟨r, k, l, rfl, s, hr, bias_valid hm s.remainder, fixed_price hh hm s,
    word_eq hh r k l, word_linear hh hr' loc⟩

/-- A sufficiently large real price on a positive integer grid admits a
linear-size cell and a single placement-independent read strategy. -/
theorem rational_cell (hh : 0 < h) (hd : 0 < D)
    (grid : ∃ z : ℤ, (D : ℝ) * w = z) (hw : (D : ℝ) + 3 ≤ budget h w) :
    ∃ M r k l : ℕ, M = slots h D w ∧ Located h D w M ∧ 4 ≤ M ∧ M = k + l ∧
      Shares h M w r k ∧ 2 * r ≤ D ∧ (0 ≤ bias M k ∧ bias M k ≤ 1) ∧
      (∀ e : Order k l, 0 ≤ mass (bias M k) e) ∧ (∑ e : Order k l, mass (bias M k) e) = 1 ∧
      (∀ x : Slot k l, ∑ e, mass (bias M k) e * fullCost h r x e = w) ∧
      wordBits h r k l = M * (1 + 2 * h + r) + k ∧
      (wordBits h r k l : ℝ) ≤ 2 * (2 + 2 * (h : ℝ) + D) * w := by
  have loc := locate hd ((by positivity : 0 ≤ (D : ℝ) + 3).trans hw)
  have hm := loc.large hw
  obtain ⟨r, k, l, sz, s, bound, hp, price, bits, cap⟩ := construct hh loc hm grid
  obtain ⟨nonneg, total⟩ := mass_law k l hp
  refine ⟨_, r, k, l, rfl, loc, hm, sz, s, bound, hp, nonneg, total, ?_, bits, cap⟩
  intro x
  rw [mass_expectation, price]

/-! ## Integer endpoints and sharpness of the four-slot condition -/

/-- When the upper budget is attained, the inferred last header funds exactly
one extra share in the entire cell. -/
theorem on_budget (hm : 1 < M) (edge : (M : ℝ) = budget h w) :
    Shares h M w 0 1 := by
  refine ⟨hm, ?_⟩
  unfold budget at edge
  unfold surplus U A
  rw [Nat.cast_zero, Nat.cast_one]
  linarith

theorem integer_price (loc : Located h 1 w M) (hm : 1 < M)
    (grid : ∃ z : ℤ, (1 : ℝ) * w = z) (s : Shares h M w r k) :
    (M : ℝ) = budget h w ∧ r = 0 ∧ k = 1 := by
  obtain ⟨z, hz⟩ := grid
  rw [one_mul] at hz
  let n : ℤ := 2 * (z - 2 * h) - 1
  have hb : budget h w = (n : ℝ) := by
    simp only [budget, hz, n]
    push_cast
    rfl
  have bot := loc.below
  have top := loc.next
  rw [hb] at bot top
  have lo : (M : ℤ) ≤ n := by exact_mod_cast bot
  have hi : n < (M : ℤ) + 1 := by exact_mod_cast top
  have edge : (M : ℝ) = budget h w := by
    rw [hb]
    exact_mod_cast (show (M : ℤ) = n by omega)
  exact ⟨edge, s.unique (on_budget hm edge)⟩

theorem zero_remainder (h : ℕ) :
    let w := 2 * (h : ℝ) + 13 / 4
    (∃ z : ℤ, (4 : ℝ) * w = z) ∧ Located h 4 w 4 ∧ Shares h 4 w 1 0 ∧ bias 4 0 = 0 := by
  dsimp
  refine ⟨⟨8 * h + 13, ?_⟩, ⟨dvd_refl _, ?_, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
  all_goals norm_num [budget, surplus, bias, U, A] <;> linarith

theorem pure_priority (h : ℕ) :
    let w := 2 * (h : ℝ) + 3
    (∃ z : ℤ, (2 : ℝ) * w = z) ∧ Located h 2 w 4 ∧ Shares h 4 w 0 3 ∧ bias 4 3 = 1 := by
  dsimp
  refine ⟨⟨4 * h + 6, ?_⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
  all_goals norm_num [budget, surplus, bias, U, A] <;> linarith

theorem three_slot_grid (h : ℕ) :
    let w := 2 * (h : ℝ) + 7 / 3
    (∃ z : ℤ, (3 : ℝ) * w = z) ∧ Located h 3 w 3 ∧ Shares h 3 w 0 2 := by
  dsimp
  refine ⟨⟨6 * h + 7, ?_⟩, ⟨dvd_refl _, ?_, ?_⟩, ⟨by decide, ?_⟩⟩
  all_goals norm_num [budget, surplus, U, A] <;> linarith

/-- The obstruction is independent of the proposed mixture. Under any law on
orders, the two distinguished marks jointly require at least three headers. -/
theorem three_slot_obstruction (hh : 0 < h) (p : Order 2 1 → ℝ)
    (nonneg : ∀ e, 0 ≤ p e) (total : ∑ e, p e = 1) :
    ¬ ∀ x : Slot 2 1, ∑ e, p e * fullCost h 0 x e = 2 * (h : ℝ) + 7 / 3 := by
  let x : Slot 2 1 := Sum.inl 0
  let y : Slot 2 1 := Sum.inl 1
  have pair (e : Order 2 1) :
      4 * (h : ℝ) + 5 ≤ fullCost h 0 x e + fullCost h 0 y e := by
    have ne : e x ≠ e y := e.injective.ne (by decide)
    have counts : 3 ≤ probes (e x) + probes (e y) := by
      rw [probes_eq, probes_eq]
      omega
    have lb : (3 : ℝ) ≤ (probes (e x) : ℝ) + probes (e y) := by exact_mod_cast counts
    have ex : extra x = 1 := rfl
    have ey : extra y = 1 := rfl
    simp only [fullCost, header, data_eq hh, ex, ey]
    push_cast
    linarith
  intro eq
  have lower := sum_le_sum (s := univ) fun e _ => mul_le_mul_of_nonneg_left (pair e) (nonneg e)
  simp only [mul_add (p _) (fullCost _ _ _ _), ← sum_mul, sum_add_distrib, total, one_mul,
    eq x, eq y] at lower
  linarith

#print axioms identifies
#print axioms Located.greatest
#print axioms Shares.unique
#print axioms integral_U
#print axioms integral_surplus
#print axioms bias_valid
#print axioms bias_fraction
#print axioms mass_law
#print axioms mass_expectation
#print axioms slot_mean
#print axioms fixed_price
#print axioms address_count
#print axioms read_count
#print axioms represent
#print axioms determines
#print axioms word_linear
#print axioms construct
#print axioms rational_cell
#print axioms integer_price
#print axioms zero_remainder
#print axioms pure_priority
#print axioms three_slot_grid
#print axioms three_slot_obstruction

end SlotMean
