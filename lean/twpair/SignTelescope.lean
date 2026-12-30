import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Conical sign products and the stage telescope

All expressions are functions on a common input type. A rule for subtraction
is deliberately absent. In particular the failure slack is a separate input.
Group index j in this file is group j+1 in the text. Stage indices agree.
-/

open Finset
noncomputable section
namespace SignTelescope

variable {X I : Type*}

/-- The constant function on the input domain. -/
def k (r : ℝ) : X → ℝ := fun _ => r

@[simp] theorem k_apply (r : ℝ) (x : X) : k r x = r := rfl

/-- The five operations required of a family of width-indexed sets. -/
structure Rules (C : ℕ → Set (X → ℝ)) : Prop where
  const : ∀ {r : ℝ}, 0 ≤ r → k r ∈ C 0
  mono : ∀ {v w f}, v ≤ w → f ∈ C v → f ∈ C w
  add : ∀ {w f g}, f ∈ C w → g ∈ C w → f + g ∈ C w
  scale : ∀ {w f} {r : ℝ}, 0 ≤ r → f ∈ C w → k r * f ∈ C w
  mul : ∀ {v w f g}, f ∈ C v → g ∈ C w → f * g ∈ C (v + w)

variable {C : ℕ → Set (X → ℝ)} {u v w : ℕ}

def Signs (C : ℕ → Set (X → ℝ)) (w : ℕ) (F G : X → ℝ) : Prop :=
  F + G ∈ C w ∧ F - G ∈ C w

theorem Rules.sum (R : Rules C) {s : Finset I} {f : I → X → ℝ}
    (h : ∀ i ∈ s, f i ∈ C w) : (∑ i ∈ s, f i) ∈ C w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact R.mono (Nat.zero_le _) (R.const (le_refl (0 : ℝ)))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact R.add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Signs.widen (R : Rules C) {F G : X → ℝ} (h : Signs C v F G)
    (hvw : v ≤ w) : Signs C w F G :=
  ⟨R.mono hvw h.1, R.mono hvw h.2⟩

/-- Average the two choices with the same product of signs. -/
theorem signs_mul (R : Rules C) {F G M N : X → ℝ}
    (a : Signs C v F G) (b : Signs C w M N) :
    Signs C (v + w) (F * M) (G * N) := by
  constructor
  · convert R.scale (by norm_num : (0 : ℝ) ≤ 1/2)
      (R.add (R.mul a.1 b.1) (R.mul a.2 b.2)) using 1
    funext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, k_apply]
    ring
  · convert R.scale (by norm_num : (0 : ℝ) ≤ 1/2)
      (R.add (R.mul a.1 b.2) (R.mul a.2 b.1)) using 1
    funext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, k_apply]
    ring

/-- Equation (3), including the empty product with values 2 and 0. -/
theorem signs_prod (R : Rules C) {s : Finset I} {F G : I → X → ℝ} {cost : I → ℕ}
    (h : ∀ i ∈ s, Signs C (cost i) (F i) (G i)) :
    Signs C (∑ i ∈ s, cost i) (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, prod_empty, prod_empty]
    constructor
    · exact R.const (by norm_num : (0 : ℝ) ≤ 1+1)
    · rw [sub_self]
      exact R.const (le_refl (0 : ℝ))
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact signs_mul R (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Correctness is expressed by support equations. The same target H must
be used when moving a rejection past another acceptance. -/
structure Trial (C : ℕ → Set (X → ℝ)) (w : ℕ) (H U P : X → ℝ) (b : ℝ) : Prop where
  yes : U ∈ C w
  fail : P ∈ C w
  no : 1 - U - P ∈ C w
  slack : k b - P ∈ C w
  accepts : U * H = U
  rejects : (1 - U - P) * H = 0

variable {H U P V : X → ℝ} {b : ℝ}

theorem Trial.not_yes (R : Rules C) (T : Trial C w H U P b) : 1 - U ∈ C w := by
  simpa using R.add T.no T.fail

theorem Trial.not_fail (R : Rules C) (T : Trial C w H U P b) : 1 - P ∈ C w := by
  convert R.add T.no T.yes using 1
  ring

theorem Trial.enlarge (R : Rules C) (T : Trial C v H U P b) {c : ℝ}
    (hvw : v ≤ w) (hbc : b ≤ c) : Trial C w H U P c where
  yes := R.mono hvw T.yes
  fail := R.mono hvw T.fail
  no := R.mono hvw T.no
  slack := by
    convert R.add (R.mono hvw T.slack)
      (R.mono (Nat.zero_le w) (R.const (sub_nonneg.mpr hbc))) using 1
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, k_apply]
    ring
  accepts := T.accepts
  rejects := T.rejects

theorem Trial.disjoint (T : Trial C w H U P b) (hV : V * H = V) :
    V * (1 - U - P) = 0 := by
  calc
    _ = (V * H) * (1 - U - P) := by rw [hV]
    _ = V * ((1 - U - P) * H) := by ring
    _ = 0 := by rw [T.rejects, mul_zero]

/-- The algebraic identity also used with a different trial's acceptance. -/
theorem sub_half_identity (T : Trial C w H U P b) (hV : V * H = V) :
    U - k (1/2) * V = U * (1 - V) + V * (k (1/2) - P) := by
  have hz := T.disjoint hV
  funext x
  have h := congrFun hz x
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply, Pi.add_apply,
    k_apply] at h ⊢
  linarith

theorem sub_half_mem (R : Rules C) (T : Trial C w H U P (1/2))
    (hV : V * H = V) (pos : V ∈ C v) (neg : 1 - V ∈ C v) :
    U - k (1/2) * V ∈ C (w + v) := by
  rw [sub_half_identity T hV, mul_comm V]
  exact R.add (R.mul T.yes neg) (R.mul T.slack pos)

/-- Insert half the signed certificate in the common remainder. -/
theorem prefix_factor (R : Rules C) (T : Trial C w H U P (1/2))
    (hV : V * H = V) (pos : V ∈ C v) (neg : 1 - V ∈ C v)
    {r : ℝ} (pair : Signs C (v + u) V (k r * H)) :
    Signs C (w + v + u) U (k (r / 2) * H) := by
  have rem := R.mono (Nat.le_add_right _ u) (sub_half_mem R T hV pos neg)
  have hw : v + u ≤ w + v + u := by omega
  constructor
  · convert R.add rem (R.scale (by norm_num : (0 : ℝ) ≤ 1/2) (R.mono hw pair.1)) using 1
    funext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, k_apply]
    ring
  · convert R.add rem (R.scale (by norm_num : (0 : ℝ) ≤ 1/2) (R.mono hw pair.2)) using 1
    funext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, k_apply]
    ring


/-- Fail if either component fails. The slack splits into both single
slacks and the intersection of failures. No disjoint inputs are needed. -/
theorem trial_pair (R : Rules C) {G Y Q : X → ℝ} {d : ℝ}
    (T : Trial C v H U P b) (S : Trial C w G Y Q d) :
    Trial C (v + w) (H * G) (U * Y) (1 - (1 - P) * (1 - Q)) (b + d) where
  yes := R.mul T.yes S.yes
  fail := by
    convert R.add (R.mono (Nat.le_add_right v w) T.fail)
      (R.mul (T.not_fail R) S.fail) using 1
    ring
  no := by
    convert R.add (R.mul T.no (S.not_fail R)) (R.mul T.yes S.no) using 1
    ring
  slack := by
    convert R.add (R.add (R.mono (Nat.le_add_right v w) T.slack)
      (R.mono (Nat.le_add_left w v) S.slack)) (R.mul T.fail S.fail) using 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, k_apply]
    ring
  accepts := by
    rw [mul_mul_mul_comm, T.accepts, S.accepts]
  rejects := by
    calc
      _ = ((1 - U - P) * H) * ((1 - Q) * G) + (U * H) * ((1 - Y - Q) * G) := by ring
      _ = 0 := by rw [T.rejects, S.rejects, zero_mul, mul_zero, add_zero]

theorem trial_prod (R : Rules C) {s : Finset I} {F Y Q : I → X → ℝ}
    {cost : I → ℕ} {bound : I → ℝ}
    (h : ∀ i ∈ s, Trial C (cost i) (F i) (Y i) (Q i) (bound i)) :
    Trial C (∑ i ∈ s, cost i) (∏ i ∈ s, F i) (∏ i ∈ s, Y i)
      (1 - ∏ i ∈ s, (1 - Q i)) (∑ i ∈ s, bound i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, prod_empty, sub_self]
    have z : (0 : X → ℝ) ∈ C 0 := R.const (le_refl (0 : ℝ))
    exact ⟨R.const zero_le_one, z, by simpa using z, by simpa using z,
      mul_one _, by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi, prod_insert hi, sum_insert hi]
    have p := trial_pair R (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))
    rwa [sub_sub_cancel] at p

section Suffix

variable {N O D Q : X → ℝ} {c : ℝ}

/-- D and Q are the new and old failure functions respectively. -/
theorem delta_identity (Tn : Trial C v H N D c) (To : Trial C w H O Q c) :
    N - O = N * Q - O * D := by
  calc
    _ = N - O - N * (1 - O - Q) + O * (1 - N - D) := by
      rw [To.disjoint Tn.accepts, Tn.disjoint To.accepts, sub_zero, add_zero]
    _ = _ := by ring

theorem suffix_minus_identity (Tn : Trial C v H N D c) (To : Trial C w H O Q c)
    (U : X → ℝ) :
    k (2*c) * U - (N - O) =
      k (2*c) * (U - k (1/2) * N) + N * (k c - Q) + O * D := by
  rw [delta_identity Tn To]
  funext x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, k_apply]
  ring

theorem suffix_plus_identity (Tn : Trial C v H N D c) (To : Trial C w H O Q c)
    (U : X → ℝ) :
    k (2*c) * U + (N - O) =
      k (2*c) * (U - k (1/2) * O) + O * (k c - D) + N * Q := by
  rw [← suffix_minus_identity To Tn]
  ring

theorem suffix_minus (R : Rules C) (hc : 0 ≤ c) (T : Trial C w H U P (1/2))
    (Tn : Trial C w H N D c) (To : Trial C w H O Q c) :
    k (2*c) * U - (N - O) ∈ C (w + w) := by
  rw [suffix_minus_identity Tn To]
  exact R.add (R.add (R.scale (mul_nonneg (by norm_num) hc)
    (sub_half_mem R T Tn.accepts Tn.yes (Tn.not_yes R))) (R.mul Tn.yes To.slack))
    (R.mul To.yes Tn.fail)

/-- The second identity follows by exchanging the two stages. -/
theorem suffix_signs (R : Rules C) (hc : 0 ≤ c) (T : Trial C w H U P (1/2))
    (Tn : Trial C w H N D c) (To : Trial C w H O Q c) :
    Signs C (w + w) (k (2*c) * U) (N - O) := by
  refine ⟨?_, suffix_minus R hc T Tn To⟩
  convert suffix_minus R hc T To Tn using 1
  ring

/-- Multiply first, then divide by the positive prefix coefficient.
This order also covers a suffix bound of zero. -/
theorem stage_mem (R : Rules C) {r : ℝ} (hr : 0 < r) {F G : X → ℝ}
    (p : Signs C v F (k r * G)) (s : Signs C w (k (2*c) * U) (N - O)) :
    k (2*c/r) * (F * U) + (G * N - G * O) ∈ C (v + w) := by
  convert R.scale (one_div_pos.mpr hr).le (signs_mul R p s).1 using 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, k_apply]
  field_simp
  ring

end Suffix

/-- The representation itself, as a function on the entire input domain. -/
theorem telescope_eq (B : ℕ → X → ℝ) (a : ℕ → ℝ) (L : ℕ) :
    k (1 - ∑ t ∈ range L, a t) * B 0 +
      ∑ t ∈ range L, (k (a t) * B 0 + (B (t+1) - B t)) = B L := by
  rw [sum_add_distrib, sum_range_sub, ← sum_mul]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, sum_apply, k_apply]
  ring

theorem telescope_mem (R : Rules C) {B : ℕ → X → ℝ} {a : ℕ → ℝ} {L : ℕ}
    (start : B 0 ∈ C w) (budget : ∑ t ∈ range L, a t ≤ 1)
    (steps : ∀ t < L, k (a t) * B 0 + (B (t+1) - B t) ∈ C w) :
    B L ∈ C w := by
  rw [← telescope_eq B a L]
  exact R.add (R.scale (sub_nonneg.mpr budget) start)
    (R.sum fun t ht => steps t (mem_range.mp ht))


/-! ## Numerical estimates for the total-input construction -/

/-- Finite geometric estimate, with no limit or infinite series. -/
theorem geom_le {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (n : ℕ) :
    ∑ j ∈ range n, q ^ j ≤ 1 / (1 - q) := by
  rw [le_div_iff (sub_pos.mpr h₁), sum_mul]
  calc
    _ = ∑ j ∈ range n, (q ^ j - q ^ (j+1)) := by
      apply sum_congr rfl
      intro j _
      rw [pow_succ, mul_sub, mul_one]
    _ = 1 - q ^ n := by rw [sum_range_sub' (fun j => q ^ j), pow_zero]
    _ ≤ 1 := sub_le_self _ (pow_nonneg h₀ _)

def K (i : ℕ) : ℕ := 256 ^ i

theorem K_succ (i : ℕ) : K (i+1) = K i * 256 := pow_succ _ _
theorem K_mono {i j : ℕ} (h : i ≤ j) : K i ≤ K j :=
  Nat.pow_le_pow_right (by decide : 256 > 0) h

theorem K_ge (i : ℕ) : i + 1 ≤ K i := by
  induction i with
  | zero => exact le_refl 1
  | succ i ih => rw [K_succ]; omega

/-- Mixed cost of expanding the uncertified labels. -/
def nodes (t j : ℕ) : ℕ := 2 ^ (t - 1 - j) * K (j+1)

theorem nodes_bound (t : ℕ) :
    127 * ∑ j ∈ range t, nodes t j ≤ 128 * K t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he : ∑ j ∈ range t, nodes (t+1) j = 2 * ∑ j ∈ range t, nodes t j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      unfold nodes
      rw [show t + 1 - 1 - j = t - 1 - j + 1 by omega, pow_succ']
      ring
    have last : nodes (t+1) t = K (t+1) := by simp [nodes]
    rw [sum_range_succ, he, last, K_succ]
    omega

/-- The exponent of the coefficient in (5), before halving. -/
def loss (t j : ℕ) : ℕ := K (j+1) * (1 + 5 * (2 ^ (t - 1 - j) - 1))

theorem exponent_bound (t : ℕ) :
    ∑ j ∈ range t, (loss t j + 1) ≤ 3 * K t := by
  by_cases ht : t = 0
  · simp [ht]
  have hlast : K t ≤ ∑ j ∈ range t, K (j+1) := by
    have h := single_le_sum (f := fun j => K (j+1)) (fun _ _ => Nat.zero_le _)
      (show t-1 ∈ range t from mem_range.mpr (by omega))
    change K (t - 1 + 1) ≤ _ at h
    rwa [show t - 1 + 1 = t by omega] at h
  have hmix : (∑ j ∈ range t, (loss t j + 1)) + 3 * ∑ j ∈ range t, K (j+1) ≤
      5 * ∑ j ∈ range t, nodes t j := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hk := K_ge (j+1)
    have hp := Nat.one_le_pow (t - 1 - j) 2 (by decide)
    have he := Nat.mul_sub_left_distrib (K (j+1)) (2 ^ (t - 1 - j)) 1
    rw [mul_one, mul_comm (K (j+1)) (2 ^ _)] at he
    unfold loss nodes
    rw [mul_add, mul_one, mul_left_comm (K (j+1)) 5, he]
    have := Nat.mul_le_mul_right (K (j+1)) hp
    rw [one_mul] at this
    omega
  have := nodes_bound t
  omega

def dyad (n : ℕ) : ℝ := (1/2 : ℝ) ^ n

theorem dyad_pos (n : ℕ) : 0 < dyad n := pow_pos (by norm_num) n
theorem dyad_anti {i j : ℕ} (h : i ≤ j) : dyad j ≤ dyad i :=
  pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) h
theorem dyad_add (i j : ℕ) : dyad (i+j) = dyad i * dyad j := pow_add _ i j

/-- Combined prefix coefficient, common suffix failure cap and stage charge. -/
def coeff (t : ℕ) : ℝ := dyad (∑ j ∈ range t, (loss t j + 1))
def cap (i : ℕ) : ℝ := 2 * dyad (9 * K i)
def charge (t : ℕ) : ℝ := 2 * cap t / coeff t

theorem coeff_prod (t : ℕ) :
    (∏ j ∈ range t, dyad (loss t j) / 2) = coeff t := by
  calc
    _ = ∏ j ∈ range t, dyad (loss t j + 1) := by
      apply prod_congr rfl
      intro j _
      rw [dyad_add, show dyad 1 = 1/2 by simp [dyad]]
      ring
    _ = _ := prod_pow_eq_pow_sum (range t) (fun j => loss t j + 1) (1/2 : ℝ)

theorem coeff_lower (t : ℕ) : dyad (3 * K t) ≤ coeff t :=
  dyad_anti (exponent_bound t)

theorem cap_pos (i : ℕ) : 0 < cap i := mul_pos (by norm_num) (dyad_pos _)

theorem charge_pos (t : ℕ) : 0 < charge t :=
  div_pos (mul_pos (by norm_num) (cap_pos t)) (dyad_pos _)

theorem charge_le (t : ℕ) : charge t ≤ 4 * dyad (6 * K t) := by
  unfold charge cap
  rw [div_le_iff (show 0 < coeff t from dyad_pos _)]
  calc
    _ = 4 * dyad (6 * K t) * dyad (3 * K t) := by
      rw [show 9 * K t = 6 * K t + 3 * K t by omega, dyad_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (coeff_lower t)
      (mul_nonneg (by norm_num) (dyad_pos _).le)

theorem reserve_le (L : ℕ) : ∑ t ∈ range L, charge t ≤ 4 / 63 := by
  calc
    _ ≤ ∑ t ∈ range L, (4 / 64 : ℝ) * (1 / 64) ^ t := by
      apply sum_le_sum
      intro t _
      refine (charge_le t).trans ?_
      calc
        _ ≤ 4 * dyad (6 * (t+1)) :=
          mul_le_mul_of_nonneg_left (dyad_anti (Nat.mul_le_mul_left 6 (K_ge t))) (by norm_num)
        _ = _ := by
          unfold dyad
          rw [pow_mul, pow_succ]
          norm_num
          ring
    _ ≤ 4 / 63 := by
      rw [← mul_sum]
      have h := geom_le (q := 1/64) (by norm_num) (by norm_num) L
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4/64)).trans (by norm_num)


/-- Group j has its exact trial at stage j+1. -/
def failure (j i : ℕ) : ℝ :=
  if i ≤ j then dyad (9 ^ (j+1-i) * K i) else 0

theorem failure_nonneg (j i : ℕ) : 0 ≤ failure j i := by
  unfold failure
  split
  · exact (dyad_pos _).le
  · exact le_refl _

theorem cap_mono {i j : ℕ} (h : i ≤ j) : cap j ≤ cap i :=
  mul_le_mul_of_nonneg_left (dyad_anti (Nat.mul_le_mul_left _ (K_mono h))) (by norm_num)

theorem cap_half (i : ℕ) : cap i ≤ 1/2 := by
  refine (cap_mono (Nat.zero_le i)).trans ?_
  norm_num [cap, K, dyad]

theorem failure_term (i n : ℕ) :
    failure (i+n) i ≤ dyad (9 * K i) * dyad n := by
  have he : 9 * K i + n ≤ 9 ^ (n+1) * K i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hk := K_ge i
      rw [pow_succ', mul_assoc]
      omega
  rw [failure, if_pos (Nat.le_add_right _ _), show i+n+1-i = n+1 by omega, ← dyad_add]
  exact dyad_anti he

theorem failure_sum (i L : ℕ) : ∑ j ∈ Ico i L, failure j i ≤ cap i := by
  rw [sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ n ∈ range (L-i), dyad (9 * K i) * dyad n := sum_le_sum fun n _ => failure_term i n
    _ ≤ cap i := by
      rw [← mul_sum, cap, mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (dyad_pos _).le
      exact (geom_le (q := 1/2) (by norm_num) (by norm_num) (L-i)).trans (by norm_num)

theorem failure_zero (j : ℕ) : failure j 0 ≤ 1/2 := by
  have hj : j ∈ Ico 0 (j+1) := mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_self _⟩
  exact (single_le_sum (f := fun n => failure n 0) (fun _ _ => failure_nonneg _ _) hj).trans
    ((failure_sum 0 (j+1)).trans (cap_half _))

/-- Any later cut only reduces the bound. In particular the new stage
includes one exact group whose failure cost is zero. -/
theorem suffix_failure (t L i : ℕ) :
    ∑ j ∈ Ico t L, failure j i ≤ cap i := by
  have he : ∑ j ∈ Ico t L, failure j i = ∑ j ∈ Ico (max t i) L, failure j i := by
    symm
    apply sum_subset
    · intro j hj
      exact mem_Ico.mpr ⟨le_trans (le_max_left _ _) (mem_Ico.mp hj).1, (mem_Ico.mp hj).2⟩
    · intro j hj hj'
      have ht := mem_Ico.mp hj
      have hji : ¬ i ≤ j := fun hji => hj' (mem_Ico.mpr ⟨max_le ht.1 hji, ht.2⟩)
      exact if_neg hji
  rw [he]
  exact (sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_Ico.mpr ⟨le_trans (le_max_right _ _) (mem_Ico.mp hj).1, (mem_Ico.mp hj).2⟩)
    (fun j _ _ => failure_nonneg j i)).trans (failure_sum i L)


/-! ## From local trial and certificate data to the padded target -/

/-- The fourth and fifth fields describe the same certificate at all cuts.
The completion width, in contrast, can depend on the cut. -/
structure Groups (X : Type*) where
  H : ℕ → X → ℝ
  U : ℕ → ℕ → X → ℝ
  P : ℕ → ℕ → X → ℝ
  V : ℕ → X → ℝ
  cert : ℕ → ℕ
  cost : ℕ → ℕ → ℕ
  extra : ℕ → ℕ → ℕ

/-- Inputs to the telescope. All analytic and conical hypotheses are local
to a single group. There are no assumptions about an aggregate sign pair,
a stage difference, a reserve sum or a final representation. -/
structure Inputs (C : ℕ → Set (X → ℝ)) (g : Groups X) (A L : ℕ) : Prop where
  room : L ≠ 0 → 2 * K L ≤ A
  trial : ∀ j < L, ∀ i ≤ j+1,
    Trial C (g.cost j i) (g.H j) (g.U j i) (g.P j i) (failure j i)
  cost_le : ∀ j < L, ∀ i ≤ j+1,
    (g.cost j i : ℝ) ≤ 4 * (A : ℝ) * (9/16) ^ (j+1-i)
  exact_fail : ∀ j < L, g.P j (j+1) = 0
  supported : ∀ j < L, g.V j * g.H j = g.V j
  pos : ∀ j < L, g.V j ∈ C (g.cert j)
  neg : ∀ j < L, 1 - g.V j ∈ C (g.cert j)
  cert_le : ∀ j < L, (g.cert j : ℝ) ≤ (A : ℝ) * (1/16) ^ (j+1)
  signs : ∀ t < L, ∀ j < t,
    Signs C (g.cert j + g.extra t j) (g.V j) (k (dyad (loss t j)) * g.H j)
  extra_le : ∀ t < L, ∀ j < t, (g.extra t j : ℝ) ≤
    (nodes t j : ℝ) + 3 * (A : ℝ) * (2/3) ^ (t-1-j)

variable {g : Groups X} {A L t : ℕ}

theorem scaled_geom {q a : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (ha : 0 ≤ a) (n : ℕ) :
    ∑ j ∈ range n, a * q ^ j ≤ a * (1 / (1-q)) := by
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geom_le h₀ h₁ n) ha

theorem scaled_tail {q a : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (ha : 0 ≤ a) (n : ℕ) :
    ∑ j ∈ range n, a * q ^ (j+1) ≤ a * (q / (1-q)) := by
  calc
    _ = ∑ j ∈ range n, a * q * q ^ j := by
      apply sum_congr rfl
      intro j _
      rw [pow_succ', mul_assoc]
    _ ≤ a * q * (1 / (1-q)) := scaled_geom h₀ h₁ (mul_nonneg ha h₀) n
    _ = _ := by ring

theorem suffix_width (D : Inputs C g A L) {i : ℕ} (hi : i ≤ t+1) :
    ∑ j ∈ Ico t L, g.cost j i ≤ 10 * A := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ n ∈ range (L-t), 4 * (A : ℝ) * (9/16) ^ n := by
      apply sum_le_sum
      intro n hn
      have := mem_range.mp hn
      refine (D.cost_le (t+n) (by omega) i (by omega)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    _ ≤ _ := by
      refine (scaled_geom (by norm_num) (by norm_num) (by positivity) _).trans ?_
      norm_num
      linarith [Nat.cast_nonneg (α := ℝ) A]

theorem nodes_room (D : Inputs C g A L) (ht : t ≤ L) :
    ∑ j ∈ range t, nodes t j ≤ A := by
  by_cases h : L = 0
  · simp [show t = 0 by omega]
  have := D.room h
  have := K_mono ht
  have := nodes_bound t
  omega

/-- Charge all four costs, with no rounding in the real upper bounds on
the integer widths. The four multipliers are 36/7, 1/15, 1 and 9. -/
theorem prefix_width (D : Inputs C g A L) (ht : t < L) :
    ∑ j ∈ range t, (g.cost j 0 + g.cert j + g.extra t j) ≤ 16 * A := by
  have hc : ∑ j ∈ range t, (g.cost j 0 : ℝ) ≤ (A : ℝ) * (36/7) := by
    calc
      _ ≤ ∑ j ∈ range t, 4 * (A : ℝ) * (9/16) ^ (j+1) :=
        sum_le_sum fun j hj => D.cost_le j (lt_of_lt_of_le (mem_range.mp hj) ht.le) 0
          (Nat.zero_le _)
      _ ≤ _ := by
        refine (scaled_tail (by norm_num) (by norm_num) (by positivity) _).trans ?_
        norm_num
        linarith
  have hv : ∑ j ∈ range t, (g.cert j : ℝ) ≤ (A : ℝ) * (1/15) := by
    calc
      _ ≤ ∑ j ∈ range t, (A : ℝ) * (1/16) ^ (j+1) :=
        sum_le_sum fun j hj => D.cert_le j (lt_of_lt_of_le (mem_range.mp hj) ht.le)
      _ ≤ _ := by
        refine (scaled_tail (by norm_num) (by norm_num) (by positivity) _).trans ?_
        norm_num
  have he : ∑ j ∈ range t, (g.extra t j : ℝ) ≤ (A : ℝ) + 9 * (A : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range t, ((nodes t j : ℝ) + 3 * (A : ℝ) * (2/3) ^ (t-1-j)) :=
        sum_le_sum fun j hj => D.extra_le t ht j (mem_range.mp hj)
      _ ≤ _ := by
        rw [sum_add_distrib, ← Nat.cast_sum,
          sum_range_reflect (fun n => 3 * (A : ℝ) * (2/3) ^ n)]
        refine add_le_add (Nat.cast_le.mpr (nodes_room D ht.le)) ?_
        refine (scaled_geom (by norm_num) (by norm_num) (by positivity) _).trans ?_
        norm_num
        linarith
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sum_add_distrib]
  linarith [Nat.cast_nonneg (α := ℝ) A]


namespace Groups

def exactPart (g : Groups X) (t : ℕ) := ∏ j ∈ range t, g.H j
def startPart (g : Groups X) (t : ℕ) := ∏ j ∈ range t, g.U j 0
def yes (g : Groups X) (t L i : ℕ) := ∏ j ∈ Ico t L, g.U j i
def fail (g : Groups X) (t L i : ℕ) := 1 - ∏ j ∈ Ico t L, (1 - g.P j i)
def target (g : Groups X) (t L : ℕ) := ∏ j ∈ Ico t L, g.H j
def B (g : Groups X) (L t : ℕ) := g.exactPart t * g.yes t L t

theorem B_zero (g : Groups X) (L : ℕ) : g.B L 0 = g.yes 0 L 0 := by
  simp [B, exactPart]

theorem B_last (g : Groups X) (L : ℕ) : g.B L L = g.exactPart L := by
  simp [B, yes]

theorem start_split (g : Groups X) (ht : t ≤ L) :
    g.B L 0 = g.startPart t * g.yes t L 0 := by
  rw [B_zero, startPart, yes, yes, prod_range_mul_prod_Ico _ ht]
  simp

end Groups

theorem exact_stage (D : Inputs C g A L) (ht : t < L) :
    g.U t (t+1) = g.H t := by
  have T := D.trial t ht (t+1) le_rfl
  have h := T.rejects
  rw [D.exact_fail t ht, sub_zero, sub_mul, one_mul, T.accepts] at h
  exact (sub_eq_zero.mp h).symm

/-- At the cut, the first new suffix factor is already exact. -/
theorem next_split (D : Inputs C g A L) (ht : t < L) :
    g.B L (t+1) = g.exactPart t * g.yes t L (t+1) := by
  have hs : Ico t L = insert t (Ico (t+1) L) := by
    ext j
    simp only [mem_Ico, mem_insert]
    omega
  unfold Groups.B Groups.exactPart Groups.yes
  rw [prod_range_succ, hs, prod_insert (by simp), exact_stage D ht, mul_assoc]

theorem prefix_16 (R : Rules C) (D : Inputs C g A L) (ht : t < L) :
    Signs C (16 * A) (g.startPart t) (k (coeff t) * g.exactPart t) := by
  have h : ∀ j ∈ range t, Signs C (g.cost j 0 + g.cert j + g.extra t j)
      (g.U j 0) (k (dyad (loss t j) / 2) * g.H j) := by
    intro j hj
    have hjt := mem_range.mp hj
    have hjL := lt_of_lt_of_le hjt ht.le
    have T := (D.trial j hjL 0 (Nat.zero_le _)).enlarge R le_rfl (failure_zero j)
    exact prefix_factor R T (D.supported j hjL) (D.pos j hjL) (D.neg j hjL)
      (D.signs t ht j hjt)
  have p := signs_prod R h
  have he : (∏ j ∈ range t, k (dyad (loss t j) / 2) : X → ℝ) = k (coeff t) := by
    funext x
    rw [prod_apply]
    exact coeff_prod t
  rw [prod_mul_distrib, he] at p
  exact Signs.widen R p (prefix_width D ht)

theorem suffix_trial (R : Rules C) (D : Inputs C g A L) {i : ℕ} (hi : i ≤ t+1) :
    Trial C (10*A) (g.target t L) (g.yes t L i) (g.fail t L i) (cap i) := by
  have h : ∀ j ∈ Ico t L, Trial C (g.cost j i) (g.H j) (g.U j i) (g.P j i)
      (failure j i) := by
    intro j hj
    have hj' := mem_Ico.mp hj
    exact D.trial j hj'.2 i (by omega)
  exact (trial_prod R h).enlarge R (suffix_width D hi) (suffix_failure t L i)

theorem suffix_20 (R : Rules C) (D : Inputs C g A L) (t : ℕ) :
    Signs C (20*A) (k (2 * cap t) * g.yes t L 0) (g.yes t L (t+1) - g.yes t L t) := by
  have T := (suffix_trial R D (Nat.zero_le (t+1))).enlarge R le_rfl (cap_half 0)
  have N := (suffix_trial (t := t) R D le_rfl).enlarge R le_rfl (cap_mono (Nat.le_succ t))
  have O := suffix_trial R D (Nat.le_succ t)
  exact Signs.widen R (suffix_signs R (cap_pos t).le T N O) (by omega)

theorem initial_10 (R : Rules C) (D : Inputs C g A L) : g.B L 0 ∈ C (10*A) := by
  rw [Groups.B_zero]
  exact (suffix_trial (t := 0) R D (Nat.zero_le _)).yes

/-- Equation (7) with the upgraded budget. -/
theorem stage_36 (R : Rules C) (D : Inputs C g A L) (ht : t < L) :
    k (charge t) * g.B L 0 + (g.B L (t+1) - g.B L t) ∈ C (36*A) := by
  rw [g.start_split ht.le, next_split D ht]
  exact R.mono (by omega : 16*A + 20*A ≤ 36*A)
    (stage_mem R (dyad_pos _) (prefix_16 R D ht) (suffix_20 R D t))

/-- Every summand in this formula has a positive representation at 36A. -/
theorem representation (R : Rules C) (D : Inputs C g A L) :
    let base := k (1 - ∑ t ∈ range L, charge t) * g.B L 0
    let step := fun t => k (charge t) * g.B L 0 + (g.B L (t+1) - g.B L t)
    base ∈ C (36*A) ∧ (∀ t < L, step t ∈ C (36*A)) ∧
      base + ∑ t ∈ range L, step t = ∏ j ∈ range L, g.H j := by
  refine ⟨R.scale (sub_nonneg.mpr ((reserve_le L).trans (by norm_num)))
    (R.mono (by omega : 10*A ≤ 36*A) (initial_10 R D)), fun _ ht => stage_36 R D ht, ?_⟩
  exact (telescope_eq (g.B L) charge L).trans (g.B_last L)

theorem exact_36 (R : Rules C) (D : Inputs C g A L) :
    (∏ j ∈ range L, g.H j) ∈ C (36*A) := by
  obtain ⟨base, steps, eq⟩ := representation R D
  rw [← eq]
  exact R.add base (R.sum fun t ht => steps t (mem_range.mp ht))


/-! ## Why a numerical failure bound does not suffice

A nonnegative function of at most w bits is the sum of its nonnegative
truth-table entries times their cylinders. We use these unsplit atoms.
-/

namespace Cube

/-- Finite sums on the full Boolean cube with a width bound per summand. -/
inductive Sum (I : Type*) (w : ℕ) : ((I → Bool) → ℝ) → Prop
  | atom {f : (I → Bool) → ℝ} (s : Finset I) (size : s.card ≤ w) (pos : ∀ x, 0 ≤ f x)
      (dep : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) : Sum I w f
  | add {f g} : Sum I w f → Sum I w g → Sum I w (f + g)

def cone (I : Type*) (w : ℕ) : Set ((I → Bool) → ℝ) := {f | Sum I w f}

theorem rules (I : Type*) : Rules (cone I) where
  const := fun h => .atom ∅ (by simp) (fun _ => h) (fun _ _ _ => rfl)
  mono := by
    intro v w f h hf
    induction hf with
    | atom s size pos dep => exact .atom s (size.trans h) pos dep
    | add _ _ ih ik => exact .add ih ik
  add := fun hf hg => .add hf hg
  scale := by
    intro w f r hr hf
    induction hf with
    | atom s size pos dep =>
      exact .atom s size (fun x => mul_nonneg hr (pos x))
        (fun x y h => congrArg (r * ·) (dep x y h))
    | add _ _ ih ik => rw [mul_add]; exact .add ih ik
  mul := by
    classical
    intro v w f g hf hg
    induction hf with
    | atom s size pos dep =>
      induction hg with
      | atom t size' pos' dep' =>
        refine .atom (s ∪ t) ((card_union_le _ _).trans (Nat.add_le_add size size'))
          (fun x => mul_nonneg (pos x) (pos' x)) ?_
        intro x y h
        exact congrArg₂ (· * ·) (dep x y (fun i hi => h i (mem_union_left _ hi)))
          (dep' x y (fun i hi => h i (mem_union_right _ hi)))
      | add _ _ ih ik => rw [mul_add]; exact .add ih ik
    | add _ _ ih ik => rw [add_mul]; exact .add ih ik

theorem nonneg {f : (I → Bool) → ℝ} (h : f ∈ cone I w) (x : I → Bool) : 0 ≤ f x := by
  induction h with
  | atom _ _ pos _ => exact pos x
  | add _ _ ih ik => exact add_nonneg ih ik

abbrev Bits := Fin 3 → Bool
def origin : Bits := fun _ => false
def neighbor (i : Fin 3) : Bits := fun j => if j = i then true else false

theorem vanish {f : Bits → ℝ} (hf : f ∈ cone (Fin 3) 2)
    (h : ∀ i, f (neighbor i) = 0) : f origin = 0 := by
  induction hf with
  | atom s size _ dep =>
    have hn : ¬ ({0,1,2} : Finset (Fin 3)) ⊆ s := by
      intro hs
      have := (card_le_card hs).trans size
      exact (by decide : ¬ ({0,1,2} : Finset (Fin 3)).card ≤ 2) this
    obtain ⟨i, _, hi⟩ := not_subset.mp hn
    refine (dep origin (neighbor i) ?_).trans (h i)
    intro j hj
    have hne : j ≠ i := fun e => hi (e ▸ hj)
    simp [origin, neighbor, hne]
  | @add f g hf hg ih ik =>
    have hz (i) := h i
    simp only [Pi.add_apply] at hz ⊢
    have h₁ : ∀ i, f (neighbor i) = 0 := fun i => by
      linarith only [hz i, nonneg hf (neighbor i), nonneg hg (neighbor i)]
    have h₂ : ∀ i, g (neighbor i) = 0 := fun i => by
      linarith only [hz i, nonneg hf (neighbor i), nonneg hg (neighbor i)]
    rw [ih h₁, ik h₂, add_zero]

def edge (i j : Fin 3) (x : Bits) : ℝ := if x i = x j then 0 else 1

def badP : Bits → ℝ := k (1/4) * (edge 0 1 + edge 1 2 + edge 0 2)

theorem edge_mem (i j : Fin 3) :
    edge i j ∈ cone (Fin 3) 2 ∧ 1 - edge i j ∈ cone (Fin 3) 2 := by
  have hs : ({i,j} : Finset (Fin 3)).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  constructor
  · refine .atom {i,j} hs (fun x => ?_) ?_
    · unfold edge
      split <;> norm_num
    · intro x y h
      simp only [edge, h i (by simp), h j (by simp)]
  · refine .atom {i,j} hs (fun x => ?_) ?_
    · simp only [Pi.sub_apply, Pi.one_apply, edge]
      split <;> norm_num
    · intro x y h
      simp only [Pi.sub_apply, Pi.one_apply, edge, h i (by simp), h j (by simp)]

/-- With probability 1/4 accept unconditionally. For each of the three
pairs use probability 1/4 to fail on disagreement and accept otherwise.
The true target and certificate are both constant one. -/
theorem pointwise_counterexample :
    badP ∈ cone (Fin 3) 2 ∧ 1 - badP ∈ cone (Fin 3) 2 ∧
    (∀ x, badP x ≤ 1/2) ∧ k (1/2) - badP ∉ cone (Fin 3) 2 ∧
    (1 - badP) - k (1/2) * 1 ∉ cone (Fin 3) (2+0) := by
  have R := rules (Fin 3)
  have hq : (0 : ℝ) ≤ 1/4 := by norm_num
  have fail := R.scale hq (R.add (R.add (edge_mem 0 1).1 (edge_mem 1 2).1) (edge_mem 0 2).1)
  have yes : 1 - badP ∈ cone (Fin 3) 2 := by
    have one : (1 : Bits → ℝ) ∈ cone (Fin 3) 2 :=
      R.mono (Nat.zero_le _) (R.const zero_le_one)
    convert R.scale hq (R.add one (R.add (R.add (edge_mem 0 1).2 (edge_mem 1 2).2)
      (edge_mem 0 2).2)) using 1
    funext x
    simp only [badP, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.one_apply, k_apply]
    ring
  have bad : k (1/2) - badP ∉ cone (Fin 3) 2 := by
    intro h
    have hz := vanish h (fun i => by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      rcases hi with rfl | rfl | rfl <;>
        norm_num [badP, edge, neighbor, h20, h21, Ne.symm h20, Ne.symm h21])
    norm_num [badP, edge, origin] at hz
  refine ⟨fail, yes, ?_, bad, ?_⟩
  · intro x
    cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
      norm_num [badP, edge, h₀, h₁, h₂]
  · convert bad using 2
    funext x
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, k_apply]
    ring

end Cube


#print axioms signs_prod
#print axioms sub_half_identity
#print axioms sub_half_mem
#print axioms trial_prod
#print axioms suffix_minus_identity
#print axioms suffix_plus_identity
#print axioms suffix_signs
#print axioms telescope_eq
#print axioms telescope_mem
#print axioms reserve_le
#print axioms prefix_16
#print axioms suffix_20
#print axioms stage_36
#print axioms representation
#print axioms exact_36
#print axioms Cube.rules
#print axioms Cube.pointwise_counterexample

end SignTelescope
end
