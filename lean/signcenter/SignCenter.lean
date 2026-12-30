import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
A finite grid for the relative deficit of a sum of even powers.
The grid is fixed before observing the finite family. The rounding witness
in the proof depends on a comparison row, never on the choice of maximizers.
-/

noncomputable section
namespace SignCenter

open Finset

/-! ### Tangents, including comparisons across zero -/

/-- The induction step has remainder `(n+1) * y^n * (z-y)^2`. -/
theorem tangent_nonneg {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (n : ℕ) :
    y ^ (n + 1) + (n + 1 : ℝ) * y ^ n * (z - y) ≤ z ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hz
    have r := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ n + 1 by
      exact add_nonneg (Nat.cast_nonneg n) zero_le_one) (pow_nonneg hy n)) (sq_nonneg (z - y))
    rw [Nat.cast_succ, pow_succ y (n + 1), pow_succ z (n + 1), pow_succ y n]
    rw [pow_succ y n] at h
    linarith only [h, r]

/-- No sign condition on the new correlation `z`. -/
theorem even_tangent {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 ≤ y) (z : ℝ) :
    y ^ (2*k) + (2*k : ℝ) * y ^ (2*k-1) * (z-y) ≤ z ^ (2*k) := by
  have h := tangent_nonneg hy (abs_nonneg z) (2*k-1)
  have he : 2*k-1+1 = 2*k := by omega
  have hc : ((↑(2*k-1 : ℕ) : ℝ) + 1) = 2*k := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k), Nat.cast_one, sub_add_cancel, Nat.cast_mul,
      Nat.cast_ofNat]
  rw [he, hc, (even_two_mul k).pow_abs] at h
  have hn : 0 ≤ (2*k : ℝ) := mul_nonneg zero_le_two (Nat.cast_nonneg k)
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (le_abs_self z) y) (mul_nonneg hn (pow_nonneg hy _))) _) h

/-! ### The signed grid -/

/-- Index `N` is zero. The endpoints are `0` and `2*N`. -/
abbrev Digit (N : ℕ) := Fin (2*N+1)
abbrev Grid (p N : ℕ) := Fin p → Digit N

def weight {N : ℕ} (i : Digit N) : ℝ := ((i.val : ℝ) - N) / N

theorem grid_size (p N : ℕ) : Fintype.card (Grid p N) = (2*N+1)^p := by
  simp only [Grid, Digit, Fintype.card_fun, Fintype.card_fin]

/-- Flip the whole coordinate, including the comparison point. -/
def orient (x z : ℝ) : ℝ := if x < 0 then -z else z

theorem orient_self (x : ℝ) : orient x x = |x| := by
  unfold orient
  split
  · exact (abs_of_neg ‹_›).symm
  · exact (abs_of_nonneg (le_of_not_gt ‹_›)).symm

theorem abs_orient (x z : ℝ) : |orient x z| = |z| := by
  unfold orient
  split <;> simp

/-- For any real target in the unit interval, round upward and encode its
magnitude on the side indicated by `x`. Multiplication recovers the sign. -/
theorem signed_round_up {N : ℕ} (hN : 0 < N) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ i : Digit N, ∃ a : ℝ, t ≤ a ∧ a < t + 1 / N ∧
      ∀ z : ℝ, weight i * z = a * orient x z := by
  have h : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let m := ⌈t * (N : ℝ)⌉₊
  have hm : m ≤ N := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right ht' h.le)
  let i : Digit N := ⟨if x < 0 then N-m else N+m, by split <;> omega⟩
  refine ⟨i, (m : ℝ)/N, (le_div_iff h).mpr (Nat.le_ceil _), ?_, ?_⟩
  · rw [← mul_div_cancel_right₀ t h.ne'] -- replace the first term on the right
    rw [← add_div]
    exact (div_lt_div_right h).mpr (Nat.ceil_lt_add_one (mul_nonneg ht h.le))
  · intro z
    by_cases hx : x < 0
    · simp only [weight, i, orient, if_pos hx, Nat.cast_sub hm]
      ring
    · simp only [weight, i, orient, if_neg hx, Nat.cast_add]
      ring

/-! ### From a tangent to a linear search -/

/-- The rounding error only hurts on positive gains. The bound uses
`1 - y^(2*k)` even when this quantity vanishes. -/
theorem rounded_tangent {k N : ℕ} (hk : 0 < k) {a y z : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : z ≤ 1)
    (ha : y ^ (2*k-1) ≤ a) (ha' : a ≤ y ^ (2*k-1) + 1 / N) :
    1 - z ^ (2*k) ≤ (1 + (2*k : ℝ) / N) * (1 - y ^ (2*k)) +
      (2*k : ℝ) * (a*y - a*z) := by
  have herr : (a - y ^ (2*k-1)) * (z-y) ≤ 1 / (N : ℝ) * (1 - y ^ (2*k)) := by
    calc
      _ ≤ (a - y ^ (2*k-1)) * (1-y) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hz y) (sub_nonneg.mpr ha)
      _ ≤ _ := mul_le_mul (by linarith only [ha'])
        (sub_le_sub_left (pow_le_of_le_one hy hy' (by omega : 2*k ≠ 0)) 1)
        (sub_nonneg.mpr hy') (div_nonneg zero_le_one (Nat.cast_nonneg N))
  have h := mul_le_mul_of_nonneg_left herr
    (show 0 ≤ (2*k : ℝ) from mul_nonneg zero_le_two (Nat.cast_nonneg k))
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h, even_tangent hk hy z]

/-- A digit chosen from the old correlation works simultaneously for every
possible new correlation, including a sign reversal. -/
theorem coordinate {k N : ℕ} (hk : 0 < k) (hN : 0 < N) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ i : Digit N, ∀ z : ℝ, |z| ≤ 1 →
      1 - z ^ (2*k) ≤ (1 + (2*k : ℝ) / N) * (1 - x ^ (2*k)) +
        (2*k : ℝ) * (weight i * x - weight i * z) := by
  obtain ⟨i, a, ha, ha', hi⟩ := signed_round_up hN x
    (pow_nonneg (abs_nonneg x) (2*k-1)) (pow_le_one _ (abs_nonneg x) hx)
  refine ⟨i, fun z hz => ?_⟩
  have hu : orient x z ≤ 1 := (le_abs_self _).trans ((abs_orient x z).le.trans hz)
  have he : orient x z ^ (2*k) = z ^ (2*k) := by
    rw [← (even_two_mul k).pow_abs (orient x z), abs_orient, (even_two_mul k).pow_abs]
  have h := rounded_tangent hk (abs_nonneg x) hx hu ha ha'.le
  rw [he, (even_two_mul k).pow_abs] at h
  rw [hi x, hi z, orient_self]
  exact h

variable {p N k : ℕ}

/-- The normalized loss, averaged over columns. -/
def deficit (k : ℕ) (x : Fin p → ℝ) : ℝ :=
  (∑ j, (1 - x j ^ (2*k))) / p

def linear (w : Grid p N) (x : Fin p → ℝ) : ℝ :=
  ∑ j, weight (w j) * x j

theorem deficit_nonneg {x : Fin p → ℝ} (hx : ∀ j, |x j| ≤ 1) :
    0 ≤ deficit k x := by
  apply div_nonneg _ (Nat.cast_nonneg p)
  apply sum_nonneg
  intro j _
  apply sub_nonneg.mpr
  rw [← (even_two_mul k).pow_abs]
  exact pow_le_one _ (abs_nonneg _) (hx j)

theorem deficit_eq (hp : 0 < p) (x : Fin p → ℝ) :
    deficit k x = 1 - (∑ j, x j ^ (2*k)) / p := by
  unfold deficit
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sub_div, div_self (Nat.cast_pos.mpr hp : (0 : ℝ) < p).ne']

/-- General mesh guarantee. A single supporting weight vector certifies
every point of the box at least as good on the linear objective. -/
theorem support (hk : 0 < k) (hN : 0 < N) {x : Fin p → ℝ}
    (hx : ∀ j, |x j| ≤ 1) :
    ∃ w : Grid p N, ∀ z : Fin p → ℝ, (∀ j, |z j| ≤ 1) → linear w x ≤ linear w z →
      deficit k z ≤ (1 + (2*k : ℝ) / N) * deficit k x := by
  have h := fun j => coordinate hk hN (hx j)
  let w : Grid p N := fun j => Classical.choose (h j)
  refine ⟨w, fun z hz hl => ?_⟩
  have hs := sum_le_sum (s := univ) (fun j _ => Classical.choose_spec (h j) (z j) (hz j))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have hzero := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (2*k : ℝ) from mul_nonneg zero_le_two (Nat.cast_nonneg k))
    (sub_nonpos.mpr hl)
  unfold linear at hzero
  rw [← sum_sub_distrib] at hzero
  unfold deficit
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hs.trans (add_le_of_nonpos_right hzero)) (Nat.cast_nonneg p)

variable {α : Type*} {S : Finset α} {X : α → Fin p → ℝ}

/-- One maximizer per weight vector. Ties can be resolved independently. -/
def LinearPicks (S : Finset α) (X : α → Fin p → ℝ) (pick : Grid p N → α) : Prop :=
  ∀ w, pick w ∈ S ∧ ∀ s ∈ S, linear w (X s) ≤ linear w (X (pick w))

theorem picks_exist (hS : S.Nonempty) (X : α → Fin p → ℝ) (N : ℕ) :
    ∃ pick : Grid p N → α, LinearPicks S X pick := by
  have h := fun w : Grid p N => S.exists_max_image (fun s => linear w (X s)) hS
  exact ⟨fun w => Classical.choose (h w), fun w => Classical.choose_spec (h w)⟩

/-- With any fixed tie rule, the least-deficit candidate works for all
rows, even when the minimum deficit on the original family is zero. -/
theorem best_pick (hk : 0 < k) (hN : 0 < N) (hX : ∀ s ∈ S, ∀ j, |X s j| ≤ 1)
    {pick : Grid p N → α} (hpick : LinearPicks S X pick) :
    ∃ b : Grid p N, (∀ w, deficit k (X (pick b)) ≤ deficit k (X (pick w))) ∧
      ∀ s ∈ S, deficit k (X (pick b)) ≤ (1 + (2*k : ℝ) / N) * deficit k (X s) := by
  obtain ⟨b, _, hb⟩ := univ.exists_min_image
    (fun w => deficit k (X (pick w))) univ_nonempty
  refine ⟨b, fun w => hb w (mem_univ _), fun s hs => ?_⟩
  obtain ⟨w, hw⟩ := support hk hN (hX s hs)
  exact (hb w (mem_univ _)).trans (hw _ (hX _ (hpick w).1) ((hpick w).2 s hs))

theorem relative_pick (hk : 0 < k) (hX : ∀ s ∈ S, ∀ j, |X s j| ≤ 1)
    {pick : Grid p (16*k) → α} (hpick : LinearPicks S X pick) :
    ∃ b, (∀ w, deficit k (X (pick b)) ≤ deficit k (X (pick w))) ∧
      ∀ s ∈ S, deficit k (X (pick b)) ≤ (9/8) * deficit k (X s) := by
  have hN : 0 < 16*k := by omega
  obtain ⟨b, hb, h⟩ := best_pick hk hN hX hpick
  have hc : 1 + (2*k : ℝ) / ↑(16*k : ℕ) = 9/8 := by
    have hp : (0 : ℝ) < ↑(16*k : ℕ) := Nat.cast_pos.mpr hN
    rw [show (2*k : ℝ) / ↑(16*k : ℕ) = 1/8 by
          apply (div_eq_iff hp.ne').mpr
          rw [Nat.cast_mul, Nat.cast_ofNat]
          ring]
    norm_num
  rw [hc] at h
  exact ⟨b, hb, h⟩

/-- Equation (3). The indices use mesh 1/(16k) in each original coordinate.
The witnesses specify the whole candidate family and a best index. -/
theorem grid_center (hk : 0 < k) (hS : S.Nonempty) (hX : ∀ s ∈ S, ∀ j, |X s j| ≤ 1) :
    ∃ (pick : Grid p (16*k) → α) (b : Grid p (16*k)),
      LinearPicks S X pick ∧ (∀ w, deficit k (X (pick b)) ≤ deficit k (X (pick w))) ∧
      ∀ s ∈ S, deficit k (X (pick b)) ≤ (9/8) * deficit k (X s) := by
  obtain ⟨pick, hpick⟩ := picks_exist hS X (16*k)
  obtain ⟨b, hb, h⟩ := relative_pick hk hX hpick
  exact ⟨pick, b, hpick, hb, h⟩

/-! ### The integer gap and the common threshold -/

variable {r n c D : ℕ}

/-- `c = 2*k-1` in the sign experiment. -/
def scale (r c k : ℕ) : ℝ := (r : ℝ)^k / (c : ℝ)^k

def gamma (D : ℕ) (T d : ℝ) : ℝ := (D + 1 - T + (8/9)*T*d) / D

theorem scale_pos (hr : 0 < r) (hc : 0 < c) : 0 < scale r c k :=
  div_pos (pow_pos (Nat.cast_pos.mpr hr) _) (pow_pos (Nat.cast_pos.mpr hc) _)

/-- The strict boundary on the real scale implies an *integer* gap of at
least one before division. No quantitative distance from a power of two. -/
theorem integer_gap (hr : 0 < r) (hc : 0 < c) (hD : scale r c k < D + 1) :
    (1 / (r : ℝ))^k ≤ (D + 1 - scale r c k) / scale r c k := by
  have hcp : 0 < (c : ℝ)^k := pow_pos (Nat.cast_pos.mpr hc) _
  have hrp : 0 < (r : ℝ)^k := pow_pos (Nat.cast_pos.mpr hr) _
  have hlt : r ^ k < (D + 1) * c ^ k := by
    have h := (div_lt_iff hcp).mp hD
    exact_mod_cast h
  have hnat : r ^ k + 1 ≤ (D + 1) * c ^ k := Nat.succ_le_of_lt hlt
  have h : (r : ℝ)^k + 1 ≤ (D + 1) * (c : ℝ)^k := by exact_mod_cast hnat
  apply (le_div_iff (scale_pos hr hc)).mpr
  unfold scale
  rw [div_pow, one_pow, ← mul_div_assoc, div_mul_cancel₀ _ hrp.ne']
  apply le_sub_iff_add_le.mpr
  rw [← add_div]
  exact (div_le_iff hcp).mpr (by linarith only [h])

theorem padding (hr : 0 < r) (hc : 0 < c) (hrn : r ≤ n) (hn : n ≤ r+1)
    (hD : scale r c k < D + 1) :
    (1 - (r : ℝ)/n)^k ≤ (D + 1 - scale r c k) / scale r c k := by
  have hp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hle : (r : ℝ) ≤ n := Nat.cast_le.mpr hrn
  have hnp := hp.trans_le hle
  have hnr : (n : ℝ) ≤ r + 1 := by exact_mod_cast hn
  have hu : (r : ℝ)/n ≤ 1 := (div_le_iff hnp).mpr (by simpa using hle)
  have he : 1 - (r : ℝ)/n ≤ 1 / (r : ℝ) := by
    calc
      _ = ((n : ℝ)-r)/n := by rw [sub_div, div_self hnp.ne']
      _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right (by linarith only [hnr]) hnp.le
      _ ≤ _ := one_div_le_one_div_of_le hp hle
  exact (pow_le_pow_left (sub_nonneg.mpr hu) he k).trans (integer_gap hr hc hD)

/-- The chord between the endpoints of the power on the padded interval. -/
theorem power_chord {u ρ : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (k : ℕ) :
    (1 - ρ*u)^k ≤ (1-u) + u*(1-ρ)^k := by
  have h : 0 ≤ 1 - ρ*u := sub_nonneg.mpr (mul_le_one hρ' hu hu')
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow := pow_le_one k (sub_nonneg.mpr hρ') (sub_le_self 1 hρ)
    have he := mul_nonneg (mul_nonneg (mul_nonneg hρ hu) (sub_nonneg.mpr hu'))
      (sub_nonneg.mpr hpow)
    rw [pow_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih h, he]

theorem padded_power (hk : 0 < k) {x ρ : ℝ} (hx : |x| ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    (1 - ρ*x^2)^k ≤ 1 - x^(2*k) + (1-ρ)^k := by
  have hu : x^2 ≤ 1 := by
    rw [← sq_abs x]
    exact pow_le_one _ (abs_nonneg _) hx
  rw [pow_mul]
  exact (power_chord (sq_nonneg _) hu hρ hρ' k).trans
    (add_le_add (sub_le_sub_left (pow_le_of_le_one (sq_nonneg x) hu hk.ne') 1)
      (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hρ') _) hu))

variable {T d e : ℝ}

theorem gamma_pos (hD : 0 < D) (hT : 0 < T) (hgap : T < D+1) (hd : 0 ≤ d) :
    0 < gamma D T d := by
  apply div_pos _ (Nat.cast_pos.mpr hD)
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr hgap)
    (mul_nonneg (mul_nonneg (by norm_num) hT.le) hd)

/-- Equation (3) converts a single computed deficit into a safe threshold
for the right side of (1) for every comparison row. -/
theorem gamma_le (D : ℕ) (hT : 0 < T) (h : d ≤ 9/8 * e) :
    gamma D T d ≤ (D + 1 - T*(1-e)) / D := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D)
  linarith only [mul_le_mul_of_nonneg_left h hT.le]

theorem ordinary (hD : 0 < D) (hT : 0 < T) (h : d ≤ 9/8 * e)
    (hg : 2/5 ≤ gamma D T d) : T*(1-e) ≤ 1 + 3*D/5 := by
  have hb := (le_div_iff (Nat.cast_pos.mpr hD : (0 : ℝ) < D)).mp
    (hg.trans (gamma_le D hT h))
  linarith only [hb]

/-- The arithmetic at the end of §4. -/
theorem margin (hD : 0 < D) (hT : 0 < T) (hgap : T < D+1) (hd : 0 ≤ d)
    (hg : gamma D T d < 2/5) :
    1/2 * (d + (D+1-T)/T) ≤ 9/16 * (D/T) * gamma D T d ∧
      9/16 * (D/T) * gamma D T d < 15/16 * gamma D T d := by
  have hp : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have he : gamma D T d * D = D + 1 - T + (8/9)*T*d := div_mul_cancel₀ _ hp.ne'
  constructor
  · apply (mul_le_mul_right hT).mp
    rw [show 1/2 * (d + (D+1-T)/T) * T = 1/2 * (d*T + (D+1-T)) by
          rw [mul_assoc, add_mul, div_mul_cancel₀ _ hT.ne'],
        show 9/16 * (D/T) * gamma D T d * T = 9/16 * (gamma D T d * D) by
          rw [mul_right_comm _ (gamma D T d), mul_assoc _ (_ / T) T, div_mul_cancel₀ _ hT.ne']
          ring, he]
    linarith only [hgap]
  · have hr : (D : ℝ)/T < 5/3 := by
      apply (div_lt_iff hT).mpr
      linarith only [he, mul_lt_mul_of_pos_right hg hp, mul_nonneg hT.le hd]
    exact mul_lt_mul_of_pos_right (by linarith only [hr]) (gamma_pos hD hT hgap hd)

/-! ### An independent proof of the balanced moment estimate

Use transpositions within a block for the moment recurrence. Reflection of
one block sharpens the first two steps. All sums over samples below are
unnormalized. No moments or independence hypotheses enter the recurrence.
-/

namespace Slice

variable {B Ω : Type*} [Fintype B] [Fintype Ω] {l : B → ℕ}

abbrev Vec (l : B → ℕ) := (b : B) → Fin (l b) → ℝ

/-- A uniform finite sample space. The two bijections act on the sample,
leave other blocks fixed, and implement the stated edits to one block.
These conditions concern the draw before fixing the first sign. -/
structure Balanced (s : Ω → Vec l) : Prop where
  large : ∀ b, 32 ≤ l b
  sign : ∀ ω b i, s ω b i ^ 2 = 1
  zero : ∀ ω b, ∑ i, s ω b i = 0
  swap : ∀ b i j, ∃ e : Ω ≃ Ω, ∀ ω,
    s (e ω) b i = s ω b j ∧ s (e ω) b j = s ω b i ∧
    (∀ t, t ≠ i → t ≠ j → s (e ω) b t = s ω b t) ∧
    ∀ a, a ≠ b → s (e ω) a = s ω a
  flip : ∀ b, ∃ e : Ω ≃ Ω, ∀ ω,
    (∀ i, s (e ω) b i = -s ω b i) ∧ ∀ a, a ≠ b → s (e ω) a = s ω a

def dot (a t : Fin n → ℝ) : ℝ := ∑ i, a i * t i
def energy (a : Fin n → ℝ) : ℝ := ∑ i, a i ^ 2
def change (a t : Fin n → ℝ) (i j : Fin n) : ℝ := (a i - a j) * (t i - t j)

def total (a t : Vec l) : ℝ := ∑ b, dot (a b) (t b)
def normSq (a : Vec l) : ℝ := ∑ b, energy (a b)
def length (l : B → ℕ) : ℕ := ∑ b, l b
def coordSum (a : Vec l) : ℝ := ∑ b, ∑ i, a b i

theorem dot_sq (a t : Fin n → ℝ) (ht : ∀ i, t i ^ 2 = 1) :
    dot a t ^ 2 ≤ n * energy a := by
  have h := sum_mul_sq_le_sq_mul_sq univ a t
  simp only [ht, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [mul_comm]
  exact h

theorem change_sum (a t : Fin n → ℝ) (ht : ∑ i, t i = 0) :
    ∑ i, ∑ j, change a t i j = 2 * n * dot a t := by
  have he (i j : Fin n) :
      change a t i j = a i*t i + a j*t j - a i*t j - t i*a j := by unfold change; ring
  simp only [he, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul, ht, dot]
  ring

theorem change_sq (a t : Fin n → ℝ) (ht : ∑ i, t i = 0) (hs : ∀ i, t i ^ 2 = 1) :
    ∑ i, ∑ j, change a t i j ^ 2 ≤ 4 * (n * energy a + dot a t ^ 2) := by
  have he (i j : Fin n) :
      change a t i j ^ 2 = 2 * (a i^2 + a j^2 - 2*(a i*a j) -
        (a i^2*t i)*t j - t i*(a j^2*t j) + 2*((a i*t i)*(a j*t j))) := by
    unfold change
    rw [mul_pow, sub_sq (t i) (t j), hs, hs]
    ring
  simp only [he, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul, ht, dot, energy]
  linarith only [sq_nonneg (∑ i, a i)]

/-- Symmetric secant bound for an odd power on the entire real line. -/
theorem odd_secant (x y : ℝ) (m : ℕ) :
    2 * (x-y) * (x^(2*m+1) - y^(2*m+1)) ≤
      (2*m+1 : ℝ) * (x-y)^2 * (x^(2*m) + y^(2*m)) := by
  induction m with
  | zero => simp; linarith only
  | succ m ih =>
    have hmono : 0 ≤ (x-y)*(x^(2*m+1)-y^(2*m+1)) := by
      have h : StrictMono (fun z : ℝ => z^(2*m+1)) :=
        (show Odd (2*m+1) from ⟨m, rfl⟩).strictMono_pow
      rcases le_total y x with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (h.monotone hle))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr (h.monotone hle))
    have hp : 0 ≤ (2*m+1 : ℝ) := by
      exact add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) zero_le_one
    have aux : 2 * (x-y) * (x^(2*m+1) - y^(2*m+1)) * (x*y) ≤
        (2*m+1 : ℝ) * (x-y)^2 * (x^(2*m+1)*x + y^(2*m+1)*y) := by
      rcases le_total 0 (x*y) with h | h
      · have hm := mul_nonneg (mul_nonneg hp (sq_nonneg (x-y))) hmono
        rw [pow_succ x (2*m), pow_succ y (2*m)] at *
        linarith only [mul_le_mul_of_nonneg_right ih h, hm]
      · apply le_trans _ (mul_nonneg (mul_nonneg hp (sq_nonneg (x-y))) _)
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [hmono]) h
        · rw [← pow_succ, ← pow_succ, show 2*m+1+1 = 2*(m+1) by omega]
          exact add_nonneg ((even_two_mul _).pow_nonneg _) ((even_two_mul _).pow_nonneg _)
    rw [Nat.cast_succ, show 2*(m+1) = 2*m+1+1 by omega,
      pow_succ x (2*m+1+1), pow_succ y (2*m+1+1), pow_succ x (2*m+1), pow_succ y (2*m+1)]
    linarith only [aux]

variable {s : Ω → Vec l}

/-- The secant inequality, summed on paired samples related by a swap. -/
theorem swap_estimate (Z u : Ω → ℝ) (e : Ω ≃ Ω)
    (hz : ∀ ω, Z ω - Z (e ω) = u ω) (hu : ∀ ω, u (e ω) = -u ω) (m : ℕ) :
    ∑ ω, 2 * u ω * Z ω ^ (2*m+1) ≤
      ∑ ω, (2*m+1 : ℝ) * u ω ^ 2 * Z ω ^ (2*m) := by
  let f := fun ω => 2 * u ω * Z ω ^ (2*m+1)
  let g := fun ω => (2*m+1 : ℝ) * u ω ^ 2 * Z ω ^ (2*m)
  have h (ω) : f ω + f (e ω) ≤ g ω + g (e ω) := by
    have hh := odd_secant (Z ω) (Z (e ω)) m
    rw [hz] at hh
    dsimp only [f, g]
    rw [hu]
    linarith only [hh]
  have ht := sum_le_sum (s := univ) (fun ω _ => h ω)
  rw [sum_add_distrib, sum_add_distrib, e.sum_comp f, e.sum_comp g] at ht
  change (∑ ω, f ω) ≤ ∑ ω, g ω
  linarith only [ht]

theorem total_difference (a t u : Vec l) (b : B) (h : ∀ v, v ≠ b → u v = t v) :
    total a t - total a u = dot (a b) (t b) - dot (a b) (u b) := by
  unfold total
  rw [← sum_sub_distrib]
  apply sum_eq_single b
  · intro v _ hv
    rw [h v hv, sub_self]
  · simp

theorem dot_difference (a t u : Fin n → ℝ) (i j : Fin n) (hi : u i = t j) (hj : u j = t i)
    (h : ∀ v, v ≠ i → v ≠ j → u v = t v) :
    dot a t - dot a u = change a t i j := by
  have he (v : Fin n) : a v*t v - a v*u v =
      (if i = v then a i * (t i - t j) else 0) -
      (if j = v then a j * (t i - t j) else 0) := by
    by_cases hvi : v = i
    · subst v
      by_cases hji : j = i
      · subst j; simp [hi]
      · rw [hi, if_pos rfl, if_neg hji]; ring
    by_cases hvj : v = j
    · subst v
      rw [hj, if_neg (Ne.symm hvi), if_pos rfl]; ring
    rw [h v hvi hvj, if_neg (Ne.symm hvi), if_neg (Ne.symm hvj), sub_self, sub_self]
  unfold dot
  rw [← sum_sub_distrib]
  simp only [he, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, change]
  ring

theorem swap_sum (hs : Balanced s) (a : Vec l) (b : B) (i j : Fin (l b)) (m : ℕ) :
    ∑ ω, 2 * change (a b) (s ω b) i j * total a (s ω) ^ (2*m+1) ≤
      ∑ ω, (2*m+1 : ℝ) * change (a b) (s ω b) i j ^ 2 * total a (s ω) ^ (2*m) := by
  obtain ⟨e, he⟩ := hs.swap b i j
  apply swap_estimate _ _ e
  · intro ω
    obtain ⟨hi, hj, hv, ht⟩ := he ω
    rw [total_difference a _ _ b ht]
    exact dot_difference _ _ _ _ _ hi hj hv
  · intro ω
    unfold change
    rw [(he ω).1, (he ω).2.1]
    ring

/-- The two sharp steps use whole-block reflection. At order four the
paired difference on the right is `4*x^2*(z-x)^2`. -/
theorem flip_sum (hs : Balanced s) (a : Vec l) (b : B) {m : ℕ} (hm : m ≤ 1) :
    ∑ ω, dot (a b) (s ω b) ^ 2 * total a (s ω) ^ (2*m) ≤
      ∑ ω, dot (a b) (s ω b) * total a (s ω) ^ (2*m+1) := by
  obtain ⟨e, he⟩ := hs.flip b
  let x := fun ω => dot (a b) (s ω b)
  let z := fun ω => total a (s ω)
  let f := fun ω => x ω ^ 2 * z ω ^ (2*m)
  let g := fun ω => x ω * z ω ^ (2*m+1)
  have h (ω) : f ω + f (e ω) ≤ g ω + g (e ω) := by
    have hx : x (e ω) = -x ω := by
      simp only [x, dot, (he ω).1, mul_neg, sum_neg_distrib]
    have hz : z (e ω) = z ω - 2*x ω := by
      have ht : z ω - z (e ω) = x ω - x (e ω) := total_difference a _ _ b (he ω).2
      linarith only [ht, hx]
    dsimp only [f, g]
    rw [hx, hz]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · norm_num; linarith only
    · norm_num; linarith only [mul_nonneg (sq_nonneg (x ω)) (sq_nonneg (z ω - x ω))]
  have ht := sum_le_sum (s := univ) (fun ω _ => h ω)
  rw [sum_add_distrib, sum_add_distrib, e.sum_comp f, e.sum_comp g] at ht
  change (∑ ω, f ω) ≤ ∑ ω, g ω
  linarith only [ht]

/-- Sum the swap estimate first over both block positions and then over
samples. The discarded term in `change_sq` is a nonnegative square. -/
theorem block_recurrence (hs : Balanced s) (a : Vec l) (b : B) (m : ℕ) :
    (l b : ℝ) * (∑ ω, dot (a b) (s ω b) * total a (s ω) ^ (2*m+1)) ≤
    (2*m+1 : ℝ) * ((l b : ℝ) * energy (a b) * (∑ ω, total a (s ω) ^ (2*m)) +
      ∑ ω, dot (a b) (s ω b) ^ 2 * total a (s ω) ^ (2*m)) := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => swap_sum hs a b i j m))
  have comm (f : Fin (l b) → Fin (l b) → Ω → ℝ) :
      (∑ i, ∑ j, ∑ ω, f i j ω) = ∑ ω, ∑ i, ∑ j, f i j ω := by
    calc
      _ = ∑ i, ∑ ω, ∑ j, f i j ω := sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := sum_comm
  rw [comm, comm] at h
  have h' := h.trans (sum_le_sum (g := fun ω =>
    4 * ((2*m+1 : ℝ) * ((l b : ℝ) * energy (a b) * total a (s ω) ^ (2*m) +
      dot (a b) (s ω b) ^ 2 * total a (s ω) ^ (2*m)))) (by
    intro ω _
    have h0 : 0 ≤ (2*m+1 : ℝ) :=
      add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) zero_le_one
    have hd := change_sq (a b) _ (hs.zero ω b) (hs.sign ω b)
    have hz : 0 ≤ total a (s ω) ^ (2*m) := (even_two_mul _).pow_nonneg _
    simp only [← sum_mul, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd h0) hz]))
  have he (ω : Ω) : (∑ i, ∑ j, 2 * change (a b) (s ω b) i j *
      total a (s ω) ^ (2*m+1)) = 4 * (l b : ℝ) *
        (dot (a b) (s ω b) * total a (s ω) ^ (2*m+1)) := by
    simp only [← sum_mul, ← mul_sum, change_sum _ _ (hs.zero ω b)]
    ring
  simp only [he, sum_add_distrib, ← mul_sum] at h'
  linarith only [h']

/-- For the second and fourth moments, `3/32` of the same quantity can
be absorbed on the left. Later steps only require Cauchy–Schwarz. -/
def factor (m : ℕ) : ℝ := if m ≤ 1 then 9/8 else 2

theorem block_step (hs : Balanced s) (a : Vec l) (b : B) (m : ℕ) :
    (∑ ω, dot (a b) (s ω b) * total a (s ω) ^ (2*m+1)) ≤
      factor m * (2*m+1 : ℝ) * energy (a b) * (∑ ω, total a (s ω) ^ (2*m)) := by
  have hl : (32 : ℝ) ≤ l b := by exact_mod_cast hs.large b
  have hp : (0 : ℝ) < l b := by linarith only [hl]
  have h := block_recurrence hs a b m
  have hm0 : (0 : ℝ) ≤ 2*m+1 :=
    add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) zero_le_one
  have hz (ω) : 0 ≤ total a (s ω) ^ (2*m) := (even_two_mul _).pow_nonneg _
  apply (mul_le_mul_left hp).mp
  unfold factor
  split
  · rename_i hm
    have hf := flip_sum hs a b hm
    have hq := sum_nonneg (s := univ) (fun ω _ =>
      mul_nonneg (sq_nonneg (dot (a b) (s ω b))) (hz ω))
    have hb := mul_le_mul_of_nonneg_right hl (hq.trans hf)
    have hm' : (2*m+1 : ℝ) ≤ 3 := by
      have hm'' : (m : ℝ) ≤ 1 := by exact_mod_cast hm
      linarith only [hm'']
    linarith only [h, hb, hq.trans hf, mul_le_mul_of_nonneg_right hm' hq, hf]
  · have hq := sum_le_sum (s := univ) (fun ω _ =>
      mul_le_mul_of_nonneg_right (dot_sq (a b) (s ω b) (hs.sign ω b)) (hz ω))
    rw [← mul_sum] at hq
    linarith only [h, mul_le_mul_of_nonneg_left hq hm0]

theorem moment_step (hs : Balanced s) (a : Vec l) (m : ℕ) :
    (∑ ω, total a (s ω) ^ (2*(m+1))) ≤
      factor m * (2*m+1 : ℝ) * normSq a * (∑ ω, total a (s ω) ^ (2*m)) := by
  have h := sum_le_sum (s := univ) (fun b _ => block_step hs a b m)
  rw [sum_comm, ← sum_mul, ← mul_sum] at h
  apply le_trans _ h
  apply le_of_eq
  apply sum_congr rfl
  intro ω _
  rw [← sum_mul, show 2*(m+1) = 2*m+1+1 by omega, pow_succ']
  rfl

theorem fourth (hs : Balanced s) (a : Vec l) :
    (∑ ω, total a (s ω) ^ 4) ≤ 1/2 * (3 : ℝ)^2 * normSq a ^ 2 * Fintype.card Ω := by
  have h₂ := moment_step hs a 0
  have h₄ := moment_step hs a 1
  norm_num [factor] at h₂ h₄
  have hA : 0 ≤ normSq a := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  have hQ := mul_nonneg (sq_nonneg (normSq a)) (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
  linarith only [h₄, mul_le_mul_of_nonneg_left h₂ hA, hQ]

/-- Increasing the exponent absorbs the factor two in the coarse steps. -/
theorem growth (hk : 2 ≤ k) :
    2 * (2*k - 1 : ℝ)^k ≤ (2*k + 1 : ℝ)^k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (0 : ℝ) < 2*k-1 := by linarith only [hk']
  have hn : (0 : ℝ) ≤ 2/(2*k-1) := div_nonneg zero_le_two h.le
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 2/(2*k-1) by linarith only [hn]) k
  have hx : (1 : ℝ) ≤ k * (2/(2*k-1)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff h).mpr
    linarith only
  have hu : (2 : ℝ) ≤ (1 + 2/(2*k-1 : ℝ))^k := by linarith only [hx, hb]
  have he : (1 + 2/(2*k-1 : ℝ))*(2*k-1) = 2*k+1 := by
    rw [add_mul, div_mul_cancel₀ _ h.ne']
    ring
  have hh := mul_le_mul_of_nonneg_right hu (pow_nonneg h.le k)
  rw [← mul_pow, he] at hh
  exact hh

/-- The complete uniform moment estimate for all `k ≥ 2`. -/
theorem moment (hs : Balanced s) (a : Vec l) (hk : 2 ≤ k) :
    (∑ ω, total a (s ω) ^ (2*k)) ≤
      1/2 * (2*k - 1 : ℝ)^k * normSq a ^ k * Fintype.card Ω := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := fourth hs a
    norm_num at h ⊢
    exact h
  | succ k hk ih =>
    have hA : 0 ≤ normSq a := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    have hm := moment_step hs a k
    have hp : 0 ≤ (2*k+1 : ℝ) :=
      add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k)) zero_le_one
    rw [factor, if_neg (by omega : ¬ k ≤ 1)] at hm
    have hb := mul_le_mul_of_nonneg_left ih
      (mul_nonneg (mul_nonneg zero_le_two hp) hA)
    have he := mul_le_mul_of_nonneg_right (growth hk)
      (mul_nonneg (mul_nonneg hp (pow_nonneg hA (k+1))) (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)))
    rw [pow_succ (normSq a)] at he
    rw [Nat.cast_succ, show (2*((k : ℝ)+1)-1) = 2*k+1 by ring, pow_succ, pow_succ]
    linarith only [hm.trans hb, he]

/-! ### Remove the global mean from a padded column -/

def center (a : Vec l) (μ : ℝ) : Vec l := fun b i => a b i - μ

theorem total_center (hs : Balanced s) (a : Vec l) (μ : ℝ) (ω : Ω) :
    total (center a μ) (s ω) = total a (s ω) := by
  apply sum_congr rfl
  intro b _
  simp only [center, dot, sub_mul, sum_sub_distrib, ← mul_sum, hs.zero, mul_zero, sub_zero]

theorem energy_center (a : Vec l) (μ : ℝ) :
    normSq (center a μ) = normSq a - 2*μ * coordSum a + length l * μ^2 := by
  have he (b : B) : energy (center a μ b) =
      energy (a b) - 2*μ * (∑ i, a b i) + (l b : ℝ) * μ^2 := by
    have h (i : Fin (l b)) : center a μ b i ^ 2 = a b i ^ 2 - 2*μ*a b i + μ^2 := by
      unfold center
      ring
    simp only [energy, h, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [normSq, he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    coordSum, length, Nat.cast_sum]

theorem residual {x : ℝ} (a : Vec l) (ha : normSq a = 1)
    (hx : coordSum a ^ 2 = r*x^2) (hn : 0 < length l) :
    normSq (center a (coordSum a / length l)) = 1 - (r : ℝ)/length l * x^2 := by
  rw [energy_center, ha, div_mul_eq_mul_div, ← hx]
  field_simp
  ring

/-- For a padded unit column after absorbing the center signs. -/
theorem column_moment (hs : Balanced s) (hk : 2 ≤ k) (hr : 0 < r)
    (hrn : r ≤ length l) (hn : length l ≤ r+1) (hc : c = 2*k-1)
    (hD : scale r c k < D+1) (a : Vec l) (ha : normSq a = 1)
    {x : ℝ} (hx : |x| ≤ 1) (hcorr : coordSum a ^ 2 = r*x^2) :
    (∑ ω, total a (s ω) ^ (2*k)) ≤
      1/2 * (c : ℝ)^k * (1 - x^(2*k) + (D+1-scale r c k) / scale r c k) * Fintype.card Ω := by
  have hcp : 0 < c := by omega
  have hc' : (c : ℝ) = 2*k - 1 := by
    rw [hc, Nat.cast_sub (by omega : 1 ≤ 2*k), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  have hnp : 0 < length l := hr.trans_le hrn
  have hρ : 0 ≤ (r : ℝ)/length l :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hρ' : (r : ℝ)/length l ≤ 1 := by
    apply (div_le_iff (Nat.cast_pos.mpr hnp : (0 : ℝ) < length l)).mpr
    rw [one_mul]
    exact Nat.cast_le.mpr hrn
  have hm := moment hs (center a (coordSum a / length l)) hk
  simp only [total_center hs, residual a ha hcorr hnp, ← hc'] at hm
  apply hm.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg c) k))
  exact (padded_power (by omega : 0 < k) hx hρ hρ').trans
    (add_le_add_left (padding hr hcp hrn hn hD) _)

end Slice

/-- Raw score F on unnormalized dot products, with the denominator of §1. -/
def score (c k : ℕ) (z : Fin p → ℝ) : ℝ := (∑ j, z j^(2*k)) / (p * (c : ℝ)^k)

theorem score_eq (hp : 0 < p) {z x : Fin p → ℝ} (h : ∀ j, z j ^ 2 = r*x j ^ 2) :
    score c k z = scale r c k * (1 - deficit k x) := by
  have he : (∑ j, z j^(2*k)) = (r : ℝ)^k * ∑ j, x j^(2*k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_mul, h j, mul_pow, pow_mul]
  rw [deficit_eq hp, sub_sub_cancel]
  unfold scale score
  rw [he, div_mul_div_comm, mul_comm ((c : ℝ)^k)]

theorem score_neg (z : Fin p → ℝ) : score c k (-z) = score c k z := by
  simp only [score, Pi.neg_apply, (even_two_mul _).neg_pow]

theorem deficit_neg (x : Fin p → ℝ) : deficit k (-x) = deficit k x := by
  simp only [deficit, Pi.neg_apply, (even_two_mul _).neg_pow]

namespace Slice

variable {B Ω : Type*} [Fintype B] [Fintype Ω] [Nonempty Ω] {l : B → ℕ} {s : Ω → Vec l}

/-- The average over the actual sample space. Columns share the same draw. -/
def meanScore (c k : ℕ) (a : Fin p → Vec l) (s : Ω → Vec l) : ℝ :=
  (∑ ω, score c k (fun j => total (a j) (s ω))) / Fintype.card Ω

theorem mean_bound (hs : Balanced s) (hp : 0 < p) (hk : 2 ≤ k) (hr : 0 < r)
    (hrn : r ≤ length l) (hn : length l ≤ r+1) (hc : c = 2*k-1)
    (hD : scale r c k < D+1) (a : Fin p → Vec l) (ha : ∀ j, normSq (a j) = 1)
    {x : Fin p → ℝ} (hx : ∀ j, |x j| ≤ 1) (hcorr : ∀ j, coordSum (a j) ^ 2 = r*x j^2) :
    meanScore c k a s ≤ 1/2 * (deficit k x + (D+1-scale r c k) / scale r c k) := by
  have h := sum_le_sum (s := univ) (fun j _ =>
    column_moment hs hk hr hrn hn hc hD (a j) (ha j) (hx j) (hcorr j))
  rw [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have hΩ : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcp : 0 < (c : ℝ)^k := pow_pos (Nat.cast_pos.mpr (by omega : 0 < c)) _
  have hpp : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  unfold meanScore score
  rw [← sum_div, sum_comm]
  apply (div_le_iff hΩ).mpr
  apply (div_le_iff (mul_pos hpp hcp)).mpr
  apply h.trans
  unfold deficit
  rw [show ∀ u v : ℝ, 1/2 * (c : ℝ)^k * (u + p*v) * Fintype.card Ω =
      1/2 * (u / p + v) * Fintype.card Ω * (p * (c : ℝ)^k) by
    intro u v
    have he : (u/p + v)*p = u + p*v := by rw [add_mul, div_mul_cancel₀ _ hpp.ne', mul_comm v]
    rw [← he]
    ring]

/-- Equation (4), with strict slack, under explicit symmetry, norm and
correlation conditions. The bound holds for every qualifying center. -/
theorem partner_margin (hs : Balanced s) (hp : 0 < p) (hk : 2 ≤ k) (hr : 0 < r)
    (hrn : r ≤ length l) (hn : length l ≤ r+1) (hc : c = 2*k-1)
    (hD : 0 < D) (hgap : scale r c k < D+1)
    (a : Fin p → Vec l) (ha : ∀ j, normSq (a j) = 1) {x : Fin p → ℝ}
    (hx : ∀ j, |x j| ≤ 1) (hcorr : ∀ j, coordSum (a j) ^ 2 = r*x j^2)
    (hg : gamma D (scale r c k) (deficit k x) < 2/5) :
    meanScore c k a s < 15/16 * gamma D (scale r c k) (deficit k x) := by
  have hm := margin hD (scale_pos hr (by omega : 0 < c)) hgap (deficit_nonneg hx) hg
  exact ((mean_bound hs hp hk hr hrn hn hc hgap a ha hx hcorr).trans hm.1).trans_lt hm.2

end Slice

/-! ### The uniform product of balanced blocks -/

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

namespace Slice

abbrev Block (n : ℕ) := {t : Fin n → Bool // ∑ i, sign (t i) = 0}

theorem block_nonempty (hn : Even n) : Nonempty (Block n) := by
  obtain ⟨m, rfl⟩ := hn
  refine ⟨Fin.append (fun _ : Fin m => true) (fun _ : Fin m => false), ?_⟩
  rw [Fin.sum_univ_add]
  simp [sign]

def transposeBlock (i j : Fin n) : Equiv.Perm (Block n) :=
  let f : Block n → Block n := fun t => ⟨fun v => t.val (Equiv.swap i j v),
    (Equiv.sum_comp (Equiv.swap i j) (fun v => sign (t.val v))).trans t.property⟩
  Function.Involutive.toPerm f (by
    intro t
    apply Subtype.ext
    funext v
    exact congrArg t.val (Equiv.swap_apply_self i j v))

def flipBlock (n : ℕ) : Equiv.Perm (Block n) :=
  let f : Block n → Block n := fun t => ⟨fun i => !(t.val i), by
    simp only [sign_not, sum_neg_distrib, t.property, neg_zero]⟩
  Function.Involutive.toPerm f (by
    intro t
    apply Subtype.ext
    funext v
    exact Bool.not_not _)

variable {B : Type*} [Fintype B] [DecidableEq B] {l : B → ℕ}

abbrev Draw (l : B → ℕ) := ∀ b, Block (l b)

theorem draw_nonempty (he : ∀ b, Even (l b)) : Nonempty (Draw l) :=
  ⟨fun b => Classical.choice (block_nonempty (he b))⟩

def signs (l : B → ℕ) (ω : Draw l) : Vec l := fun b i => sign ((ω b).val i)

/-- Lift a bijection of one factor, preserving every other coordinate. -/
def edit (b : B) (e : Equiv.Perm (Block (l b))) : Equiv.Perm (Draw l) where
  toFun ω := Function.update ω b (e (ω b))
  invFun ω := Function.update ω b (e.symm (ω b))
  left_inv ω := by simp only [Function.update_same, Equiv.symm_apply_apply,
    Function.update_idem, Function.update_eq_self]
  right_inv ω := by simp only [Function.update_same, Equiv.apply_symm_apply,
    Function.update_idem, Function.update_eq_self]

theorem edit_same (b : B) (e : Equiv.Perm (Block (l b))) (ω : Draw l) :
    edit b e ω b = e (ω b) := Function.update_same _ _ _

theorem edit_other (b : B) (e : Equiv.Perm (Block (l b))) (ω : Draw l) (v : B)
    (h : v ≠ b) : signs l (edit b e ω) v = signs l ω v := by
  have he : edit b e ω v = ω v := Function.update_noteq h _ _
  funext i
  unfold signs
  rw [he]

theorem product_balanced (hl : ∀ b, 32 ≤ l b) : Balanced (signs l) where
  large := hl
  sign := fun _ _ _ => sign_sq _
  zero := fun ω b => (ω b).property
  swap := by
    intro b i j
    refine ⟨edit b (transposeBlock i j), fun ω => ⟨?_, ?_, ?_, edit_other _ _ ω⟩⟩
    · unfold signs
      rw [edit_same]
      exact congrArg (fun t => sign ((ω b).val t)) (Equiv.swap_apply_left i j)
    · unfold signs
      rw [edit_same]
      exact congrArg (fun t => sign ((ω b).val t)) (Equiv.swap_apply_right i j)
    · intro t hi hj
      unfold signs
      rw [edit_same]
      exact congrArg (fun v => sign ((ω b).val v)) (Equiv.swap_apply_of_ne_of_ne hi hj)
  flip := by
    intro b
    refine ⟨edit b (flipBlock _), fun ω => ⟨?_, edit_other _ _ ω⟩⟩
    intro i
    unfold signs
    rw [edit_same]
    exact sign_not _

end Slice

/-! ### Specialization to the actual sign cube -/

namespace Cube

open Slice

abbrev Row (r : ℕ) := Fin r → Bool
abbrev Matrix (p r : ℕ) := Fin p → Fin r → ℝ

variable (A : Matrix p r) {u : ℝ}

def raw (t : Row r) (j : Fin p) : ℝ := dot (A j) (fun i => sign (t i))

/-- `u` is the positive square root of `r` in the theorems below. -/
def corr (u : ℝ) (t : Row r) (j : Fin p) : ℝ := raw A t j / u

theorem corr_sq (hu : 0 < u) (hu' : u^2 = r) (t : Row r) (j : Fin p) :
    raw A t j ^ 2 = r * corr A u t j ^ 2 := by
  unfold corr
  rw [div_pow, ← hu', mul_div_cancel₀ _ (pow_pos hu 2).ne']

theorem corr_box (ha : ∀ j, energy (A j) = 1) (hu : 0 < u) (hu' : u^2 = r)
    (t : Row r) (j : Fin p) : |corr A u t j| ≤ 1 := by
  apply (sq_le_one_iff_abs_le_one _).mp
  unfold corr raw
  rw [div_pow, div_le_one (pow_pos hu 2), hu']
  exact (dot_sq _ _ (fun i => sign_sq (t i))).trans (by rw [ha, mul_one])

def coefficient (w : Grid p N) (i : Fin r) : ℝ := ∑ j, weight (w j) * A j i

/-- Ties go to +1. This function does not inspect the comparison row. -/
def pick (w : Grid p N) : Row r := fun i => decide (0 ≤ coefficient A w i)

theorem linear_eq (w : Grid p N) (t : Row r) :
    linear w (corr A u t) = (∑ i, coefficient A w i * sign (t i)) / u := by
  simp only [linear, corr, raw, dot, coefficient, ← mul_div_assoc, ← sum_div, mul_sum,
    sum_mul, mul_assoc]
  rw [sum_comm]

theorem picks (hu : 0 < u) : LinearPicks univ (corr A u) (pick (N := N) A) := by
  intro w
  refine ⟨mem_univ _, fun t _ => ?_⟩
  rw [linear_eq, linear_eq]
  apply div_le_div_of_nonneg_right _ hu.le
  apply sum_le_sum
  intro i _
  by_cases h : 0 ≤ coefficient A w i
  · cases t i <;> simp [sign, pick, h]
  · cases t i <;> simp [sign, pick, h]
    linarith only [h]

theorem raw_score (hp : 0 < p) (hu : 0 < u) (hu' : u^2 = r) (t : Row r) :
    score c k (raw A t) = scale r c k * (1 - deficit k (corr A u t)) :=
  score_eq hp (corr_sq A hu hu' t)

/-- The same center controls every threshold. The comparison uses the raw
score of the specified row. -/
theorem cube_center (ha : ∀ j, energy (A j) = 1) (hu : 0 < u) (hu' : u^2 = r)
    (hp : 0 < p) (hk : 0 < k) (hc : 0 < c) (hD : 0 < D) (hgap : scale r c k < D+1) :
    ∃ b : Grid p (16*k),
      let d := deficit k (corr A u (pick A b))
      let g := gamma D (scale r c k) d
      (∀ w : Grid p (16*k), score c k (raw A (pick A w)) ≤ score c k (raw A (pick A b))) ∧
      (∀ t, d ≤ 9/8 * deficit k (corr A u t)) ∧ 0 < g ∧
      (∀ t, g ≤ (D+1 - score c k (raw A t)) / D) ∧
      (2/5 ≤ g → ∀ t, score c k (raw A t) ≤ 1 + 3*D/5) := by
  have hr : 0 < r := Nat.cast_pos.mp (hu' ▸ pow_pos hu 2 : (0 : ℝ) < r)
  have hT : 0 < scale r c k := scale_pos hr hc
  have hx := corr_box A ha hu hu'
  obtain ⟨b, hb, hd⟩ := relative_pick hk (fun t _ => hx t) (picks A hu)
  refine ⟨b, fun w => ?_, fun t => hd t (mem_univ _),
    gamma_pos hD hT hgap (deficit_nonneg (hx _)), fun t => ?_, fun hg t => ?_⟩
  · rw [raw_score A hp hu hu', raw_score A hp hu hu']
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hb w) _) hT.le
  · rw [raw_score A hp hu hu']
    exact gamma_le D hT (hd t (mem_univ _))
  · rw [raw_score A hp hu hu']
    exact ordinary hD hT (hd t (mem_univ _)) hg

/-! ### Embed real positions in the blocks, absorbing the center signs -/

variable {B : Type*} [Fintype B] [DecidableEq B] {l : B → ℕ}

abbrev Slot (l : B → ℕ) := (b : B) × Fin (l b)

theorem layout_exists (hrn : r ≤ length l) : Nonempty (Fin r ↪ Slot l) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Slot, Fintype.card_sigma, Fintype.card_fin, length] using hrn

variable (ι : Fin r ↪ Slot l)

def pad (x : Fin r → ℝ) : Vec l := fun b i =>
  Function.extend ι x (fun _ => 0) ⟨b, i⟩

theorem pad_sum (x : Fin r → ℝ) (f : Slot l → ℝ → ℝ) (h0 : ∀ v, f v 0 = 0) :
    ∑ b, ∑ i, f ⟨b, i⟩ (pad ι x b i) = ∑ i, f (ι i) (x i) := by
  rw [sum_sigma', univ_sigma_univ]
  symm
  refine Fintype.sum_of_injective ι ι.injective _ _ ?_ ?_
  · intro v hv
    change f v (Function.extend ι x (fun _ => 0) v) = 0
    rw [Function.extend_apply' _ _ v hv, h0]
  · intro i
    change f (ι i) (x i) = f (ι i) (Function.extend ι x (fun _ => 0) (ι i))
    rw [ι.injective.extend_apply]

def absorbed (h : Row r) (j : Fin p) : Vec l :=
  pad ι (fun i => A j i * sign (h i))

theorem absorbed_energy (h : Row r) (j : Fin p) :
    normSq (absorbed A ι h j) = energy (A j) := by
  unfold normSq absorbed energy
  rw [pad_sum ι _ (fun _ x => x^2) (by simp)]
  simp only [mul_pow, sign_sq, mul_one]

theorem absorbed_sum (h : Row r) (j : Fin p) :
    coordSum (absorbed A ι h j) = raw A h j :=
  pad_sum ι _ (fun _ x => x) (fun _ => rfl)

/-- Multiply the center by the sampled signs, ignoring any unused slot. -/
def partner (h : Row r) (ω : Draw l) : Row r := fun i =>
  let t := (ω (ι i).fst).val (ι i).snd
  if h i then t else !t

theorem partner_dot (h : Row r) (ω : Draw l) (j : Fin p) :
    total (absorbed A ι h j) (signs l ω) = raw A (partner ι h ω) j := by
  have he := pad_sum ι (fun i => A j i * sign (h i))
    (fun v x => x * signs l ω v.fst v.snd) (by simp)
  apply he.trans
  apply sum_congr rfl
  intro i _
  have hm (z : ℝ) (x y : Bool) : z * sign x * sign y = z * sign (if x then y else !y) := by
    cases x <;> cases y <;> simp [sign]
  exact hm (A j i) (h i) ((ω (ι i).fst).val (ι i).snd)

/-- Choose the representative positive at position `q`. -/
def positiveAt (q : Fin r) (t : Row r) : Row r := if t q then t else fun i => !(t i)

theorem positiveAt_true (q : Fin r) (t : Row r) : positiveAt q t q = true := by
  unfold positiveAt
  cases ht : t q <;> simp [ht]

theorem positiveAt_score (q : Fin r) (t : Row r) :
    score c k (raw A (positiveAt q t)) = score c k (raw A t) := by
  unfold positiveAt
  split
  · rfl
  · have he : raw A (fun i => !(t i)) = -raw A t := by
      funext j
      simp only [raw, dot, sign_not, mul_neg, sum_neg_distrib, Pi.neg_apply]
    rw [he, score_neg]

/-- Equation (4) for the finite uniform product itself. Average
before conditioning any sign of the multiplier. -/
theorem cube_margin (ha : ∀ j, energy (A j) = 1) (hu : 0 < u) (hu' : u^2 = r)
    (hp : 0 < p) (hk : 2 ≤ k) (hc : c = 2*k-1) (hD : 0 < D) (hgap : scale r c k < D+1)
    (hl : ∀ b, 32 ≤ l b) (he : ∀ b, Even (l b)) (hn : length l ≤ r+1)
    (h : Row r) (hg : gamma D (scale r c k) (deficit k (corr A u h)) < 2/5) :
    (∑ ω : Draw l, score c k (raw A (partner ι h ω))) / Fintype.card (Draw l)
      < 15/16 * gamma D (scale r c k) (deficit k (corr A u h)) := by
  haveI : Nonempty (Draw l) := draw_nonempty he
  have hr : 0 < r := Nat.cast_pos.mp (hu' ▸ pow_pos hu 2 : (0 : ℝ) < r)
  have hrn : r ≤ length l := by
    simpa only [Slot, Fintype.card_sigma, Fintype.card_fin, length] using
      Fintype.card_le_of_embedding ι
  have hh := partner_margin (product_balanced hl) hp hk hr hrn hn hc hD hgap
    (absorbed A ι h) (fun j => (absorbed_energy A ι h j).trans (ha j))
    (corr_box A ha hu hu' h) (by intro j; rw [absorbed_sum, corr_sq A hu hu']) hg
  simpa only [meanScore, partner_dot] using hh

/-! ### Fixing the first sign without changing the margin -/

/-- Condition on one side of a score-preserving involution. -/
theorem half_mean {Ω : Type*} [Fintype Ω] (e : Equiv.Perm Ω)
    (b : Ω → Bool) (f : Ω → ℝ) {M : ℝ}
    (hb : ∀ ω, b (e ω) = !(b ω)) (hf : ∀ ω, f (e ω) = f ω)
    (h : (∑ ω, f ω) / Fintype.card Ω < M) [Nonempty Ω] :
    let S := univ.filter (fun ω => b ω = true)
    (∑ ω ∈ S, f ω) / S.card < M := by
  let S := univ.filter (fun ω => b ω = true)
  let g := fun ω => if b ω then f ω - M else 0
  have he (ω : Ω) : f ω - M = g ω + g (e ω) := by
    dsimp only [g]
    rw [hb, hf]
    cases b ω <;> simp
  have hsum : (∑ ω, (f ω - M)) < 0 := by
    have h' := (div_lt_iff (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card Ω)).mp h
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact sub_neg.mpr h'
  simp_rw [he] at hsum
  rw [sum_add_distrib, Equiv.sum_comp e g] at hsum
  have hS : (∑ ω ∈ S, (f ω - M)) < 0 := by
    dsimp only [S]
    rw [sum_filter]
    change (∑ ω, g ω) < 0
    linarith only [hsum]
  have hn : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
    intro hz
    rw [hz, sum_empty] at hS
    exact lt_irrefl _ hS))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm] at hS
  exact (div_lt_iff (Nat.cast_pos.mpr hn : (0 : ℝ) < S.card)).mpr (sub_neg.mp hS)

def bit (q : Fin r) (ω : Draw l) : Bool := (ω (ι q).fst).val (ι q).snd

def fixedDraws (q : Fin r) : Finset (Draw l) := univ.filter (fun ω => bit ι q ω = true)

theorem reverse_score (h : Row r) (ω : Draw l) :
    score c k (raw A (partner ι h (Equiv.piCongrRight (fun b => flipBlock (l b)) ω))) =
      score c k (raw A (partner ι h ω)) := by
  let e : Equiv.Perm (Draw l) := Equiv.piCongrRight (fun b => flipBlock (l b))
  have he : raw A (partner ι h (e ω)) = -raw A (partner ι h ω) := by
    funext j
    have hneg (b : B) (i : Fin (l b)) : signs l (e ω) b i = -signs l ω b i := sign_not _
    rw [Pi.neg_apply, ← partner_dot, ← partner_dot]
    simp only [total, dot, hneg, mul_neg, sum_neg_distrib]
  change score c k (raw A (partner ι h (e ω))) = _
  rw [he, score_neg]

theorem positiveAt_deficit (q : Fin r) (t : Row r) :
    deficit k (corr A u (positiveAt q t)) = deficit k (corr A u t) := by
  unfold positiveAt
  split
  · rfl
  · have he : corr A u (fun i => !(t i)) = -corr A u t := by
      funext j
      simp only [corr, raw, dot, sign_not, mul_neg, sum_neg_distrib, neg_div, Pi.neg_apply]
    rw [he, deficit_neg]

/-- A single grid search gives (3), the common ticket bound, the ordinary
branch and (4) under the actual first-sign constraint. Use the embedding
of the real coordinates into the padded blocks and let `q` be the first
real coordinate. The deficit comparison ranges over the whole cube. -/
theorem center_and_margin (ha : ∀ j, energy (A j) = 1) (hu : 0 < u) (hu' : u^2 = r)
    (hp : 0 < p) (hk : 2 ≤ k) (hc : c = 2*k-1) (hD : 0 < D) (hgap : scale r c k < D+1)
    (hl : ∀ b, 32 ≤ l b) (he : ∀ b, Even (l b)) (hn : length l ≤ r+1) (q : Fin r) :
    ∃ b : Grid p (16*k),
      let h := positiveAt q (pick A b)
      let d := deficit k (corr A u h)
      let g := gamma D (scale r c k) d
      let S := fixedDraws ι q
      h q = true ∧
      (∀ w : Grid p (16*k), score c k (raw A (pick A w)) ≤ score c k (raw A h)) ∧
      (∀ t, d ≤ 9/8 * deficit k (corr A u t)) ∧ 0 < g ∧
      (∀ t, g ≤ (D+1 - score c k (raw A t)) / D) ∧
      (2/5 ≤ g → ∀ t, score c k (raw A t) ≤ 1 + 3*D/5) ∧
      (g < 2/5 → (∑ ω ∈ S, score c k (raw A (partner ι h ω))) / S.card < 15/16 * g) := by
  obtain ⟨b, hb, hd, hg, ht, ho⟩ :=
    cube_center A ha hu hu' hp (by omega : 0 < k) (by omega : 0 < c) hD hgap
  refine ⟨b, positiveAt_true _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [positiveAt_score] using hb
  · simpa only [positiveAt_deficit] using hd
  · simpa only [positiveAt_deficit] using hg
  · simpa only [positiveAt_deficit] using ht
  · simpa only [positiveAt_deficit] using ho
  · intro hsmall
    haveI : Nonempty (Draw l) := draw_nonempty he
    let h := positiveAt q (pick A b)
    exact half_mean (Equiv.piCongrRight (fun v => flipBlock (l v))) (bit ι q)
      (fun ω => score c k (raw A (partner ι h ω))) (fun _ => rfl) (reverse_score A ι h)
      (cube_margin A ι ha hu hu' hp hk hc hD hgap hl he hn h hsmall)

end Cube
end SignCenter

#print axioms SignCenter.even_tangent
#print axioms SignCenter.signed_round_up
#print axioms SignCenter.grid_size
#print axioms SignCenter.support
#print axioms SignCenter.grid_center
#print axioms SignCenter.integer_gap
#print axioms SignCenter.margin
#print axioms SignCenter.Slice.moment
#print axioms SignCenter.Slice.partner_margin
#print axioms SignCenter.Slice.product_balanced
#print axioms SignCenter.Cube.cube_center
#print axioms SignCenter.Cube.cube_margin
#print axioms SignCenter.Cube.center_and_margin
