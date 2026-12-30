import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer parity widths at unscaled prices

A numeral in the bit layout is a natural number. A price is a rational
number of probes. The arithmetic reduction uses a *single* CRT solution for
the total extra width, so it also identifies the last unattainable grid point.
-/

namespace StCrt
open Finset

section IntegerSplit

variable {a M x e r : ℕ}

/-- The congruence that makes the extra width integral. -/
theorem header_congruence (eq : x = a * e + M * r) : a * e ≡ x [MOD M] := by
  rw [eq]
  simpa using (dvd_mul_right M r).zero_modEq_nat.add_left (a * e)

/-- The least nonnegative CRT representative is the extra width times M.
The inequality on x forces the remaining multiple of a to be positive. -/
theorem split_grid (ha : 0 < a) (hM : 0 < M) (co : a.Coprime M)
    (hx : M * (a - 1) < x) :
    ∃ e r : ℕ, 0 < e ∧ r < a ∧ x = a * e + M * r := by
  let z := Nat.chineseRemainder co x 0
  obtain ⟨r, hr⟩ := Nat.modEq_zero_iff_dvd.mp z.property.2
  have hz : z.val < a * M := Nat.chineseRemainder_lt_mul co x 0 ha.ne' hM.ne'
  rw [hr, mul_comm a] at hz
  have hsmall := Nat.lt_of_mul_lt_mul_left hz
  have hlt : z.val < x := by
    rw [hr]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left M (by omega : r ≤ a - 1)) hx
  obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' hlt.le).mp z.property.1
  refine ⟨e, r, ?_, hsmall, by omega⟩
  by_contra! h
  rw [show e = 0 by omega, mul_zero] at he
  omega

/-- Maximality among all header counts that are affordable and satisfy the
congruence. A larger such count would cost at least one full period more. -/
theorem header_maximal (hM : 0 < M) (co : a.Coprime M)
    (hr : r < a) (eq : x = a * e + M * r)
    {f : ℕ} (hcost : a * f ≤ x) (hmod : a * f ≡ x [MOD M]) : f ≤ e := by
  have same : e ≡ f [MOD M] :=
    Nat.ModEq.cancel_left_of_coprime co.symm.gcd_eq_one
      ((header_congruence eq).trans hmod.symm)
  by_contra! h
  have hstep := Nat.mul_le_mul_left a (same.add_le_of_lt h)
  rw [mul_add, mul_comm a M] at hstep
  have := Nat.mul_lt_mul_of_pos_left hr hM
  omega

/-- Sharpness. The point immediately below the uniform solvability range
has no positive header even if the upper limit on r is removed. -/
theorem last_gap (ha : 0 < a) (hM : 0 < M) (co : a.Coprime M) (he : 0 < e) :
    M * (a - 1) ≠ a * e + M * r := by
  intro eq
  have hd : M ∣ a * e :=
    Nat.modEq_zero_iff_dvd.mp ((header_congruence eq).trans (dvd_mul_right M _).modEq_zero_nat)
  have hdiv : M ∣ e := co.symm.dvd_of_dvd_mul_left hd
  have hle := Nat.mul_le_mul_left a (Nat.le_of_dvd he hdiv)
  rw [mul_comm a M] at hle
  have hlt := Nat.mul_lt_mul_of_pos_left (show a - 1 < a by omega) hM
  exact hlt.not_le (hle.trans ((Nat.le_add_right _ _).trans_eq eq.symm))

end IntegerSplit

/-- Expected number of inspected headers with the final header inferred. -/
def U (M : ℕ) : ℚ := (M + 1 : ℚ) / 2 - 1 / M

/-- Price per unit of header width, before adding extra shares. -/
def W (M d : ℕ) : ℚ := U M + 2 * d

/-- The integer numerator on the M-grid, for a multiple of four. -/
def numerator (M d : ℕ) : ℕ := M * (M + 1) / 2 - 1 + 2 * d * M

section Numerator

variable {M : ℕ} (d : ℕ)

theorem numerator_factor {k : ℕ} (hk : 0 < k) :
    numerator (4 * k) d + 1 = 2 * k * (4 * k + 1 + 4 * d) := by
  have h : 1 ≤ 2 * k * (4 * k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold numerator
  rw [show 4 * k * (4 * k + 1) = 2 * (2 * k * (4 * k + 1)) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.add_right_comm,
    Nat.sub_add_cancel h]
  ring

/-- An explicit inverse. Writing M = 4k and T = M + 1 + 4d gives
a = 2kT - 1 and a² - 1 = M T (kT - 1). -/
theorem numerator_inverse (hM : 0 < M) (h4 : 4 ∣ M) :
    numerator M d * numerator M d ≡ 1 [MOD M] := by
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := by omega
  have h : (numerator (4 * k) d : ℤ) + 1 = 2 * k * (4 * k + 1 + 4 * d) := by
    exact_mod_cast numerator_factor d hk
  apply Nat.ModEq.symm
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨(4 * k + 1 + 4 * (d : ℤ)) * (k * (4 * k + 1 + 4 * d) - 1), ?_⟩
  rw [Nat.cast_mul, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, eq_sub_of_add_eq h]
  ring

theorem numerator_coprime (hM : 0 < M) (h4 : 4 ∣ M) :
    (numerator M d).Coprime M :=
  Nat.coprime_of_mul_modEq_one _ (numerator_inverse d hM h4)

theorem numerator_eq (hM : 0 < M) (h4 : 4 ∣ M) :
    (numerator M d : ℚ) = M * W M d := by
  obtain ⟨k, rfl⟩ := h4
  have hk : 0 < k := by omega
  have h : (numerator (4 * k) d : ℚ) + 1 = 2 * k * (4 * k + 1 + 4 * d) := by
    exact_mod_cast numerator_factor d hk
  unfold W U
  rw [eq_sub_of_add_eq h]
  push_cast
  field_simp
  ring

theorem W_lower (hM : 2 ≤ M) : (M : ℚ) / 2 ≤ W M d := by
  have h : (2 : ℚ) ≤ M := by exact_mod_cast hM
  have hu : (1 : ℚ) / M ≤ 1 / 2 := (div_le_iff (by linarith : (0 : ℚ) < M)).mpr (by linarith)
  unfold W U
  linarith [Nat.cast_nonneg (α := ℚ) d]

theorem W_pos (hM : 2 ≤ M) : 0 < W M d := by
  have h : (2 : ℚ) ≤ M := by exact_mod_cast hM
  linarith [W_lower d hM]

end Numerator

section Search

/-- A permutation sends each slot to its zero-based rank. Averaging any
rank-only cost over all permutations gives the uniform rank average, for
each fixed mark. -/
theorem uniform_rank {M : ℕ} (mark : Fin M) (f : ℕ → ℚ) :
    (∑ σ : Equiv.Perm (Fin M), f (σ mark).val) / Fintype.card (Equiv.Perm (Fin M)) =
      (∑ i ∈ range M, f i) / M := by
  let F (i : Fin M) := ∑ σ : Equiv.Perm (Fin M), f (σ i).val
  have hsame (i : Fin M) : F mark = F i := by
    apply Fintype.sum_equiv (Equiv.equivCongr (Equiv.swap mark i) (Equiv.refl (Fin M)))
    intro σ
    change f (σ mark).val = f (σ (Equiv.swap mark i i)).val
    rw [Equiv.swap_apply_right]
  have hc : (Fintype.card (Equiv.Perm (Fin M)) : ℚ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hm : (M : ℚ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt mark.isLt)).ne'
  apply (div_eq_div_iff hc hm).mpr
  calc
    F mark * (M : ℚ) = ∑ _i : Fin M, F mark := by simp [nsmul_eq_mul, mul_comm]
    _ = ∑ i : Fin M, F i := sum_congr rfl fun i _ => hsame i
    _ = ∑ σ : Equiv.Perm (Fin M), ∑ i : Fin M, f (σ i).val := sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin M), ∑ i ∈ range M, f i := by
      refine sum_congr rfl fun σ _ => ?_
      exact (Equiv.sum_comp σ (fun i => f i.val)).trans (Fin.sum_univ_eq_sum_range f M)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- The last slot requires no header inspection. -/
def headers (M i : ℕ) : ℕ := min (i + 1) (M - 1)

private theorem triangular (n : ℕ) :
    (∑ i ∈ range n, ((i : ℚ) + 1)) = n * (n + 1 : ℚ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem mean_headers {M : ℕ} (hM : 0 < M) :
    (∑ i ∈ range M, (headers M i : ℚ)) / M = U M := by
  obtain _ | m := M
  · omega
  have h : (∑ i ∈ range m, (headers (m + 1) i : ℚ)) = m * (m + 1 : ℚ) / 2 := by
    refine Eq.trans (sum_congr rfl ?_) (triangular m)
    intro i hi
    have hi' := mem_range.mp hi
    simp [headers, min_eq_left (show i + 1 ≤ m by omega)]
  rw [sum_range_succ, h, show headers (m + 1) m = m by simp [headers], U]
  push_cast
  field_simp
  ring

/-- Each data parity has twice the header width, plus all the extra shares
on the first parity. No width depends on the marked slot. -/
def width (e r i : ℕ) : ℕ := 2 * e + if i = 0 then r else 0

def reserve (e r : ℕ) (seen : Finset ℕ) : ℕ := ∑ i ∈ seen, width e r i

theorem total_data {d : ℕ} (hd : 0 < d) (e r : ℕ) :
    reserve e r (range d) = 2 * d * e + r := by
  simp [reserve, width, sum_add_distrib, hd]
  ring

/-- Physical probe count for a complete read, at rank i. -/
def probes (M d e r i : ℕ) : ℕ := headers M i * e + reserve e r (range d)

/-- Expected complete bill in bit probes for each placement of the mark. -/
def bill {M : ℕ} (mark : Fin M) (d e r : ℕ) : ℚ :=
  (∑ σ : Equiv.Perm (Fin M), (probes M d e r (σ mark).val : ℚ)) /
    Fintype.card (Equiv.Perm (Fin M))

theorem bill_eq {M d : ℕ} (mark : Fin M) (hd : 0 < d) (e r : ℕ) :
    bill mark d e r = e * W M d + r := by
  have hM : 0 < M := (Nat.zero_le _).trans_lt mark.isLt
  have h : (M : ℚ) ≠ 0 := by positivity
  rw [bill, uniform_rank mark (fun i => (probes M d e r i : ℚ))]
  simp only [probes, total_data hd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
  rw [W, ← mean_headers hM]
  field_simp
  ring

end Search

section Unscaled

variable {M d e r : ℕ} {q B δ : ℚ}

/-- M q = x is the *input* grid condition. The result is in probes,
without any scale factor. -/
theorem unscaled_split (hM : 2 ≤ M) (h4 : 4 ∣ M) {x : ℕ}
    (grid : (x : ℚ) = M * q) (hq : M * W M d - 1 < q) :
    ∃ e r : ℕ, 0 < e ∧ (r : ℚ) < M * W M d ∧
      q = e * W M d + r ∧ numerator M d * e ≡ x [MOD M] ∧
      (∀ f : ℕ, (f : ℚ) * W M d ≤ q →
        numerator M d * f ≡ x [MOD M] → f ≤ e) := by
  have hp : 0 < M := by omega
  have hm : (0 : ℚ) < M := by positivity
  have ha := numerator_eq d hp h4
  have hap : 0 < numerator M d :=
    Nat.cast_pos (α := ℚ) |>.mp (ha.symm ▸ mul_pos hm (W_pos d hM))
  have hbound : M * (numerator M d - 1) < x := by
    have h : (M : ℚ) * ↑(numerator M d - 1) < x := by
      rw [Nat.cast_sub hap, Nat.cast_one, ha, grid]
      exact mul_lt_mul_of_pos_left hq hm
    exact_mod_cast h
  have co := numerator_coprime d hp h4
  obtain ⟨e, r, he, hr, eq⟩ := split_grid hap hp co hbound
  refine ⟨e, r, he, ?_, ?_, header_congruence eq, ?_⟩
  · rw [← ha]
    exact_mod_cast hr
  · apply mul_left_cancel₀ hm.ne'
    rw [← grid, eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ha]
    ring
  · intro f hf hmod
    apply header_maximal hp co hr eq _ hmod
    have h : (numerator M d : ℚ) * f ≤ x := by
      rw [ha, grid, mul_assoc, mul_comm (W M d)]
      exact mul_le_mul_of_nonneg_left hf hm.le
    exact_mod_cast h

/-- The precise bound before allocating the two halves of the slack. -/
theorem data_estimate {n : ℕ} (hM : 2 ≤ M) (hd : 0 < d)
    (eq : q = e * W M d + r) (hr : (r : ℚ) < M * W M d) (hq : q ≤ B * n) :
    (reserve e r (range d) : ℚ) < (2 * d * B / W M d) * n + M * W M d := by
  have hw := W_pos d hM
  have he : (e : ℚ) ≤ B * n / W M d := by
    apply (le_div_iff hw).mpr
    linarith [Nat.cast_nonneg (α := ℚ) r]
  rw [total_data hd]
  push_cast
  apply add_lt_add_of_le_of_lt _ hr
  calc
    2 * (d : ℚ) * e ≤ 2 * d * (B * n / W M d) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- All shares for one cell, including data at unmarked slots. -/
def cellBits (M d e r : ℕ) : ℕ := M * (e + reserve e r (range d))

theorem cellBits_le (hM : 2 ≤ M) (hd : 0 < d) (eq : q = e * W M d + r) :
    (cellBits M d e r : ℚ) ≤ M * q := by
  have hu : (1 : ℚ) ≤ U M := by
    have h : (2 : ℚ) ≤ M := by exact_mod_cast hM
    have := W_lower 0 hM
    simp only [W, Nat.cast_zero, mul_zero, add_zero] at this
    linarith
  rw [cellBits, total_data hd, eq, W]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℚ) e)]

/-- The data budget is a bound on the loss from one incomplete cell. -/
structure Allocation (M d : ℕ) (q budget : ℚ) (e r : ℕ) : Prop where
  positive : 0 < e
  remainder : (r : ℚ) < M * W M d
  price : q = e * W M d + r
  full : ∀ mark : Fin M, bill mark d e r = q
  data : (reserve e r (range d) : ℚ) ≤ budget
  storage : (cellBits M d e r : ℚ) ≤ M * q

theorem allocate {n x : ℕ} (hM : 2 ≤ M) (h4 : 4 ∣ M) (hd : 0 < d)
    (grid : (x : ℚ) = M * q) (lo : M * W M d - 1 < q) (hi : q ≤ B * n)
    (ratio : 2 * d * B / W M d ≤ δ / 2) (period : M * W M d ≤ δ * n / 2) :
    ∃ e r, Allocation M d q (δ * n) e r := by
  obtain ⟨e, r, he, hr, eq, _⟩ := unscaled_split hM h4 grid lo
  refine ⟨e, r, he, hr, eq, fun mark => (bill_eq mark hd e r).trans eq.symm,
    ?_, cellBits_le hM hd eq⟩
  apply (data_estimate hM hd eq hr hi).le.trans
  linarith [mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg (α := ℚ) n)]

end Unscaled

section Uniform

variable {M D d : ℕ} {m B δ : ℚ}

/-- Choose the common number of slots before seeing the scale n. -/
theorem choose_slots (d : ℕ) (B : ℚ) (hD : 0 < D) (hδ : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ 4 ∣ M ∧ D ∣ M ∧ 2 * d * B / W M d ≤ δ / 2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (8 * d * B / δ))
  let M := 4 * D * k
  have hkM : k ≤ M := Nat.le_mul_of_pos_left k (by positivity)
  have hkM' : (k : ℚ) ≤ M := by exact_mod_cast hkM
  have hM : 2 ≤ M := by
    have := (le_max_left _ _).trans (hk.le.trans hkM')
    exact_mod_cast this
  refine ⟨M, hM, dvd_mul_of_dvd_left (Nat.dvd_mul_right 4 D) k,
    dvd_mul_of_dvd_left (Nat.dvd_mul_left D 4) k, ?_⟩
  have h := (div_le_iff hδ).mp ((le_max_right _ _).trans (hk.le.trans hkM'))
  apply (div_le_iff (W_pos d hM)).mpr
  linarith [mul_le_mul_of_nonneg_left (W_lower d hM) hδ.le]

/-- A scale threshold independent of the individual prices. -/
theorem choose_scale (M d : ℕ) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      M * W M d ≤ m * n ∧ M * W M d ≤ δ * n / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (M * W M d / m) (2 * M * W M d / δ)))
  have h1 := (le_max_left _ _).trans hN.le
  refine ⟨N, by exact_mod_cast h1, ?_⟩
  intro n hn
  have h := (le_max_right _ _).trans (hN.le.trans (Nat.cast_le.mpr hn))
  have low := (div_le_iff hm).mp ((le_max_left _ _).trans h)
  have high := (div_le_iff hδ).mp ((le_max_right _ _).trans h)
  constructor <;> linarith

/-- A single M and threshold work for every grid price between the two
linear envelopes, even for non-affine price schedules. -/
theorem uniform_prices (B : ℚ) (hd : 0 < d) (hD : 0 < D) (hm : 0 < m) (hδ : 0 < δ) :
    ∃ M N : ℕ, 2 ≤ M ∧ 4 ∣ M ∧ D ∣ M ∧ 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ q : ℚ, m * n ≤ q → q ≤ B * n →
        (∃ x : ℕ, (x : ℚ) = M * q) → ∃ e r, Allocation M d q (δ * n) e r := by
  obtain ⟨M, hM, h4, hDM, ratio⟩ := choose_slots d B hD hδ
  obtain ⟨N, hN, hscale⟩ := choose_scale M d hm hδ
  refine ⟨M, N, hM, h4, hDM, hN, ?_⟩
  rintro n hn q lo hi ⟨x, hx⟩
  obtain ⟨hlo, period⟩ := hscale n hn
  exact allocate hM h4 hd hx (by linarith) hi ratio period

theorem clear_denominator {v : ℚ} (hv : 0 ≤ v) (hden : v.den ∣ M) :
    ∃ x : ℕ, (x : ℚ) = M * v := by
  obtain ⟨k, rfl⟩ := hden
  have h : (v.num : ℚ) = v.den * v := by
    have hn : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
    exact (mul_div_cancel₀ (v.num : ℚ) hn).symm.trans
      (congrArg (fun w : ℚ => (v.den : ℚ) * w) v.num_div_den)
  have hnum : 0 ≤ v.num := by
    have : (0 : ℚ) ≤ v.num := h.symm ▸ mul_nonneg (Nat.cast_nonneg _) hv
    exact_mod_cast this
  refine ⟨v.num.toNat * k, ?_⟩
  rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hnum, h, Nat.cast_mul]
  ring

theorem affine_grid {v c : ℚ} (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hvM : v.den ∣ M) (hcM : c.den ∣ M) (n : ℕ) :
    ∃ x : ℕ, (x : ℚ) = M * (c + n * v) := by
  obtain ⟨y, hy⟩ := clear_denominator hv hvM
  obtain ⟨z, hz⟩ := clear_denominator hc hcM
  refine ⟨z + n * y, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, hy, hz]
  ring

end Uniform

/-- Finite menus of rational affine prices, including c = 0 for pure
integer scaling. The denominator, slot count and storage coefficient are
uniform in n and the menu index. The same statement applies to a disjoint
union of menus. -/
theorem affine_menu {ι : Type*} {d : ℕ} {δ : ℚ} {s : Finset ι} (hs : s.Nonempty)
    (hd : 0 < d) (hδ : 0 < δ) (c v : ι → ℚ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hv : ∀ i ∈ s, 0 < v i) :
    ∃ (M N : ℕ) (C : ℚ), 2 ≤ M ∧ 4 ∣ M ∧ 1 ≤ N ∧ 0 < C ∧
      (∀ i ∈ s, (c i).den ∣ M ∧ (v i).den ∣ M) ∧
      ∀ n : ℕ, N ≤ n → ∀ i ∈ s, ∃ e r : ℕ,
        Allocation M d (c i + n * v i) (δ * n) e r ∧
        (cellBits M d e r : ℚ) ≤ C * n := by
  let D := ∏ i ∈ s, (c i).den * (v i).den
  have hD : 0 < D := Nat.pos_of_ne_zero <| prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (c i).den_nz (v i).den_nz
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image v hs
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun i => c i + v i) hs
  let B := c k + v k
  have hB : 0 < B := add_pos_of_nonneg_of_pos (hc k hk) (hv k hk)
  obtain ⟨M, N, hM, h4, hDM, hN, hall⟩ := uniform_prices B hd hD (hv j hj) hδ
  have hden (i : ι) (hi : i ∈ s) : (c i).den ∣ M ∧ (v i).den ∣ M := by
    have h : (c i).den * (v i).den ∣ M :=
      (dvd_prod_of_mem (fun t => (c t).den * (v t).den) hi).trans hDM
    exact ⟨(Nat.dvd_mul_right _ _).trans h, (Nat.dvd_mul_left _ _).trans h⟩
  refine ⟨M, N, M * B, hM, h4, hN, by positivity, hden, ?_⟩
  intro n hn i hi
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hN.trans hn
  have lo : v j * n ≤ c i + n * v i := by
    linarith [mul_le_mul_of_nonneg_right (hmin i hi) (Nat.cast_nonneg (α := ℚ) n), hc i hi]
  have hiq : c i + n * v i ≤ B * n := by
    have h : c i + v i ≤ B := hmax i hi
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) n),
      mul_le_mul_of_nonneg_left h1 (hc i hi)]
  obtain ⟨hcM, hvM⟩ := hden i hi
  obtain ⟨e, r, a⟩ :=
    hall n hn _ lo hiq (affine_grid (hv i hi).le (hc i hi) hvM hcM n)
  refine ⟨e, r, a, a.storage.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hiq (by positivity)

section Reservation

/-- Once the last candidate is known there is no further search cost. -/
theorem search_done : U 1 = 0 := by norm_num [U]

/-- At j+1 uniform candidates there are j misses and one hit. -/
theorem search_step {j : ℕ} (hj : 0 < j) (e : ℕ) :
    e * U (j + 1) = e + (j : ℚ) / (j + 1) * (e * U j) := by
  unfold U
  push_cast
  field_simp
  ring

/-- At the first completed data parity of a fresh candidate, reserve its
entire width on a hit. The misses alone pay the expected search decrement.
Multiplication by the miss probability is explicit. -/
theorem blind_step {j : ℕ} (hj : 0 < j) (e r i : ℕ) :
    e * U (j + 1) + (width e r i : ℚ) / (j + 1 : ℚ) ≤
      width e r i + (j : ℚ) / (j + 1) * (e * U j) := by
  have hj' : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have hw : (2 : ℚ) * e ≤ width e r i := by
    exact_mod_cast (Nat.le_add_right (2 * e) (if i = 0 then r else 0))
  rw [search_step hj]
  have h : (width e r i : ℚ) / (j + 1 : ℚ) ≤ (width e r i : ℚ) / 2 := by
    apply (div_le_iff (by positivity : 0 < (j : ℚ) + 1)).mpr
    linarith [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (α := ℚ) (width e r i))]
  linarith

/-- Search potential at opening plus reservations of distinct completed
marked parities. This charge need not be paid on each outcome separately. -/
def charge (M e r : ℕ) (seen : Finset ℕ) : ℚ :=
  e * U M + reserve e r seen

variable {d M e r : ℕ} {q b : ℚ}

theorem reservation_gap (hd : 0 < d) (a : Allocation M d q b e r)
    {seen : Finset ℕ} (hs : seen ⊆ range d) :
    q - charge M e r seen =
      ((reserve e r (range d) - reserve e r seen : ℕ) : ℚ) ∧
    0 ≤ q - charge M e r seen ∧
    q - charge M e r seen ≤ if seen ≠ range d then b else 0 := by
  have hle : reserve e r seen ≤ reserve e r (range d) := sum_le_sum_of_subset hs
  have eq : q - charge M e r seen = ((reserve e r (range d) - reserve e r seen : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle, a.price, charge, W, total_data hd]
    push_cast
    ring
  refine ⟨eq, eq.symm ▸ Nat.cast_nonneg _, ?_⟩
  rw [eq]
  split
  · exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans a.data
  · rename_i h
    rw [not_ne_iff.mp h, Nat.sub_self, Nat.cast_zero]

variable {ι : Type*}

/-- A path is indexed by its set of distinct opened cells. -/
def incomplete (s : Finset ι) (d : ℕ) (seen : ι → Finset ℕ) : Finset ι :=
  s.filter fun i => seen i ≠ range d

def indicatorJ (s : Finset ι) (d : ℕ) (seen : ι → Finset ℕ) : ℕ :=
  if s.card = 1 ∧ 0 < (incomplete s d seen).card then 1 else 0

theorem incomplete_count (s : Finset ι) (d : ℕ) (seen : ι → Finset ℕ) :
    (incomplete s d seen).card ≤ indicatorJ s d seen + 2 * (s.card - 1) := by
  have h : (incomplete s d seen).card ≤ s.card := card_le_card (filter_subset _ _)
  unfold indicatorJ
  split <;> omega

/-- The aggregate inequality is pathwise for the *charges*. It has no
probabilistic hypothesis and includes the empty path. -/
theorem pathwise {κ ζ : ℚ} (s : Finset ι) (hd : 0 < d) (hb : 0 ≤ b)
    (hk : 2 * b ≤ κ) (hz : b ≤ ζ)
    (q : ι → ℚ) (e r : ι → ℕ) (seen : ι → Finset ℕ)
    (alloc : ∀ i ∈ s, Allocation M d (q i) b (e i) (r i))
    (valid : ∀ i ∈ s, seen i ⊆ range d) :
    (∑ i ∈ s, q i) - κ * ↑(s.card - 1) - ζ * indicatorJ s d seen ≤
      ∑ i ∈ s, charge M (e i) (r i) (seen i) := by
  have gaps : (∑ i ∈ s, (q i - charge M (e i) (r i) (seen i))) ≤
      ∑ i ∈ s, if seen i ≠ range d then b else 0 :=
    sum_le_sum fun i hi => (reservation_gap hd (alloc i hi) (valid i hi)).2.2
  rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at gaps
  have cnt : ((incomplete s d seen).card : ℚ) ≤
      (indicatorJ s d seen : ℚ) + 2 * ↑(s.card - 1) := by
    exact_mod_cast incomplete_count s d seen
  have loss : ((incomplete s d seen).card : ℚ) * b ≤
      κ * ↑(s.card - 1) + ζ * indicatorJ s d seen := by
    linarith only [mul_le_mul_of_nonneg_right cnt hb,
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℚ) (s.card - 1)),
      mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℚ) (indicatorJ s d seen))]
  linarith only [gaps.trans loss]

end Reservation

section Obstructions

/-- The boundary in the rational statement is strict. Even an arbitrarily
large extra width cannot attain this price with a positive header. -/
theorem no_bill_at_gap {M d e : ℕ} (hM : 2 ≤ M) (h4 : 4 ∣ M)
    (hd : 0 < d) (he : 0 < e) (mark : Fin M) (r : ℕ) :
    bill mark d e r ≠ M * W M d - 1 := by
  intro h
  rw [bill_eq mark hd] at h
  have hp : 0 < M := by omega
  have ha := numerator_eq d hp h4
  have hap : 0 < numerator M d :=
    Nat.cast_pos (α := ℚ) |>.mp (ha.symm ▸ mul_pos (Nat.cast_pos.mpr hp) (W_pos d hM))
  apply last_gap (r := r) hap hp (numerator_coprime d hp h4) he
  have h' : (M : ℚ) * ↑(numerator M d - 1) = (numerator M d : ℚ) * e + M * r := by
    rw [Nat.cast_sub hap, Nat.cast_one, ha, ← h]
    ring
  exact_mod_cast h'

/-- Clearing a denominator of two is insufficient. For M = 4k+2, every
price n+1/2 fails, regardless of n, e and r. This is specific to this
layout and search protocol. -/
theorem even_slot_obstruction (k n e r : ℕ) {d : ℕ} (hd : 0 < d)
    (mark : Fin (4 * k + 2)) : bill mark d e r ≠ (n : ℚ) + 1 / 2 := by
  let M := 4 * k + 2
  let t := 4 * k ^ 2 + 5 * k + 1 + d * M
  have hW : (M : ℚ) * W M d = 2 * (t : ℚ) := by
    dsimp only [W, U, t, M]
    push_cast
    field_simp
    ring
  intro eq
  rw [bill_eq mark hd] at eq
  have h : (2 : ℚ) * (t * (e : ℚ) + (2 * k + 1) * (r : ℚ)) =
      2 * ((2 * k + 1) * (n : ℚ) + k) + 1 := by
    calc
      _ = (M : ℚ) * (e * W M d + r) := by
        rw [mul_add (M : ℚ), mul_comm (e : ℚ), ← mul_assoc, hW]
        dsimp only [M]
        push_cast
        ring
      _ = _ := by rw [eq]; dsimp only [M]; push_cast; ring
  have hnat : 2 * (t * e + (2 * k + 1) * r) = 2 * ((2 * k + 1) * n + k) + 1 := by
    exact_mod_cast h
  omega

end Obstructions

end StCrt

#print axioms StCrt.header_congruence
#print axioms StCrt.split_grid
#print axioms StCrt.header_maximal
#print axioms StCrt.last_gap
#print axioms StCrt.numerator_factor
#print axioms StCrt.numerator_inverse
#print axioms StCrt.numerator_coprime
#print axioms StCrt.numerator_eq
#print axioms StCrt.W_lower
#print axioms StCrt.W_pos
#print axioms StCrt.uniform_rank
#print axioms StCrt.mean_headers
#print axioms StCrt.total_data
#print axioms StCrt.bill_eq
#print axioms StCrt.unscaled_split
#print axioms StCrt.data_estimate
#print axioms StCrt.cellBits_le
#print axioms StCrt.allocate
#print axioms StCrt.choose_slots
#print axioms StCrt.choose_scale
#print axioms StCrt.uniform_prices
#print axioms StCrt.clear_denominator
#print axioms StCrt.affine_grid
#print axioms StCrt.affine_menu
#print axioms StCrt.search_done
#print axioms StCrt.search_step
#print axioms StCrt.blind_step
#print axioms StCrt.reservation_gap
#print axioms StCrt.incomplete_count
#print axioms StCrt.pathwise
#print axioms StCrt.no_bill_at_gap
#print axioms StCrt.even_slot_obstruction
