import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Signed second flips and a shared success tape

Finite laws for equations (10) and (14) of one-draw.md. All sums enumerate
outcomes. A signed factor changes the reported bit, never a sampling weight.
-/

set_option autoImplicit false

noncomputable section

namespace Zen.EpFlip

open Finset

/-- Mass function on a finite space. -/
def IsLaw {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

theorem IsLaw.bounds {A : Type*} [Fintype A] {p : A → ℝ} (hp : IsLaw p) (a : A) :
    0 ≤ p a ∧ p a ≤ 1 := by
  refine ⟨hp.1 a, ?_⟩
  exact (single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ a)).trans_eq hp.2

def sign (b : Bool) : ℝ := if b then 1 else -1

def coin (m : ℝ) (b : Bool) : ℝ := (1 + sign b * m) / 2

theorem coin_law {m : ℝ} (hm : -1 ≤ m ∧ m ≤ 1) : IsLaw (coin m) := by
  constructor
  · intro b
    cases b <;> simp [coin, sign] <;> linarith [hm.1, hm.2]
  · rw [Fintype.sum_bool]
    simp [coin, sign]
    ring

theorem coin_mean (m : ℝ) : ∑ b, coin m b * sign b = m := by
  rw [Fintype.sum_bool]
  simp [coin, sign]
  ring

/-- A binary law is determined by its sign mean. -/
theorem law_of_mean {p : Bool → ℝ} (hp : IsLaw p) {m : ℝ}
    (h : ∑ b, p b * sign b = m) : p = coin m := by
  have ht := hp.2
  simp only [Fintype.sum_bool] at ht h
  simp [sign] at h
  funext b
  cases b <;> simp [coin, sign] <;> linarith

def channel (r : ℝ) (x : Bool) : Bool → ℝ := coin (r * sign x)

theorem channel_flip (r : ℝ) (x : Bool) : channel r x (!x) = (1 - r) / 2 := by
  cases x <;> simp [channel, coin, sign] <;> ring

theorem channel_law {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (x : Bool) :
    IsLaw (channel r x) := by
  apply coin_law
  cases x <;> simp [sign] <;> constructor <;> linarith [hr.1, hr.2]

def toggle (y z : Bool) : ℝ := if y = z then 1 else -1

theorem cancel_bit (r : ℝ) (x z : Bool) :
    ∑ y, channel r x y * channel r y z * toggle y z = if x = z then r else 0 := by
  cases x <;> cases z <;> simp [Fintype.sum_bool, channel, coin, sign, toggle] <;> ring

section Words

variable {I : Type*} [Fintype I]

abbrev Word (I : Type*) := I → Bool

/-- Independent observations, also used for the fresh second flips. -/
def noise (ρ : I → ℝ) (x y : Word I) : ℝ := ∏ i, channel (ρ i) (x i) (y i)

def parity (y z : Word I) : ℝ := ∏ i, toggle (y i) (z i)

theorem parity_count (y z : Word I) :
    parity y z = (-1 : ℝ) ^ (univ.filter (fun i => y i ≠ z i)).card := by
  rw [← prod_const, prod_filter]
  simp [parity, toggle, ite_not]

variable [DecidableEq I]

theorem noise_law {ρ : I → ℝ} (hr : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (x : Word I) :
    IsLaw (noise ρ x) := by
  constructor
  · intro y
    exact prod_nonneg fun i _ => (channel_law (hr i) (x i)).1 (y i)
  · change ∑ y : I → Bool, ∏ i, channel (ρ i) (x i) (y i) = 1
    rw [← Fintype.prod_sum (fun i b => channel (ρ i) (x i) b)]
    exact Fintype.prod_eq_one _ fun i => (channel_law (hr i) (x i)).2

/-- For fixed source and destination sum over *every* intermediate word. -/
theorem cancel_word (ρ : I → ℝ) (x z : Word I) :
    ∑ y, noise ρ x y * noise ρ y z * parity y z =
      if x = z then ∏ i, ρ i else 0 := by
  unfold noise parity
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b =>
    channel (ρ i) (x i) b * channel (ρ i) b (z i) * toggle b (z i))]
  simp only [cancel_bit]
  split
  · next h => simp [h]
  · next h =>
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := not_forall.mp (mt funext h)
      exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Algebraic form of (10). The table can contain arbitrary real entries. -/
theorem signed_action (ρ : I → ℝ) (x : Word I) (H : Word I → ℝ) :
    (∑ y, ∑ z, noise ρ x y * noise ρ y z * parity y z * H z) =
      (∏ i, ρ i) * H x := by
  rw [sum_comm]
  simp only [← sum_mul, cancel_word, ite_mul, zero_mul]
  simp

/-- The means determine the entire first observation law under independence. -/
theorem noise_of_means {ρ : I → ℝ} {x : Word I} {p : I → Bool → ℝ}
    (hp : ∀ i, IsLaw (p i)) (hm : ∀ i, ∑ b, p i b * sign b = ρ i * sign (x i))
    (y : Word I) : (∏ i, p i (y i)) = noise ρ x y := by
  exact prod_congr rfl fun i _ => congrFun (law_of_mean (hp i) (hm i)) (y i)

/-- First observe y, then independently flip coordinates of y to obtain z. -/
def paths (ρ : I → ℝ) (x : Word I) (p : Word I × Word I) : ℝ :=
  noise ρ x p.1 * noise ρ p.1 p.2

theorem paths_law {ρ : I → ℝ} (hr : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (x : Word I) :
    IsLaw (paths ρ x) := by
  constructor
  · exact fun p => mul_nonneg ((noise_law hr x).1 p.1) ((noise_law hr p.1).1 p.2)
  · rw [Fintype.sum_prod_type]
    have hn : ∀ y : Word I, ∑ z, noise ρ y z = 1 := fun y => (noise_law hr y).2
    simp only [paths, ← mul_sum, hn, mul_one]

/-- Apply one negation per second flip. -/
def emit (y z : Word I) (b : Bool) : Bool := if parity y z = 1 then b else !b

theorem emit_mass (y z : Word I) (m : ℝ) (b : Bool) :
    (∑ c, if emit y z c = b then coin m c else 0) = coin (parity y z * m) b := by
  have hp : parity y z = 1 ∨ parity y z = -1 := by
    rw [parity_count]
    exact neg_one_pow_eq_or ℝ _
  rcases hp with h | h <;> cases b <;> simp [Fintype.sum_bool, emit, h, coin, sign]

/-- Averaging sign laws averages their means. -/
theorem mix_coin {A : Type*} [Fintype A] {p : A → ℝ} (hp : IsLaw p) (m : A → ℝ)
    (b : Bool) : (∑ a, p a * coin (m a) b) = coin (∑ a, p a * m a) b := by
  simp only [coin, ← mul_div_assoc, ← sum_div, mul_add, mul_one, sum_add_distrib, hp.2]
  rw [mul_sum]
  congr 2
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

/-- Enumerate the actual two sampled words and the bit drawn from H at the second word. -/
def answer (ρ : I → ℝ) (x : Word I) (H : Word I → ℝ) (b : Bool) : ℝ :=
  ∑ p, paths ρ x p * ∑ c, if emit p.1 p.2 c = b then coin (H p.2) c else 0

theorem answer_eq {ρ : I → ℝ} (hr : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (x : Word I) (H : Word I → ℝ) (b : Bool) :
    answer ρ x H b = coin ((∏ i, ρ i) * H x) b := by
  unfold answer
  simp only [emit_mass]
  rw [mix_coin (paths_law hr x) (fun p => parity p.1 p.2 * H p.2)]
  rw [Fintype.sum_prod_type]
  simp only [paths, ← mul_assoc, signed_action]

theorem scale_bounds {ρ : I → ℝ} (hr : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    0 ≤ ∏ i, ρ i ∧ ∏ i, ρ i ≤ 1 :=
  ⟨prod_nonneg fun i _ => (hr i).1, prod_le_one (fun i _ => (hr i).1) fun i _ => (hr i).2⟩

/-- Equation (10), including feasibility of every table coin and the final law. -/
theorem realizes {ρ : I → ℝ} (hr : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (x : Word I) {H : Word I → ℝ} (hH : ∀ z, -1 ≤ H z ∧ H z ≤ 1) :
    (∀ z, IsLaw (coin (H z))) ∧ IsLaw (answer ρ x H) ∧
      ∑ b, answer ρ x H b * sign b = (∏ i, ρ i) * H x := by
  have he : answer ρ x H = coin ((∏ i, ρ i) * H x) := funext (answer_eq hr x H)
  rw [he]
  refine ⟨fun z => coin_law (hH z), coin_law ?_, coin_mean _⟩
  obtain ⟨hn, hu⟩ := scale_bounds hr
  constructor
  · have h := mul_le_mul_of_nonneg_left (hH x).1 hn
    linarith
  · exact (mul_le_mul_of_nonneg_left (hH x).2 hn).trans (by simpa using hu)

end Words

section Tapes

variable {A Ω : Type*} [Fintype Ω]

/-- Uniform mass of a tape event. -/
def mass (s : Finset Ω) : ℝ := (s.card : ℝ) / Fintype.card Ω

variable [Nonempty Ω]

theorem total_pos (Ω : Type*) [Fintype Ω] [Nonempty Ω] : 0 < (Fintype.card Ω : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem mass_bounds (s : Finset Ω) : 0 ≤ mass s ∧ mass s ≤ 1 := by
  unfold mass
  refine ⟨div_nonneg (Nat.cast_nonneg _) (total_pos Ω).le, ?_⟩
  rw [div_le_iff (total_pos Ω), one_mul]
  exact_mod_cast card_le_univ s

theorem half_iff (s : Finset Ω) :
    1 / 2 ≤ mass s ↔ Fintype.card Ω ≤ s.card + s.card := by
  unfold mass
  rw [le_div_iff (total_pos Ω)]
  have h : (1 : ℝ) / 2 * Fintype.card Ω ≤ s.card ↔
      (Fintype.card Ω : ℝ) ≤ s.card + (s.card : ℝ) := by
    constructor <;> intro <;> linarith
  rw [h]
  exact_mod_cast Iff.rfl

/-- A single table, chosen for all words before the experiment starts. -/
theorem cut_half (S : A → Finset Ω) (he : Even (Fintype.card Ω))
    (hs : ∀ x, 1 / 2 ≤ mass (S x)) :
    ∃ T : A → Finset Ω, ∀ x, T x ⊆ S x ∧ mass (T x) = 1 / 2 := by
  obtain ⟨n, hn⟩ := he
  have hc : ∀ x, ∃ t ⊆ S x, t.card = n := by
    intro x
    have h := (half_iff _).mp (hs x)
    rw [hn] at h
    exact exists_subset_card_eq (by omega)
  let T (x : A) := Classical.choose (hc x)
  have ht (x : A) : T x ⊆ S x ∧ (T x).card = n := Classical.choose_spec (hc x)
  refine ⟨T, fun x => ⟨(ht x).1, ?_⟩⟩
  unfold mass
  rw [div_eq_iff (total_pos Ω).ne', (ht x).2, hn, Nat.cast_add]
  ring

/-- Exact obstruction on the original uniform tape, when there is at least one word. -/
theorem cut_half_iff [Nonempty A] (S : A → Finset Ω) :
    (∃ T : A → Finset Ω, ∀ x, T x ⊆ S x ∧ mass (T x) = 1 / 2) ↔
      Even (Fintype.card Ω) ∧ ∀ x, 1 / 2 ≤ mass (S x) := by
  constructor
  · rintro ⟨T, ht⟩
    constructor
    · obtain ⟨x⟩ := ‹Nonempty A›
      have h := (ht x).2
      rw [mass, div_eq_iff (total_pos Ω).ne'] at h
      refine ⟨(T x).card, ?_⟩
      have he : (Fintype.card Ω : ℝ) = (T x).card + ((T x).card : ℝ) := by linarith
      exact_mod_cast he
    · intro x
      rw [← (ht x).2]
      apply div_le_div_of_nonneg_right _ (total_pos Ω).le
      exact_mod_cast card_le_card (ht x).1
  · exact fun h => cut_half S h.1 h.2

/-- The extra fair bit does not affect the baseline event. -/
def pad (S : A → Finset Ω) (x : A) : Finset (Ω × Bool) :=
  S x ×ˢ univ

theorem pad_even (Ω : Type*) [Fintype Ω] : Even (Fintype.card (Ω × Bool)) := by
  refine ⟨Fintype.card Ω, ?_⟩
  simp [Fintype.card_prod, mul_two]

theorem pad_mass (S : A → Finset Ω) (x : A) : mass (pad S x) = mass (S x) := by
  simp only [mass, pad, card_product, card_univ, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)

variable [DecidableEq Ω]

/-- Column ω of the selection table, evaluated at a hypothetical word z. -/
def mark (T : A → Finset Ω) (ω : Ω) (z : A) : ℝ := if ω ∈ T z then 1 else 0

theorem mark_bounds (T : A → Finset Ω) (ω : Ω) (z : A) :
    -1 ≤ mark T ω z ∧ mark T ω z ≤ 1 := by
  unfold mark
  split <;> norm_num

theorem sum_marks (T : A → Finset Ω) (s : Finset Ω) (x : A) :
    ∑ ω ∈ s, mark T ω x = ((s ∩ T x).card : ℝ) := by
  unfold mark
  rw [← sum_filter]
  have h : s.filter (fun ω => ω ∈ T x) = s ∩ T x := by
    ext ω
    simp
  simp [h]

/-- A prefix uses a subset of the trials in (11). Failure events may overlap
arbitrarily on the common uniform tape. Apply separately at each word. -/
theorem success_from_caps {J : Type*} [Fintype J] (s : Finset J) (fail : J → Finset Ω)
    {c : J → ℝ} {k : ℕ} (hk : 0 < k) (hf : ∀ j, mass (fail j) ≤ c j)
    (hc : ∑ j, c j ≤ (1 / 2 : ℝ) ^ (8 * k)) :
    1 / 2 ≤ mass (s.biUnion fail)ᶜ := by
  have hu : mass (s.biUnion fail) ≤ 1 / 2 := by
    calc
      mass (s.biUnion fail) ≤ ∑ j ∈ s, mass (fail j) := by
        unfold mass
        rw [← sum_div, ← Nat.cast_sum]
        apply div_le_div_of_nonneg_right _ (total_pos Ω).le
        exact_mod_cast card_biUnion_le (s := s) (t := fail)
      _ ≤ ∑ j ∈ s, c j := sum_le_sum fun j _ => hf j
      _ ≤ ∑ j, c j := sum_le_sum_of_subset_of_nonneg (subset_univ s)
        fun j _ _ => (mass_bounds (fail j)).1.trans (hf j)
      _ ≤ (1 / 2 : ℝ) ^ (8 * k) := hc
      _ ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hsum : mass (s.biUnion fail) + mass (s.biUnion fail)ᶜ = 1 := by
    unfold mass
    rw [← add_div, ← Nat.cast_add, card_add_card_compl, div_self (total_pos Ω).ne']
  linarith

end Tapes

section Delivery

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

/-- Uniform tape, restricted to baseline success. The very same tape indexes H.
Failure contributes zero and the denominator is the size of the full space. -/
def deliver (ρ : I → ℝ) (S T : Word I → Finset Ω) (x : Word I) (σ : Bool) : ℝ :=
  (∑ ω ∈ S x, answer ρ x (mark T ω) σ) / Fintype.card Ω

theorem deliver_eq {ρ : I → ℝ} (hr : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (S T : Word I → Finset Ω) (x : Word I) (σ : Bool) :
    deliver ρ S T x σ =
      (mass (S x) + sign σ * ((∏ i, ρ i) * mass (S x ∩ T x))) / 2 := by
  unfold deliver
  simp only [answer_eq hr, coin, ← sum_div, sum_add_distrib, ← mul_sum, sum_marks]
  rw [sum_const, nsmul_eq_mul, mul_one]
  unfold mass
  ring

variable [Nonempty Ω]

/-- The output gate can only discard successful runs. -/
theorem deliver_bounds {ρ : I → ℝ} (hr : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (S T : Word I → Finset Ω) (x : Word I) (σ : Bool) :
    0 ≤ deliver ρ S T x σ ∧ deliver ρ S T x σ ≤ mass (S x) ∧ mass (S x) ≤ 1 := by
  have h (ω : Ω) := (realizes hr x (mark_bounds T ω)).2.1.bounds σ
  refine ⟨div_nonneg (sum_nonneg fun ω _ => (h ω).1) (total_pos Ω).le, ?_,
    (mass_bounds _).2⟩
  apply div_le_div_of_nonneg_right _ (total_pos Ω).le
  simpa using sum_le_sum (s := S x) (fun ω _ => (h ω).2)

/-- Equation (14) for a supplied half-table. -/
theorem prefix_eq {ρ : I → ℝ} (hr : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    {S T : Word I → Finset Ω} (ht : ∀ z, T z ⊆ S z ∧ mass (T z) = 1 / 2)
    (x : Word I) (σ : Bool) :
    deliver ρ S T x σ = (mass (S x) + sign σ * (1 / 2 * ∏ i, ρ i)) / 2 := by
  rw [deliver_eq hr, inter_eq_right.mpr (ht x).1, (ht x).2]
  ring

/-- One selection works for all inputs and both signs. The displayed value
is a feasible unconditional delivery probability bounded by baseline success. -/
theorem prefix_half {ρ : I → ℝ} (hr : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (S : Word I → Finset Ω) (he : Even (Fintype.card Ω))
    (hs : ∀ z, 1 / 2 ≤ mass (S z)) :
    ∃ T : Word I → Finset Ω, (∀ z, T z ⊆ S z ∧ mass (T z) = 1 / 2) ∧
      ∀ x σ, deliver ρ S T x σ = (mass (S x) + sign σ * (1 / 2 * ∏ i, ρ i)) / 2 ∧
        0 ≤ deliver ρ S T x σ ∧ deliver ρ S T x σ ≤ mass (S x) ∧ mass (S x) ≤ 1 := by
  obtain ⟨T, ht⟩ := cut_half S he hs
  exact ⟨T, ht, fun x σ => ⟨prefix_eq hr ht x σ, deliver_bounds hr S T x σ⟩⟩

/-- Control experiment. The baseline sees ω but the table is indexed by
an independent uniform tape v. -/
def redraw (ρ : I → ℝ) (S T : Word I → Finset Ω) (x : Word I) (σ : Bool) : ℝ :=
  (∑ _ω ∈ S x, (∑ v, answer ρ x (mark T v) σ) / Fintype.card Ω) / Fintype.card Ω

theorem redraw_gap {ρ : I → ℝ} (hr : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    {S T : Word I → Finset Ω} (ht : ∀ z, T z ⊆ S z ∧ mass (T z) = 1 / 2)
    (x : Word I) (σ : Bool) :
    deliver ρ S T x σ - redraw ρ S T x σ =
      sign σ * ((1 - mass (S x)) * (∏ i, ρ i) / 4) := by
  have hu : mass (univ : Finset Ω) = 1 := by
    rw [mass, card_univ, div_self (total_pos Ω).ne']
  have hf : redraw ρ S T x σ =
      mass (S x) * deliver ρ (fun _ => univ) T x σ := by
    unfold redraw mass deliver
    rw [sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
  rw [prefix_eq hr ht, hf, deliver_eq hr, univ_inter, (ht x).2, hu]
  ring

theorem redraw_strict {ρ : I → ℝ} (hr : ∀ i, 0 < ρ i ∧ ρ i ≤ 1)
    {S T : Word I → Finset Ω} (ht : ∀ z, T z ⊆ S z ∧ mass (T z) = 1 / 2)
    {x : Word I} (hx : mass (S x) < 1) :
    redraw ρ S T x true < deliver ρ S T x true := by
  have hp : 0 < ∏ i, ρ i := prod_pos fun i _ => (hr i).1
  rw [← sub_pos, redraw_gap (fun i => ⟨(hr i).1.le, (hr i).2⟩) ht]
  simp only [sign, if_true, one_mul]
  exact div_pos (mul_pos (sub_pos.mpr hx) hp) (by norm_num)

end Delivery

section Groups

variable {G : Type*} [Fintype G]

/-- Each group i contributes K i coordinates, including padding. -/
abbrev Coord (K : G → ℕ) := Σ i, Fin (K i)

theorem group_product (K : G → ℕ) (r : G → ℝ) :
    (∏ c : Coord K, r c.1) = ∏ i, r i ^ K i := by
  rw [← univ_sigma_univ, prod_sigma]
  simp

/-- Equation (9) in natural-exponent form. -/
def theta (u : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((2 : ℕ) ^ u - 1)

theorem theta_bounds (u : ℕ) : 0 < theta u ∧ theta u ≤ 1 :=
  ⟨pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _, pow_le_one _ (by norm_num) (by norm_num)⟩

def rates (K u : G → ℕ) (c : Coord K) : ℝ := theta (u c.1)

def bias (K u : G → ℕ) : ℝ := 1 / 2 * ∏ i, theta (u i) ^ K i

theorem bias_bounds (K u : G → ℕ) : 0 < bias K u ∧ bias K u ≤ 1 / 2 := by
  have hn (i : G) := pow_pos (theta_bounds (u i)).1 (K i)
  have hu (i : G) := pow_le_one (K i) (theta_bounds (u i)).1.le (theta_bounds (u i)).2
  refine ⟨mul_pos (by norm_num) (prod_pos fun i _ => hn i), ?_⟩
  exact mul_le_of_le_one_right (by norm_num) (prod_le_one (fun i _ => (hn i).le) fun i _ => hu i)

variable [DecidableEq G] {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- Equation (14) with the paper's rates, allowing arbitrary group sizes
and levels. Padding removes the even-cardinality premise. -/
theorem grouped_prefix (K u : G → ℕ) (S : Word (Coord K) → Finset Ω)
    (hs : ∀ z, 1 / 2 ≤ mass (S z)) :
    ∃ T : Word (Coord K) → Finset (Ω × Bool),
      (∀ z, T z ⊆ pad S z ∧ mass (T z) = 1 / 2) ∧
      ∀ x σ, deliver (rates K u) (pad S) T x σ =
          (mass (S x) + sign σ * bias K u) / 2 ∧
        0 ≤ deliver (rates K u) (pad S) T x σ ∧
        deliver (rates K u) (pad S) T x σ ≤ mass (S x) ∧ mass (S x) ≤ 1 := by
  have hr (c : Coord K) : 0 ≤ rates K u c ∧ rates K u c ≤ 1 :=
    ⟨(theta_bounds _).1.le, (theta_bounds _).2⟩
  have hs' (z) : 1 / 2 ≤ mass (pad S z) := by rw [pad_mass]; exact hs z
  obtain ⟨T, ht, h⟩ := prefix_half hr (pad S) (pad_even Ω) hs'
  refine ⟨T, ht, fun x σ => ?_⟩
  have hb : 1 / 2 * ∏ c, rates K u c = bias K u := by
    unfold bias
    rw [← group_product K (fun i => theta (u i))]
    rfl
  simpa only [hb, pad_mass] using h x σ

end Groups

end Zen.EpFlip

#print axioms Zen.EpFlip.noise_of_means
#print axioms Zen.EpFlip.cancel_word
#print axioms Zen.EpFlip.signed_action
#print axioms Zen.EpFlip.paths_law
#print axioms Zen.EpFlip.realizes
#print axioms Zen.EpFlip.success_from_caps
#print axioms Zen.EpFlip.cut_half
#print axioms Zen.EpFlip.cut_half_iff
#print axioms Zen.EpFlip.deliver_eq
#print axioms Zen.EpFlip.prefix_half
#print axioms Zen.EpFlip.redraw_gap
#print axioms Zen.EpFlip.redraw_strict
#print axioms Zen.EpFlip.bias_bounds
#print axioms Zen.EpFlip.grouped_prefix
