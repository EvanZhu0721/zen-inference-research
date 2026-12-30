import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Integer parameters for the maximum of two sampling prices

The inputs in the book have positive lengths. Only n needs to be positive
for these numerical results. The search expectation below is the closed
form in the text. This file does not identify it with a random process.
-/

noncomputable section

namespace PmParam

structure Regime (n : ℕ) (ε γ : ℝ) : Prop where
  hn : 0 < n
  he : 0 < ε
  half : ε ≤ 1 / 2
  hg : 0 < γ

def beta (ε γ : ℝ) : ℝ := ε * γ / (8 * (1 + γ))

structure Layout where
  n : ℕ
  m : ℕ
  e : ℕ
  B : ℕ
  a : ℕ

def markArgument (m : ℕ) (ε γ : ℝ) : ℝ :=
  (16 + 8 * γ * ↑(m + 1) * m) / beta ε γ + 2 / (γ * ε)

def select (n m : ℕ) (ε γ : ℝ) : Layout :=
  ⟨n, m, ⌈16 / ε⌉₊ + 2, ⌈16 * (n : ℝ) / beta ε γ⌉₊, ⌈markArgument m ε γ⌉₊⟩

namespace Layout

variable (p : Layout)

def J := p.m + 1
def c := p.e * (p.a + 1)
def V : ℝ := 2 + ((p.B : ℝ) + 1) / 2 - 1 / p.B
def w : ℝ := p.J * p.c * p.V

def t (ε γ : ℝ) : ℕ := ⌊(1 - ε / 2) * γ * p.w⌋₊
def misses (q : ℕ) : ℕ := ⌈(q : ℝ) / (↑p.e - 1)⌉₊
def M (r : ℕ) : ℕ := p.a + 2 + p.misses (r * p.m)
def U (r : ℕ) : ℝ :=
  (↑(p.M r) + 1) / (↑p.a + 1) - 1 / (p.M r).choose p.a
def s (r : ℕ) : ℝ := p.J * p.e * p.U r
def factor : ℝ := (p.e : ℝ) / (↑p.e - 1)
def fee : ℝ := 2 * (p.J : ℝ) * p.e + 3 * p.J * p.c * p.n

theorem c_eq : (p.c : ℝ) = (p.e : ℝ) * (↑p.a + 1) := by
  unfold c
  push_cast
  rfl

theorem w_eq : p.w = (p.J : ℝ) * (p.e * (↑p.a + 1)) * p.V := by
  rw [w, c_eq]

end Layout

variable {n m : ℕ} {ε γ : ℝ} {p : Layout}

theorem beta_bounds (hε : 0 < ε) (hγ : 0 < γ) :
    0 < beta ε γ ∧ beta ε γ ≤ ε / 8 := by
  unfold beta
  exact ⟨by positivity, (div_le_iff (by positivity)).2 (by nlinarith)⟩

/-- Lower bounds from the three ceilings. They also suffice for larger layouts. -/
structure Sized (p : Layout) (ε γ : ℝ) extends Regime p.n ε γ : Prop where
  headers : 16 / ε + 2 ≤ (p.e : ℝ)
  inner : 16 * (p.n : ℝ) / beta ε γ ≤ p.B
  marks : markArgument p.m ε γ ≤ (p.a : ℝ)

theorem sized (m : ℕ) (h : Regime n ε γ) : Sized (select n m ε γ) ε γ := by
  refine ⟨h, ?_, Nat.le_ceil _, Nat.le_ceil _⟩
  change 16 / ε + 2 ≤ ((⌈16 / ε⌉₊ + 2 : ℕ) : ℝ)
  push_cast
  exact add_le_add_right (Nat.le_ceil _) _

namespace Sized

variable (h : Sized p ε γ)

theorem e_two : 2 ≤ p.e := by
  have he := h.he
  have : (2 : ℝ) ≤ p.e := le_trans (le_add_of_nonneg_left (by positivity)) h.headers
  exact_mod_cast this

theorem B_scale : 16 * (p.n : ℝ) ≤ (p.B : ℝ) * beta ε γ :=
  (div_le_iff (beta_bounds h.he h.hg).1).1 h.inner

theorem B_three : 3 ≤ p.B := by
  have hn : 1 ≤ (p.n : ℝ) := Nat.one_le_cast.mpr h.hn
  have hb : beta ε γ ≤ 1 := by linarith [(beta_bounds h.he h.hg).2, h.half]
  have b : (3 : ℝ) ≤ p.B := by
    linarith [h.B_scale, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg p.B : (0 : ℝ) ≤ _)]
  exact_mod_cast b

theorem V_bounds : 1 ≤ p.V ∧ (p.B : ℝ) / 2 ≤ p.V ∧ p.V ≤ (p.B : ℝ) + 3 := by
  have hb : (3 : ℝ) ≤ p.B := by exact_mod_cast h.B_three
  have hi := div_le_self (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ p.B by linarith)
  have hp : (0 : ℝ) ≤ 1 / p.B := by positivity
  unfold Layout.V
  constructor
  · linarith
  constructor <;> linarith

theorem a_bounds :
    16 + 8 * γ * p.J * p.m ≤ (p.a : ℝ) * beta ε γ ∧
    2 / (γ * ε) ≤ (p.a : ℝ) := by
  have hb := (beta_bounds h.he h.hg).1
  have hε := h.he
  have hγ := h.hg
  have ha := h.marks
  unfold markArgument at ha
  exact ⟨(div_le_iff hb).1 ((le_add_of_nonneg_right (by positivity)).trans ha),
    (le_add_of_nonneg_left (by positivity)).trans ha⟩

theorem a_pos : 0 < p.a := by
  have hε := h.he
  have hγ := h.hg
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h.a_bounds.2)

theorem w_lower : (p.a : ℝ) + 1 ≤ p.w := by
  have hj : (1 : ℝ) ≤ p.J := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have he : (2 : ℝ) ≤ p.e := by exact_mod_cast h.e_two
  rw [Layout.w_eq]
  calc
    _ = (1 : ℝ) * (1 * (↑p.a + 1)) * 1 := by ring
    _ ≤ _ := by gcongr; exacts [by linarith, h.V_bounds.1]

theorem w_pos : 0 < p.w := lt_of_lt_of_le (by positivity) h.w_lower

theorem scale_margin : 2 / ε ≤ γ * p.w := by
  have hd := (div_le_iff (mul_pos h.hg h.he)).1 h.a_bounds.2
  apply (div_le_iff h.he).2
  have hx : (p.a : ℝ) ≤ p.w := by linarith [h.w_lower]
  linarith [mul_le_mul_of_nonneg_right hx (mul_pos h.hg h.he).le]

theorem factor_bound : p.factor ≤ 1 + ε / 16 := by
  have he : (2 : ℝ) ≤ p.e := by exact_mod_cast h.e_two
  have hx : 16 / ε ≤ (p.e : ℝ) - 1 := by linarith [h.headers]
  apply (div_le_iff (show (0 : ℝ) < ↑p.e - 1 by linarith)).2
  linarith [(div_le_iff h.he).1 hx]

end Sized

section Rounding

/-- A floor consumes less than one unit of the available εX/2 slack. -/
theorem floor_window {X : ℝ} (he : 0 < ε) (hh : ε ≤ 1 / 2) (hx : 2 / ε ≤ X) :
    (1 - ε) * X ≤ (⌊(1 - ε / 2) * X⌋₊ : ℝ) ∧
    (⌊(1 - ε / 2) * X⌋₊ : ℝ) ≤ (1 - ε / 2) * X := by
  have hp : 0 < X := lt_of_lt_of_le (by positivity) hx
  constructor
  · linarith [Nat.lt_floor_add_one ((1 - ε / 2) * X), (div_le_iff he).1 hx]
  · exact Nat.floor_le (mul_nonneg (by linarith) hp.le)

theorem Sized.t_bounds (h : Sized p ε γ) :
    (1 - ε) * γ * p.w ≤ (p.t ε γ : ℝ) ∧
    (p.t ε γ : ℝ) ≤ (1 - ε / 2) * γ * p.w := by
  unfold Layout.t
  simpa only [mul_assoc] using floor_window h.he h.half h.scale_margin

theorem Sized.t_pos (h : Sized p ε γ) : 0 < p.t ε γ := by
  have h1 : 0 < 1 - ε := by linarith [h.half]
  exact Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos (mul_pos h1 h.hg) h.w_pos) h.t_bounds.1)

theorem Sized.t_upper (h : Sized p ε γ) : (p.t ε γ : ℝ) ≤ γ * p.w := by
  linarith [h.t_bounds.2, mul_pos (mul_pos h.he h.hg) h.w_pos]

theorem Sized.adjusted (h : Sized p ε γ) :
    p.factor * p.t ε γ ≤ (1 - ε / 4) * γ * p.w := by
  calc
    _ ≤ (1 + ε / 16) * (p.t ε γ : ℝ) :=
      mul_le_mul_of_nonneg_right h.factor_bound (Nat.cast_nonneg _)
    _ ≤ (1 + ε / 16) * ((1 - ε / 2) * γ * p.w) :=
      mul_le_mul_of_nonneg_left h.t_bounds.2 (by have := h.he; positivity)
    _ = ((1 + ε / 16) * (1 - ε / 2)) * γ * p.w := by ring
    _ ≤ _ := by
      have := h.hg
      have := h.w_pos
      gcongr
      nlinarith [h.he]

theorem Layout.width_pos (he : 2 ≤ p.e) : (0 : ℝ) < ↑p.e - 1 := by
  have : (2 : ℝ) ≤ p.e := by exact_mod_cast he
  linarith

theorem Layout.misses_lt (he : 2 ≤ p.e) (q : ℕ) :
    (p.misses q : ℝ) < (q : ℝ) / (↑p.e - 1) + 1 :=
  Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) (Layout.width_pos he).le)

/-- A prefix of k misses suffices exactly when its integer capacity covers q. -/
theorem Layout.misses_le_iff (he : 2 ≤ p.e) (q k : ℕ) :
    p.misses q ≤ k ↔ q ≤ k * (p.e - 1) := by
  rw [Layout.misses, Nat.ceil_le, div_le_iff (Layout.width_pos he)]
  have hw : ((p.e - 1 : ℕ) : ℝ) = ↑p.e - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p.e), Nat.cast_one]
  rw [← hw, ← Nat.cast_mul, Nat.cast_le]

/-- Integer capacity, including a possibly partially used final miss. -/
theorem Layout.misses_spec (he : 2 ≤ p.e) (q : ℕ) :
    q ≤ p.misses q * (p.e - 1) ∧ p.misses q * (p.e - 1) < q + (p.e - 1) := by
  have hd := Layout.width_pos he
  refine ⟨(Layout.misses_le_iff he q _).mp le_rfl, ?_⟩
  have hup : (p.misses q : ℝ) * (↑p.e - 1) < (q : ℝ) + (↑p.e - 1) := by
    have hx : (p.misses q : ℝ) - 1 < (q : ℝ) / (↑p.e - 1) := by
      linarith [Layout.misses_lt he q]
    linarith [(lt_div_iff hd).1 hx]
  have hw : ((p.e - 1 : ℕ) : ℝ) = ↑p.e - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p.e), Nat.cast_one]
  rw [← hw] at hup
  exact_mod_cast hup

theorem Layout.misses_zero (p : Layout) : p.misses 0 = 0 := by
  simp [Layout.misses]

theorem Layout.slots (p : Layout) (r : ℕ) :
    p.M r - p.a = 2 + p.misses (r * p.m) := by
  unfold Layout.M
  omega

/-- Even after all forced misses, the next test is real, with one spare slot.
The second inequality covers the other m searches after one forced miss. -/
theorem Layout.hit_reserve (he : 2 ≤ p.e) {q r : ℕ} (hq : q ≤ r * p.m) :
    p.a + p.misses q + 1 < p.M r ∧ p.a + 1 < p.M r := by
  have hm : p.misses q ≤ p.misses (r * p.m) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hq) (Layout.width_pos he).le)
  unfold Layout.M
  omega

theorem Layout.s_nonneg (p : Layout) (r : ℕ) : 0 ≤ p.s r := by
  have ha : p.a ≤ p.M r := by unfold Layout.M; omega
  have hc : (1 : ℝ) ≤ (p.M r).choose p.a := Nat.one_le_cast.mpr (Nat.choose_pos ha)
  have hu : 0 ≤ p.U r := by
    apply sub_nonneg.mpr
    refine (div_le_self zero_le_one hc).trans ((le_div_iff (by positivity)).2 ?_)
    simpa using Nat.cast_le (α := ℝ) |>.mpr ha
  unfold Layout.s
  positivity

end Rounding

namespace Sized

variable (h : Sized p ε γ)

/-- Price of the fixed work on II, before using the lower bound on B. -/
theorem fee_ratio : p.fee / p.w ≤ 5 * p.n / p.V := by
  have hv : 0 < p.V := by linarith [h.V_bounds.1]
  have hn : 1 ≤ (p.n : ℝ) := Nat.one_le_cast.mpr h.hn
  have he : (p.e : ℝ) ≤ p.c := by
    rw [Layout.c_eq]
    exact le_mul_of_one_le_right (by positivity) (by simp)
  have hall : (p.J : ℝ) * p.e ≤ (p.J : ℝ) * p.c * p.n := by
    apply le_trans (b := (p.J : ℝ) * p.c)
    · gcongr
    · exact le_mul_of_one_le_right (by positivity) hn
  apply (div_le_div_iff h.w_pos hv).2
  rw [Layout.fee, Layout.w]
  linarith [mul_le_mul_of_nonneg_right hall hv.le]

theorem fee_budget : p.fee ≤ (5 / 8) * beta ε γ * p.w := by
  have hv : 0 < p.V := by linarith [h.V_bounds.1]
  have hb := (beta_bounds h.he h.hg).1
  apply (div_le_iff h.w_pos).1
  apply h.fee_ratio.trans
  apply (div_le_iff hv).2
  linarith [mul_le_mul_of_nonneg_right h.V_bounds.2.1 hb.le, h.B_scale]

/-- Bound the number of data-carrying headers without charging for padding. -/
theorem payload :
    (p.t ε γ : ℝ) / (↑p.e - 1) ≤ 2 * γ * p.J * (↑p.a + 1) * p.V := by
  have hd := Layout.width_pos h.e_two
  have he : (p.e : ℝ) ≤ 2 * (↑p.e - 1 : ℝ) := by
    have : (2 : ℝ) ≤ p.e := by exact_mod_cast h.e_two
    linarith
  have hv : 0 < p.V := by linarith [h.V_bounds.1]
  have hg := h.hg
  apply (div_le_iff hd).2
  apply h.t_upper.trans
  rw [Layout.w_eq]
  linarith [mul_le_mul_of_nonneg_left he
    (show 0 ≤ γ * p.J * (↑p.a + 1) * p.V by positivity)]

theorem slots_upper :
    (p.M (p.t ε γ) : ℝ) ≤ (p.a : ℝ) + 3 +
      2 * γ * p.J * (↑p.a + 1) * p.V * p.m := by
  have hm := Layout.misses_lt h.e_two (p.t ε γ * p.m)
  rw [Nat.cast_mul, ← div_mul_eq_mul_div] at hm
  rw [Layout.M]
  push_cast
  linarith [mul_le_mul_of_nonneg_right h.payload (Nat.cast_nonneg p.m : (0 : ℝ) ≤ _)]

theorem search_ratio :
    p.s (p.t ε γ) / p.w ≤
      (↑p.a + 4) / ((↑p.a + 1) ^ 2 * p.V) + 2 * γ * p.J * p.m / (↑p.a + 1) := by
  let r := p.t ε γ
  have hv : 0 < p.V := by linarith [h.V_bounds.1]
  have ha : (0 : ℝ) < ↑p.a + 1 := by positivity
  have hU : p.U r * (↑p.a + 1) ≤ (p.M r : ℝ) + 1 := by
    rw [Layout.U, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact sub_le_self _ (by positivity)
  have hM : (p.M r : ℝ) + 1 ≤
      ↑p.a + 4 + 2 * γ * p.J * p.m * (↑p.a + 1) * p.V := by
    dsimp only [r]
    linarith only [h.slots_upper]
  have hscale : p.s r / p.w * ((↑p.a + 1) ^ 2 * p.V) = p.U r * (↑p.a + 1) := by
    rw [div_mul_eq_mul_div, div_eq_iff h.w_pos.ne', Layout.s, Layout.w_eq]
    ring
  apply (mul_le_mul_right (show 0 < (↑p.a + 1 : ℝ) ^ 2 * p.V by positivity)).mp
  rw [hscale]
  refine (hU.trans hM).trans (le_of_eq ?_)
  field_simp
  ring

theorem search_budget : p.s (p.t ε γ) ≤ (1 / 4) * beta ε γ * p.w := by
  have hv := h.V_bounds.1
  have ha : (0 : ℝ) < ↑p.a + 1 := by positivity
  have hb := (beta_bounds h.he h.hg).1
  have hsmall : (↑p.a + 4) / ((↑p.a + 1) ^ 2 * p.V) ≤ 4 / (↑p.a + 1) := by
    apply (div_le_div_iff (by positivity) ha).2
    have hi := mul_le_mul_of_nonneg_left hv (sq_nonneg (↑p.a + 1 : ℝ))
    nlinarith [Nat.cast_nonneg p.a (α := ℝ)]
  apply (div_le_iff h.w_pos).1
  apply h.search_ratio.trans
  apply (add_le_add_right hsmall _).trans
  rw [← add_div]
  exact (div_le_iff ha).2 (by linarith [h.a_bounds.1])

end Sized

/-- Equation (9), specialized to the prescribed ceilings and floor. -/
theorem equation9 (m : ℕ) (h : Regime n ε γ) :
    let p := select n m ε γ
    let r := p.t ε γ
    (1 - ε) * γ * p.w ≤ (r : ℝ) ∧
    p.factor * r ≤ (1 - ε / 4) * γ * p.w ∧
    p.s r ≤ beta ε γ * p.w ∧ p.fee ≤ beta ε γ * p.w := by
  have hs := sized m h
  have hb := mul_pos (beta_bounds h.he h.hg).1 hs.w_pos
  exact ⟨hs.t_bounds.1, hs.adjusted, by linarith [hs.search_budget],
    by linarith [hs.fee_budget]⟩

theorem admissible (m : ℕ) (h : Regime n ε γ) :
    let p := select n m ε γ
    let r := p.t ε γ
    2 ≤ p.e ∧ 3 ≤ p.B ∧ 0 < p.a ∧ p.a < p.M r ∧ p.c = p.e * (p.a + 1) ∧
    0 < p.w ∧ 0 < r ∧ 0 ≤ p.s r ∧ 2 / ε ≤ γ * p.w ∧ p.factor ≤ 1 + ε / 16 := by
  have hs := sized m h
  exact ⟨hs.e_two, hs.B_three, hs.a_pos, by unfold Layout.M; omega, rfl,
    hs.w_pos, hs.t_pos, Layout.s_nonneg _ _, hs.scale_margin, hs.factor_bound⟩

/-- With u distinct probes and expansion r, all r*u shares fit. -/
theorem packing (h : Regime n ε γ) {u : ℕ} (hu : u ≤ m) :
    let p := select n m ε γ
    let r := p.t ε γ
    let k := p.misses (r * u)
    r * u ≤ k * (p.e - 1) ∧ k * (p.e - 1) < r * u + (p.e - 1) ∧
    p.a + k + 1 < p.M r ∧ p.a + 1 < p.M r ∧
    p.M r - p.a = 2 + p.misses (r * m) := by
  let p := select n m ε γ
  let r := p.t ε γ
  have he := (sized m h).e_two
  have hs := Layout.misses_spec he (r * u)
  have hr := Layout.hit_reserve he (r := r) (q := r * u) (Nat.mul_le_mul_left r hu)
  exact ⟨hs.1, hs.2, hr.1, hr.2, p.slots r⟩

namespace Layout

variable (p : Layout) (r : ℕ)

/-- Search index, slot, then header share or inner-code coordinate and data share. -/
abbrev Bit := Fin p.J × Fin (p.M r) ×
    (Fin p.e ⊕ ((Fin p.n × Fin p.B × Fin 3) × Fin p.c))

/-- An extension is indexed by the slot in search zero, a nonfinal header
share, and the bit and parity-share indices of the auxiliary word. -/
abbrev Extension := Fin (p.M r) × Fin (p.e - 1) × Fin p.m × Fin r
abbrev Address := (Bit p r × Fin 2) ⊕ Extension p r

def physical : Address p r → Bit p r
  | .inl (b, _) => b
  | .inr (slot, i, _, _) =>
    (⟨0, Nat.succ_pos _⟩, slot, .inl ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)

theorem address_count :
    Fintype.card (Address p r) =
      2 * p.J * p.M r * (p.e + 3 * p.B * p.n * p.c) + p.M r * (p.e - 1) * r * p.m := by
  simp only [Address, Extension, Bit, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- First-search misses and one hit, at most two headers for each of the
other searches, and a three-probe inner evaluation per primary probe. -/
def workII (u d : ℕ) : ℕ :=
  p.e * (p.misses (r * u) + 1 + 2 * p.m) + 3 * p.J * p.c * d

end Layout

/-- The padding part alone costs strictly less than one header, also at u = 0. -/
theorem padding (he : 2 ≤ p.e) (r u : ℕ) :
    (p.e : ℝ) * p.misses (r * u) < p.factor * r * u + p.e := by
  have hp : (0 : ℝ) < p.e := Nat.cast_pos.mpr (by omega)
  have hu := mul_lt_mul_of_pos_left (Layout.misses_lt he (r * u)) hp
  rw [Nat.cast_mul, mul_add, mul_one, ← mul_div_assoc] at hu
  rw [Layout.factor, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc (p.e : ℝ)]
  exact hu

theorem workII_lt (he : 2 ≤ p.e) (r u : ℕ) {d : ℕ} (hd : d ≤ p.n) :
    (p.workII r u d : ℝ) < p.factor * r * u + p.fee := by
  have hx : 3 * (p.J : ℝ) * p.c * d ≤ 3 * p.J * p.c * p.n := by gcongr
  rw [Layout.workII, Layout.fee]
  push_cast
  unfold Layout.J at *
  push_cast at *
  linarith [padding he r u]

section Length

/-- This formula uses only addition and multiplication with natural
coefficients. Its arguments are n, m, 1/ε and γ + 1/γ. -/
def lengthPoly (n m x g : ℝ) : ℝ :=
  let j := m + 1
  let E := 16 * x + 3
  let b := 128 * n * x * (1 + g) + 1
  let a := 128 * x * (1 + g) + 64 * x * (1 + g) * j * m + 2 * g * x + 1
  let c := E * (a + 1)
  let r := g * (j * c * (b + 3))
  let slots := a + 3 + 2 * g * j * (a + 1) * (b + 3) * m
  2 * j * slots * (E + 3 * b * n * c) + slots * E * r * m

/-- Cancel γ against the denominator of β before bounding the two terms. -/
theorem ceiling_bounds (m : ℕ) (h : Regime n ε γ) :
    let p := select n m ε γ
    let x := 1 / ε
    let g := γ + 1 / γ
    (p.e : ℝ) ≤ 16 * x + 3 ∧
    (p.B : ℝ) ≤ 128 * n * x * (1 + g) + 1 ∧
    (p.a : ℝ) ≤ 128 * x * (1 + g) + 64 * x * (1 + g) * (↑m + 1) * m + 2 * g * x + 1 := by
  have he := h.he
  have hg := h.hg
  have hb := (beta_bounds he hg).1
  have h1 : 1 / γ ≤ γ + 1 / γ := le_add_of_nonneg_left hg.le
  have h2 : γ ≤ γ + 1 / γ := le_add_of_nonneg_right (by positivity)
  dsimp only [select]
  constructor
  · push_cast
    rw [← mul_div_assoc, mul_one]
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 / ε by positivity)]
  constructor
  · have hB : 16 * (n : ℝ) / beta ε γ = 128 * n * (1 / ε) * (1 + 1 / γ) := by
      unfold beta
      field_simp
      ring
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    rw [hB]
    gcongr
  · have ha : markArgument m ε γ =
        128 * (1 / ε) * (1 + 1 / γ) +
          64 * (1 / ε) * (1 + γ) * (↑m + 1) * m + 2 * (1 / γ) * (1 / ε) := by
      unfold markArgument beta
      push_cast
      field_simp
      ring
    apply (Nat.ceil_lt_add_one (by unfold markArgument; positivity)).le.trans
    rw [ha]
    gcongr

theorem polynomial_bound (m : ℕ) (h : Regime n ε γ) :
    let p := select n m ε γ
    (Fintype.card (p.Address (p.t ε γ)) : ℝ) ≤
      lengthPoly n m (1 / ε) (γ + 1 / γ) := by
  let p := select n m ε γ
  let x := 1 / ε
  let g := γ + 1 / γ
  let j := (m : ℝ) + 1
  let E := 16 * x + 3
  let b := 128 * n * x * (1 + g) + 1
  let a := 128 * x * (1 + g) + 64 * x * (1 + g) * j * m + 2 * g * x + 1
  let c := E * (a + 1)
  let r := g * (j * c * (b + 3))
  let slots := a + 3 + 2 * g * j * (a + 1) * (b + 3) * m
  have hs : Sized p ε γ := sized m h
  have hγ := h.hg
  have hx : 0 < x := one_div_pos.mpr h.he
  have hg : γ ≤ g := le_add_of_nonneg_right (by positivity)
  have hj : (p.J : ℝ) = j := by
    change ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1
    push_cast
    rfl
  have hm : p.m = m := rfl
  have hn : p.n = n := rfl
  have he : (p.e : ℝ) ≤ E := (ceiling_bounds m h).1
  have hb : (p.B : ℝ) ≤ b := (ceiling_bounds m h).2.1
  have ha : (p.a : ℝ) ≤ a := (ceiling_bounds m h).2.2
  have hc : (p.c : ℝ) ≤ c := by rw [Layout.c_eq]; dsimp only [c]; gcongr
  have hv : p.V ≤ b + 3 := hs.V_bounds.2.2.trans (by gcongr)
  have hvp : 0 < p.V := by linarith [hs.V_bounds.1]
  have ht : (p.t ε γ : ℝ) ≤ r := by
    apply hs.t_upper.trans
    rw [Layout.w, hj]
    dsimp only [r]
    gcongr
  have hM : (p.M (p.t ε γ) : ℝ) ≤ slots := by
    apply hs.slots_upper.trans
    rw [hj, hm]
    dsimp only [slots]
    gcongr
  have hw : ((p.e - 1 : ℕ) : ℝ) ≤ E := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans he
  change (Fintype.card (p.Address (p.t ε γ)) : ℝ) ≤
    2 * j * slots * (E + 3 * b * n * c) + slots * E * r * m
  rw [Layout.address_count]
  push_cast
  rw [hj, hm, hn]
  gcongr

end Length

section Mixtures

open scoped BigOperators

/-- Sum the integer charge over any finite distribution of traces.
Here u counts logical auxiliary probes and d counts logical primary probes. -/
theorem typeII_average {Ω : Type*} [Fintype Ω] (he : 2 ≤ p.e) (r : ℕ)
    (wt : Ω → ℝ) (u d : Ω → ℕ) (hwt : ∀ i, 0 ≤ wt i) (htotal : ∑ i, wt i = 1)
    (hd : ∀ i, d i ≤ p.n) {zU : ℝ} (hu : ∑ i, wt i * u i ≤ zU) :
    ∑ i, wt i * p.workII r (u i) (d i) ≤ p.factor * r * zU + p.fee := by
  have hfactor : 0 ≤ p.factor := div_nonneg (Nat.cast_nonneg _) (Layout.width_pos he).le
  calc
    _ ≤ ∑ i, (p.factor * r * (wt i * u i) + wt i * p.fee) := by
      apply Finset.sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_left (workII_lt he r (u i) (hd i)).le (hwt i)).trans ?_
      exact le_of_eq (by ring)
    _ = p.factor * r * (∑ i, wt i * u i) + p.fee := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htotal, one_mul]
    _ ≤ _ := by gcongr

/-- For one common output row, a and d are the root-leaf masses. The two
last hypotheses charge the probability of starting to expected probes. -/
theorem common_roots {Y : Type*} [Fintype Y] (row a d : Y → ℝ) {A D : ℝ}
    (htotal : ∑ y, row y = 1) (ha : ∀ y, a y ≤ row y) (hd : ∀ y, d y ≤ row y)
    (hA : 1 - ∑ y, a y ≤ A) (hD : 1 - ∑ y, d y ≤ D) :
    0 ≤ 1 - ∑ y, min (a y) (d y) ∧ 1 - ∑ y, min (a y) (d y) ≤ A + D := by
  constructor
  · apply sub_nonneg.mpr
    rw [← htotal]
    exact Finset.sum_le_sum fun y _ => (min_le_left _ _).trans (ha y)
  · have hs : ∑ y, (a y + d y) ≤ ∑ y, (row y + min (a y) (d y)) := by
      apply Finset.sum_le_sum
      intro y _
      rcases le_total (a y) (d y) with h | h
      · rw [min_eq_left h]
        linarith [hd y]
      · rw [min_eq_right h]
        linarith [ha y]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htotal] at hs
    linarith

/-- This identity for β converts the probability of a noncommon branch
to at most ε/8 of the larger price. No division by a price is needed. -/
theorem root_allowance {A D q : ℝ} (he : 0 < ε) (hg : 0 < γ) (hq : q ≤ A + D) :
    beta ε γ * q ≤ ε / 8 * max A (γ * D) := by
  let Z := max A (γ * D)
  have hA : A ≤ Z := le_max_left _ _
  have hD : γ * D ≤ Z := le_max_right _ _
  have hq' : γ * q ≤ (1 + γ) * Z := by
    linarith [mul_le_mul_of_nonneg_left (hq.trans (add_le_add_right hA D)) hg.le]
  rw [beta, div_mul_eq_mul_div]
  apply (div_le_iff (by positivity)).2
  change ε * γ * q ≤ ε / 8 * Z * (8 * (1 + γ))
  linarith [mul_le_mul_of_nonneg_left hq' he.le]

end Mixtures

section Budgets

/-- Bounds (7) are compared as numerical expressions. q is the retained
probability and zT, zU are costs conditional on the retained branch. -/
theorem both_budgets (m : ℕ) (h : Regime n ε γ) {q zT zU : ℝ}
    (hq : 0 ≤ q) (hu : 0 ≤ zU) (hstart : q ≤ q * zT + q * zU) :
    let p := select n m ε γ
    let r := p.t ε γ
    let Z := max (q * zT) (γ * (q * zU))
    max (q * (p.s r + p.w * zT)) (q * (p.factor * r * zU + p.fee)) ≤
      p.w * (Z + beta ε γ * q) ∧
    p.w * (Z + beta ε γ * q) ≤ (1 + ε / 8) * p.w * Z := by
  let p := select n m ε γ
  let r := p.t ε γ
  let Z := max (q * zT) (γ * (q * zU))
  have hw : 0 < p.w := (sized m h).w_pos
  obtain ⟨_, hadj, hs, hf⟩ := equation9 m h
  have hI : q * (p.s r + p.w * zT) ≤ p.w * (Z + beta ε γ * q) := by
    have ha : q * zT ≤ Z := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left hs hq, mul_le_mul_of_nonneg_left ha hw.le]
  have hII : q * (p.factor * r * zU + p.fee) ≤ p.w * (Z + beta ε γ * q) := by
    have hbase : p.factor * r ≤ γ * p.w := by
      linarith only [hadj, mul_pos (mul_pos h.he h.hg) hw]
    have hd : γ * (q * zU) ≤ Z := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_left hf hq,
      mul_le_mul_of_nonneg_right hbase (mul_nonneg hq hu), mul_le_mul_of_nonneg_left hd hw.le]
  refine ⟨max_le hI hII, ?_⟩
  have hq' : beta ε γ * q ≤ ε / 8 * Z := root_allowance h.he h.hg hstart
  change p.w * (Z + beta ε γ * q) ≤ (1 + ε / 8) * p.w * Z
  linarith only [mul_le_mul_of_nonneg_left hq' hw.le]

/-- The two direct rescalings used with (6). -/
theorem normalized (m : ℕ) (h : Regime n ε γ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    let p := select n m ε γ
    let r := p.t ε γ
    (p.w + p.s r) * A / p.w ≤ (1 + ε) * A ∧ (1 - ε) * γ * D ≤ r * D / p.w := by
  have hw := (sized m h).w_pos
  obtain ⟨ht, _, hs, _⟩ := equation9 m h
  have hb : beta ε γ ≤ ε := by linarith [(beta_bounds h.he h.hg).2, h.he]
  constructor
  · apply (div_le_iff hw).2
    have hs' := hs.trans (mul_le_mul_of_nonneg_right hb hw.le)
    linarith only [mul_le_mul_of_nonneg_right hs' hA]
  · apply (le_div_iff hw).2
    linarith only [mul_le_mul_of_nonneg_right ht hD]

/-- With dominance on the residual target the auxiliary expression fits
inside the primary cost even before adding s. q = 0 needs no division. -/
theorem dominated_budget (m : ℕ) (h : Regime n ε γ) {q zT zU : ℝ}
    (hq : 0 ≤ q) (ht : 1 ≤ zT) (hu : 0 ≤ zU) (hdom : γ * zU ≤ zT) :
    let p := select n m ε γ
    let r := p.t ε γ
    let II := p.factor * r * zU + p.fee
    let cap := (1 - ε / 4) * p.w * zT + beta ε γ * p.w
    II ≤ cap ∧ cap ≤ p.w * zT ∧
    max (q * (p.s r + p.w * zT)) (q * II) = q * (p.s r + p.w * zT) := by
  let p := select n m ε γ
  let r := p.t ε γ
  have hw : 0 < p.w := (sized m h).w_pos
  obtain ⟨_, hadj, _, hf⟩ := equation9 m h
  have hcoef : 0 ≤ (1 - ε / 4) * p.w := mul_nonneg (by linarith [h.half]) hw.le
  have hII : p.factor * r * zU + p.fee ≤ (1 - ε / 4) * p.w * zT + beta ε γ * p.w := by
    linarith only [hf, mul_le_mul_of_nonneg_right hadj hu, mul_le_mul_of_nonneg_left hdom hcoef]
  have hcap : (1 - ε / 4) * p.w * zT + beta ε γ * p.w ≤ p.w * zT := by
    linarith only [mul_le_mul_of_nonneg_right (beta_bounds h.he h.hg).2 hw.le,
      mul_le_mul_of_nonneg_left ht (mul_pos h.he hw).le, mul_pos h.he hw]
  refine ⟨hII, hcap, max_eq_left (mul_le_mul_of_nonneg_left ?_ hq)⟩
  exact (hII.trans hcap).trans (le_add_of_nonneg_left (p.s_nonneg r))

end Budgets

end PmParam

end

#print axioms PmParam.sized
#print axioms PmParam.admissible
#print axioms PmParam.equation9
#print axioms PmParam.Sized.search_budget
#print axioms PmParam.Sized.fee_budget
#print axioms PmParam.Layout.misses_le_iff
#print axioms PmParam.packing
#print axioms PmParam.Layout.address_count
#print axioms PmParam.polynomial_bound
#print axioms PmParam.workII_lt
#print axioms PmParam.typeII_average
#print axioms PmParam.common_roots
#print axioms PmParam.root_allowance
#print axioms PmParam.both_budgets
#print axioms PmParam.normalized
#print axioms PmParam.dominated_budget
