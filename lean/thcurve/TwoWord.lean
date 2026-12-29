import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A two-word construction at a private read cap

All probabilities are conditional on a fixed input. The only primitive noisy
operation is an independent sign with correctness probability (1 + l) / 2.
First derive the threshold interface from truncated walks. Then compose
the signals, a public threshold lottery, and the private continuation.
-/

noncomputable section

open Filter Topology

namespace ThCurve

/-- `true` represents the positive sign. -/
def sign (a : Bool) : ℝ := if a then 1 else -1

def bsc (m : ℝ) (a s : Bool) : ℝ := (1 + m * (sign a * sign s)) / 2

structure Channel where
  l : ℝ
  pos : 0 < l
  le : l ≤ 1

namespace Channel

variable (d : Channel)

/-- Odds of an error relative to a correct response. -/
def odds : ℝ := (1 - d.l) / (1 + d.l)

def m (k : ℕ) : ℝ := (1 - d.odds ^ k) / (1 + d.odds ^ k)

def price (k : ℕ) : ℝ := k * d.m k / d.l

theorem odds_nonneg : 0 ≤ d.odds :=
  div_nonneg (sub_nonneg.mpr d.le) (by linarith [d.pos])

theorem odds_lt : d.odds < 1 := by
  unfold odds
  rw [div_lt_iff (show 0 < 1 + d.l by linarith [d.pos])]
  linarith [d.pos]

theorem denom (k : ℕ) : 0 < 1 + d.odds ^ k :=
  add_pos_of_pos_of_nonneg one_pos (pow_nonneg d.odds_nonneg k)

theorem m_range (k : ℕ) : 0 ≤ d.m k ∧ d.m k ≤ 1 := by
  unfold m
  constructor
  · exact div_nonneg (sub_nonneg.mpr (pow_le_one k d.odds_nonneg d.odds_lt.le)) (d.denom k).le
  · rw [div_le_iff (d.denom k)]
    linarith [pow_nonneg d.odds_nonneg k]

@[simp] theorem m_zero : d.m 0 = 0 := by simp [m]

@[simp] theorem m_one : d.m 1 = d.l := by
  have hd := (d.denom 1).ne'
  rw [pow_one] at hd
  unfold m
  rw [pow_one, div_eq_iff hd]
  unfold odds
  have hp : 0 < 1 + d.l := by linarith [d.pos]
  field_simp
  ring

/-- For the noisy case this is exactly the manuscript's hyperbolic knot.
Here `log ((1+l)/(1-l)) / 2` is the real inverse hyperbolic tangent. -/
theorem m_tanh (h : d.l < 1) (k : ℕ) :
    d.m k = Real.tanh (k * (Real.log ((1 + d.l) / (1 - d.l)) / 2)) := by
  let z : ℝ := k * (Real.log ((1 + d.l) / (1 - d.l)) / 2)
  have hr : Real.exp (-z) / Real.exp z = d.odds ^ k := by
    rw [← Real.exp_sub, show -z - z = -(k * Real.log ((1 + d.l) / (1 - d.l))) by
      dsimp only [z]; ring, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (div_pos (by linarith [d.pos]) (by linarith)), ← inv_pow, inv_div]
    rfl
  change d.m k = Real.tanh z
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, m, ← hr]
  field_simp

/-- One fresh reply. In coordinates oriented toward the true sign, a
correct reply increments the counter and an incorrect one decrements it. -/
def step (up down : ℝ) : ℝ := (1 + d.l) / 2 * up + (1 - d.l) / 2 * down

theorem step_mono {a b x y : ℝ} (hu : a ≤ x) (hv : b ≤ y) :
    d.step a b ≤ d.step x y :=
  add_le_add (mul_le_mul_of_nonneg_left hu (by linarith [d.pos]))
    (mul_le_mul_of_nonneg_left hv (by linarith [d.le]))

/-- Expected truncated reward starting at j. There is a charge c per
query and a payoff f only at an actual exit. At zero remaining fuel
an interior state still has no exit payoff. -/
def walk (N : ℕ) (c : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 ∨ j = N then f j else 0
  | n + 1, j => if j = 0 ∨ j = N then f j else
      c + d.step (walk N c f n (j + 1)) (walk N c f n (j - 1))

variable {N : ℕ} {c : ℝ} {f : ℕ → ℝ}

private theorem walk_inc (hc : 0 ≤ c) (hf : ∀ j, 0 ≤ f j) (n j : ℕ) :
    d.walk N c f n j ≤ d.walk N c f (n + 1) j := by
  induction n generalizing j with
  | zero =>
    rw [walk, walk]
    split
    · exact le_rfl
    · have first (i : ℕ) : 0 ≤ d.walk N c f 0 i := by
        rw [walk]
        split
        · exact hf _
        · exact le_rfl
      have hs := d.step_mono (first (j + 1)) (first (j - 1))
      rw [show d.step 0 0 = 0 by simp [step]] at hs
      exact add_nonneg hc hs
  | succ n ih =>
    rw [walk, walk]
    split
    · exact le_rfl
    · exact add_le_add_left (d.step_mono (ih _) (ih _)) _

/-- A drift bound controls the charge even at the exact channel l = 1. -/
private theorem walk_bound (hc : 0 ≤ c) (hf : ∀ j, 0 ≤ f j)
    (n j : ℕ) (hj : j ≤ N) :
    d.walk N c f n j ≤ max (f 0) (f N) + (N - (j : ℝ)) * c / d.l := by
  let B (i : ℕ) := max (f 0) (f N) + (N - (i : ℝ)) * c / d.l
  have hB (j : ℕ) (hj : j ≤ N) : max (f 0) (f N) ≤ B j :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr hj)) hc) d.pos.le)
  have exit (j : ℕ) (hj : j ≤ N) (h : j = 0 ∨ j = N) : f j ≤ B j := by
    apply le_trans _ (hB j hj)
    rcases h with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  change _ ≤ B j
  induction n generalizing j with
  | zero =>
    rw [walk]
    split
    · exact exit j hj (by assumption)
    · exact (le_trans (hf 0) (le_max_left _ _)).trans (hB j hj)
  | succ n ih =>
    rw [walk]
    split
    · exact exit j hj (by assumption)
    · rename_i h
      have hp : 1 ≤ j := by omega
      have hu : j + 1 ≤ N := by omega
      have hv : j - 1 ≤ N := by omega
      have eq : c + d.step (B (j + 1)) (B (j - 1)) = B j := by
        dsimp only [step, B]
        rw [Nat.cast_sub hp, Nat.cast_add, Nat.cast_one]
        have hpos := d.pos
        field_simp
        ring
      rw [← eq]
      exact add_le_add_left (d.step_mono (ih _ hu) (ih _ hv)) _

/-- Adding the linear drift term to a solution makes it harmonic. The
increment over the second half is the first increment times odds^k. -/
private theorem midpoint (k : ℕ) (V : ℕ → ℝ)
    (hV : ∀ j, j + 2 ≤ k + k →
      V (j+1) = c + d.step (V (j+2)) (V j)) :
    V k = (1 + d.m k) / 2 * V (k+k) + (1 - d.m k) / 2 * V 0 + d.price k * c := by
  let W (i : ℕ) := V i + i * c / d.l
  have flux (i : ℕ) (hi : i + 1 ≤ k + k) :
      W (i+1) - d.odds * W i = W 1 - d.odds * W 0 := by
    induction i with
    | zero => rfl
    | succ j ih =>
      refine Eq.trans ?_ (ih (by omega))
      have h := hV j hi
      dsimp only [step] at h
      dsimp only [W, odds]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, h]
      have hl := d.pos
      field_simp
      ring
  have shift (i : ℕ) (hi : i ≤ k) :
      W (k+i) - W i = d.odds ^ i * (W k - W 0) := by
    induction i with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, ← ih (by omega), ← Nat.add_assoc]
      linarith only [flux (k+j) (by omega), flux j (by omega)]
  have h := shift k le_rfl
  dsimp only [W] at h
  rw [Nat.cast_add, Nat.cast_zero, zero_mul, zero_div, add_zero] at h
  have hl := d.pos
  have hd := d.denom k
  unfold price m
  field_simp at h ⊢
  linarith only [congrArg (fun x => x * (1 + d.odds ^ k)) h]

/-- Limit of a finite-horizon reward at the midpoint of [0, 2k].
The expected cost uses capped counts, including work on paths still open. -/
theorem walk_limit (k : ℕ) (hc : 0 ≤ c) (hf : ∀ j, 0 ≤ f j) :
    Tendsto (fun n => d.walk (k+k) c f n k) atTop
      (𝓝 ((1 + d.m k) / 2 * f (k+k) + (1 - d.m k) / 2 * f 0 + d.price k * c)) := by
  let V (j : ℕ) := ⨆ n, d.walk (k+k) c f n j
  have lim (j : ℕ) (hj : j ≤ k+k) :
      Tendsto (fun n => d.walk (k+k) c f n j) atTop (𝓝 (V j)) := by
    apply tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => d.walk_inc hc hf n j)
    refine ⟨max (f 0) (f (k+k)) + (((k+k : ℕ) : ℝ) - j) * c / d.l, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact d.walk_bound hc hf n j hj
  have edge (j : ℕ) (hj : j = 0 ∨ j = k+k) : V j = f j := by
    apply tendsto_nhds_unique (lim j (by omega))
    have eq (n : ℕ) : d.walk (k+k) c f n j = f j := by
      cases n <;> rw [walk, if_pos hj]
    simp only [eq]
    exact tendsto_const_nhds
  have interior (j : ℕ) (hj : j+2 ≤ k+k) :
      V (j+1) = c + d.step (V (j+2)) (V j) := by
    apply tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (lim (j+1) (by omega)))
    have hi : ¬ (j+1 = 0 ∨ j+1 = k+k) := by omega
    have eq (n : ℕ) : d.walk (k+k) c f (n+1) (j+1) =
        c + d.step (d.walk (k+k) c f n (j+2)) (d.walk (k+k) c f n j) := by
      rw [walk, if_neg hi, Nat.add_sub_cancel]
    simp only [eq, step]
    exact tendsto_const_nhds.add ((tendsto_const_nhds.mul (lim _ hj)).add
      (tendsto_const_nhds.mul (lim j (by omega))))
  have eq := d.midpoint k V interior
  rw [edge (k+k) (Or.inr rfl), edge 0 (Or.inl rfl)] at eq
  exact eq ▸ lim k (by omega)

/-- Now count *observed* signs without knowing a. The initial counter is k,
the upper exit is k+k, and a positive response always increments it.
Only the primitive channel probabilities refer to the true input. -/
def raw (a : Bool) (N : ℕ) (c : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 ∨ j = N then f j else 0
  | n + 1, j => if j = 0 ∨ j = N then f j else
      c + (bsc d.l a true * raw a N c f n (j + 1) +
           bsc d.l a false * raw a N c f n (j - 1))

private theorem raw_pos (n j : ℕ) :
    d.raw true N c f n j = d.walk N c f n j := by
  induction n generalizing j with
  | zero => rw [raw, walk]
  | succ n ih =>
    rw [raw, walk, ih, ih]
    simp [step, bsc, sign, sub_eq_add_neg]

private theorem raw_neg (n j : ℕ) (hj : j ≤ N) :
    d.raw false N c f n j = d.walk N c (fun i => f (N-i)) n (N-j) := by
  have edge (i : ℕ) (hi : i ≤ N) : (N-i = 0 ∨ N-i = N) ↔ (i = 0 ∨ i = N) := by omega
  induction n generalizing j with
  | zero => simp only [raw, walk, edge j hj, Nat.sub_sub_self hj]
  | succ n ih =>
    simp only [raw, walk, edge j hj, Nat.sub_sub_self hj]
    split
    · rfl
    · rename_i h
      rw [ih (j+1) (by omega), ih (j-1) (by omega),
          show N-(j+1) = N-j-1 by omega, show N-(j-1) = N-j+1 by omega]
      simp [step, bsc, sign]
      ring

theorem raw_limit (k : ℕ) (a : Bool) (hc : 0 ≤ c) (hf : ∀ j, 0 ≤ f j) :
    Tendsto (fun n => d.raw a (k+k) c f n k) atTop
      (𝓝 ((1 + d.m k) / 2 * f (if a then k+k else 0) +
          (1 - d.m k) / 2 * f (if a then 0 else k+k) + d.price k * c)) := by
  cases a with
  | true =>
    simp only [raw_pos, if_true]
    exact d.walk_limit k hc hf
  | false =>
    have hr (n : ℕ) := d.raw_neg (N := k+k) (f := f) (c := c) n k (by omega)
    simp only [hr, Nat.add_sub_cancel, Bool.false_eq_true, if_false]
    simpa only [Nat.sub_self, Nat.sub_zero] using
      d.walk_limit k hc (f := fun i => f (k+k-i)) (fun i => hf _)

/-- At zero threshold the signal is a fresh fair coin. Otherwise it
is the sign of the observed sum at the first exit. -/
def signal (k n : ℕ) (a s : Bool) : ℝ :=
  if k = 0 then 1 / 2 else
    d.raw a (k+k) 0 (fun j => if (j = k+k ↔ s = true) then 1 else 0) n k

def requests (k n : ℕ) (a : Bool) : ℝ := d.raw a (k+k) 1 (fun _ => 0) n k

theorem signal_limit (k : ℕ) (a s : Bool) :
    Tendsto (fun n => d.signal k n a s) atTop (𝓝 (bsc (d.m k) a s)) := by
  by_cases hk : k = 0
  · simp only [hk, signal, if_true, bsc, m_zero, zero_mul, add_zero]
    exact tendsto_const_nhds
  let f (j : ℕ) : ℝ := if (j = k+k ↔ s = true) then 1 else 0
  have hf (j : ℕ) : 0 ≤ f j := by
    dsimp only [f]
    split <;> norm_num
  have h := d.raw_limit k a (le_refl (0 : ℝ)) hf
  have h0 : 0 ≠ k+k := by omega
  simp only [signal, if_neg hk]
  convert h using 2
  cases a <;> cases s <;> simp [bsc, sign, f, h0] <;> ring

theorem requests_limit (k : ℕ) (a : Bool) :
    Tendsto (fun n => d.requests k n a) atTop (𝓝 (d.price k)) := by
  simpa only [requests, mul_zero, add_zero, zero_add, mul_one] using
    d.raw_limit k a zero_le_one (f := fun _ => 0) (fun _ => le_rfl)

end Channel


theorem bsc_total (m : ℝ) (a : Bool) : bsc m a true + bsc m a false = 1 := by
  simp only [bsc, sign, if_true, Bool.false_eq_true, if_false]
  ring

theorem bsc_nonneg {m : ℝ} (hm : 0 ≤ m ∧ m ≤ 1) (a s : Bool) : 0 ≤ bsc m a s := by
  cases a <;> cases s <;> simp [bsc, sign] <;> linarith [hm.1, hm.2]

theorem Channel.termination (d : Channel) (k : ℕ) (a : Bool) :
    Tendsto (fun n => d.signal k n a true + d.signal k n a false) atTop (𝓝 1) := by
  simpa only [bsc_total] using (d.signal_limit k a true).add (d.signal_limit k a false)

/-! ## The two-point lottery -/

/-- Buy both signals at k with probability 1-t, or both at k+1 with t. -/
structure Lottery where
  k : ℕ
  t : ℝ

def Lottery.valid (L : Lottery) : Prop := 0 ≤ L.t ∧ L.t ≤ 1

def Lottery.mean (L : Lottery) (f : ℕ → ℝ) : ℝ :=
  (1 - L.t) * f L.k + L.t * f (L.k+1)

namespace Channel

variable (d : Channel)

def knot (k : ℕ) : ℝ := d.m k ^ 2

def height (k : ℕ) : ℝ := k * d.m k

@[simp] theorem knot_zero : d.knot 0 = 0 := by simp [knot]
@[simp] theorem knot_one : d.knot 1 = d.l ^ 2 := by simp [knot]

theorem knot_strict (h : d.l < 1) : StrictMono d.knot := by
  apply strictMono_nat_of_lt_succ
  intro k
  have ho : 0 < d.odds := div_pos (by linarith) (by linarith [d.pos])
  have hm : d.m k < d.m (k+1) := by
    unfold m
    rw [div_lt_div_iff (d.denom k) (d.denom (k+1)), pow_succ]
    nlinarith only [mul_lt_mul_of_pos_left d.odds_lt (pow_pos ho k)]
  unfold knot
  nlinarith only [hm, (d.m_range k).1]

theorem knot_exists {x : ℝ} (hx : x < 1) : ∃ k, x ≤ d.knot k := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - x) / 4 by linarith) d.odds_lt
  have hm : 1 - 2 * d.odds ^ k ≤ d.m k := by
    rw [m, le_div_iff (d.denom k)]
    nlinarith only [sq_nonneg (d.odds ^ k)]
  exact ⟨k, by unfold knot; linarith only [hm, hk, sq_nonneg (d.m k - 1)]⟩

/-- Use the first right endpoint reaching x. Only x in (0,1) is needed. -/
def left (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ k, x ≤ d.knot k then Nat.find h - 1 else 0

theorem bracket {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    d.knot (d.left x) < x ∧ x ≤ d.knot (d.left x + 1) := by
  classical
  have h := d.knot_exists hx'
  have hr : x ≤ d.knot (Nat.find h) := Nat.find_spec h
  have hp : Nat.find h ≠ 0 := by
    intro he
    rw [he, knot_zero] at hr
    exact hx.not_le hr
  rw [left, dif_pos h]
  constructor
  · exact lt_of_not_ge (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega))
  · rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find h by omega)]

def interpolate (x : ℝ) : Lottery :=
  let k := d.left x
  ⟨k, (x - d.knot k) / (d.knot (k+1) - d.knot k)⟩

/-- Piecewise linear interpolation in squared reliability, before division by l. -/
def phi (x : ℝ) : ℝ := (d.interpolate x).mean d.height

theorem interpolation {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (d.interpolate x).valid ∧ (d.interpolate x).mean d.knot = x := by
  obtain ⟨ha, hb⟩ := d.bracket hx hx'
  have h := sub_pos.mpr (ha.trans_le hb)
  dsimp only [interpolate, Lottery.valid, Lottery.mean]
  refine ⟨⟨div_nonneg (sub_nonneg.mpr ha.le) h.le, ?_⟩, ?_⟩
  · rw [div_le_iff h]
    linarith
  · field_simp
    ring

theorem first_line {x : ℝ} (h : x ≤ d.l ^ 2) :
    d.left x = 0 ∧ d.phi x = x / d.l := by
  classical
  have h1 : x ≤ d.knot 1 := by rwa [knot_one]
  have hex : ∃ k, x ≤ d.knot k := ⟨1, h1⟩
  have he : d.left x = 0 := by
    rw [left, dif_pos hex]
    exact Nat.sub_eq_zero_of_le (Nat.find_min' hex h1)
  refine ⟨he, ?_⟩
  simp [phi, interpolate, Lottery.mean, he, height]
  have hl := d.pos
  field_simp
  ring

theorem exact_line (h : d.l = 1) {x : ℝ} (hx' : x ≤ 1) :
    d.phi x = x := by
  rw [(d.first_line (by rw [h]; simpa using hx')).2, h, div_one]

end Channel

/-! ## Independent purchases and the fair first word -/

abbrev Pair := Bool × Bool

def total (f : Pair → ℝ) : ℝ :=
  f (true,true) + f (true,false) + f (false,true) + f (false,false)

theorem total_mono {f g : Pair → ℝ} (h : ∀ y, f y ≤ g y) : total f ≤ total g :=
  add_le_add (add_le_add (add_le_add (h _) (h _)) (h _)) (h _)

def Law (f : Pair → ℝ) : Prop := (∀ y, 0 ≤ f y) ∧ total f = 1

def parity (a y : Pair) : ℝ :=
  (sign a.1 * sign y.1) * (sign a.2 * sign y.2)

def anti (x : ℝ) (a y : Pair) : ℝ := (1 - x * parity a y) / 4

theorem anti_total (x : ℝ) (a : Pair) : total (anti x a) = 1 := by
  simp only [total, anti, parity, sign, if_true, Bool.false_eq_true, if_false]
  ring

theorem unit_product (a y : Bool) : sign a * sign y = 1 ∨ sign a * sign y = -1 := by
  cases a <;> cases y <;> norm_num [sign]

theorem parity_unit (a y : Pair) : parity a y = 1 ∨ parity a y = -1 := by
  rcases unit_product a.1 y.1 with h | h <;> rcases unit_product a.2 y.2 with g | g <;>
    norm_num [parity, h, g]

theorem anti_law {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (a : Pair) : Law (anti x a) := by
  refine ⟨fun y => ?_, anti_total _ _⟩
  rcases parity_unit a y with h | h <;> rw [anti, h] <;> linarith [hx.1, hx.2]

/-- The tapes are independent given the fixed table and the chosen thresholds. -/
def independent (m₁ m₂ : ℝ) (a s : Pair) : ℝ :=
  bsc m₁ a.1 s.1 * bsc m₂ a.2 s.2

theorem independent_law {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁ ∧ m₁ ≤ 1)
    (h₂ : 0 ≤ m₂ ∧ m₂ ≤ 1) (a : Pair) : Law (independent m₁ m₂ a) := by
  refine ⟨fun s => mul_nonneg (bsc_nonneg h₁ _ _) (bsc_nonneg h₂ _ _), ?_⟩
  calc
    _ = (bsc m₁ a.1 true + bsc m₁ a.1 false) * (bsc m₂ a.2 true + bsc m₂ a.2 false) := by
      dsimp only [total, independent]
      ring
    _ = 1 := by rw [bsc_total, bsc_total, one_mul]

def second (s : Pair) (first : Bool) : Bool := if s.1 = s.2 then !first else first

theorem second_sign (s : Pair) (first : Bool) :
    sign (second s first) = -sign first * sign s.1 * sign s.2 := by
  rcases s with ⟨i,j⟩
  cases i <;> cases j <;> cases first <;> norm_num [second, sign]

/-- Toss a fresh fair coin for word one. Word two is then deterministic. -/
def emit (s y : Pair) : ℝ := if y.2 = second s y.1 then 1/2 else 0

theorem emit_law (s : Pair) : Law (emit s) := by
  constructor
  · intro y
    unfold emit
    split <;> norm_num
  · dsimp only [total, emit]
    cases second s true <;> cases second s false <;> norm_num

def answer (signals : Pair → ℝ) (y : Pair) : ℝ :=
  total (fun s => signals s * emit s y)

theorem answer_formula (m₁ m₂ : ℝ) (a y : Pair) :
    answer (independent m₁ m₂ a) y = anti (m₁ * m₂) a y := by
  have ht : sign true = 1 := rfl
  have hf : sign false = -1 := rfl
  rcases y with ⟨i,j⟩
  cases i <;> cases j <;>
    simp [answer, total, independent, bsc, emit, second, anti, parity, ht, hf] <;> ring

/-- Conditional law on the no-read branch. First choose a threshold,
then purchase a pair at that common threshold, then run the output rule. -/
def skip (d : Channel) (L : Lottery) (a y : Pair) : ℝ :=
  L.mean (fun k => answer (independent (d.m k) (d.m k) a) y)

theorem skip_formula (d : Channel) (L : Lottery) (a : Pair) :
    skip d L a = anti (L.mean d.knot) a := by
  funext y
  simp only [skip, Lottery.mean, answer_formula, anti, Channel.knot]
  ring

/-! ## The exact target and a policy-independent obstruction -/

def target (b : ℝ) (a : Pair) (H : Bool) (y : Pair) : ℝ :=
  (1 + b * sign H * (sign a.1 * sign y.1)) *
  (1 + b * sign H * (sign a.2 * sign y.2)) / 4

theorem target_total (b : ℝ) (a : Pair) (H : Bool) : total (target b a H) = 1 := by
  simp only [total, target, sign, if_true, Bool.false_eq_true, if_false]
  ring

/-- The entire common envelope, including its dependence on the table. -/
theorem envelope {b : ℝ} (hb : 0 ≤ b) (a y : Pair) :
    min (target b a true y) (target b a false y) = (1-b) * anti b a y := by
  have ht : sign true = 1 := rfl
  have hf : sign false = -1 := rfl
  rcases unit_product a.1 y.1 with h | h <;> rcases unit_product a.2 y.2 with g | g <;>
    rw [target, target, ht, hf, anti, parity, h, g] <;>
    first | (rw [min_eq_left (by linarith)]; ring) | (rw [min_eq_right (by linarith)]; ring)

theorem overlap {b : ℝ} (hb : 0 ≤ b) (a : Pair) :
    total (fun y => min (target b a true y) (target b a false y)) = 1 - b := by
  simp only [envelope hb]
  calc
    _ = (1-b) * total (anti b a) := by dsimp only [total]; ring
    _ = 1 - b := by rw [anti_total, mul_one]

/-- At just one table, decompose the two exact laws into a common
no-read contribution and arbitrary nonnegative read contributions.
The cap may even be checked for just one of the two hidden signs. -/
theorem necessary {b p : ℝ} (hb : 0 ≤ b) (a : Pair)
    (u : Pair → ℝ) (r : Bool → Pair → ℝ)
    (hr : ∀ H y, 0 ≤ r H y)
    (he : ∀ H y, u y + r H y = target b a H y)
    (H₀ : Bool) (hc : total (r H₀) ≤ p) : b ≤ p := by
  have hu : total u ≤ 1 - b := by
    rw [← overlap hb a]
    apply total_mono
    intro y
    apply le_min
    · linarith only [he true y, hr true y]
    · linarith only [he false y, hr false y]
  have hs : total u + total (r H₀) = 1 := by
    rw [← target_total b a H₀]
    unfold total
    simp only [← he]
    ring
  linarith only [hu, hs, hc]

/-! ## The two regimes and their pointwise slack -/

def cutoff (b : ℝ) : ℝ := 2*b - b^2

def demand (b p : ℝ) : ℝ := (cutoff b - p) / (1-p)

theorem demand_range {b p : ℝ} (hb : b < 1) (hp : b ≤ p) (ha : p < cutoff b) :
    0 < demand b p ∧ demand b p ≤ b := by
  have hq : 0 < 1-p := by unfold cutoff at ha; nlinarith [sq_nonneg (1-b)]
  refine ⟨div_pos (sub_pos.mpr ha) hq, ?_⟩
  rw [demand, div_le_iff hq, cutoff]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hb.le)]

/-- In the active regime, unused envelope mass lies wholly on the
disagreeing outcomes. Both this identity and its sign are needed. -/
theorem active_slack {b p : ℝ} (hp : p < 1) (a y : Pair) :
    (1-b) * anti b a y - (1-p) * anti (demand b p) a y =
      (p-b) * anti 1 a y := by
  have h := (sub_pos.mpr hp).ne'
  unfold anti demand cutoff
  field_simp
  ring

/-- In the free regime the additional slack is uniform. -/
theorem free_slack (b p : ℝ) (a y : Pair) :
    (1-b) * anti b a y - (1-p) * anti 0 a y =
      (cutoff b - b) * anti 1 a y + (p - cutoff b) / 4 := by
  unfold anti cutoff
  ring

/-! ## A finite approximation to the whole experiment -/

/-- Each tape has its own cap n. Both run, including when one has not
yet stopped. The joint mass only counts pairs of completed signals. -/
def bought (d : Channel) (i j n : ℕ) (a s : Pair) : ℝ :=
  d.signal i n a.1 s.1 * d.signal j n a.2 s.2

theorem purchase (d : Channel) (i j : ℕ) (a : Pair) :
    Law (independent (d.m i) (d.m j) a) ∧
    (∀ s, Tendsto (fun n => bought d i j n a s) atTop
      (𝓝 (independent (d.m i) (d.m j) a s))) ∧
    Tendsto (fun n => d.requests i n a.1 + d.requests j n a.2) atTop
      (𝓝 (d.price i + d.price j)) :=
  ⟨independent_law (d.m_range i) (d.m_range j) a,
   fun s => (d.signal_limit i a.1 s.1).mul (d.signal_limit j a.2 s.2),
   (d.requests_limit i a.1).add (d.requests_limit j a.2)⟩

/-- Terminal output masses, expected noisy requests, and probability
of reading. On truncated trials the first component can be deficient. -/
structure Trial where
  mass : Pair → ℝ
  work : ℝ
  reads : ℝ

def branch (t : ℝ) (lo hi : Trial) : Trial where
  mass y := (1-t) * lo.mass y + t * hi.mass y
  work := (1-t) * lo.work + t * hi.work
  reads := (1-t) * lo.reads + t * hi.reads

def two (d : Channel) (k n : ℕ) (a : Pair) : Trial where
  mass := answer (bought d k k n a)
  work := d.requests k n a.1 + d.requests k n a.2
  reads := 0

def before (d : Channel) (L : Lottery) (n : ℕ) (a : Pair) : Trial :=
  branch L.t (two d L.k n a) (two d (L.k+1) n a)

def sublaw (d : Channel) (L : Lottery) (p : ℝ) (a y : Pair) : ℝ :=
  (1-p) * skip d L a y

def residual (d : Channel) (L : Lottery) (b p : ℝ) (a : Pair) (H : Bool) (y : Pair) : ℝ :=
  target b a H y - sublaw d L p a y

/-- This function is used only after the private read reveals a and H. -/
def fill (d : Channel) (L : Lottery) (b p : ℝ) (a : Pair) (H : Bool) (y : Pair) : ℝ :=
  residual d L b p a H y / p

/-- The first coin selects immediate disclosure, or the entire no-read trial. -/
def policy (d : Channel) (L : Lottery) (b p : ℝ) (a : Pair) (H : Bool) (n : ℕ) : Trial :=
  branch p (before d L n a) ⟨fill d L b p a H, 0, 1⟩

theorem read_probability (d : Channel) (L : Lottery) (b p : ℝ) (a : Pair) (H : Bool) (n : ℕ) :
    (policy d L b p a H n).reads = p := by
  simp [policy, branch, before, two]

private theorem two_limit (d : Channel) (k : ℕ) (a y : Pair) :
    Tendsto (fun n => (two d k n a).mass y) atTop
      (𝓝 (answer (independent (d.m k) (d.m k) a) y)) := by
  have e (s : Pair) := ((purchase d k k a).2.1 s).mul
    (tendsto_const_nhds (x := emit s y))
  exact (((e (true,true)).add (e (true,false))).add (e (false,true))).add (e (false,false))

theorem before_limit (d : Channel) (L : Lottery) (a y : Pair) :
    Tendsto (fun n => (before d L n a).mass y) atTop (𝓝 (skip d L a y)) :=
  (tendsto_const_nhds.mul (two_limit d L.k a y)).add
    (tendsto_const_nhds.mul (two_limit d (L.k+1) a y))

theorem work_limit (d : Channel) (L : Lottery) (b p : ℝ) (a : Pair) (H : Bool) :
    Tendsto (fun n => (policy d L b p a H n).work) atTop
      (𝓝 (2 * (1-p) * L.mean d.height / d.l)) := by
  have e (k : ℕ) := (purchase d k k a).2.2
  have r := (tendsto_const_nhds (x := 1-p)).mul
    (((tendsto_const_nhds (x := 1-L.t)).mul (e L.k)).add
     ((tendsto_const_nhds (x := L.t)).mul (e (L.k+1))))
  simp only [policy, branch, before, two, mul_zero, add_zero]
  convert r using 2
  unfold Channel.price Lottery.mean Channel.height
  ring

/-! ## Completion after disclosure -/

/-- Never evaluate the active formula at p = 1. -/
def point (b p : ℝ) : ℝ := if p < cutoff b then demand b p else 0

def plan (d : Channel) (b p : ℝ) : Lottery := d.interpolate (point b p)

theorem zero_lottery (d : Channel) : d.interpolate 0 = ⟨0,0⟩ := by
  simp [Channel.interpolate, (d.first_line (sq_nonneg d.l)).1]

theorem point_range {b p : ℝ} (hb : b < 1) (hp : b ≤ p) :
    0 ≤ point b p ∧ point b p < 1 := by
  unfold point
  split
  · rename_i h
    obtain ⟨hl, hu⟩ := demand_range hb hp h
    exact ⟨hl.le, hu.trans_lt hb⟩
  · exact ⟨le_rfl, zero_lt_one⟩

theorem plan_spec (d : Channel) {b p : ℝ} (hb : b < 1) (hp : b ≤ p) :
    (plan d b p).valid ∧ (plan d b p).mean d.knot = point b p := by
  obtain ⟨hl, hu⟩ := point_range hb hp
  unfold plan
  rcases hl.eq_or_lt with h | h
  · rw [← h, zero_lottery]
    simp [Lottery.valid, Lottery.mean]
  · exact d.interpolation h hu

theorem plan_skip (d : Channel) {b p : ℝ} (hb : b < 1) (hp : b ≤ p) (a : Pair) :
    skip d (plan d b p) a = anti (point b p) a := by
  rw [skip_formula, (plan_spec d hb hp).2]

theorem unused {b p : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (hp : b ≤ p) (a y : Pair) :
    (1-p) * anti (point b p) a y ≤ (1-b) * anti b a y := by
  have h1 := (anti_law (x := 1) ⟨zero_le_one, le_rfl⟩ a).1 y
  apply sub_nonneg.mp
  unfold point
  split
  · rename_i h
    have hlt : p < 1 := by unfold cutoff at h; nlinarith [sq_nonneg (1-b)]
    rw [active_slack hlt]
    exact mul_nonneg (sub_nonneg.mpr hp) h1
  · rename_i h
    rw [free_slack]
    have hcut : b ≤ cutoff b := by unfold cutoff; nlinarith
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hcut) h1)
      (div_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (by norm_num))

theorem residual_nonneg (d : Channel) {b p : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (hp : b ≤ p)
    (a : Pair) (H : Bool) (y : Pair) : 0 ≤ residual d (plan d b p) b p a H y := by
  rw [residual, sublaw, plan_skip d hb' hp]
  apply sub_nonneg.mpr
  refine (unused hb hb' hp a y).trans ?_
  rw [← envelope hb]
  cases H
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem sublaw_total (d : Channel) (L : Lottery) (p : ℝ) (a : Pair) :
    total (sublaw d L p a) = 1-p := by
  calc
    _ = (1-p) * total (skip d L a) := by dsimp only [total, sublaw]; ring
    _ = 1-p := by rw [skip_formula, anti_total, mul_one]

theorem residual_total (d : Channel) (L : Lottery) (b p : ℝ) (a : Pair) (H : Bool) :
    total (residual d L b p a H) = p := by
  calc
    _ = total (target b a H) - total (sublaw d L p a) := by
      dsimp only [total, residual]
      ring
    _ = p := by rw [target_total, sublaw_total]; ring

theorem fill_law (d : Channel) {b p : ℝ} (hb : 0 < b) (hb' : b < 1) (hp : b ≤ p)
    (a : Pair) (H : Bool) : Law (fill d (plan d b p) b p a H) := by
  have ht := hb.trans_le hp
  refine ⟨fun y => div_nonneg (residual_nonneg d hb.le hb' hp a H y) ht.le, ?_⟩
  calc
    _ = total (residual d (plan d b p) b p a H) / p := by dsimp only [total, fill]; ring
    _ = 1 := by rw [residual_total, div_self ht.ne']

theorem reassemble (d : Channel) (L : Lottery) (b : ℝ) {p : ℝ} (hp : 0 < p)
    (a : Pair) (H : Bool) (y : Pair) :
    sublaw d L p a y + p * fill d L b p a H y = target b a H y := by
  rw [fill, mul_div_cancel₀ _ hp.ne', residual]
  ring

theorem output_limit (d : Channel) (L : Lottery) (b : ℝ) {p : ℝ} (hp : 0 < p)
    (a : Pair) (H : Bool) (y : Pair) :
    Tendsto (fun n => (policy d L b p a H n).mass y) atTop (𝓝 (target b a H y)) := by
  rw [← reassemble d L b hp a H y]
  exact (tendsto_const_nhds.mul (before_limit d L a y)).add tendsto_const_nhds

theorem completion (d : Channel) (L : Lottery) (b : ℝ) {p : ℝ} (hp : 0 < p)
    (a : Pair) (H : Bool) :
    Tendsto (fun n => total (policy d L b p a H n).mass) atTop (𝓝 1) := by
  have h := output_limit d L b hp a H
  rw [← target_total b a H]
  exact (((h (true,true)).add (h (true,false))).add (h (false,true))).add (h (false,false))

/-- The entire contract, separately at every fixed table and hidden sign.
No independence of an exit sign and the time taken to obtain it is needed. -/
structure Implements (d : Channel) (L : Lottery) (b p C : ℝ) : Prop where
  read_coin : 0 < p ∧ p ≤ 1
  lottery : L.valid
  skip_law : ∀ a, Law (skip d L a)
  sub_nonneg : ∀ a y, 0 ≤ sublaw d L p a y
  sub_total : ∀ a, total (sublaw d L p a) = 1-p
  rest_nonneg : ∀ a H y, 0 ≤ residual d L b p a H y
  rest_total : ∀ a H, total (residual d L b p a H) = p
  read_law : ∀ a H, Law (fill d L b p a H)
  reconstruction : ∀ a H y, sublaw d L p a y + p * fill d L b p a H y = target b a H y
  exact_output : ∀ a H y,
    Tendsto (fun n => (policy d L b p a H n).mass y) atTop (𝓝 (target b a H y))
  termination : ∀ a H, Tendsto (fun n => total (policy d L b p a H n).mass) atTop (𝓝 1)
  read_probability : ∀ a H n, (policy d L b p a H n).reads = p
  expected_requests : ∀ a H, Tendsto (fun n => (policy d L b p a H n).work) atTop (𝓝 C)

theorem upper (d : Channel) {b p : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hp : b ≤ p) (hp' : p ≤ 1) :
    Implements d (plan d b p) b p (2 * (1-p) * d.phi (point b p) / d.l) := by
  have ht := hb.trans_le hp
  have hs (a : Pair) : Law (skip d (plan d b p) a) := by
    rw [plan_skip d hb' hp]
    obtain ⟨hl, hu⟩ := point_range hb' hp
    exact anti_law ⟨hl, hu.le⟩ a
  exact {
    read_coin := ⟨ht,hp'⟩
    lottery := (plan_spec d hb' hp).1
    skip_law := hs
    sub_nonneg := fun a y => mul_nonneg (sub_nonneg.mpr hp') ((hs a).1 y)
    sub_total := sublaw_total d _ p
    rest_nonneg := residual_nonneg d hb.le hb' hp
    rest_total := residual_total d _ b p
    read_law := fill_law d hb hb' hp
    reconstruction := reassemble d _ b ht
    exact_output := output_limit d _ b ht
    termination := completion d _ b ht
    read_probability := read_probability d _ b p
    expected_requests := work_limit d _ b p
  }

/-- Equation (2), achievability only. -/
theorem active_upper (d : Channel) {b p : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hp : b ≤ p) (ha : p < cutoff b) :
    Implements d (d.interpolate (demand b p)) b p
      (2 * (1-p) * d.phi (demand b p) / d.l) := by
  have hlt : p < 1 := by unfold cutoff at ha; nlinarith [sq_nonneg (1-b)]
  simpa only [plan, point, if_pos ha] using upper d hb hb' hp hlt.le

theorem free_upper (d : Channel) {b p : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hf : cutoff b ≤ p) (hp' : p ≤ 1) :
    Implements d ⟨0,0⟩ b p 0 ∧
    (∀ a y, sublaw d ⟨0,0⟩ p a y = (1-p)/4) ∧
    (∀ a H n, (policy d ⟨0,0⟩ b p a H n).work = 0) := by
  have hp : b ≤ p := le_trans (by unfold cutoff; nlinarith) hf
  refine ⟨?_, ?_, ?_⟩
  · simpa [plan, point, if_neg (not_lt.mpr hf), Channel.phi, zero_lottery, Lottery.mean,
      Channel.height] using upper d hb hb' hp hp'
  · intro a y
    rw [sublaw, skip_formula]
    simp [Lottery.mean, anti]
    ring
  · intro a H n
    have hz (s : Bool) : d.requests 0 n s = 0 := by
      cases n <;> simp [Channel.requests, Channel.raw]
    simp [policy, branch, before, two, hz]

theorem first_segment_upper (d : Channel) {b p : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hp : b ≤ p) (ha : p < cutoff b)
    (hx : demand b p ≤ d.l ^ 2) :
    Implements d (d.interpolate (demand b p)) b p (2 * (cutoff b - p) / d.l ^ 2) := by
  have hlt : p < 1 := by unfold cutoff at ha; nlinarith [sq_nonneg (1-b)]
  have e : 2 * (1-p) * d.phi (demand b p) / d.l = 2 * (cutoff b - p) / d.l ^ 2 := by
    rw [(d.first_line hx).2, demand]
    have hq := sub_pos.mpr hlt
    have hl := d.pos
    field_simp
    ring
  rw [← e]
  exact active_upper d hb hb' hp ha

theorem exact_channel_upper (d : Channel) (he : d.l = 1) {b p : ℝ}
    (hb : 0 < b) (hb' : b < 1) (hp : b ≤ p) (ha : p < cutoff b) :
    Implements d (d.interpolate (demand b p)) b p (2 * (cutoff b - p)) := by
  have hx : demand b p ≤ d.l ^ 2 := by
    rw [he, one_pow]
    exact (demand_range hb' hp ha).2.trans hb'.le
  simpa only [he, one_pow, div_one] using first_segment_upper d hb hb' hp ha hx

/-! ## Why marginal reliability alone is insufficient -/

/-- Copy one signal onto both wires at an equal-sign table. -/
def copied (m : ℝ) (a : Bool) (s : Pair) : ℝ :=
  if s.1 = s.2 then bsc m a s.1 else 0

/-- At p=b this coupling already overshoots one target atom on the
no-read branch, even when the correct squared reliability m^2 is b. -/
theorem copied_overflow {m b : ℝ} (hm : 0 ≤ m ∧ m ≤ 1) (hb : b < 1)
    (a H : Bool) :
    Law (copied m a) ∧
    (∀ s, copied m a (s,true) + copied m a (s,false) = bsc m a s ∧
          copied m a (true,s) + copied m a (false,s) = bsc m a s) ∧
    target b (a,a) H (true,false) < (1-b) * answer (copied m a) (true,false) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro s
    unfold copied
    split
    · exact bsc_nonneg hm _ _
    · exact le_rfl
  · simp [total, copied, bsc_total]
  · intro s
    cases s <;> simp [copied]
  · have ho : answer (copied m a) (true,false) = 1/2 := by
      simp [answer, total, copied, emit, second]
      rw [← add_mul, bsc_total, one_mul]
    have ht : target b (a,a) H (true,false) = (1-b^2)/4 := by
      cases a <;> cases H <;> simp [target, sign] <;> ring
    rw [ho, ht]
    linarith only [sq_pos_of_pos (sub_pos.mpr hb)]

end ThCurve

#print axioms ThCurve.Channel.m_tanh
#print axioms ThCurve.Channel.termination
#print axioms ThCurve.purchase
#print axioms ThCurve.Channel.knot_strict
#print axioms ThCurve.Channel.interpolation
#print axioms ThCurve.second_sign
#print axioms ThCurve.emit_law
#print axioms ThCurve.answer_formula
#print axioms ThCurve.necessary
#print axioms ThCurve.upper
#print axioms ThCurve.active_upper
#print axioms ThCurve.free_upper
#print axioms ThCurve.first_segment_upper
#print axioms ThCurve.exact_channel_upper
#print axioms ThCurve.copied_overflow
