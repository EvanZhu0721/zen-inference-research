import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite probability kernels for the one-block construction. Every sum runs over
an actual finite type. Rows are indexed by the true state, columns by the guess.
-/

open BigOperators

noncomputable section

namespace FCInv

section Finite
variable {α β : Type} [Fintype α] [Fintype β]

def Prob (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def Law (p : α → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Also used for signed rows, without any positivity convention. -/
def avg (p v : α → ℝ) : ℝ := ∑ i, p i * v i

def bind (p : α → ℝ) (k : α → β → ℝ) (y : β) : ℝ :=
  avg p (fun i => k i y)

def independent (p : α → ℝ) (q : β → ℝ) (ij : α × β) : ℝ :=
  p ij.1 * q ij.2

def coin (p : ℝ) (y : Bool) : ℝ := if y then p else 1 - p

@[simp] theorem coin_true (p : ℝ) : coin p true = p := rfl

@[simp] theorem coin_false (p : ℝ) : coin p false = 1 - p := rfl

theorem law_coin {p : ℝ} (h : Prob p) : Law (coin p) := by
  constructor
  · intro y
    cases y
    · exact sub_nonneg.mpr h.2
    · exact h.1
  · rw [Fintype.sum_bool, coin_true, coin_false]
    ring

theorem Law.eq_coin {p : Bool → ℝ} (h : Law p) : p = coin (p true) := by
  have ht := h.2
  rw [Fintype.sum_bool] at ht
  funext y
  cases y
  · rw [coin_false]
    linarith
  · rfl

theorem Law.at_prob {p : α → ℝ} (h : Law p) (i : α) : Prob (p i) := by
  refine ⟨h.1 i, ?_⟩
  calc
    _ ≤ ∑ j, p j := Finset.single_le_sum (f := p) (fun j _ => h.1 j) (Finset.mem_univ i)
    _ = 1 := h.2

theorem avg_const {p : α → ℝ} (h : Law p) (c : ℝ) :
    avg p (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, h.2, one_mul]

theorem avg_scale (p v : α → ℝ) (c : ℝ) :
    avg p (fun i => c * v i) = c * avg p v := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem avg_sub (p v w : α → ℝ) :
    avg p (fun i => v i - w i) = avg p v - avg p w := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_add (p v w : α → ℝ) :
    avg p (fun i => v i + w i) = avg p v + avg p w := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_swap (p : α → ℝ) (q : β → ℝ) (f : α → β → ℝ) :
    avg p (fun i => avg q (f i)) = avg q (fun j => avg p (fun i => f i j)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem avg_mono {p v w : α → ℝ} (hp : Law p) (h : ∀ i, v i ≤ w i) :
    avg p v ≤ avg p w :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

theorem Law.bind {p : α → ℝ} {k : α → β → ℝ} (hp : Law p)
    (hk : ∀ i, Law (k i)) : Law (bind p k) := by
  constructor
  · intro y
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) ((hk i).1 y)
  · simp only [FCInv.bind, avg]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun i => (hk i).2, mul_one, hp.2]

theorem sum_product (p : α → ℝ) (q : β → ℝ) :
    (∑ ij : α × β, p ij.1 * q ij.2) = (∑ i, p i) * ∑ j, q j := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem Law.independent {p : α → ℝ} {q : β → ℝ} (hp : Law p) (hq : Law q) :
    Law (independent p q) := by
  refine ⟨fun ij => mul_nonneg (hp.1 ij.1) (hq.1 ij.2), ?_⟩
  simp only [FCInv.independent, sum_product, hp.2, hq.2, one_mul]

/-- Three disjoint branches. The last branch receives the unused mass. -/
def mix (w t : ℝ) (p q r : α → ℝ) (i : α) : ℝ :=
  w * p i + t * q i + (1 - w - t) * r i

theorem law_mix {w t : ℝ} {p q r : α → ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hle : w + t ≤ 1) (hp : Law p) (hq : Law q) (hr : Law r) :
    Law (mix w t p q r) := by
  constructor
  · intro i
    exact add_nonneg (add_nonneg (mul_nonneg hw (hp.1 i)) (mul_nonneg ht (hq.1 i)))
      (mul_nonneg (by linarith) (hr.1 i))
  · simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2, hr.2]
    ring

end Finite

section Matrices
variable {α β : Type}

/-- Kronecker product with the two coordinates kept as a pair. -/
def kron (A : α → α → ℝ) (B : β → β → ℝ) (i j : α × β) : ℝ :=
  A i.1 j.1 * B i.2 j.2

def ident [DecidableEq α] (i j : α) : ℝ := if i = j then 1 else 0

variable [Fintype α] [Fintype β]

def comp (A B : α → α → ℝ) (i k : α) : ℝ := ∑ j, A i j * B j k

theorem comp_kron (A B : α → α → ℝ) (C D : β → β → ℝ) :
    comp (kron A C) (kron B D) = kron (comp A B) (comp C D) := by
  funext i k
  simp only [comp, kron, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem kron_ident [DecidableEq α] [DecidableEq β] :
    kron (ident : α → α → ℝ) (ident : β → β → ℝ) = ident := by
  funext i j
  simp only [kron, ident, Prod.ext_iff]
  split_ifs <;> simp_all

theorem cancel_avg [DecidableEq α] {A B : α → α → ℝ} (h : comp A B = ident)
    (v : α → ℝ) (i : α) : avg (A i) (fun j => avg (B j) v) = v i := by
  calc
    _ = ∑ k, comp A B i k * v k := by
      simp only [avg, comp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = v i := by simp [h, ident]

def rowNorm (A : α → α → ℝ) (i : α) : ℝ := ∑ j, |A i j|

theorem kron_rowNorm (A : α → α → ℝ) (B : β → β → ℝ) (i : α × β) :
    rowNorm (kron A B) i = rowNorm A i.1 * rowNorm B i.2 := by
  simp only [rowNorm, kron, abs_mul]
  exact sum_product (fun x => |A i.1 x|) (fun y => |B i.2 y|)

theorem rowNorm_sub_ident [DecidableEq α] (A : α → α → ℝ) (i : α)
    (h : 1 ≤ A i i) :
    rowNorm (fun x y => A x y - ident x y) i = rowNorm A i - 1 := by
  have single : ∀ j, |A i j - ident i j| = |A i j| - ident i j := by
    intro j
    by_cases hij : i = j
    · subst j
      rw [show ident i i = 1 from if_pos rfl, abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (show 0 ≤ A i i by linarith)]
    · simp [ident, hij]
  simp only [rowNorm, single, Finset.sum_sub_distrib]
  simp [ident]

end Matrices

section Noise

abbrev Context := Bool × Bool

def noise (e : ℝ) (i j : Bool) : ℝ := if i = j then 1 - e else e

def undo (e : ℝ) (i j : Bool) : ℝ := (if i = j then 1 - e else -e) / (1 - 2*e)

def Q (e : ℝ) := kron (noise e) (noise e)

def R (e : ℝ) := kron (undo e) (undo e)

variable {e : ℝ}

theorem law_noise (he : Prob e) (i : Bool) : Law (noise e i) := by
  constructor
  · intro j
    unfold noise
    split
    · exact sub_nonneg.mpr he.2
    · exact he.1
  · cases i <;> simp [Fintype.sum_bool, noise]

theorem law_Q (he : Prob e) (d : Context) : Law (Q e d) :=
  (law_noise he d.1).independent (law_noise he d.2)

theorem noise_undo (he : 1 - 2*e ≠ 0) : comp (noise e) (undo e) = ident := by
  funext i j
  cases i <;> cases j <;> simp [comp, Fintype.sum_bool, noise, undo, ident] <;>
    field_simp <;> ring

theorem undo_noise (he : 1 - 2*e ≠ 0) : comp (undo e) (noise e) = ident := by
  funext i j
  cases i <;> cases j <;> simp [comp, Fintype.sum_bool, noise, undo, ident] <;>
    field_simp <;> ring

theorem QR (he : 1 - 2*e ≠ 0) : comp (Q e) (R e) = ident := by
  rw [Q, R, comp_kron, noise_undo he, kron_ident]

theorem RQ (he : 1 - 2*e ≠ 0) : comp (R e) (Q e) = ident := by
  rw [Q, R, comp_kron, undo_noise he, kron_ident]

theorem undo_norm (h0 : 0 ≤ e) (h : e < 1/2) (i : Bool) :
    rowNorm (undo e) i = 1 / (1 - 2*e) := by
  have ha : 0 ≤ 1 - e := by linarith
  have hd : 0 ≤ 1 - 2*e := by linarith
  cases i <;> simp [rowNorm, Fintype.sum_bool, undo, abs_div,
    abs_of_nonneg ha, abs_of_nonneg hd, abs_of_nonneg h0] <;> ring

theorem undo_diag (h0 : 0 ≤ e) (h : e < 1/2) (i : Bool) :
    1 ≤ undo e i i := by
  rw [undo, if_pos rfl, le_div_iff (by linarith : 0 < 1 - 2*e)]
  linarith

/-- All rows attain the same distance from the identity. -/
theorem inverse_distance (h0 : 0 ≤ e) (h : e < 1/2) (i : Context) :
    rowNorm (fun x y => R e x y - ident x y) i = 1 / (1 - 2*e)^2 - 1 := by
  have hdiag : 1 ≤ R e i i := one_le_mul_of_one_le_of_one_le
    (undo_diag h0 h i.1) (undo_diag h0 h i.2)
  rw [rowNorm_sub_ident _ i hdiag, R, kron_rowNorm, undo_norm h0 h, undo_norm h0 h]
  rw [← sq, div_pow, one_pow]

theorem inverse_error (h0 : 0 ≤ e) (h : e ≤ 1/256) (i : Context) :
    rowNorm (fun x y => R e x y - ident x y) i ≤ 6*e := by
  rw [inverse_distance h0 (by linarith), sub_le_iff_le_add,
    div_le_iff (pow_pos (by linarith : 0 < 1 - 2*e) 2)]
  have h1 : 0 ≤ e * (2 - 20*e) := mul_nonneg h0 (by linarith)
  linarith [show 0 ≤ e^3 from pow_nonneg h0 3]

def flipRate (j : ℕ) : ℝ := (1/2 : ℝ)^j / 256

theorem flipRate_valid (j : ℕ) : 0 < flipRate j ∧ flipRate j ≤ 1/256 := by
  unfold flipRate
  exact ⟨div_pos (pow_pos (by norm_num) _) (by norm_num),
    div_le_div_of_nonneg_right (pow_le_one _ (by norm_num) (by norm_num)) (by norm_num)⟩

end Noise

section Correction
variable {α σ : Type} [Fintype α] [Fintype σ]

def regularWeight (e : ℝ) : ℝ := 1 - 64*e

def correctionWeight (e θ : ℝ) : ℝ := 128*e*θ

/-- Equation (10), before averaging over either random draw. -/
def correction (A : α → α → ℝ) (e : ℝ) (v : α → ℝ) (i : α) : ℝ :=
  (avg (A i) v - regularWeight e * v i) / (128*e)

theorem weights {e θ : ℝ} (h0 : 0 ≤ e) (h : e ≤ 1/256)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1/2) :
    0 ≤ regularWeight e ∧ 0 ≤ correctionWeight e θ ∧
      regularWeight e + correctionWeight e θ ≤ 1 := by
  unfold regularWeight correctionWeight
  refine ⟨by linarith, mul_nonneg (by linarith) ht, ?_⟩
  linarith [mul_le_mul_of_nonneg_left ht' h0]

theorem avg_bound (p v : α → ℝ) {c : ℝ} (hv : ∀ j, |v j| ≤ c) :
    |avg p v| ≤ (∑ j, |p j|) * c := by
  unfold avg
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

theorem correction_error [DecidableEq α] {A : α → α → ℝ} {e : ℝ}
    (he : 0 < e) (i : α)
    (hr : rowNorm (fun x y => A x y - ident x y) i ≤ 6*e)
    {v : α → ℝ} (hv : ∀ j, |v j| ≤ 5/3) :
    |correction A e v i - v i / 2| ≤ 10/128 := by
  let p := fun j => A i j - ident i j
  have diff : avg p v = avg (A i) v - v i := by
    simp only [avg, p, sub_mul, Finset.sum_sub_distrib]
    simp [ident]
  have eqn : correction A e v i - v i / 2 = avg p v / (128*e) := by
    rw [diff, correction, regularWeight]
    field_simp
    ring
  have hd : 0 < 128*e := by linarith
  rw [eqn, abs_div, abs_of_pos hd, div_le_iff hd]
  refine (avg_bound p v hv).trans ?_
  change rowNorm (fun x y => A x y - ident x y) i * (5/3) ≤ _
  linarith

/-- The correction is strictly internal even at the extreme permitted biases. -/
theorem correction_interval [DecidableEq α] {A : α → α → ℝ} {e : ℝ}
    (he : 0 < e) (i : α)
    (hr : rowNorm (fun x y => A x y - ident x y) i ≤ 6*e)
    {v : α → ℝ} (hv : ∀ j, 1/3 ≤ v j ∧ v j ≤ 5/3) :
    17/192 ≤ correction A e v i ∧ correction A e v i ≤ 175/192 := by
  have ha : ∀ j, |v j| ≤ 5/3 := by
    intro j
    rw [abs_of_nonneg (show 0 ≤ v j by linarith [(hv j).1])]
    exact (hv j).2
  obtain ⟨l, u⟩ := abs_le.mp (correction_error he i hr ha)
  constructor <;> linarith [(hv i).1, (hv i).2]

theorem avg_div (p v : α → ℝ) (c : ℝ) :
    avg p (fun i => v i / c) = avg p v / c := by
  simp only [avg, ← mul_div_assoc, Finset.sum_div]

/-- Averaging the independent signal commutes with the signed inverse. -/
theorem correction_mean (A : α → α → ℝ) (e : ℝ) (p : σ → ℝ)
    (v : σ → α → ℝ) (i : α) :
    avg p (fun z => correction A e (v z) i) =
      correction A e (fun j => avg p (fun z => v z j)) i := by
  unfold correction
  rw [avg_div, avg_sub, avg_scale, avg_swap p (A i) v]

/-- The response to any guess row, before using the inverse property. -/
theorem corrected_response (q : α → ℝ) (A : α → α → ℝ)
    {e : ℝ} (he : 0 < e) (θ : ℝ)
    (p : σ → ℝ) (v : σ → α → ℝ) (target : α → ℝ)
    (hmean : ∀ i, avg p (fun z => v z i) = target i) :
    regularWeight e * avg q (fun i => θ * target i) +
      correctionWeight e θ * avg q (fun i => avg p (fun z => correction A e (v z) i)) =
      θ * avg q (fun i => avg (A i) target) := by
  have hfun : (fun i => avg p (fun z => v z i)) = target := funext hmean
  simp only [correction_mean, hfun]
  unfold correction correctionWeight
  rw [avg_scale, avg_div, avg_sub, avg_scale]
  field_simp
  ring

/-- Cancellation needs only a right inverse. Positivity is proved separately. -/
theorem corrected_exact [DecidableEq α] {T A : α → α → ℝ}
    (hinv : comp T A = ident) {e : ℝ} (he : 0 < e) (θ : ℝ)
    (p : σ → ℝ) (v : σ → α → ℝ) (target : α → ℝ)
    (hmean : ∀ i, avg p (fun z => v z i) = target i) (d : α) :
    regularWeight e * avg (T d) (fun i => θ * target i) +
      correctionWeight e θ * avg (T d) (fun i => avg p (fun z => correction A e (v z) i)) =
      θ * target d := by
  rw [corrected_response (T d) A he θ p v target hmean, cancel_avg hinv]

end Correction

section Signals

def sign (x : Bool) : ℝ := if x then 1 else -1

@[simp] theorem abs_sign (x : Bool) : |sign x| = 1 := by cases x <;> norm_num [sign]

/-- A constant on the two diagonal contexts, identity on both off-diagonals. -/
def g (d : Context) (x : ℝ) : ℝ := if d.1 = d.2 then sign d.1 else x

def F (s : Bool) (b x : ℝ) (d : Context) : ℝ := 1 + sign s * b * g d x

def output (d : Context) (f : Bool) : Bool := if f then d.2 else d.1

theorem g_output (d : Context) (f : Bool) (hd : d ≠ (true, false)) :
    g d (sign f) = sign (output d f) := by
  rcases d with ⟨m, p⟩
  cases m <;> cases p <;> cases f <;> simp_all [g, output, sign]

def amplitude (b : ℝ) : ℝ := 3*b/2

def signDraw (a : ℝ) (f : Bool) := coin ((1 + a * sign f)/2)

theorem law_signDraw {a : ℝ} (ha : Prob a) (f : Bool) : Law (signDraw a f) := by
  apply law_coin
  have hb : |a * sign f| ≤ 1 := by
    rw [abs_mul, abs_sign, mul_one, abs_of_nonneg ha.1]
    exact ha.2
  obtain ⟨l, u⟩ := abs_le.mp hb
  constructor <;> linarith

theorem signDraw_mean (a : ℝ) (f : Bool) :
    avg (signDraw a f) sign = a * sign f := by
  simp [avg, Fintype.sum_bool, signDraw, sign]
  ring

variable {b θ e : ℝ}

theorem amplitude_prob (hb : 0 < b) (hu : b ≤ 1/2) : Prob (amplitude b) := by
  unfold amplitude
  constructor <;> linarith

theorem F_input (hb : 0 ≤ b) (hu : b ≤ 1/2) (s f : Bool) (d : Context) :
    1/2 ≤ F s b (sign f) d ∧ F s b (sign f) d ≤ 3/2 := by
  have hg : |g d (sign f)| = 1 := by unfold g; split <;> exact abs_sign _
  have bound : |sign s * b * g d (sign f)| ≤ 1/2 := by
    rw [abs_mul, abs_mul, abs_sign, hg, abs_of_nonneg hb, one_mul, mul_one]
    exact hu
  obtain ⟨l, u⟩ := abs_le.mp bound
  unfold F
  constructor <;> linarith

theorem rare_mass (hb : 0 ≤ b) (hu : b ≤ 1/2) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (s f : Bool) (d : Context) :
    Prob (θ * F s b (sign f) d) ∧ θ * F s b (sign f) d ≤ 3*θ/2 := by
  obtain ⟨lo, hi⟩ := F_input hb hu s f d
  have hi' := mul_le_mul_of_nonneg_left hi ht
  exact ⟨⟨mul_nonneg ht (by linarith), by linarith⟩, by linarith⟩

def features (s : Bool) (b : ℝ) (z : Bool) := F s b (sign z / amplitude b)

theorem features_bounds (hb : 0 < b) (hu : b ≤ 1/2) (s z : Bool) (d : Context) :
    1/3 ≤ features s b z d ∧ features s b z d ≤ 5/3 := by
  have ha : 0 < amplitude b := by unfold amplitude; linarith
  have bound : |sign s * b * g d (sign z / amplitude b)| ≤ 2/3 := by
    rw [abs_mul, abs_mul, abs_sign, abs_of_pos hb, one_mul]
    unfold g
    split
    · rw [abs_sign, mul_one]
      linarith
    · rw [abs_div, abs_sign, abs_of_pos ha, ← mul_div_assoc, div_le_iff ha]
      unfold amplitude
      linarith
  obtain ⟨l, u⟩ := abs_le.mp bound
  unfold features F
  constructor <;> linarith

theorem features_mean (hb : 0 < b) (hu : b ≤ 1/2) (s f : Bool) (d : Context) :
    avg (signDraw (amplitude b) f) (fun z => features s b z d) = F s b (sign f) d := by
  have ha : 0 < amplitude b := by unfold amplitude; linarith
  have hp := law_signDraw (amplitude_prob hb hu) f
  have hg : avg (signDraw (amplitude b) f) (fun z => g d (sign z / amplitude b)) =
      g d (sign f) := by
    unfold g
    by_cases h : d.1 = d.2
    · simp only [if_pos h, avg_const hp]
    · simp only [if_neg h, avg_div, signDraw_mean]
      field_simp
  unfold features F
  rw [avg_add, avg_const hp, avg_scale, hg]

def correctCoin (e b : ℝ) (s : Bool) (i : Context) (z : Bool) :=
  coin (correction (R e) e (features s b z) i)

theorem correctCoin_interval (he : 0 < e) (he' : e ≤ 1/256)
    (hb : 0 < b) (hu : b ≤ 1/2) (s : Bool) (i : Context) (z : Bool) :
    17/192 ≤ correctCoin e b s i z true ∧ correctCoin e b s i z true ≤ 175/192 :=
  correction_interval he i (inverse_error he.le he' i) (features_bounds hb hu s z)

theorem law_correctCoin (he : 0 < e) (he' : e ≤ 1/256)
    (hb : 0 < b) (hu : b ≤ 1/2) (s : Bool) (i : Context) (z : Bool) :
    Law (correctCoin e b s i z) := by
  obtain ⟨lo, hi⟩ := correctCoin_interval he he' hb hu s i z
  change 17/192 ≤ correction _ _ _ _ at lo
  change correction _ _ _ _ ≤ 175/192 at hi
  apply law_coin
  constructor <;> linarith

end Signals

section Candidates

variable {α β : Type} [Fintype α] [Fintype β]

theorem avg_independent (p : α → ℝ) (q : β → ℝ) (v : α × β → ℝ) :
    avg (independent p q) v = avg p (fun x => avg q (fun y => v (x,y))) := by
  simp only [avg, Fintype.sum_prod_type, independent, mul_assoc, Finset.mul_sum]

theorem avg_fst (p : α → ℝ) {q : β → ℝ} (hq : Law q) (v : α → ℝ) :
    avg (independent p q) (fun t => v t.1) = avg p v := by
  simp only [avg_independent, avg_const hq]

theorem avg_snd {p : α → ℝ} (hp : Law p) (q : β → ℝ) (v : β → ℝ) :
    avg (independent p q) (fun t => v t.2) = avg q v := by
  simp only [avg_independent, avg_const hp]

def point (x y : Bool) : ℝ := if x = y then 1 else 0

theorem law_point (x : Bool) : Law (point x) := by
  constructor
  · intro y
    unfold point
    split <;> norm_num
  · simp [point]

def hit (x : Bool) := point x true

theorem avg_hit (p : ℝ) : avg (coin p) hit = p := by
  simp [avg, Fintype.sum_bool, hit, point]

/-- Negative constant, input-dependent candidate, positive constant. -/
abbrev Triple := Bool × Bool × Bool

def pick (t : Triple) (i : Context) : Bool :=
  if i.1 = i.2 then (if i.1 then t.2.2 else t.1) else t.2.1

def agree (t : Triple) : Bool := (t.1 == t.2.1) && (t.2.1 == t.2.2)

def consult (t : Triple) : ℝ := if agree t then 0 else 1

def marginals (p : Triple → ℝ) (θ b : ℝ) (s f : Bool) : Prop :=
  ∀ i, avg p (fun t => hit (pick t i)) = θ * F s b (sign f) i

/-- The middle draw is the conditional pair draw, with both constants fresh. -/
def candidates (θ b : ℝ) (s f : Bool) :=
  independent (coin (θ * F s b (sign f) (false,false)))
    (independent (coin (θ * F s b (sign f) (false,true)))
      (coin (θ * F s b (sign f) (true,true))))

variable {θ b : ℝ} {s f : Bool} {p : Triple → ℝ}

theorem candidate_spec (hb : 0 ≤ b) (hu : b ≤ 1/2) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (s f : Bool) : Law (candidates θ b s f) ∧ marginals (candidates θ b s f) θ b s f := by
  have h i := law_coin (rare_mass hb hu ht ht' s f i).1
  have hn := h (false,false)
  have hx := h (false,true)
  have hp := h (true,true)
  refine ⟨hn.independent (hx.independent hp), ?_⟩
  rintro ⟨x,y⟩
  cases x <;> cases y
  · exact (avg_fst _ (hx.independent hp) hit).trans (avg_hit _)
  · exact (avg_snd hn _ (fun t : Bool × Bool => hit t.1)).trans
      ((avg_fst _ hp hit).trans (avg_hit _))
  · exact (avg_snd hn _ (fun t : Bool × Bool => hit t.1)).trans
      ((avg_fst _ hp hit).trans (avg_hit _))
  · exact (avg_snd hn _ (fun t : Bool × Bool => hit t.2)).trans
      ((avg_snd hx _ hit).trans (avg_hit _))

/-- No independence among the three candidates is required for this bound. -/
theorem consult_bound (hp : Law p) (hm : marginals p θ b s f)
    (hb : 0 ≤ b) (hu : b ≤ 1/2) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2) :
    avg p consult ≤ 9*θ/2 := by
  have union : ∀ t, consult t ≤ hit (pick t (false,false)) +
      hit (pick t (false,true)) + hit (pick t (true,true)) := by
    rintro ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> norm_num [consult, agree, pick, hit, point]
  refine (avg_mono hp union).trans ?_
  rw [avg_add, avg_add, hm, hm, hm]
  have hi i := (rare_mass hb hu ht ht' s f i).2
  linarith [hi (false,false), hi (false,true), hi (true,true)]

/-- Consult the context only on disagreement. -/
def regularStep (q : Context → ℝ) (t : Triple) : Bool → ℝ :=
  if agree t then point t.1 else bind q (fun i => point (pick t i))

def regular (p : Triple → ℝ) (q : Context → ℝ) := bind p (regularStep q)

theorem regularStep_eq {q : Context → ℝ} (hq : Law q) (t : Triple) :
    regularStep q t = bind q (fun i => point (pick t i)) := by
  unfold regularStep
  split
  · rename_i h
    have hall : ∀ i, pick t i = t.1 := by
      simp only [agree, Bool.and_eq_true, beq_iff_eq] at h
      intro i
      unfold pick
      split_ifs <;> simp_all
    funext y
    simp only [bind, hall, avg_const hq]
  · rfl

theorem law_regular {q : Context → ℝ} (hp : Law p) (hq : Law q) :
    Law (regular p q) := by
  refine hp.bind (fun t => ?_)
  rw [regularStep_eq hq]
  exact hq.bind (fun i => law_point _)

theorem regular_rare {q : Context → ℝ} (hq : Law q) (hm : marginals p θ b s f) :
    regular p q true = avg q (fun i => θ * F s b (sign f) i) := by
  simp only [regular, bind, regularStep_eq hq]
  change avg p (fun t => avg q (fun i => hit (pick t i))) = _
  rw [avg_swap p q (fun t i => hit (pick t i))]
  exact congrArg (avg q) (funext hm)

end Candidates

section Sampler
variable {e θ b : ℝ} {s f : Bool} {p : Triple → ℝ}

/-- Both the row of context guesses and the sign distribution are fixed
    given the input. In particular the sign law cannot depend on the guess. -/
def repair (q : Context → ℝ) (e b : ℝ) (s f : Bool) :=
  bind q (fun i => bind (signDraw (amplitude b) f) (correctCoin e b s i))

def sampler (p : Triple → ℝ) (q : Context → ℝ) (e θ b : ℝ) (s f : Bool) :=
  mix (regularWeight e) (correctionWeight e θ)
    (regular p q) (repair q e b s f) (coin 0)

theorem law_repair {q : Context → ℝ} (hq : Law q) (he : 0 < e) (he' : e ≤ 1/256)
    (hb : 0 < b) (hu : b ≤ 1/2) (s f : Bool) : Law (repair q e b s f) :=
  hq.bind fun i => (law_signDraw (amplitude_prob hb hu) f).bind
    (law_correctCoin he he' hb hu s i)

theorem law_sampler {q : Context → ℝ} (hp : Law p) (hq : Law q)
    (he : 0 < e) (he' : e ≤ 1/256) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (hb : 0 < b) (hu : b ≤ 1/2) (s f : Bool) : Law (sampler p q e θ b s f) := by
  obtain ⟨hw, hc, hle⟩ := weights he.le he' ht ht'
  exact law_mix hw hc hle (law_regular hp hq) (law_repair hq he he' hb hu s f)
    (law_coin ⟨le_rfl, zero_le_one⟩)

theorem sampler_response {q : Context → ℝ} (hq : Law q) (hm : marginals p θ b s f)
    (he : 0 < e) (hb : 0 < b) (hu : b ≤ 1/2) :
    sampler p q e θ b s f true = θ * avg q (fun i => avg (R e i) (F s b (sign f))) := by
  rw [sampler, mix, regular_rare hq hm, coin_true, mul_zero, add_zero]
  exact corrected_response q (R e) he θ (signDraw (amplitude b) f)
    (features s b) _ (features_mean hb hu s f)

/-- Equality of both output masses, including the leftover common branch.
    Any coupling of the three candidates with the correct marginals works. -/
theorem sampler_exact (hp : Law p) (hm : marginals p θ b s f)
    (he : 0 < e) (he' : e ≤ 1/256) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (hb : 0 < b) (hu : b ≤ 1/2) (d : Context) :
    sampler p (Q e d) e θ b s f = coin (θ * F s b (sign f) d) := by
  have hq := law_Q (e := e) ⟨he.le, by linarith⟩ d
  have hl := law_sampler hp hq he he' ht ht' hb hu s f
  apply hl.eq_coin.trans
  apply congrArg coin
  rw [sampler, mix, regular_rare hq hm, coin_true, mul_zero, add_zero]
  exact corrected_exact (QR (e := e) (by linarith)) he θ
    (signDraw (amplitude b) f) (features s b) _ (features_mean hb hu s f) d

/-- Instantiate the matched rare/common pair at any dyadic scale. -/
def pair (j : ℕ) (θ b : ℝ) (s f : Bool) (d : Context) :=
  sampler (candidates θ b s f) (Q (flipRate j) d) (flipRate j) θ b s f

theorem pair_spec (ht : 0 ≤ θ) (ht' : θ ≤ 1/2) (hb : 0 < b) (hu : b ≤ 1/2)
    (j : ℕ) (s f : Bool) (d : Context) :
    Law (pair j θ b s f d) ∧
    pair j θ b s f d = coin (θ * F s b (sign f) d) ∧
    avg (candidates θ b s f) consult ≤ 9*θ/2 := by
  obtain ⟨hp, hm⟩ := candidate_spec hb.le hu ht ht' s f
  obtain ⟨he, he'⟩ := flipRate_valid j
  have hq := law_Q (e := flipRate j) ⟨he.le, by linarith⟩ d
  exact ⟨law_sampler hp hq he he' ht ht' hb hu s f,
    sampler_exact hp hm he he' ht ht' hb hu d, consult_bound hp hm hb.le hu ht ht'⟩

/-- Monotonicity excludes the reverse context. Flow balance recovers the
    common letter with its own bias magnitude. -/
theorem matched_rows {c : ℝ} (ht : 0 ≤ θ) (ht' : θ ≤ 1/2) (hb : 0 < b)
    (hu : b ≤ 1/2) (flow : θ*b = (1-θ)*c) (j : ℕ) (s f : Bool) (d : Context)
    (hd : d ≠ (true,false)) :
    pair j θ b s f d true = θ * (1 + sign s * b * sign (output d f)) ∧
    pair j θ b s f d false = (1-θ) * (1 - sign s * c * sign (output d f)) := by
  rw [(pair_spec ht ht' hb hu j s f d).2.1, coin_true, coin_false, F, g_output d f hd]
  refine ⟨rfl, ?_⟩
  linarith [congrArg (fun a => a * sign s * sign (output d f)) flow]

end Sampler

section SharedFlip

/- A failure case. The true context is (false,false). Flip both bits on a
   single common Bernoulli event and keep the original product-based repair. -/
def shared (e : ℝ) (i : Context) : ℝ := if i.1 = i.2 then noise e false i.1 else 0

variable {e θ b : ℝ}

theorem law_shared (he : Prob e) : Law (shared e) := by
  constructor
  · intro i
    unfold shared
    split
    · exact (law_noise he false).1 _
    · exact le_rfl
  · simp [Fintype.sum_prod_type, Fintype.sum_bool, shared, noise]

theorem shared_marginals (e : ℝ) :
    bind (shared e) (fun i => point i.1) = noise e false ∧
    bind (shared e) (fun i => point i.2) = noise e false := by
  constructor <;> funext x <;> cases x <;>
    simp [bind, avg, Fintype.sum_prod_type, Fintype.sum_bool, shared, noise, point]

theorem shared_response (he : 0 < e) (he' : e ≤ 1/256) (b : ℝ) (i : Context) :
    avg (R e i) (F true b (sign false)) = 1 - b + 2*b * R e i (true,true) := by
  have hq := law_Q (e := e) ⟨he.le, by linarith⟩
  have hconst : avg (R e i) (fun _ => 1 - b) = 1 - b := by
    have hc := cancel_avg (RQ (e := e) (by linarith)) (fun _ => 1 - b) i
    simpa only [fun j => avg_const (hq j)] using hc
  have hF : F true b (sign false) =
      fun j => 1 - b + 2*b * ident (true,true) j := by
    funext j
    rcases j with ⟨x,y⟩
    cases x <;> cases y <;> simp [F, g, sign, ident] <;> ring
  rw [hF, avg_add, hconst, avg_scale]
  simp [avg, ident]

theorem shared_bias (he : 0 < e) (he' : e ≤ 1/256) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (hb : 0 < b) (hu : b ≤ 1/2) :
    sampler (candidates θ b true false) (shared e) e θ b true false true -
      θ * F true b (sign false) (false,false) =
      θ * (2*b) * (e*(1-e)) / (1-2*e)^2 := by
  have hm := (candidate_spec hb.le hu ht ht' true false).2
  have hq := law_shared (e := e) ⟨he.le, by linarith⟩
  rw [sampler_response hq hm he hb hu]
  simp only [shared_response he he', avg_add, avg_const hq, avg_scale]
  have hd : 1 - 2*e ≠ 0 := by linarith
  simp [avg, Fintype.sum_prod_type, Fintype.sum_bool, shared, noise, R, kron, undo, F, g, sign]
  field_simp
  ring

theorem shared_failure (he : 0 < e) (he' : e ≤ 1/256) (ht : 0 < θ) (ht' : θ ≤ 1/2)
    (hb : 0 < b) (hu : b ≤ 1/2) :
    θ * F true b (sign false) (false,false) <
      sampler (candidates θ b true false) (shared e) e θ b true false true := by
  rw [← sub_pos, shared_bias he he' ht.le ht' hb hu]
  exact div_pos (mul_pos (mul_pos ht (mul_pos (by norm_num) hb))
    (mul_pos he (by linarith))) (pow_pos (by linarith) _)

end SharedFlip

section SmallBias

/-- Within a selected pair, pay for the sign on mass 2 θ b / u.
    Calling the rare outcome true or false is determined by its orientation. -/
def smallPair (u θ b : ℝ) (s h : Bool) :=
  mix (2*θ*b/u) (θ - θ*b/u) (signDraw u (s == h)) (point true) (point false)

variable {u θ b : ℝ}

theorem small_weights (hu : 0 < u) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (hb : 0 ≤ b) (hbu : b ≤ u) :
    0 ≤ 2*θ*b/u ∧ 0 ≤ θ - θ*b/u ∧ 2*θ*b/u + (θ - θ*b/u) ≤ 1 ∧
    1 - 2*θ*b/u - (θ - θ*b/u) = 1 - θ - θ*b/u := by
  have hc : θ*b/u ≤ θ := (div_le_iff hu).mpr (mul_le_mul_of_nonneg_left hbu ht)
  refine ⟨div_nonneg (mul_nonneg (by linarith) hb) hu.le, sub_nonneg.mpr hc, ?_, ?_⟩
  · rw [show 2*θ*b/u = 2*(θ*b/u) by ring]
    linarith
  · ring

theorem small_exact (hu : 0 < u) (hu' : u ≤ 1/2) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (hb : 0 ≤ b) (hbu : b ≤ u) (s h : Bool) :
    Law (smallPair u θ b s h) ∧
    smallPair u θ b s h = coin (θ * (1 + sign s * b * sign h)) := by
  obtain ⟨hw, hc, hsum, _⟩ := small_weights hu ht ht' hb hbu
  have hl : Law (smallPair u θ b s h) :=
    law_mix hw hc hsum (law_signDraw ⟨hu.le, by linarith⟩ _) (law_point _) (law_point _)
  refine ⟨hl, hl.eq_coin.trans (congrArg coin ?_)⟩
  have hs : sign (s == h) = sign s * sign h := by
    cases s <;> cases h <;> norm_num [sign]
  simp [smallPair, mix, signDraw, point, hs]
  field_simp
  ring

end SmallBias

section Timeout

/-- One trial hits with probability p. After a miss, stop with probability q. -/
def denom (p q : ℝ) : ℝ := q + (1-q)*p

def hitChance (p q : ℝ) : ℝ := p / denom p q

def retry (p q : ℝ) : ℝ := (1-p)*(1-q)

def capped (p q finish : ℝ) : ℕ → ℝ
  | 0 => finish
  | n+1 => p + retry p q * capped p q finish n

def calls (p q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1 + retry p q * calls p q n

variable {p q : ℝ}

theorem denom_pos (hp : 0 ≤ p) (hq : 0 < q) (hq' : q ≤ 1) : 0 < denom p q :=
  add_pos_of_pos_of_nonneg hq (mul_nonneg (sub_nonneg.mpr hq') hp)

theorem retry_bounds (hp : Prob p) (hq : q ≤ 1) : 0 ≤ retry p q ∧ retry p q ≤ 1-q := by
  have h := sub_nonneg.mpr hq
  exact ⟨mul_nonneg (sub_nonneg.mpr hp.2) h, mul_le_of_le_one_left h (by linarith [hp.1])⟩

theorem hit_prob (hp : Prob p) (hq : 0 < q) (hq' : q ≤ 1) : Prob (hitChance p q) := by
  have hd := denom_pos hp.1 hq hq'
  refine ⟨div_nonneg hp.1 hd.le, (div_le_iff hd).mpr ?_⟩
  unfold denom
  linarith [mul_nonneg hq.le (sub_nonneg.mpr hp.2)]

/-- A finite cap with a full-read completion has the exact geometric hit law. -/
theorem capped_hit (hp : Prob p) (hq : 0 < q) (hq' : q ≤ 1) (n : ℕ) :
    capped p q (hitChance p q) n = hitChance p q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [capped, ih, hitChance, retry]
    have hd := denom_pos hp.1 hq hq'
    field_simp
    unfold denom
    ring

theorem cap_bounds (hp : Prob p) (hq : 0 < q) (hq' : q ≤ 1) (n : ℕ) :
    capped p q 1 n - capped p q 0 n = retry p q ^ n ∧
    retry p q ^ n ≤ (1-q)^n ∧ calls p q n ≤ 1/q := by
  obtain ⟨hr, hr'⟩ := retry_bounds hp hq'
  refine ⟨?_, pow_le_pow_left hr hr' n, ?_⟩
  · induction n with
    | zero => simp [capped]
    | succ n ih =>
      rw [capped, capped, pow_succ, ← ih]
      ring
  · induction n with
    | zero => exact div_nonneg zero_le_one hq.le
    | succ n ih =>
      rw [calls]
      have h := mul_le_mul_of_nonneg_left ih hr
      have h' := mul_le_mul_of_nonneg_right hr' (div_nonneg zero_le_one hq.le : 0 ≤ 1/q)
      have hid : 1 + (1-q) * (1/q) = 1/q := by field_simp
      linarith

theorem hit_gap {p₀ p₁ l : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hl : 0 ≤ l)
    (h₀ : 0 ≤ p₀) (u₀ : p₀ ≤ 3*q/2) (h₁ : 0 ≤ p₁) (u₁ : p₁ ≤ 3*q/2)
    (hg : 2*l*q ≤ p₁-p₀) :
    2*l/(5/2)^2 ≤ hitChance p₁ q - hitChance p₀ q := by
  have d₀ := denom_pos h₀ hq hq'
  have d₁ := denom_pos h₁ hq hq'
  have diff : hitChance p₁ q - hitChance p₀ q =
      q*(p₁-p₀)/(denom p₁ q * denom p₀ q) := by
    unfold hitChance
    field_simp
    unfold denom
    ring
  have upper : ∀ r, 0 ≤ r → r ≤ 3*q/2 → denom r q ≤ 5*q/2 := by
    intro r hr hu
    unfold denom
    linarith [mul_nonneg hq.le hr]
  have hd := mul_le_mul (upper p₁ h₁ u₁) (upper p₀ h₀ u₀) d₀.le (by linarith)
  rw [diff, le_div_iff (mul_pos d₁ d₀)]
  calc
    _ ≤ 2*l/(5/2)^2 * (5*q/2 * (5*q/2)) :=
      mul_le_mul_of_nonneg_left hd (div_nonneg (by linarith) (sq_nonneg _))
    _ = q*(2*l*q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg hq.le

end Timeout

section Assembly

variable {Y K : Type} [Fintype Y] [Fintype K] [DecidableEq Y]

/-- Forget the split index. Several different pairs may produce the same letter. -/
def assemble (free : Y → ℝ) (name : K × Bool → Y) (m : K → ℝ)
    (draw : K → Bool → ℝ) (y : Y) : ℝ :=
  free y + ∑ t : K × Bool, if name t = y then m t.1 * draw t.1 t.2 else 0

theorem avg_assemble (free : Y → ℝ) (name : K × Bool → Y) (m : K → ℝ)
    (draw : K → Bool → ℝ) (v : Y → ℝ) :
    avg (assemble free name m draw) v =
      avg free v + ∑ k, m k * avg (draw k) (fun r => v (name (k,r))) := by
  simp only [avg, assemble, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  simp [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_add]

theorem sum_assemble (free : Y → ℝ) (name : K × Bool → Y) (m : K → ℝ)
    {draw : K → Bool → ℝ} (hd : ∀ k, Law (draw k)) :
    ∑ y, assemble free name m draw y = (∑ y, free y) + ∑ k, m k := by
  have h := avg_assemble free name m draw (fun _ => 1)
  simp only [avg, mul_one, fun k => (hd k).2] at h
  exact h

/-- Input data for the matching in (8). Only the unbiased masses are
    partitioned here. Recovery of both tilted rows is a conclusion. -/
structure Split (p bias : Y → ℝ) (K : Type) [Fintype K] where
  name : K × Bool → Y
  free : Y → ℝ
  m : K → ℝ
  θ : K → ℝ
  b : K → ℝ
  s : K → Bool
  free_nn : ∀ y, 0 ≤ free y
  m_nn : ∀ k, 0 ≤ m k
  rare : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1/2
  bound : ∀ k, 0 ≤ b k ∧ b k ≤ 1/2
  partition : assemble free name m (fun k => coin (θ k)) = p
  unbiased : ∀ y, free y * bias y = 0
  orientation : ∀ k, bias (name (k,true)) = sign (s k) * b k
  balance : ∀ k, θ k * bias (name (k,true)) + (1-θ k) * bias (name (k,false)) = 0

namespace Split
variable {p bias : Y → ℝ} (a : Split p bias K)

theorem total (hp : Law p) : (∑ y, a.free y) + ∑ k, a.m k = 1 := by
  have hc (k : K) := law_coin (p := a.θ k) ⟨(a.rare k).1, by linarith [(a.rare k).2]⟩
  rw [← sum_assemble a.free a.name a.m hc, a.partition, hp.2]

theorem flow : ∑ k, a.m k * a.θ k * a.b k = avg p (fun y => |bias y|) / 2 := by
  have hz : avg a.free (fun y => |bias y|) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    simpa only [abs_mul, abs_of_nonneg (a.free_nn y), abs_zero] using congrArg abs (a.unbiased y)
  have hpair (k : K) : avg (coin (a.θ k)) (fun r => |bias (a.name (k,r))|) =
      2 * a.θ k * a.b k := by
    have hs : |bias (a.name (k,true))| = a.b k := by
      rw [a.orientation, abs_mul, abs_sign, one_mul, abs_of_nonneg (a.bound k).1]
    have h := congrArg abs (eq_neg_of_add_eq_zero_left (a.balance k))
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (a.rare k).1, hs,
      abs_of_nonneg (show 0 ≤ 1 - a.θ k by linarith [(a.rare k).2])] at h
    rw [avg, Fintype.sum_bool, coin_true, coin_false, hs, ← h]
    ring
  have hv := avg_assemble a.free a.name a.m (fun k => coin (a.θ k)) (fun y => |bias y|)
  rw [a.partition, hz, zero_add] at hv
  rw [hv, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [hpair]
  ring

def draw (u : ℝ) (j : K → ℕ) (f : Bool) (d : Context) (k : K) :=
  if a.b k ≤ u then smallPair u (a.θ k) (a.b k) (a.s k) (output d f)
  else pair (j k) (a.θ k) (a.b k) (a.s k) f d

theorem draw_spec {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2)
    (j : K → ℕ) (f : Bool) (d : Context) (hd : d ≠ (true,false)) (k : K) :
    Law (a.draw u j f d k) ∧
    a.draw u j f d k = coin (a.θ k * (1 + sign (a.s k) * a.b k * sign (output d f))) := by
  obtain ⟨ht, ht'⟩ := a.rare k
  obtain ⟨hb, hb'⟩ := a.bound k
  unfold draw
  split
  · rename_i h
    exact small_exact hu hu' ht ht' hb h _ _
  · rename_i h
    obtain ⟨hl, heq, _⟩ := pair_spec ht ht' (lt_trans hu (lt_of_not_ge h)) hb' (j k) (a.s k) f d
    rw [F, g_output d f hd] at heq
    exact ⟨hl, heq⟩

def channel (u : ℝ) (j : K → ℕ) (f : Bool) (d : Context) :=
  assemble a.free a.name a.m (a.draw u j f d)

theorem channel_exact (hp : Law p) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2)
    (j : K → ℕ) (f : Bool) (d : Context) (hd : d ≠ (true,false)) :
    Law (a.channel u j f d) ∧
    ∀ y, a.channel u j f d y = p y * (1 + bias y * sign (output d f)) := by
  have h k := a.draw_spec hu hu' j f d hd k
  constructor
  · constructor
    · intro y
      apply add_nonneg (a.free_nn y)
      apply Finset.sum_nonneg
      intro t _
      split
      · exact mul_nonneg (a.m_nn t.1) ((h t.1).1.1 t.2)
      · exact le_rfl
    · exact (sum_assemble a.free a.name a.m (fun k => (h k).1)).trans (a.total hp)
  · have each (t : K × Bool) : a.draw u j f d t.1 t.2 =
        coin (a.θ t.1) t.2 * (1 + bias (a.name t) * sign (output d f)) := by
      rcases t with ⟨k,r⟩
      change a.draw u j f d k r = coin (a.θ k) r * (1 + bias (a.name (k,r)) * _)
      rw [(h k).2, ← a.orientation]
      cases r
      · rw [coin_false, coin_false]
        linarith [congrArg (fun v => v * sign (output d f)) (a.balance k)]
      · rfl
    intro y
    have hy := congrFun a.partition y
    rw [← hy]
    unfold channel assemble
    rw [add_mul, Finset.sum_mul]
    congr 1
    · linarith [congrArg (fun v => v * sign (output d f)) (a.unbiased y)]
    · apply Finset.sum_congr rfl
      intro t _
      by_cases heq : a.name t = y
      · rw [if_pos heq, if_pos heq, each, heq, mul_assoc]
      · simp only [if_neg heq, zero_mul]

end Split
end Assembly

#print axioms comp_kron
#print axioms noise_undo
#print axioms undo_noise
#print axioms QR
#print axioms RQ
#print axioms inverse_distance
#print axioms inverse_error
#print axioms weights
#print axioms correction_error
#print axioms corrected_exact
#print axioms features_bounds
#print axioms features_mean
#print axioms correctCoin_interval
#print axioms regular_rare
#print axioms consult_bound
#print axioms law_sampler
#print axioms sampler_exact
#print axioms pair_spec
#print axioms matched_rows
#print axioms shared_marginals
#print axioms shared_bias
#print axioms shared_failure
#print axioms small_exact
#print axioms hit_prob
#print axioms capped_hit
#print axioms cap_bounds
#print axioms hit_gap
#print axioms Split.flow
#print axioms Split.channel_exact

end FCInv
