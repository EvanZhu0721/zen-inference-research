import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exact amplification at one cutoff

The sample space is a finite table of independent raw candidates, including
padding and failed verifications. Costs count hidden sites. All probabilities
are real. In particular there is no assumption about a machine RNG.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace ExactAmplification

section Finite

variable {A : Type} [Fintype A] {p : A → ℝ}

def IsLaw (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def avg (p f : A → ℝ) : ℝ := ∑ a, p a * f a

theorem avg_const (hp : IsLaw p) (b : ℝ) : avg p (fun _ => b) = b := by
  rw [avg, ← sum_mul, hp.2, one_mul]

theorem avg_add (p f g : A → ℝ) :
    avg p (fun a => f a + g a) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (p f g : A → ℝ) :
    avg p (fun a => f a - g a) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_scale (p : A → ℝ) (b : ℝ) (f : A → ℝ) :
    avg p (fun a => b * f a) = b * avg p f := by
  simp only [avg, mul_sum, mul_left_comm b]

theorem avg_le (hp : IsLaw p) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    avg p f ≤ avg p g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hp.1 a)

theorem avg_nonneg (hp : IsLaw p) {f : A → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ avg p f :=
  sum_nonneg fun a _ => mul_nonneg (hp.1 a) (h a)

/-- Product measure on the actual ordered table, including repeated entries. -/
def iid (p : A → ℝ) (n : ℕ) (t : Fin n → A) : ℝ := ∏ i, p (t i)

theorem iid_law (hp : IsLaw p) (n : ℕ) : IsLaw (iid p n) := by
  refine ⟨fun t => prod_nonneg fun i _ => hp.1 (t i), ?_⟩
  unfold iid
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : A) => p a)]
  simp [hp.2]

def tally (b : A → ℝ) {n : ℕ} (t : Fin n → A) : ℝ := ∑ i, b (t i)

private def prepend {n : ℕ} : ((Fin n → A) × A) ≃ (Fin (n+1) → A) where
  toFun x := Fin.cons x.2 x.1
  invFun t := (fun i => t i.succ, t 0)
  left_inv := by
    rintro ⟨t,a⟩
    simp
  right_inv := by
    intro t
    funext i
    cases i using Fin.cases <;> simp

private theorem avg_succ (p : A → ℝ) (n : ℕ) (F : (Fin (n+1) → A) → ℝ) :
    avg (iid p (n+1)) F =
      avg (iid p n) (fun t => avg p (fun a => F (Fin.cons a t))) := by
  unfold avg
  rw [← (prepend (A := A) (n := n)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  change iid p (n+1) (Fin.cons a t) * F (Fin.cons a t) = _
  unfold iid
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

@[simp] private theorem tally_cons (b : A → ℝ) {n : ℕ} (a : A) (t : Fin n → A) :
    tally b (Fin.cons a t) = b a + tally b t := by
  rw [tally, Fin.sum_univ_succ]
  simp [tally]

/-- The Bernoulli recursion is derived from the product law. -/
theorem count_step (hp : IsLaw p) {b : A → ℝ} (hb : ∀ a, b a = 0 ∨ b a = 1)
    (n : ℕ) (f : ℝ → ℝ) :
    avg (iid p (n+1)) (fun t => f (tally b t)) =
      avg p b * avg (iid p n) (fun t => f (1 + tally b t)) +
      (1 - avg p b) * avg (iid p n) (fun t => f (tally b t)) := by
  rw [avg_succ, ← avg_scale, ← avg_scale, ← avg_add]
  congr 1
  funext t
  simp only [tally_cons]
  have split : (fun a => f (b a + tally b t)) =
      fun a => f (1 + tally b t) * b a + f (tally b t) * (1 - b a) := by
    funext a
    rcases hb a with h | h <;> simp [h]
  rw [split, avg_add, avg_scale, avg_scale, avg_sub, avg_const hp]
  ring

theorem count_mean (hp : IsLaw p) {b : A → ℝ} (hb : ∀ a, b a = 0 ∨ b a = 1)
    (n : ℕ) : avg (iid p n) (fun t => tally b t) = n * avg p b := by
  induction n with
  | zero => simp [avg, tally]
  | succ n ih =>
    rw [count_step hp hb n (fun z => z), avg_add, avg_const (iid_law hp n), ih]
    push_cast
    ring

/-- A free centering parameter also handles the shifted square used in clipping. -/
theorem count_square (hp : IsLaw p) {b : A → ℝ} (hb : ∀ a, b a = 0 ∨ b a = 1)
    (n : ℕ) (z : ℝ) :
    avg (iid p n) (fun t => (tally b t - z)^2) =
      (n * avg p b - z)^2 + n * avg p b * (1 - avg p b) := by
  induction n generalizing z with
  | zero => simp [avg, tally, iid]
  | succ n ih =>
    rw [count_step hp hb n (fun x => (x - z)^2)]
    simp only [show ∀ x : ℝ, 1 + x - z = x - (z-1) by intro x; ring,
      ih, Nat.cast_succ]
    ring


private theorem mark_step (hp : IsLaw p) {b m : A → ℝ}
    (hb : ∀ a, b a = 0 ∨ b a = 1) (hm : ∀ a, b a = 0 → m a = 0)
    (n : ℕ) (f : ℝ → ℝ) :
    avg (iid p (n+1)) (fun t => tally m t * f (tally b t)) =
      avg p m * avg (iid p n) (fun t => f (1 + tally b t)) +
      avg p b * avg (iid p n) (fun t => tally m t * f (1 + tally b t)) +
      (1 - avg p b) * avg (iid p n) (fun t => tally m t * f (tally b t)) := by
  rw [avg_succ, ← avg_scale, ← avg_scale, ← avg_scale, ← avg_add, ← avg_add]
  congr 1
  funext t
  simp only [tally_cons]
  have split : (fun a => (m a + tally m t) * f (b a + tally b t)) =
      fun a => f (1 + tally b t) * m a + (tally m t * f (1 + tally b t)) * b a +
        (tally m t * f (tally b t)) * (1 - b a) := by
    funext a
    rcases hb a with h | h
    · simp [h, hm a h]
    · simp [h, add_mul, mul_comm]
  rw [split, avg_add, avg_add, avg_scale, avg_scale, avg_scale, avg_sub, avg_const hp]
  ring

/-- A mark carried only by hits retains its share against every count statistic. -/
theorem mark_identity (hp : IsLaw p) {b m : A → ℝ} {r : ℝ}
    (hb : ∀ a, b a = 0 ∨ b a = 1) (hm : ∀ a, b a = 0 → m a = 0)
    (hr : avg p m = r * avg p b) (n : ℕ) (f : ℝ → ℝ) :
    avg (iid p n) (fun t => tally m t * f (tally b t)) =
      r * avg (iid p n) (fun t => tally b t * f (tally b t)) := by
  induction n generalizing f with
  | zero => simp [avg, tally]
  | succ n ih =>
    rw [mark_step hp hb hm, mark_step hp hb (fun _ h => h), hr,
      ih (fun x => f (1 + x)), ih f]
    ring

/-- Uniform selection among successful positions, thinned by a function of the count. -/
theorem uniform_share (hp : IsLaw p) {b m : A → ℝ} {r : ℝ}
    (hb : ∀ a, b a = 0 ∨ b a = 1) (hm : ∀ a, b a = 0 → m a = 0)
    (hr : avg p m = r * avg p b) (n : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    avg (iid p n) (fun t => f (tally b t) * (tally m t / tally b t)) =
      r * avg (iid p n) (fun t => f (tally b t)) := by
  have mul : ∀ x : ℝ, x * (f x / x) = f x := by
    intro x
    by_cases h : x = 0
    · simp [h, hf]
    · exact mul_div_cancel₀ _ h
  have eq := mark_identity hp hb hm hr n (fun x => f x / x)
  simp only [mul] at eq
  rw [← eq]
  congr 1
  funext t
  ring

/-- Sum against the binomial law, with both endpoint probabilities allowed. -/
def binomial (p : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * p^k * (1-p)^(n-k) * f k

private theorem binomial_step (p : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    binomial p (n+1) f = p * binomial p n (fun z => f (1+z)) +
      (1-p) * binomial p n f := by
  unfold binomial
  rw [sum_range_succ', mul_sum, mul_sum]
  -- Align the second sum with indices 1,...,n+1 by appending the zero term.
  let g := fun k : ℕ => (1-p) * ((n.choose k : ℝ) * p^k * (1-p)^(n-k) * f k)
  have align : ∑ k ∈ range (n+1), g k =
      (∑ k ∈ range (n+1), g (k+1)) + g 0 := by
    rw [← sum_range_succ', sum_range_succ g (n+1)]
    simp [g, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
  rw [align, ← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl ?_
    intro k _
    dsimp [g]
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, Nat.cast_add,
      Nat.cast_one, add_comm (k : ℝ) 1, pow_succ]
    by_cases h : k + 1 ≤ n
    · have shift : n - k = (n - (k+1)) + 1 := by omega
      rw [shift, pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
      simp
      ring
  · simp [g, pow_succ]
    ring

theorem count_binomial (hp : IsLaw p) {b : A → ℝ} (hb : ∀ a, b a = 0 ∨ b a = 1)
    (n : ℕ) (f : ℝ → ℝ) :
    avg (iid p n) (fun t => f (tally b t)) = binomial (avg p b) n f := by
  induction n generalizing f with
  | zero => simp [avg, tally, iid, binomial]
  | succ n ih =>
    rw [count_step hp hb, binomial_step, ih (fun x => f (1+x)), ih f]

end Finite

section Estimates

variable {A : Type} [Fintype A] {p : A → ℝ} {D ε σ x : ℝ} {n : ℕ}

def q (ε : ℝ) := 1 - 2 * ε
def beta (ε : ℝ) := q ε / (1 - ε)
def clip (ε z : ℝ) := min 1 (beta ε * z)
def trials (D σ : ℝ) : ℕ := ⌈D / σ^2⌉₊

/-- σ controls the standard deviation. The manuscript takes σ = ε. -/
structure Budget (D σ : ℝ) (n : ℕ) : Prop where
  pos : 0 < D
  radius : 0 < σ
  enough : D ≤ (n : ℝ) * σ^2

theorem ceil_budget (hd : 0 < D) (hs : 0 < σ) : Budget D σ (trials D σ) :=
  ⟨hd, hs, (div_le_iff (pow_pos hs 2)).mp (Nat.le_ceil _)⟩

theorem Budget.npos (H : Budget D σ n) : 0 < (n : ℝ) := by
  have h := H.pos.trans_le H.enough
  exact pos_of_mul_pos_left h (sq_nonneg σ)

theorem scaled_moments (hp : IsLaw p) {b : A → ℝ} (hb : ∀ a, b a = 0 ∨ b a = 1)
    (hmean : avg p b = x / D) (H : Budget D σ n) :
    avg (iid p n) (fun t => D / n * tally b t) = x ∧
    avg (iid p n) (fun t => (D / n * tally b t - x)^2) = x * (D-x) / n := by
  have hn := H.npos.ne'
  have hd := H.pos.ne'
  constructor
  · rw [avg_scale, count_mean hp hb, hmean]
    field_simp
    ring
  · have shift (a : ℝ) : (D / n * a - x)^2 = (D / n)^2 * (a - n * (x / D))^2 := by
      rw [← mul_pow]
      congr 1
      field_simp
      ring
    simp only [shift]
    rw [avg_scale, count_square hp hb, hmean]
    field_simp
    ring

theorem variance_bound (H : Budget D σ n) (hx1 : x ≤ 1) :
    x * (D - x) / n ≤ σ^2 := by
  apply (div_le_iff H.npos).mpr
  have h := mul_le_mul_of_nonneg_right hx1 H.pos.le
  nlinarith [H.enough, sq_nonneg x]

structure Rate (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε < 1/2

theorem Rate.rest (R : Rate ε) : 0 < 1 - ε := by linarith [R.small]
theorem Rate.qpos (R : Rate ε) : 0 < q ε := by unfold q; linarith [R.small]
theorem Rate.qle (R : Rate ε) : q ε ≤ 1 := by unfold q; linarith [R.pos]

theorem clip_range (R : Rate ε) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ clip ε z ∧ clip ε z ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg (div_nonneg R.qpos.le R.rest.le) hz), min_le_left _ _⟩

/-- The positive-part bound uses a shifted square and no square roots. -/
theorem pointwise_gap (R : Rate ε) (hs : 0 < σ) (hx1 : x ≤ 1) (z : ℝ) :
    0 ≤ q ε * z - (1-ε) * clip ε z ∧
    4 * σ * (q ε * z - (1-ε) * clip ε z) ≤ q ε * (z - x + σ)^2 := by
  have id : (1-ε) * (beta ε * z) = q ε * z := by
    rw [← mul_assoc, beta, mul_div_cancel₀ _ R.rest.ne']
  have lo := mul_le_mul_of_nonneg_left (min_le_right 1 (beta ε * z)) R.rest.le
  refine ⟨sub_nonneg.mpr (lo.trans_eq id), ?_⟩
  unfold clip
  rcases le_total (beta ε * z) 1 with h | h
  · rw [min_eq_right h, id, sub_self, mul_zero]
    exact mul_nonneg R.qpos.le (sq_nonneg _)
  rw [min_eq_left h, mul_one]
  have hqx : q ε * x ≤ 1 - ε := by
    have h' := mul_le_mul_of_nonneg_left hx1 R.qpos.le
    unfold q at *
    linarith [R.pos]
  calc
    _ ≤ 4 * σ * (q ε * (z - x)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    _ ≤ _ := by
      have := mul_nonneg R.qpos.le (sq_nonneg (z - x - σ))
      linarith

/-- Any unbiased estimator with this second moment admits the same correction. -/
theorem clipping_error (hp : IsLaw p) (R : Rate ε) (hs : 0 < σ) (hx1 : x ≤ 1)
    {Z : A → ℝ} (hmean : avg p Z = x) (hvar : avg p (fun a => (Z a - x)^2) ≤ σ^2) :
    0 ≤ q ε * x - (1-ε) * avg p (fun a => clip ε (Z a)) ∧
    q ε * x - (1-ε) * avg p (fun a => clip ε (Z a)) ≤ q ε * σ / 2 := by
  let L := fun a => q ε * Z a - (1-ε) * clip ε (Z a)
  have eq : avg p L = q ε * x - (1-ε) * avg p (fun a => clip ε (Z a)) := by
    dsimp only [L]
    rw [avg_sub, avg_scale, avg_scale, hmean]
  rw [← eq]
  refine ⟨avg_nonneg hp (fun a => (pointwise_gap R hs hx1 (Z a)).1), ?_⟩
  have shift : avg p (fun a => (Z a - x + σ)^2) ≤ 2 * σ^2 := by
    simp only [show ∀ z : ℝ, (z + σ)^2 = z^2 + (2 * σ) * z + σ^2 by intro z; ring]
    rw [avg_add, avg_add, avg_scale, avg_sub, avg_const hp, avg_const hp, hmean]
    linarith
  have pos : 0 < 4 * σ := by linarith
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = avg p (fun a => (4 * σ) * L a) := (avg_scale _ _ _).symm
    _ ≤ avg p (fun a => q ε * (Z a - x + σ)^2) :=
      avg_le hp fun a => (pointwise_gap R hs hx1 (Z a)).2
    _ = q ε * avg p (fun a => (Z a - x + σ)^2) := avg_scale _ _ _
    _ ≤ q ε * (2 * σ^2) := mul_le_mul_of_nonneg_left shift R.qpos.le
    _ = _ := by ring

end Estimates

section Candidates

variable {C : Type} [Fintype C]

/-- Complete a vector of label masses by putting the surplus on null. -/
def pad (u : C → ℝ) : Option C → ℝ
  | none => 1 - ∑ c, u c
  | some c => u c

theorem pad_law {u : C → ℝ} (h : ∀ c, 0 ≤ u c) (hs : ∑ c, u c ≤ 1) :
    IsLaw (pad u) := by
  constructor
  · rintro (_|c)
    · exact sub_nonneg.mpr hs
    · exact h c
  · rw [Fintype.sum_option]
    simp [pad]

/-- The public list already omits prefix conflicts and ineligible entries.
The Boolean test is performed only on the drawn candidate. -/
structure Row (C : Type) [Fintype C] where
  u : C → ℝ
  good : C → Bool
  nonneg : ∀ c, 0 ≤ u c
  total : (∑ c, if good c then u c else 0) ≤ 1

namespace Row

variable (a : Row C) {D ε σ : ℝ} {n : ℕ}

def w (c : C) := if a.good c then a.u c else 0
def x := ∑ c, a.w c
def draw (D : ℝ) := pad (fun c => a.u c / D)
def hit : Option C → ℝ
  | none => 0
  | some c => if a.good c then 1 else 0

theorem w_nonneg (c : C) : 0 ≤ a.w c := by
  unfold w
  split
  · exact a.nonneg c
  · exact le_rfl

theorem x_nonneg : 0 ≤ a.x := sum_nonneg fun c _ => a.w_nonneg c
theorem x_le : a.x ≤ 1 := a.total

theorem share_mul (c : C) : a.w c / a.x * a.x = a.w c := by
  by_cases h : a.x = 0
  · have hw : a.w c ≤ a.x := single_le_sum (fun i _ => a.w_nonneg i) (mem_univ c)
    rw [h, mul_zero]
    exact le_antisymm (a.w_nonneg c) (hw.trans_eq h)
  · exact div_mul_cancel₀ _ h

theorem draw_law (hd : 0 < D) (hu : ∑ c, a.u c ≤ D) : IsLaw (a.draw D) := by
  apply pad_law (fun c => div_nonneg (a.nonneg c) hd.le)
  rw [← sum_div]
  exact (div_le_one hd).mpr hu

theorem hit_bit (o : Option C) : a.hit o = 0 ∨ a.hit o = 1 := by
  cases o with
  | none => exact Or.inl rfl
  | some c => simp [hit]

theorem avg_hit (D : ℝ) : avg (a.draw D) a.hit = a.x / D := by
  rw [avg, Fintype.sum_option, x, sum_div]
  simp only [hit, mul_zero, zero_add]
  apply sum_congr rfl
  intro c _
  cases h : a.good c <;> simp [w, h, draw, pad]

abbrev Table (C : Type) (n : ℕ) := Fin n → Option C

def law (D : ℝ) (n : ℕ) := iid (a.draw D) n
def hits {n : ℕ} (t : Table C n) := tally a.hit t

theorem hits_nonneg (t : Table C n) : 0 ≤ a.hits t := by
  unfold hits tally
  apply sum_nonneg
  intro i _
  rcases a.hit_bit (t i) with h | h <;> simp [h]

variable [DecidableEq C]

def mark (c : C) (o : Option C) := if o = some c then a.hit o else 0
def share (t : Table C n) (c : C) := tally (a.mark c) t / a.hits t

/-- Each successful position receives exactly 1/X before thinning. -/
def position (t : Table C n) (i : Fin n) := a.hit (t i) / a.hits t

theorem position_law (t : Table C n) (hx : 0 < a.hits t) : IsLaw (a.position t) := by
  constructor
  · intro i
    apply div_nonneg _ hx.le
    rcases a.hit_bit (t i) with h | h <;> simp [h]
  · unfold position
    rw [← sum_div]
    exact div_self hx.ne'

theorem position_label (t : Table C n) (c : C) :
    (∑ i, if t i = some c then a.position t i else 0) = a.share t c := by
  simp only [position, share, tally, mark, sum_div]
  apply sum_congr rfl
  intro i _
  by_cases h : t i = some c <;> simp [h]

theorem mark_mean (c : C) (D : ℝ) :
    avg (a.draw D) (a.mark c) = a.w c / a.x * avg (a.draw D) a.hit := by
  rw [a.avg_hit, ← mul_div_assoc, a.share_mul]
  simp only [avg, mark, mul_ite, mul_zero, Fintype.sum_ite_eq']
  cases h : a.good c <;> simp [w, h, draw, pad, hit]

theorem share_nonneg (t : Table C n) (c : C) : 0 ≤ a.share t c := by
  refine div_nonneg (sum_nonneg fun i _ => ?_) (a.hits_nonneg t)
  unfold mark
  split
  · rcases a.hit_bit (t i) with h | h <;> simp [h]
  · exact le_rfl

theorem share_sum (t : Table C n) : ∑ c, a.share t c = a.hits t / a.hits t := by
  unfold share
  rw [← sum_div]
  congr 1
  unfold tally
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases t i <;> simp [mark, hit]

theorem thinned_label (hd : 0 < D) (hu : ∑ i, a.u i ≤ D)
    (n : ℕ) (c : C) (f : ℝ → ℝ) (hf : f 0 = 0) :
    avg (a.law D n) (fun t => f (a.hits t) * a.share t c) =
      a.w c / a.x * avg (a.law D n) (fun t => f (a.hits t)) := by
  apply uniform_share (a.draw_law hd hu) a.hit_bit _ (a.mark_mean c D) n f hf
  intro o ho
  simp [mark, ho]

/-- Only a positive-probability event is conditioned on. -/
theorem conditional_label (hd : 0 < D) (hu : ∑ i, a.u i ≤ D)
    (n : ℕ) (c : C) {k : ℕ} (hk : 0 < k)
    (hevent : 0 < avg (a.law D n) (fun t => if a.hits t = k then 1 else 0)) :
    avg (a.law D n) (fun t => if a.hits t = k then a.share t c else 0) /
      avg (a.law D n) (fun t => if a.hits t = k then 1 else 0) = a.w c / a.x := by
  apply (div_eq_iff hevent.ne').mpr
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := a.thinned_label hd hu n c (fun z => if z = k then 1 else 0)
    (by simp [hk'.ne])
  simpa only [ite_mul, one_mul, zero_mul] using h

end Row
end Candidates

section Algorithm

variable {C : Type} [Fintype C] {a : Row C} {D ε σ : ℝ} {n : ℕ}

def thin (D ε : ℝ) (n : ℕ) (k : ℝ) := clip ε (D / n * k)

namespace Row

/-- Only the full-read branch needs the input-dependent binomial sum. -/
def y (a : Row C) (D ε : ℝ) (n : ℕ) :=
  (1-ε) * binomial (a.x / D) n (thin D ε n)

def repair (a : Row C) (D ε : ℝ) (n : ℕ) := (q ε * a.x - a.y D ε n) / ε

def full (a : Row C) (D ε : ℝ) (n : ℕ) (c : C) :=
  a.repair D ε n * (a.w c / a.x)

variable [DecidableEq C]

def fast (a : Row C) (D ε : ℝ) (t : Table C n) (c : C) :=
  thin D ε n (a.hits t) * a.share t c

/-- The two padded kernels are sampled on mutually exclusive branches. -/
def output (a : Row C) (D ε : ℝ) (n : ℕ) (o : Option C) :=
  (1-ε) * avg (a.law D n) (fun t => pad (a.fast D ε t) o) +
    ε * pad (a.full D ε n) o

theorem fast_total (a : Row C) (D ε : ℝ) (t : Table C n) :
    ∑ c, a.fast D ε t c = thin D ε n (a.hits t) := by
  unfold fast
  rw [← mul_sum, share_sum]
  by_cases h : a.hits t = 0
  · simp [h, thin, clip]
  · rw [div_self h, mul_one]

end Row

/-- The public budget and the available correction mass are checked separately. -/
structure Plan (a : Row C) (D ε σ : ℝ) (n : ℕ) : Prop where
  rate : Rate ε
  budget : Budget D σ n
  fits : ∑ i, a.u i ≤ D
  room : q ε * σ ≤ 2 * ε

namespace Plan

theorem paper (R : Rate ε) (hd : 0 < D) (hu : ∑ i, a.u i ≤ D) :
    Plan a D ε ε (trials D ε) := by
  refine ⟨R, ceil_budget hd R.pos, hu, ?_⟩
  nlinarith [R.qle, R.pos]

theorem wider (R : Rate ε) (hd : 0 < D) (hu : ∑ i, a.u i ≤ D) :
    Plan a D ε (2 * ε) (trials D (2 * ε)) := by
  have h : 0 < 2 * ε := by linarith [R.pos]
  refine ⟨R, ceil_budget hd h, hu, ?_⟩
  exact mul_le_of_le_one_left h.le R.qle

theorem law (P : Plan a D ε σ n) : IsLaw (a.law D n) :=
  iid_law (a.draw_law P.budget.pos P.fits) n

theorem y_eq (P : Plan a D ε σ n) :
    a.y D ε n = (1-ε) * avg (a.law D n) (fun t => thin D ε n (a.hits t)) := by
  unfold Row.y Row.law Row.hits
  rw [count_binomial (a.draw_law P.budget.pos P.fits) a.hit_bit, a.avg_hit]

theorem thin_range (P : Plan a D ε σ n) (t : Row.Table C n) :
    0 ≤ thin D ε n (a.hits t) ∧ thin D ε n (a.hits t) ≤ 1 :=
  clip_range P.rate (mul_nonneg (div_nonneg P.budget.pos.le P.budget.npos.le)
    (a.hits_nonneg t))

theorem y_nonneg (P : Plan a D ε σ n) : 0 ≤ a.y D ε n := by
  rw [P.y_eq]
  exact mul_nonneg P.rate.rest.le (avg_nonneg P.law fun t => (P.thin_range t).1)

theorem gap (P : Plan a D ε σ n) :
    0 ≤ q ε * a.x - a.y D ε n ∧ q ε * a.x - a.y D ε n ≤ q ε * σ / 2 := by
  rw [P.y_eq]
  have M := scaled_moments (a.draw_law P.budget.pos P.fits) a.hit_bit
    (a.avg_hit D) P.budget
  exact clipping_error P.law P.rate P.budget.radius a.x_le M.1
    (M.2.le.trans (variance_bound P.budget a.x_le))

theorem repair_range (P : Plan a D ε σ n) :
    0 ≤ a.repair D ε n ∧ a.repair D ε n ≤ 1 := by
  exact ⟨div_nonneg P.gap.1 P.rate.pos.le,
    (div_le_one P.rate.pos).mpr (by linarith [P.gap.2, P.room])⟩

theorem zero_mass (P : Plan a D ε σ n) (hx : a.x = 0) :
    a.y D ε n = 0 ∧ a.repair D ε n = 0 := by
  have hy : a.y D ε n = 0 := by
    have h := P.gap.1
    rw [hx, mul_zero] at h
    linarith [P.y_nonneg]
  exact ⟨hy, by simp [Row.repair, hx, hy]⟩

theorem full_total (P : Plan a D ε σ n) :
    ∑ c, a.full D ε n c = a.repair D ε n := by
  unfold Row.full
  rw [← mul_sum, ← sum_div]
  change a.repair D ε n * (a.x / a.x) = _
  by_cases hx : a.x = 0
  · rw [(P.zero_mass hx).2, zero_mul]
  · rw [div_self hx, mul_one]

theorem full_law (P : Plan a D ε σ n) : IsLaw (pad (a.full D ε n)) := by
  apply pad_law
  · exact fun c => mul_nonneg P.repair_range.1 (div_nonneg (a.w_nonneg c) a.x_nonneg)
  · rw [P.full_total]
    exact P.repair_range.2

variable [DecidableEq C]

theorem fast_law (P : Plan a D ε σ n) (t : Row.Table C n) :
    IsLaw (pad (a.fast D ε t)) := by
  apply pad_law
  · exact fun c => mul_nonneg (P.thin_range t).1 (a.share_nonneg t c)
  · rw [a.fast_total]
    exact (P.thin_range t).2

theorem fast_mass (P : Plan a D ε σ n) (c : C) :
    (1-ε) * avg (a.law D n) (fun t => a.fast D ε t c) =
      a.y D ε n * (a.w c / a.x) := by
  unfold Row.fast
  rw [a.thinned_label P.budget.pos P.fits n c (thin D ε n) (by simp [thin, clip]), P.y_eq]
  ring

theorem exact_label (P : Plan a D ε σ n) (c : C) :
    a.output D ε n (some c) = q ε * a.w c := by
  simp only [Row.output, pad, P.fast_mass, Row.full, Row.repair]
  rw [← mul_assoc ε, mul_div_cancel₀ _ P.rate.pos.ne']
  calc
    _ = q ε * (a.w c / a.x * a.x) := by ring
    _ = _ := by rw [a.share_mul]

theorem exact_null (P : Plan a D ε σ n) :
    a.output D ε n none = 1 - q ε * a.x := by
  simp only [Row.output, pad, Row.fast_total, P.full_total, avg_sub, avg_const P.law]
  rw [mul_sub, ← P.y_eq, mul_sub, Row.repair, mul_div_cancel₀ _ P.rate.pos.ne']
  ring

theorem exact_output (P : Plan a D ε σ n) :
    a.output D ε n = pad (fun c => q ε * a.w c) := by
  funext o
  cases o with
  | some c => exact P.exact_label c
  | none => rw [P.exact_null, pad, ← mul_sum, Row.x]

theorem output_law (P : Plan a D ε σ n) : IsLaw (a.output D ε n) := by
  rw [P.exact_output]
  apply pad_law (fun c => mul_nonneg P.rate.qpos.le (a.w_nonneg c))
  rw [← mul_sum]
  exact (mul_le_of_le_one_right P.rate.qpos.le a.x_le).trans P.rate.qle

end Plan
end Algorithm


section Bits

abbrev Bits (j : ℕ) := Fin j → Bool
abbrev Mask (j : ℕ) := Fin j → Option Bool

variable {i j : ℕ} {C : Type} [Fintype C]

def sites (m : Mask j) := univ.filter fun k => m k ≠ none
def agrees (m : Mask j) (s : Bits j) : Bool :=
  decide (∀ k, m k ≠ none → m k = some (s k))

/-- Count completions without dividing by their cardinality. -/
theorem completion_count (m : Mask j) :
    (2 : ℝ)^(sites m).card * (∑ s : Bits j, if agrees m s then (1 : ℝ) else 0) =
    2^j := by
  let f := fun k (b : Bool) => if m k ≠ none → m k = some b then (1 : ℝ) else 0
  let g := fun k => if m k ≠ none then (2 : ℝ) else 1
  have factor (k : Fin j) : g k * (∑ b, f k b) = 2 := by
    rw [Fintype.sum_bool]
    rcases h : m k with _ | (_|_) <;> norm_num [g, f, h]
  have cnt : (∑ s : Bits j, if agrees m s then (1 : ℝ) else 0) =
      ∏ k, ∑ b, f k b := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro s _
    simp [f, prod_boole, agrees]
  have width : (2 : ℝ)^(sites m).card = ∏ k, g k := by
    dsimp only [g]
    rw [prod_ite]
    simp [sites]
  rw [width, cnt, ← prod_mul_distrib]
  simp only [factor, prod_const, card_univ, Fintype.card_fin]

/-- Prefix and suffix are arbitrary coordinate blocks. Only a subprobability
bound on all rows is needed, so unrelated certificates may be omitted. -/
structure Family (C : Type) [Fintype C] (i j : ℕ) where
  front : C → Mask i
  back : C → Mask j
  weight : C → ℝ
  nonneg : ∀ c, 0 ≤ weight c
  covers : ∀ (p : Bits i) (s : Bits j),
    (∑ c, if agrees (front c) p && agrees (back c) s then weight c else 0) ≤ 1

namespace Family

variable (F : Family C i j) (p : Bits i) (h : ℕ) (s : Bits j)

def active (c : C) : Bool :=
  agrees (F.front c) p && decide ((sites (F.back c)).card ≤ h)

def offer (c : C) := if F.active p h c then F.weight c else 0
def verify (c : C) := F.active p h c && agrees (F.back c) s

theorem offer_nonneg (c : C) : 0 ≤ F.offer p h c := by
  unfold offer
  split
  · exact F.nonneg c
  · exact le_rfl

theorem eligible_bound :
    (∑ c, if F.verify p h s c then F.offer p h c else 0) ≤ 1 := by
  refine (sum_le_sum ?_).trans (F.covers p s)
  intro c _
  by_cases ha : F.active p h c = true
  · have hf := (Bool.and_eq_true _ _).mp ha
    simp [verify, offer, ha, hf.1]
  · simp only [verify, Bool.and_eq_true, ha, false_and, if_false]
    split
    · exact F.nonneg c
    · exact le_rfl

def row : Row C where
  u := F.offer p h
  good := F.verify p h s
  nonneg := F.offer_nonneg p h
  total := F.eligible_bound p h s

theorem target (c : C) :
    (F.row p h s).w c =
      if F.active p h c && agrees (F.back c) s then F.weight c else 0 := by
  cases ha : F.active p h c <;> simp [Row.w, row, verify, offer, ha]

private theorem column (c : C) :
    (2 : ℝ)^j * F.offer p h c ≤
      2^h * ∑ t : Bits j, (F.row p h t).w c := by
  by_cases ha : F.active p h c = true
  · have hw : (sites (F.back c)).card ≤ h := of_decide_eq_true
      ((Bool.and_eq_true _ _).mp ha).2
    have hpow := pow_le_pow_right (show (1 : ℝ) ≤ 2 by norm_num) hw
    have hs : (∑ t : Bits j, (F.row p h t).w c) =
        (∑ t : Bits j, if agrees (F.back c) t then (1 : ℝ) else 0) * F.weight c := by
      rw [sum_mul]
      apply sum_congr rfl
      intro t _
      simp [target, ha, ite_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hpow
      (sum_nonneg fun t _ => (F.row p h t).w_nonneg c))
    rw [hs, ← mul_assoc, completion_count, offer, if_pos ha]
  · simp [offer, ha, target]

/-- Uniform completion of hidden sites bounds the public sampling mass. -/
theorem offer_bound : ∑ c, F.offer p h c ≤ (2 : ℝ)^h := by
  have hd : 0 < (2 : ℝ)^j := pow_pos (by norm_num) _
  apply le_of_mul_le_mul_left _ hd
  calc
    _ = ∑ c, (2 : ℝ)^j * F.offer p h c := mul_sum _ _ _
    _ ≤ ∑ c, (2 : ℝ)^h * ∑ t : Bits j, (F.row p h t).w c :=
      sum_le_sum fun c _ => F.column p h c
    _ = (2 : ℝ)^h * ∑ t : Bits j, (F.row p h t).x := by
      rw [← mul_sum, sum_comm]
      rfl
    _ ≤ (2 : ℝ)^h * ∑ _ : Bits j, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => (F.row p h t).x_le)
        (pow_nonneg (by norm_num) h)
    _ = _ := by simp [Bits, Fintype.card_fun, mul_comm]

/-- The entire proposal table is independent of the hidden row. -/
theorem public_law (s' : Bits j) (n : ℕ) :
    (F.row p h s).law (2^h) n = (F.row p h s').law (2^h) n := rfl

end Family
end Bits

section Queries

variable {C : Type} [Fintype C] {i j n : ℕ} {ε σ : ℝ}

theorem agrees_local {m : Mask j} {s s' : Bits j}
    (heq : ∀ k ∈ sites m, s k = s' k) : agrees m s = agrees m s' := by
  have same : (∀ k, m k ≠ none → m k = some (s k)) ↔
      (∀ k, m k ≠ none → m k = some (s' k)) := by
    constructor
    · intro ha k hk
      rw [← heq k (mem_filter.mpr ⟨mem_univ k, hk⟩)]
      exact ha k hk
    · intro ha k hk
      rw [heq k (mem_filter.mpr ⟨mem_univ k, hk⟩)]
      exact ha k hk
  simp only [agrees, same]

namespace Family

variable (F : Family C i j) (p : Bits i) (h : ℕ) (s : Bits j)

def inspectSites : Option C → Finset (Fin j)
  | none => ∅
  | some c => if F.active p h c then sites (F.back c) else ∅

def requested (t : Row.Table C n) :=
  univ.biUnion fun k => F.inspectSites p h (t k)

theorem inspect_bound (o : Option C) : (F.inspectSites p h o).card ≤ h := by
  cases o with
  | none => simp [inspectSites]
  | some c =>
    by_cases ha : F.active p h c = true
    · simp only [inspectSites, if_pos ha]
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp ha).2
    · simp [inspectSites, ha]

theorem hit_local (s' : Bits j) (o : Option C)
    (heq : ∀ k ∈ F.inspectSites p h o, s k = s' k) :
    (F.row p h s).hit o = (F.row p h s').hit o := by
  cases o with
  | none => rfl
  | some c =>
    by_cases ha : F.active p h c = true
    · simp only [inspectSites, if_pos ha] at heq
      simp only [Row.hit, row, verify, agrees_local heq]
    · simp [Row.hit, row, verify, ha]

/-- The fast kernel is completely determined by the cache and new reads,
even on tables having probability zero. -/
theorem fast_local [DecidableEq C] (s' : Bits j) (t : Row.Table C n)
    (cache : Finset (Fin j)) (hc : ∀ k ∈ cache, s k = s' k)
    (hr : ∀ k ∈ F.requested p h t \ cache, s k = s' k) (D ε : ℝ) :
    pad ((F.row p h s).fast D ε t) = pad ((F.row p h s').fast D ε t) := by
  have hitEq (l : Fin n) :
      (F.row p h s).hit (t l) = (F.row p h s').hit (t l) := by
    apply F.hit_local
    intro k hk
    by_cases hcache : k ∈ cache
    · exact hc k hcache
    · exact hr k (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l, mem_univ l, hk⟩, hcache⟩)
  apply congrArg pad
  funext c
  simp only [Row.fast, Row.share, Row.hits, tally, Row.mark, hitEq]

theorem new_reads (t : Row.Table C n) (cache : Finset (Fin j)) :
    (F.requested p h t \ cache).card ≤ h * n := by
  refine (card_le_card sdiff_subset).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ : Fin n, h := sum_le_sum fun k _ => F.inspect_bound p h (t k)
    _ = _ := by simp [Nat.mul_comm]

/-- Count the union of distinct new sites in the fast branch. The other
branch reads every remaining site. The same cache is fixed before either. -/
def cost (ε : ℝ) (n : ℕ) (cache : Finset (Fin j)) : ℝ :=
  (1-ε) * avg (iid (pad (fun c => F.offer p h c / 2^h)) n)
    (fun t => ((F.requested p h t \ cache).card : ℝ)) +
    ε * ((univ \ cache).card : ℝ)

theorem cost_bound (cache : Finset (Fin j)) (P : Plan (F.row p h s) (2^h) ε σ n) :
    F.cost p h ε n cache ≤ (h : ℝ) * n + ε * j := by
  have fastBound :
      avg ((F.row p h s).law (2^h) n)
        (fun t => ((F.requested p h t \ cache).card : ℝ)) ≤ (h : ℝ) * n := by
    refine le_trans (avg_le P.law (g := fun _ => (h : ℝ) * n) ?_) (avg_const P.law _).le
    intro t
    dsimp only
    exact_mod_cast F.new_reads p h t cache
  have fullBound : ((univ \ cache).card : ℝ) ≤ j := by
    have hcard := card_le_univ (univ \ cache)
    rw [Fintype.card_fin] at hcard
    exact_mod_cast hcard
  apply add_le_add _ (mul_le_mul_of_nonneg_left fullBound P.rate.pos.le)
  refine (mul_le_mul_of_nonneg_left fastBound P.rate.rest.le).trans ?_
  exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg h) (Nat.cast_nonneg n))
    (sub_le_self _ P.rate.pos.le)

theorem paper_plan (R : Rate ε) :
    Plan (F.row p h s) (2^h) ε ε (trials (2^h) ε) :=
  Plan.paper R (pow_pos (by norm_num) h) (F.offer_bound p h)

theorem wider_plan (R : Rate ε) :
    Plan (F.row p h s) (2^h) ε (2*ε) (trials (2^h) (2*ε)) :=
  Plan.wider R (pow_pos (by norm_num) h) (F.offer_bound p h)

variable [DecidableEq C]

/-- A joint guarantee on the same algorithm, for a fixed prefix, row and cache. -/
theorem at_budget (cache : Finset (Fin j)) (P : Plan (F.row p h s) (2^h) ε σ n) :
    let a := F.row p h s
    IsLaw (a.draw (2^h)) ∧
    (∀ t : Row.Table C n, IsLaw (pad (a.fast (2^h) ε t))) ∧
    IsLaw (pad (a.full (2^h) ε n)) ∧
    IsLaw (a.output (2^h) ε n) ∧
    a.output (2^h) ε n = pad (fun c => q ε *
      (if F.active p h c && agrees (F.back c) s then F.weight c else 0)) ∧
    0 ≤ q ε * a.x - a.y (2^h) ε n ∧
    q ε * a.x - a.y (2^h) ε n ≤ q ε * σ / 2 ∧
    F.cost p h ε n cache ≤ (h : ℝ) * n + ε * j := by
  refine ⟨(F.row p h s).draw_law P.budget.pos P.fits, P.fast_law, P.full_law,
    P.output_law, ?_, P.gap.1, P.gap.2, F.cost_bound p h s cache P⟩
  simp only [P.exact_output, target]

/-- Equation (2), including the null mass and the pre-correction error. -/
theorem one_cutoff (cache : Finset (Fin j)) (R : Rate ε) :
    let T := trials (2^h) ε
    let a := F.row p h s
    a.output (2^h) ε T = pad (fun c => q ε *
      (if F.active p h c && agrees (F.back c) s then F.weight c else 0)) ∧
    0 ≤ q ε * a.x - a.y (2^h) ε T ∧ q ε * a.x - a.y (2^h) ε T ≤ ε ∧
    F.cost p h ε T cache ≤ (h : ℝ) * T + ε * j := by
  obtain ⟨_, _, _, _, hout, hlo, hhi, hcost⟩ :=
    F.at_budget p h s cache (F.paper_plan p h s R)
  exact ⟨hout, hlo, hhi.trans (by nlinarith [R.pos, R.qle]), hcost⟩

/-- The same slope q with one quarter of the unrounded trial budget. -/
theorem fewer_trials (cache : Finset (Fin j)) (R : Rate ε) :
    let T := trials (2^h) (2*ε)
    let a := F.row p h s
    a.output (2^h) ε T = pad (fun c => q ε *
      (if F.active p h c && agrees (F.back c) s then F.weight c else 0)) ∧
    0 ≤ q ε * a.x - a.y (2^h) ε T ∧ q ε * a.x - a.y (2^h) ε T ≤ ε ∧
    F.cost p h ε T cache ≤ (h : ℝ) * T + ε * j := by
  obtain ⟨_, _, _, _, hout, hlo, hhi, hcost⟩ :=
    F.at_budget p h s cache (F.wider_plan p h s R)
  exact ⟨hout, hlo, hhi.trans (by nlinarith [R.pos, R.qle]), hcost⟩

end Family
end Queries


theorem quarter_budget (D ε : ℝ) : D / (2 * ε)^2 = (D / ε^2) / 4 := by
  ring

section Dependence

variable {C : Type} [Fintype C]

/-- A negative control. Every position receives the same raw draw. -/
def copiedMass (a : Row C) (ε : ℝ) (n : ℕ) :=
  (1-ε) * avg (a.draw 2) (fun o =>
    thin 2 ε n (a.hits (fun _ : Fin n => o)))

/-- At density 1/2, even a full-read branch that always succeeds cannot
compensate for perfect dependence, no matter how long the table is. -/
theorem copied_failure (a : Row C) (hu : ∑ c, a.u c ≤ 2) (hx : a.x = 1)
    {ε : ℝ} (R : Rate ε) (he : ε < 1/5) (n : ℕ) :
    copiedMass a ε n + ε < q ε * a.x := by
  have upper : avg (a.draw 2) (fun o =>
      thin 2 ε n (a.hits (fun _ : Fin n => o))) ≤ avg (a.draw 2) a.hit := by
    apply avg_le (a.draw_law (by norm_num) hu)
    intro o
    rcases a.hit_bit o with h | h
    · simp [thin, clip, Row.hits, tally, h]
    · rw [h]
      exact min_le_left _ _
  rw [a.avg_hit, hx] at upper
  rw [copiedMass, hx, q]
  linarith [mul_le_mul_of_nonneg_left upper R.rest.le]

/-- One eligible label of weight one, accepted on this row. -/
def singletonRow : Row Unit where
  u := fun _ => 1
  good := fun _ => true
  nonneg := by simp
  total := by simp

theorem copied_example {ε : ℝ} (R : Rate ε) (he : ε < 1/5) (n : ℕ) :
    copiedMass singletonRow ε n + ε < q ε := by
  have hx : singletonRow.x = 1 := by simp [Row.x, Row.w, singletonRow]
  simpa only [hx, mul_one] using
    copied_failure singletonRow (by norm_num [singletonRow]) hx R he n

end Dependence

#print axioms iid_law
#print axioms count_binomial
#print axioms scaled_moments
#print axioms Row.position_law
#print axioms Row.position_label
#print axioms Row.conditional_label
#print axioms clipping_error
#print axioms Plan.zero_mass
#print axioms Plan.exact_output
#print axioms Family.offer_bound
#print axioms Family.public_law
#print axioms Family.fast_local
#print axioms Family.at_budget
#print axioms Family.one_cutoff
#print axioms Family.fewer_trials
#print axioms quarter_budget
#print axioms copied_example

end ExactAmplification
