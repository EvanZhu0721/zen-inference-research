import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A four-state obstruction to extracting the full probe deficit

Trees can interleave auxiliary queries with either block probe and repeat queries.
The bill counts distinct reads. Every simulation below is a finite mixture of
actual direct trees, each correct on all inputs. Freezing an auxiliary string
is only used to analyze their bills.
-/

namespace GroupNoise
noncomputable section

variable {n N : ℕ} {p c : ℝ}

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Target (n : ℕ) := Bits n → Bool → Bool

inductive Tree (n : ℕ) where
  | answer (b : Bool)
  | bit (i : Fin n) (next : Bool → Tree n)
  | askX (next : Bool → Tree n)
  | askY (next : Bool → Tree n)

structure Receipt (n : ℕ) where
  out : Bool
  bits : Finset (Fin n)
  rx : Bool
  ry : Bool

def run (a : Bits n) (x y : Bool) : Tree n → Receipt n
  | .answer b => ⟨b, ∅, false, false⟩
  | .bit i k =>
    let r := run a x y (k (a i))
    { r with bits := insert i r.bits }
  | .askX k => { run a x y (k x) with rx := true }
  | .askY k => { run a x y (k y) with ry := true }

def Exact (f : Target n) (t : Tree n) : Prop :=
  ∀ a x y, (run a x y t).out = f a x

def Direct : Tree n → Prop
  | .answer _ => True
  | .bit _ k | .askX k => ∀ b, Direct (k b)
  | .askY _ => False

/-- A missing X query makes the *entire* receipt independent of X at this Y. -/
theorem noX (a : Bits n) (x y : Bool) (t : Tree n)
    (h : (run a x y t).rx = false) (z : Bool) : run a x y t = run a z y t := by
  induction t with
  | answer => rfl
  | bit i k ih => simp only [run, ih (a i) h]
  | askX => simp [run] at h
  | askY k ih => simp only [run, ih y h]

theorem direct_run (a : Bits n) (x y : Bool) (t : Tree n) (h : Direct t) :
    run a x y t = run a x false t ∧ (run a x y t).ry = false := by
  induction t with
  | answer => exact ⟨rfl, rfl⟩
  | bit i k ih =>
    obtain ⟨he, hn⟩ := ih (a i) (h (a i))
    exact ⟨by simp only [run, he], hn⟩
  | askX k ih =>
    obtain ⟨he, hn⟩ := ih x (h x)
    exact ⟨by simp only [run, he], hn⟩
  | askY => exact False.elim h

/-- The first block request depends only on the auxiliary string. -/
def yFirst (a : Bits n) : Tree n → Bool
  | .bit i k => yFirst a (k (a i))
  | .askY _ => true
  | _ => false

theorem y_paid (a : Bits n) (t : Tree n) (h : yFirst a t = true) (x y : Bool) :
    (run a x y t).ry = true := by
  induction t with
  | bit i k ih => exact ih (a i) h
  | askY => rfl
  | _ => simp [yFirst] at h

theorem other_paid (a : Bits n) (t : Tree n) (h : yFirst a t = false) (x y : Bool) :
    ((run a x y t).rx || (run a x y t).ry) = (run a x y t).rx := by
  induction t with
  | bit i k ih => exact ih (a i) h
  | askY => simp [yFirst] at h
  | _ => rfl

/-- Membership in T. Testing X = false suffices, even after more bit probes. -/
def buys (a : Bits n) (t : Tree n) (y : Bool) : Bool := (run a false y t).rx

theorem buys_iff (a : Bits n) (t : Tree n) (x y : Bool) :
    (run a x y t).rx = buys a t y := by
  unfold buys
  cases h : (run a false y t).rx with
  | false => rw [← noX a false y t h x, h]
  | true =>
    cases e : (run a x y t).rx with
    | true => rfl
    | false => rw [noX a x y t e false, h] at e; contradiction

/-! Two compilations into direct trees. A coin is fixed before execution. -/

inductive Coin where
  | fixed (b : Bool)
  | copy

def reply (r : Coin) (x : Bool) : Bool :=
  match r with
  | .fixed b => b
  | .copy => x

def translate (r : Coin) : Tree n → Tree n
  | .answer b => .answer b
  | .bit i k => .bit i (fun b => translate r (k b))
  | .askX k => .askX (fun b => translate r (k b))
  | .askY k =>
    match r with
    | .fixed b => translate r (k b)
    | .copy => .askX (fun b => translate r (k b))

def recode (r : Coin) (s : Receipt n) : Receipt n :=
  { s with rx := match r with | .fixed _ => s.rx | .copy => s.rx || s.ry
           ry := false }

theorem translated_direct (r : Coin) (t : Tree n) : Direct (translate r t) := by
  induction t with
  | answer => trivial
  | bit _ _ ih | askX _ ih => exact ih
  | askY k ih => cases r with
    | fixed b => exact ih b
    | copy => exact ih

theorem translated_run (r : Coin) (a : Bits n) (x y : Bool) (t : Tree n) :
    run a x y (translate r t) = recode r (run a x (reply r x) t) := by
  induction t with
  | answer => cases r <;> rfl
  | bit i k ih => simp only [translate, run, ih]; rfl
  | askX k ih => cases r <;> simp [translate, run, ih, recode, reply]
  | askY k ih => cases r <;> simp [translate, run, ih, recode, reply]

/-- In the second simulation use the independent marginal only if Y comes
first. Commit to that reply for every subsequent Y, even after buying X. -/
def hybrid (b : Bool) (r : Coin) : Tree n → Tree n
  | .answer z => .answer z
  | .bit i k => .bit i (fun z => hybrid b r (k z))
  | .askX k => translate r (.askX k)
  | .askY k => translate (.fixed b) (.askY k)

theorem hybrid_direct (b : Bool) (r : Coin) (t : Tree n) : Direct (hybrid b r t) := by
  induction t with
  | answer => trivial
  | bit _ _ ih => exact ih
  | askX k => exact translated_direct r (.askX k)
  | askY k => exact translated_direct (.fixed b) (.askY k)

theorem hybrid_run (b : Bool) (r : Coin) (a : Bits n) (x y : Bool) (t : Tree n) :
    run a x y (hybrid b r t) =
      run a x y (translate (if yFirst a t then .fixed b else r) t) := by
  induction t with
  | bit i k ih => simp only [hybrid, run, ih, yFirst, translate]
  | _ => rfl

theorem translated_exact {f : Target n} {t : Tree n} (ht : Exact f t) (r : Coin) :
    Exact f (translate r t) := by
  intro a x y
  rw [translated_run]
  exact ht a x (reply r x)

theorem hybrid_exact {f : Target n} {t : Tree n} (ht : Exact f t) (b : Bool) (r : Coin) :
    Exact f (hybrid b r t) := by
  intro a x y
  rw [hybrid_run]
  exact translated_exact ht _ a x y

/-! Four-state accounting. The arguments of a table are X and then Y. -/

def flag (b : Bool) : ℝ := if b then 1 else 0

def bitCost (a : Bits n) (t : Tree n) (x y : Bool) : ℝ :=
  (run a x y t).bits.card

theorem bit_bounds (hn : n ≤ N) (a : Bits n) (t : Tree n) (x y : Bool) :
    0 ≤ bitCost a t x y ∧ bitCost a t x y ≤ N := by
  unfold bitCost
  have h := Finset.card_le_univ (run a x y t).bits
  rw [Fintype.card_fin] at h
  exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (h.trans hn)⟩

def avg (p : ℝ) (g : Bool → ℝ) := (1 - p) * g false + p * g true

def joint (p : ℝ) (g : Bool → Bool → ℝ) :=
  avg p fun x => avg (if x then 3 / 4 else 1 / 4) (g x)

def marginal (p : ℝ) : ℝ := (1 - p) / 4 + 3 * p / 4
def peak (p : ℝ) : ℝ := max (1 - p) p

def bill (c : ℝ) (s : Receipt n) :=
  (s.bits.card : ℝ) + c * flag s.rx + c / 4 * flag s.ry

def physical (p c : ℝ) (a : Bits n) (t : Tree n) :=
  joint p fun x y => bill c (run a x y t)

def mix (g : Coin → ℝ) := (g (.fixed false) + g (.fixed true)) / 4 + g .copy / 2

def online (p c : ℝ) (a : Bits n) (t : Tree n) :=
  mix fun r => physical p c a (translate r t)

def independent (p c : ℝ) (a : Bits n) (t : Tree n) :=
  avg (marginal p) fun b => mix fun r => physical p c a (hybrid b r t)

theorem direct_bill (p c : ℝ) (a : Bits n) (t : Tree n) (ht : Direct t) :
    physical p c a t =
      avg p fun x => bitCost a t x false + c * flag (run a x false t).rx := by
  simp only [physical, joint, avg, bill, bitCost, (direct_run a _ _ t ht).2,
    (direct_run a _ true t ht).1, show flag false = 0 from rfl]
  split_ifs <;> ring

theorem fixed_bill (p c : ℝ) (a : Bits n) (t : Tree n) (b : Bool) :
    physical p c a (translate (.fixed b) t) =
      avg p fun x => bitCost a t x b + c * flag (run a x b t).rx := by
  rw [direct_bill _ _ _ _ (translated_direct _ _)]
  simp only [bitCost, translated_run, recode, reply]

theorem copy_bill (p c : ℝ) (a : Bits n) (t : Tree n) :
    physical p c a (translate .copy t) =
      avg p fun x => bitCost a t x x + c * flag ((run a x x t).rx || (run a x x t).ry) := by
  rw [direct_bill _ _ _ _ (translated_direct _ _)]
  simp only [bitCost, translated_run, recode, reply]

/-- The extra X charge at a Y leaf includes the price of the posterior
mass. The same two indicators determine both simulations. -/
def post (p : ℝ) (T : Bool → Bool) :=
  ((1 - p) * flag (T false) + p * flag (T true)) / 2

def splits (T : Bool → Bool) := (flag (T false) + flag (T true)) / 4

theorem physical_y (p c : ℝ) (a : Bits n) (t : Tree n) (h : yFirst a t = true) :
    physical p c a t = joint p (bitCost a t) + c / 4 +
      c * (splits (buys a t) + post p (buys a t)) := by
  simp only [physical, joint, avg, bill, bitCost, y_paid a t h, buys_iff a t,
    show flag true = 1 from rfl, splits, post, Bool.false_eq_true, ↓reduceIte]
  ring

theorem online_y (p c : ℝ) (a : Bits n) (t : Tree n) (h : yFirst a t = true) :
    online p c a t = joint p (bitCost a t) + c * (1 / 2 + splits (buys a t)) := by
  simp only [online, mix, fixed_bill, copy_bill, joint, avg, y_paid a t h, buys_iff a t,
    Bool.or_true, show flag true = 1 from rfl, splits, Bool.false_eq_true, ↓reduceIte]
  ring

/-- The two signed column transfers under independent sampling. -/
def drift (p : ℝ) (d : Bool → Bool → ℝ) :=
  p * (1 - p) / 2 * (d true false - d false false) +
  p * (1 - p) / 2 * (d false true - d true true)

theorem independent_y (p c : ℝ) (a : Bits n) (t : Tree n) (h : yFirst a t = true) :
    independent p c a t = physical p c a t - c / 4 + drift p (bitCost a t) := by
  have hb (b : Bool) (r : Coin) : physical p c a (hybrid b r t) =
      physical p c a (translate (.fixed b) t) := by
    simp only [physical, hybrid_run, h, ↓reduceIte]
  rw [physical_y p c a t h]
  simp only [independent, mix, hb, fixed_bill, buys_iff a t, splits, post,
    joint, avg, marginal, drift, Bool.false_eq_true, ↓reduceIte]
  ring

theorem independent_other (p c : ℝ) (a : Bits n) (t : Tree n) (h : yFirst a t = false) :
    independent p c a t = online p c a t := by
  have hb (b : Bool) (r : Coin) : physical p c a (hybrid b r t) =
      physical p c a (translate r t) := by
    simp only [physical, hybrid_run, h, Bool.false_eq_true, ↓reduceIte]
  simp only [independent, avg, hb, online]
  ring

theorem online_other (p c : ℝ) (a : Bits n) (t : Tree n) (h : yFirst a t = false) :
    online p c a t = physical p c a t -
      c / 4 * joint p (fun x y => flag (run a x y t).ry) := by
  simp only [online, mix, fixed_bill, copy_bill, other_paid a t h]
  simp only [physical, bill, bitCost, joint, avg, Bool.false_eq_true, ↓reduceIte]
  ring

theorem flag_bounds (b : Bool) : 0 ≤ flag b ∧ flag b ≤ 1 := by
  cases b <;> simp [flag]

structure Prior (p : ℝ) : Prop where
  lo : 0 ≤ p
  hi : p ≤ 1

theorem marginal_prior (hp : Prior p) : Prior (marginal p) := by
  constructor <;> unfold marginal <;> linarith [hp.lo, hp.hi]

theorem avg_le {l : ℝ} {g : Bool → ℝ} (hp : Prior p) (h : ∀ b, l ≤ g b) :
    l ≤ avg p g := by
  unfold avg
  linarith only [mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr hp.hi),
    mul_le_mul_of_nonneg_left (h true) hp.lo]

theorem mix_le {l : ℝ} {g : Coin → ℝ} (h : ∀ r, l ≤ g r) : l ≤ mix g := by
  unfold mix
  linarith only [h (.fixed false), h (.fixed true), h .copy]

theorem joint_nonneg {g : Bool → Bool → ℝ} (hp : Prior p) (h : ∀ x y, 0 ≤ g x y) :
    0 ≤ joint p g := by
  apply avg_le hp
  intro x
  apply avg_le _ (h x)
  cases x <;> constructor <;> norm_num

/-- Without a subsequent X probe the two auxiliary bills in a column
agree. Otherwise their directed difference is bounded by N. -/
theorem column_bound (hn : n ≤ N) (a : Bits n) (t : Tree n) (y x z : Bool) :
    bitCost a t x y - bitCost a t z y ≤ N * flag (buys a t y) := by
  cases h : buys a t y with
  | false =>
    have e := noX a x y t ((buys_iff a t x y).trans h) z
    simp [bitCost, e, flag]
  | true =>
    simp only [show flag true = 1 from rfl, mul_one]
    exact (sub_le_self _ (bit_bounds hn a t z y).1).trans (bit_bounds hn a t x y).2

theorem drift_bound (hp : Prior p) (hn : n ≤ N) (a : Bits n) (t : Tree n) :
    drift p (bitCost a t) ≤ N * peak p * post p (buys a t) := by
  have hp0 := sub_nonneg.mpr hp.hi
  have hk : 0 ≤ p * (1 - p) / 2 := div_nonneg (mul_nonneg hp.lo hp0) (by norm_num)
  have aux (y : Bool) : 0 ≤ (N : ℝ) * flag (buys a t y) :=
    mul_nonneg (Nat.cast_nonneg _) (flag_bounds _).1
  have h0 : p * (1 - p) ≤ peak p * (1 - p) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hp0
  have h1 : p * (1 - p) ≤ p * peak p :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hp.lo
  unfold drift post
  linarith only [mul_le_mul_of_nonneg_left (column_bound hn a t false true false) hk,
    mul_le_mul_of_nonneg_left (column_bound hn a t true false true) hk,
    mul_le_mul_of_nonneg_right h0 (aux false), mul_le_mul_of_nonneg_right h1 (aux true)]

def H (p : ℝ) (a : Bits n) (t : Tree n) :=
  if yFirst a t then post p (buys a t) else 0

/-- Paired bounds on the same frozen tree. No policy receives a for free. -/
theorem frozen (hp : Prior p) (hc : 0 < c) (hn : n ≤ N) (a : Bits n) (t : Tree n) :
    online p c a t - physical p c a t ≤ c / 4 * flag (yFirst a t) - c * H p a t ∧
    independent p c a t - physical p c a t ≤
      -(c / 4) * flag (yFirst a t) + N * peak p * H p a t := by
  cases h : yFirst a t with
  | true =>
    simp only [H, h, ↓reduceIte, show flag true = 1 from rfl,
      independent_y p c a t h, online_y p c a t h, physical_y p c a t h]
    constructor <;> linarith only [drift_bound hp hn a t]
  | false =>
    have h0 : 0 ≤ joint p (fun x y => flag (run a x y t).ry) :=
      joint_nonneg hp (fun _ _ => (flag_bounds _).1)
    simp only [H, h, Bool.false_eq_true, ↓reduceIte, show flag false = 0 from rfl,
      independent_other p c a t h, online_other p c a t h]
    constructor <;> linarith only [mul_nonneg hc.le h0]

/-! Integration over an arbitrary auxiliary law, independent of the block. -/

structure Law (n : ℕ) where
  mass : Bits n → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

/-- The book's i.i.d. bits are one possible family of laws. -/
def iid {b : ℝ} (hb : Prior b) (n : ℕ) : Law n where
  mass a := ∏ i, if a i then b else 1 - b
  nonneg a := Finset.prod_nonneg fun i _ => by
    split
    · exact hb.lo
    · exact sub_nonneg.mpr hb.hi
  total := by
    have h := Fintype.prod_sum (ι := Fin n) (κ := fun _ => Bool)
      (fun _ x => if x then b else 1 - b)
    rw [← h]
    simp [Fintype.sum_bool]

def mean (w : Law n) (g : Bits n → ℝ) := ∑ a, w.mass a * g a

theorem mean_mono (w : Law n) {f g : Bits n → ℝ} (h : ∀ a, f a ≤ g a) :
    mean w f ≤ mean w g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (w.nonneg a)

theorem mean_const (w : Law n) (k : ℝ) : mean w (fun _ => k) = k := by
  rw [mean, ← Finset.sum_mul, w.total, one_mul]

theorem mean_add (w : Law n) (f g : Bits n → ℝ) :
    mean w (fun a => f a + g a) = mean w f + mean w g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (w : Law n) (f g : Bits n → ℝ) :
    mean w (fun a => f a - g a) = mean w f - mean w g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul (w : Law n) (k : ℝ) (f : Bits n → ℝ) :
    mean w (fun a => k * f a) = k * mean w f := by
  simp only [mean, Finset.mul_sum, mul_left_comm k]

theorem mean_div (w : Law n) (k : ℝ) (f : Bits n → ℝ) :
    mean w (fun a => f a / k) = mean w f / k := by
  simp only [mean, Finset.sum_div, mul_div_assoc]

theorem mean_avg (w : Law n) (q : ℝ) (g : Bits n → Bool → ℝ) :
    mean w (fun a => avg q (g a)) = avg q (fun b => mean w fun a => g a b) := by
  simp only [avg, mean_add, mean_mul]

theorem mean_mix (w : Law n) (g : Bits n → Coin → ℝ) :
    mean w (fun a => mix (g a)) = mix (fun r => mean w fun a => g a r) := by
  simp only [mix, mean_add, mean_div]

def price (p c : ℝ) (w : Law n) (t : Tree n) := mean w (fun a => physical p c a t)

def theta (w : Law n) (t : Tree n) := mean w (fun a => flag (yFirst a t))
def Hbar (p : ℝ) (w : Law n) (t : Tree n) := mean w (fun a => H p a t)

theorem theta_bounds (w : Law n) (t : Tree n) : 0 ≤ theta w t ∧ theta w t ≤ 1 := by
  unfold theta
  constructor
  · rw [← mean_const w 0]
    exact mean_mono w fun a => (flag_bounds _).1
  · rw [← mean_const w 1]
    exact mean_mono w fun a => (flag_bounds _).2

/-- Any direct lower bound applies to both mixtures. All deterministic
trees in their supports are chosen independently of the auxiliary input. -/
theorem two_bills (hp : Prior p) (hc : 0 < c) (hn : n ≤ N) (w : Law n)
    {f : Target n} {t : Tree n} (ht : Exact f t) {l : ℝ}
    (hl : ∀ s, Direct s → Exact f s → l ≤ price p c w s) :
    l - price p c w t ≤ c / 4 * theta w t - c * Hbar p w t ∧
    l - price p c w t ≤ -(c / 4) * theta w t + N * peak p * Hbar p w t := by
  have ha : l ≤ mean w (fun a => online p c a t) := by
    unfold online
    rw [mean_mix]
    exact mix_le fun r => hl _ (translated_direct r t) (translated_exact ht r)
  have hb : l ≤ mean w (fun a => independent p c a t) := by
    unfold independent
    rw [mean_avg]
    apply avg_le (marginal_prior hp)
    intro b
    rw [mean_mix]
    exact mix_le fun r => hl _ (hybrid_direct b r t) (hybrid_exact ht b r)
  have u := mean_mono w (fun a => (frozen hp hc hn a t).1)
  have v := mean_mono w (fun a => (frozen hp hc hn a t).2)
  simp only [mean_sub, mean_add, mean_mul] at u v
  exact ⟨(sub_le_sub_right ha _).trans u, (sub_le_sub_right hb _).trans v⟩

def ceiling (p c : ℝ) (N : ℕ) :=
  c / 4 * max 0 ((N * peak p - c) / (N * peak p + c))

/-- Eliminate the same H with nonnegative weights, including N = 0. -/
theorem cancel_post {w d θ h : ℝ} (hw : 0 ≤ w) (hc : 0 < c)
    (hθ : 0 ≤ θ ∧ θ ≤ 1) (ha : d ≤ c / 4 * θ - c * h)
    (hb : d ≤ -(c / 4) * θ + w * h) :
    d ≤ c / 4 * max 0 ((w - c) / (w + c)) := by
  have hd : 0 < w + c := add_pos_of_nonneg_of_pos hw hc
  have h1 : d ≤ c / 4 * (θ * ((w - c) / (w + c))) := by
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff hd]
    linarith only [mul_le_mul_of_nonneg_left ha hw, mul_le_mul_of_nonneg_left hb hc.le]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hc.le (by norm_num)))
  apply le_trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) hθ.1)
  exact mul_le_of_le_one_left (le_max_left _ _) hθ.2

theorem bound_tree (hp : Prior p) (hc : 0 < c) (hn : n ≤ N) (w : Law n)
    {f : Target n} {t : Tree n} (ht : Exact f t) {l : ℝ}
    (hl : ∀ s, Direct s → Exact f s → l ≤ price p c w s) :
    l - price p c w t ≤ ceiling p c N := by
  obtain ⟨ha, hb⟩ := two_bills hp hc hn w ht hl
  exact cancel_post (mul_nonneg (Nat.cast_nonneg N) (hp.lo.trans (le_max_right _ _)))
    hc (theta_bounds w t) ha hb

/-! The minima exist even though trees may contain redundant probes. -/

def collect (f : Target n) : List (Fin n) → Bits n → Tree n
  | [], v => .askX fun x => .answer (f v x)
  | i :: is, v => .bit i fun b => collect f is (Function.update v i b)

theorem collect_direct (f : Target n) (is : List (Fin n)) (v : Bits n) :
    Direct (collect f is v) := by
  induction is generalizing v with
  | nil => exact fun _ => trivial
  | cons _ _ ih => exact fun _ => ih _

theorem collect_run (f : Target n) (is : List (Fin n)) (a v : Bits n)
    (h : ∀ i, i ∉ is → v i = a i) (x y : Bool) :
    (run a x y (collect f is v)).out = f a x := by
  induction is generalizing v with
  | nil =>
    have hv : v = a := funext fun i => h i (by simp)
    subst v
    rfl
  | cons i is ih =>
    apply ih (Function.update v i (a i))
    intro j hj
    by_cases e : j = i
    · subst j
      simp [Function.update]
    · simpa [Function.update, e] using h j (by simp [hj, e])

theorem direct_exists (f : Target n) : ∃ t, Direct t ∧ Exact f t := by
  refine ⟨collect f Finset.univ.toList (fun _ => false), collect_direct _ _ _, ?_⟩
  intro a x y
  exact collect_run _ _ _ _ (fun i hi => by simp at hi) x y

instance : Finite (Receipt n) :=
  Finite.of_injective (fun s : Receipt n => (s.out, s.bits, s.rx, s.ry)) (by
    intro s t
    cases s
    cases t
    simp)

def prices (p c : ℝ) (w : Law n) (ok : Tree n → Prop) : Set ℝ :=
  {z | ∃ t, ok t ∧ price p c w t = z}

theorem prices_finite (p c : ℝ) (w : Law n) (ok : Tree n → Prop) :
    (prices p c w ok).Finite := by
  let value (r : Bits n → Bool → Bool → Receipt n) :=
    mean w fun a => joint p fun x y => bill c (r a x y)
  apply (Set.finite_range value).subset
  rintro _ ⟨t, _, rfl⟩
  exact ⟨fun a x y => run a x y t, rfl⟩

def L (p c : ℝ) (w : Law n) (f : Target n) :=
  sInf (prices p c w fun t => Direct t ∧ Exact f t)

def P (p c : ℝ) (w : Law n) (f : Target n) := sInf (prices p c w (Exact f))

theorem L_le (p c : ℝ) (w : Law n) (f : Target n) (t : Tree n)
    (hd : Direct t) (ht : Exact f t) : L p c w f ≤ price p c w t :=
  csInf_le (prices_finite p c w (fun s => Direct s ∧ Exact f s)).bddBelow ⟨t, ⟨hd, ht⟩, rfl⟩

theorem optima (p c : ℝ) (w : Law n) (f : Target n) :
    (∃ t, (Direct t ∧ Exact f t) ∧ price p c w t = L p c w f) ∧
    (∃ t, Exact f t ∧ price p c w t = P p c w f) := by
  obtain ⟨t, hd, ht⟩ := direct_exists f
  constructor
  · apply Set.Nonempty.csInf_mem _ (prices_finite p c w (fun s => Direct s ∧ Exact f s))
    exact ⟨_, t, ⟨hd, ht⟩, rfl⟩
  · apply Set.Nonempty.csInf_mem _ (prices_finite p c w (Exact f))
    exact ⟨_, t, ht, rfl⟩

theorem target_bound (hp : Prior p) (hc : 0 < c) (hn : n ≤ N) (w : Law n) (f : Target n) :
    L p c w f - P p c w f ≤ ceiling p c N := by
  obtain ⟨t, ht, hpay⟩ := (optima p c w f).2
  rw [← hpay]
  exact bound_tree hp hc hn w ht (L_le p c w f)

/-- All targets on at most N bits, including the case of an empty string. -/
def advantages (p c : ℝ) (w : ∀ m, Law m) (N : ℕ) : Set ℝ :=
  ⋃ m : Fin (N + 1), Set.range (fun f : Target m => L p c (w m) f - P p c (w m) f)

def V (p c : ℝ) (w : ∀ m, Law m) (N : ℕ) := sSup (advantages p c w N)

theorem advantages_nonempty (p c : ℝ) (w : ∀ m, Law m) (N : ℕ) :
    (advantages p c w N).Nonempty :=
  ⟨_, Set.mem_iUnion.mpr ⟨0, (fun _ _ => false), rfl⟩⟩

theorem V_attained (p c : ℝ) (w : ∀ m, Law m) (N : ℕ) :
    V p c w N ∈ advantages p c w N :=
  (advantages_nonempty p c w N).csSup_mem
    (Set.finite_iUnion fun _ => Set.finite_range _)

theorem V_bound (hp : Prior p) (hc : 0 < c) (w : ∀ m, Law m) (N : ℕ) :
    V p c w N ≤ c / 4 * max 0 ((N * peak p - c) / (N * peak p + c)) := by
  obtain ⟨m, f, h⟩ := Set.mem_iUnion.mp (V_attained p c w N)
  rw [← h]
  exact target_bound hp hc (Nat.le_of_lt_succ m.isLt) (w m) f

/-! Identify D from stopped records, independently of the target optimization.
The first component of each entry is false for X and true for Y. -/

abbrev History := List (Bool × Bool)
def emptyBits : Bits 0 := Fin.elim0

def history (x y : Bool) : Tree 0 → History
  | .answer _ => []
  | .bit i _ => Fin.elim0 i
  | .askX k => (false, x) :: history x y (k x)
  | .askY k => (true, y) :: history x y (k y)

/-- A deterministic translated tree which spends nothing on X has
identical original records for both labels under that coin. -/
theorem history_free (t : Tree 0) (r : Coin) (x : Bool)
    (h : (run emptyBits x false (translate r t)).rx = false) (z : Bool) :
    history x (reply r x) t = history z (reply r z) t := by
  induction t with
  | answer => rfl
  | bit i => exact Fin.elim0 i
  | askX => simp [translate, run] at h
  | askY k ih =>
    cases r with
    | copy => simp [translate, run] at h
    | fixed b =>
      exact congrArg (List.cons (true, b)) (ih b h)

def event (t : Tree 0) (E : History → Bool) (x y : Bool) :=
  flag (E (history x y t))

def gap (t : Tree 0) (E : History → Bool) :=
  |avg (1 / 4) (event t E false) - avg (3 / 4) (event t E true)|

/-- Total variation by its event characterization, with no choice of
an optimal event built into the model. -/
def TV (t : Tree 0) := sSup (Set.range (gap t))

theorem event_bounds (t : Tree 0) (E : History → Bool) : 0 ≤ gap t E ∧ gap t E ≤ 1 := by
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  have h (x y : Bool) : 0 ≤ event t E x y ∧ event t E x y ≤ 1 := flag_bounds _
  unfold avg
  constructor <;> linarith only [h false false, h false true, h true false, h true true]

theorem event_le_TV (t : Tree 0) (E : History → Bool) : gap t E ≤ TV t := by
  apply le_csSup _ (Set.mem_range_self E)
  exact ⟨1, by rintro _ ⟨e, rfl⟩; exact (event_bounds t e).2⟩

def diff (t : Tree 0) (E : History → Bool) (r : Coin) :=
  event t E false (reply r false) - event t E true (reply r true)

theorem coin_cost (hp : Prior p) (hc : 0 < c) (t : Tree 0) (E : History → Bool)
    (r : Coin) : c * |diff t E r| ≤ physical p c emptyBits (translate r t) := by
  rw [direct_bill _ _ _ _ (translated_direct _ _)]
  apply avg_le hp
  intro x
  have hb := (bit_bounds (le_refl 0) emptyBits (translate r t) x false).1
  cases h : (run emptyBits x false (translate r t)).rx with
  | false =>
    have he : history false (reply r false) t = history true (reply r true) t :=
      (history_free t r x h false).symm.trans (history_free t r x h true)
    simpa [diff, event, he, flag] using hb
  | true =>
    have hd : |diff t E r| ≤ 1 := by
      unfold diff event
      apply abs_le.mpr
      constructor <;> linarith only [flag_bounds (E (history false (reply r false) t)),
        flag_bounds (E (history true (reply r true) t))]
    rw [show flag true = 1 from rfl]
    exact (mul_le_mul_of_nonneg_left hd hc.le).trans (le_add_of_nonneg_left hb)

theorem event_cost (hp : Prior p) (hc : 0 < c) (t : Tree 0) (E : History → Bool) :
    c * gap t E ≤ online p c emptyBits t := by
  have he : gap t E = |mix (diff t E)| := by
    unfold gap mix diff avg
    simp only [reply]
    congr 1
    ring
  have h (r : Coin) : -physical p c emptyBits (translate r t) ≤ c * diff t E r ∧
      c * diff t E r ≤ physical p c emptyBits (translate r t) := by
    apply abs_le.mp
    rw [abs_mul, abs_of_pos hc]
    exact coin_cost hp hc t E r
  rw [he, ← abs_of_pos hc, ← abs_mul, abs_of_pos hc]
  apply abs_le.mpr
  unfold online mix
  constructor <;> linarith only [h (.fixed false), h (.fixed true), h .copy]

theorem TV_cost (hp : Prior p) (hc : 0 < c) (t : Tree 0) :
    c * TV t ≤ online p c emptyBits t := by
  rw [mul_comm, ← le_div_iff hc]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨E, rfl⟩
  rw [le_div_iff hc, mul_comm]
  exact event_cost hp hc t E

theorem frozen_H_nonneg (hp : Prior p) (a : Bits n) (t : Tree n) : 0 ≤ H p a t := by
  unfold H post
  split
  · exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hp.hi) (flag_bounds _).1)
      (mul_nonneg hp.lo (flag_bounds _).1)) (by norm_num)
  · exact le_rfl

def score (p c : ℝ) (t : Tree 0) := c * TV t - physical p c emptyBits t
def D (p c : ℝ) := sSup (Set.range (score p c))

theorem score_le (hp : Prior p) (hc : 0 < c) (t : Tree 0) : score p c t ≤ c / 4 := by
  have h := (frozen hp hc (le_refl 0) emptyBits t).1
  have hf := (flag_bounds (yFirst emptyBits t)).2
  unfold score
  linarith only [h, TV_cost hp hc t, mul_nonneg hc.le (frozen_H_nonneg hp emptyBits t),
    mul_le_mul_of_nonneg_left hf hc.le]

def justY : Tree 0 := .askY fun y => .answer y

theorem justY_cost (p c : ℝ) : physical p c emptyBits justY = c / 4 := by
  simp [physical, joint, avg, bill, justY, run, flag]
  ring

theorem justY_gap : gap justY (fun l => decide (l = [(true, false)])) = 1 / 2 := by
  norm_num [gap, avg, event, justY, history, flag]

theorem justY_TV (hp : Prior p) (hc : 0 < c) : TV justY = 1 / 2 := by
  have h := score_le hp hc justY
  rw [score, justY_cost] at h
  apply le_antisymm
  · apply le_of_mul_le_mul_left _ hc
    linarith
  · rw [← justY_gap]
    exact event_le_TV _ _

theorem D_exact (hp : Prior p) (hc : 0 < c) : D p c = c / 4 := by
  have hu : ∀ z ∈ Set.range (score p c), z ≤ c / 4 := by
    rintro _ ⟨t, rfl⟩
    exact score_le hp hc t
  have hne : (Set.range (score p c)).Nonempty := ⟨_, justY, rfl⟩
  apply le_antisymm (csSup_le hne hu)
  have hy : score p c justY = c / 4 := by
    rw [score, justY_TV hp hc, justY_cost]
    ring
  exact le_csSup ⟨c / 4, hu⟩ ⟨justY, hy⟩

/-- Exact label evaluation cannot avoid X on even one legal input. -/
theorem must_read_X {t : Tree n} (ht : Exact (fun _ x => x) t)
    (a : Bits n) (x y : Bool) : (run a x y t).rx = true := by
  cases h : (run a x y t).rx with
  | true => rfl
  | false =>
    have e := congrArg Receipt.out (noX a x y t h (!x))
    rw [ht, ht] at e
    cases x <;> contradiction

theorem exact_cost (hp : Prior p) (hc : 0 < c) (w : Law n) :
    P p c w (fun _ x => x) = c := by
  let f : Target n := fun _ x => x
  obtain ⟨t, ht, hpay⟩ := (optima p c w f).2
  apply le_antisymm
  · let s : Tree n := .askX fun x => .answer x
    have hs : Exact f s := fun _ _ _ => rfl
    have hprice : price p c w s = c := by
      unfold price
      have he (a : Bits n) : physical p c a s = c := by
        simp [physical, joint, avg, bill, s, run, flag]
        ring
      simp only [he, mean_const]
    exact csInf_le (prices_finite p c w (Exact f)).bddBelow ⟨s, hs, hprice⟩
  · change c ≤ P p c w f
    rw [← hpay]
    apply (mean_const w c).symm.le.trans
    apply mean_mono
    intro a
    unfold physical joint
    apply avg_le hp
    intro x
    apply avg_le (g := fun y => bill c (run a x y t))
    · cases x <;> constructor <;> norm_num
    intro y
    rw [bill, must_read_X ht, show flag true = 1 from rfl, mul_one]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (div_nonneg hc.le (by norm_num)) (flag_bounds _).1))

theorem V_nonneg (p c : ℝ) (w : ∀ m, Law m) (N : ℕ) : 0 ≤ V p c w N := by
  obtain ⟨m, f, h⟩ := Set.mem_iUnion.mp (V_attained p c w N)
  rw [← h, sub_nonneg]
  obtain ⟨t, ⟨_, ht⟩, he⟩ := (optima p c (w m) f).1
  exact csInf_le (prices_finite p c (w m) (Exact f)).bddBelow ⟨t, ht, he⟩

theorem V_zero (hp : Prior p) (hc : 0 < c) (w : ∀ m, Law m) (h : N * peak p ≤ c) :
    V p c w N = 0 := by
  have hw : 0 ≤ N * peak p := mul_nonneg (Nat.cast_nonneg _) (hp.lo.trans (le_max_right _ _))
  have hu := V_bound hp hc w N
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (add_nonneg hw hc.le)), mul_zero] at hu
  exact le_antisymm hu (V_nonneg p c w N)

/-- Explicit lower certificate on the unrealized deficit. -/
theorem deficit (hp : Prior p) (hc : 0 < c) (w : ∀ m, Law m) (N : ℕ) :
    c / 4 * min 1 (2 * c / (N * peak p + c)) ≤ D p c - V p c w N := by
  rw [D_exact hp hc]
  have hw : 0 ≤ N * peak p := mul_nonneg (Nat.cast_nonneg _) (hp.lo.trans (le_max_right _ _))
  have hd := add_pos_of_nonneg_of_pos hw hc
  have hs : 2 * c / (N * peak p + c) = 1 - (N * peak p - c) / (N * peak p + c) := by
    apply (div_eq_iff hd.ne').mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have hm (q : ℝ) : min 1 (1 - q) = 1 - max 0 q := by
    rcases le_total 0 q with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith), sub_zero]
  rw [hs, hm, mul_sub, mul_one]
  exact sub_le_sub_left (V_bound hp hc w N) _

theorem iid_deficit {b : ℝ} (hp : Prior p) (hc : 0 < c) (hb : Prior b) (N : ℕ) :
    c / 4 * min 1 (2 * c / (N * peak p + c)) ≤ D p c - V p c (iid hb) N :=
  deficit hp hc _ N

theorem balanced (w : ∀ m, Law m) (hn : 2 ≤ N) :
    1 / ((N : ℝ) + 2) ≤ D (1 / 2) 1 - V (1 / 2) 1 w N := by
  have h := deficit (p := 1 / 2) (c := 1) (by constructor <;> norm_num) (by norm_num) w N
  have he : peak (1 / 2) = 1 / 2 := by norm_num [peak]
  rw [he] at h
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have hd : 0 < (N : ℝ) * (1 / 2) + 1 := by linarith
  rw [min_eq_right ((div_le_iff hd).mpr (by linarith))] at h
  apply le_trans _ h
  rw [← mul_div_assoc]
  exact (div_le_div_iff (by linarith) hd).mpr (by linarith)

/-! A stress test for the second simulation. For p ≤ 1/2 the column
Y = true has the larger drift per unit of H. Spending all N bits only
on the mismatch there attains the coefficient. This tree is deliberately
inefficient and makes no claim about optimal trees. -/

theorem collect_bits (f : Target n) (is : List (Fin n)) (v a : Bits n) (x y : Bool) :
    (run a x y (collect f is v)).bits = is.toFinset := by
  induction is generalizing v with
  | nil => rfl
  | cons i is ih => simp [collect, run, ih]

def stress (n : ℕ) : Tree n :=
  .askY fun y => if y then
    .askX fun x => if x then .answer false else
      collect (fun _ _ => false) Finset.univ.toList (fun _ => false)
  else .answer false

theorem stress_exact (n : ℕ) : Exact (fun _ _ => false) (stress n) := by
  intro a x y
  cases y with
  | false => rfl
  | true =>
    cases x with
    | true => rfl
    | false =>
      exact collect_run (fun _ _ => false) Finset.univ.toList a (fun _ => false)
        (fun _ hi => by simp at hi) false true

theorem stress_tight (h : p ≤ 1 / 2) (c : ℝ) (a : Bits N) :
    H p a (stress N) = p / 2 ∧
    independent p c a (stress N) - physical p c a (stress N) =
      -(c / 4) + N * peak p * H p a (stress N) := by
  have hy : yFirst a (stress N) = true := rfl
  have he : H p a (stress N) = p / 2 := by
    simp [H, yFirst, post, buys, stress, run, flag]
  refine ⟨he, ?_⟩
  rw [independent_y p c a _ hy, he, peak, max_eq_left (by linarith)]
  simp [drift, bitCost, stress, run, collect_bits]
  ring

#print axioms GroupNoise.stress_exact
#print axioms GroupNoise.stress_tight
#print axioms GroupNoise.frozen
#print axioms GroupNoise.two_bills
#print axioms GroupNoise.optima
#print axioms GroupNoise.V_attained
#print axioms GroupNoise.V_bound
#print axioms GroupNoise.D_exact
#print axioms GroupNoise.exact_cost
#print axioms GroupNoise.V_zero
#print axioms GroupNoise.deficit
#print axioms GroupNoise.iid_deficit
#print axioms GroupNoise.balanced

end
end GroupNoise
