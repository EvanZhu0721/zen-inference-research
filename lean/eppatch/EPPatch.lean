import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# One-draw, §6. Exact mass accounting for single-group replacements

All probabilities are evaluated at a fixed input. Independent tests compose by
multiplication. The prefix experiment of (14) is external. We derive the
ordered repair list, its sign-coupled branches and the entire finite budget.
-/

namespace Zen.EPPatch

noncomputable section

/-- Ordered sums permit repeated and even identical changes. -/
def total {α : Type} (f : α → ℝ) : List α → ℝ
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_append {α : Type} (f : α → ℝ) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, add_assoc]

def Prob (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

theorem Prob.mul {x y : ℝ} (hx : Prob x) (hy : Prob y) : Prob (x * y) :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

theorem Prob.compl {x : ℝ} (hx : Prob x) : Prob (1 - x) :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

theorem prob_one : Prob 1 := ⟨zero_le_one, le_rfl⟩

/-- Probability that all listed independent trials pass, given failure rates. -/
def pass (p : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | j :: js => (1 - p j) * pass p js

theorem pass_prob (p : ℕ → ℝ) (js : List ℕ) (hp : ∀ j ∈ js, Prob (p j)) :
    Prob (pass p js) := by
  induction js with
  | nil => exact prob_one
  | cons j js ih =>
    exact (hp j (by simp)).compl.mul (ih fun i hi => hp i (by simp [hi]))

/-- The probability of a first failure is at most the sum of allowances. -/
theorem pass_lower (p c : ℕ → ℝ) (js : List ℕ)
    (hp : ∀ j ∈ js, Prob (p j) ∧ p j ≤ c j) :
    1 - total c js ≤ pass p js := by
  induction js with
  | nil => simp [pass, total]
  | cons j js ih =>
    have ht : ∀ i ∈ js, Prob (p i) ∧ p i ≤ c i := fun i hi => hp i (by simp [hi])
    have hj := hp j (by simp)
    have hu := (pass_prob p js fun i hi => (ht i hi).1).2
    rw [pass, total]
    nlinarith only [ih ht, hj.2, mul_le_mul_of_nonneg_left hu hj.1.1]

/-- The two rates may be in either order. The other groups pass with chance V. -/
structure Change where
  old : ℝ
  new : ℝ
  c : ℝ
  V : ℝ

def Change.d (e : Change) := e.old - e.new
def Change.delta (e : Change) := e.V * e.d

structure Change.OK (e : Change) : Prop where
  pos : 0 < e.c
  bound : |e.d| ≤ e.c
  rest : Prob e.V

/-- A row need only have a common envelope for old and new failures. -/
def PairBounds (p q c : ℕ → ℝ) (js : List ℕ) : Prop :=
  ∀ j ∈ js, Prob (p j) ∧ Prob (q j) ∧ p j ≤ c j ∧ q j ≤ c j

/-- For ascending groups, replace the tail first. At j the lower indices
still use p (accumulated in z), and the upper indices already use q. -/
def sweep (p q c : ℕ → ℝ) (z : ℝ) : List ℕ → List Change
  | [] => []
  | j :: js =>
    sweep p q c (z * (1 - p j)) js ++
      if c j = 0 then [] else [⟨p j, q j, c j, z * pass q js⟩]

/-- Locate an arbitrary replacement in the generated list. The higher groups
are all visited first. The factor V at j contains the old lower trials and
the new higher trials, with neither trial of j included. -/
theorem sweep_focus (p q c : ℕ → ℝ) (z : ℝ) (lo hi : List ℕ) {j : ℕ} (hc : c j ≠ 0) :
    ∃ later, sweep p q c z (lo ++ j :: hi) =
      sweep p q c (z * pass p lo * (1 - p j)) hi ++
        ⟨p j, q j, c j, z * pass p lo * pass q hi⟩ :: later := by
  induction lo generalizing z with
  | nil =>
    refine ⟨[], ?_⟩
    rw [List.nil_append, sweep, if_neg hc, pass, mul_one]
  | cons i lo ih =>
    obtain ⟨later, he⟩ := ih (z * (1 - p i))
    rw [List.cons_append, sweep, he, List.append_assoc, List.cons_append, pass,
      ← mul_assoc z (1 - p i) (pass p lo)]
    exact ⟨_, rfl⟩

/-- The single-row product identity with zero allowances actually omitted. -/
theorem sweep_delta (p q c : ℕ → ℝ) (z : ℝ) (js : List ℕ)
    (h : PairBounds p q c js) :
    total Change.delta (sweep p q c z js) = z * (pass q js - pass p js) := by
  induction js generalizing z with
  | nil => simp [sweep, total, pass]
  | cons j js ih =>
    have hj := h j (by simp)
    have ht : PairBounds p q c js := fun i hi => h i (by simp [hi])
    rw [sweep, total_append, ih _ ht, pass, pass]
    split
    next hz =>
      have he : p j = q j := by linarith [hj.1.1, hj.2.1.1, hj.2.2.1, hj.2.2.2]
      rw [he, total]
      ring
    next => simp only [total, Change.delta, Change.d]; ring

theorem sweep_valid (p q c : ℕ → ℝ) (z : ℝ) (js : List ℕ)
    (h : PairBounds p q c js) (hz : Prob z) :
    ∀ e ∈ sweep p q c z js, e.OK := by
  induction js generalizing z with
  | nil => simp [sweep]
  | cons j js ih =>
    have hj := h j (by simp)
    have ht : PairBounds p q c js := fun i hi => h i (by simp [hi])
    intro e he
    rw [sweep, List.mem_append] at he
    rcases he with he | he
    · exact ih _ ht (hz.mul hj.1.compl) e he
    split at he
    · simp at he
    next hc =>
      simp only [List.mem_singleton] at he
      subst e
      refine ⟨lt_of_le_of_ne (hj.1.1.trans hj.2.2.1) (Ne.symm hc), ?_, ?_⟩
      · change |p j - q j| ≤ c j
        rw [abs_le]
        constructor <;> linarith [hj.1.1, hj.2.1.1, hj.2.2.1, hj.2.2.2]
      · exact hz.mul (pass_prob q js fun i hi => (ht i hi).2.1)

theorem sweep_cost (p q c : ℕ → ℝ) (z : ℝ) (js : List ℕ) :
    total Change.c (sweep p q c z js) = total c js := by
  induction js generalizing z with
  | nil => rfl
  | cons j js ih =>
    rw [sweep, total_append, ih, total]
    split
    next h => simp [total, h]
    next => simp [total, add_comm]

/-! ## The implementable rejection test in branch two -/

/-- Choose j with mass 2cⱼ, then require all preceding successes and accept
with probability pⱼ/cⱼ. The recursive multiplier is the preceding pass test.
Unused selection mass never triggers rejection. -/
def rejection (p c : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | j :: js =>
    (if c j = 0 then 0 else (2 * c j) * (p j / c j)) +
    (1 - p j) * rejection p c js

theorem rejection_eq (p c : ℕ → ℝ) (js : List ℕ)
    (h : ∀ j ∈ js, 0 ≤ p j ∧ p j ≤ c j) :
    rejection p c js = 2 * (1 - pass p js) := by
  induction js with
  | nil => simp [rejection, pass]
  | cons j js ih =>
    have hj := h j (by simp)
    rw [rejection, ih (fun i hi => h i (by simp [hi])), pass]
    split
    next hz =>
      have hp : p j = 0 := le_antisymm (hj.2.trans_eq hz) hj.1
      simp [hp]
    next hn =>
      rw [mul_assoc, mul_div_cancel₀ _ hn]
      ring

structure SelectorOK (p c : ℕ → ℝ) (js : List ℕ) : Prop where
  trials : ∀ j ∈ js, Prob (p j)
  weights : ∀ j ∈ js, 0 ≤ 2 * c j
  fits : Prob (total (fun j => 2 * c j) js)
  coins : ∀ j ∈ js, c j ≠ 0 → Prob (p j / c j)
  passRange : 1/2 ≤ pass p js ∧ pass p js ≤ 1
  rejects : rejection p c js = 2 * (1 - pass p js)
  feasible : Prob (rejection p c js)

theorem selector_valid (p c : ℕ → ℝ) (js : List ℕ)
    (h : ∀ j ∈ js, Prob (p j) ∧ p j ≤ c j) (hc : total c js ≤ 1/2) :
    SelectorOK p c js := by
  have h0 : ∀ j ∈ js, 0 ≤ p j ∧ p j ≤ c j := fun j hj => ⟨(h j hj).1.1, (h j hj).2⟩
  have hn : ∀ j ∈ js, 0 ≤ c j := fun j hj => (h0 j hj).1.trans (h0 j hj).2
  have ht : total (fun j => 2 * c j) js = 2 * total c js := by
    clear h hc h0 hn
    induction js with
    | nil => simp [total]
    | cons j js ih => simp [total, ih, mul_add]
  have hu := (pass_prob p js fun j hj => (h j hj).1).2
  have hl := pass_lower p c js h
  have he := rejection_eq p c js h0
  refine ⟨fun j hj => (h j hj).1, fun j hj => by linarith [hn j hj], ?_, ?_,
    ⟨by linarith, hu⟩, he, ?_⟩
  · constructor <;> linarith
  · intro j hj hjc
    have hpos := lt_of_le_of_ne (hn j hj) (Ne.symm hjc)
    exact ⟨div_nonneg (h0 j hj).1 hpos.le, (div_le_one hpos).mpr (h0 j hj).2⟩
  · constructor <;> linarith

/-! ## Relative weights and success masses -/

structure Branch where
  weight : ℝ
  chance : ℝ

def Branch.OK (b : Branch) : Prop := 0 ≤ b.weight ∧ Prob b.chance
def Branch.mass (b : Branch) := b.weight * b.chance
def Valid (bs : List Branch) : Prop := ∀ b ∈ bs, b.OK
def weight := total Branch.weight
def mass := total Branch.mass

theorem valid_append {bs ds : List Branch} (hb : Valid bs) (hd : Valid ds) :
    Valid (bs ++ ds) := by
  intro b h
  rcases List.mem_append.mp h with h | h
  · exact hb b h
  · exact hd b h

/-- Multiply each weight by a common factor and require a fresh prefix pass. -/
def gate (w x : ℝ) (bs : List Branch) : List Branch :=
  bs.map fun b => ⟨w * b.weight, x * b.chance⟩

theorem gate_valid {w x : ℝ} {bs : List Branch}
    (hw : 0 ≤ w) (hx : Prob x) (hb : Valid bs) : Valid (gate w x bs) := by
  intro b h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact ⟨mul_nonneg hw (hb a ha).1, hx.mul (hb a ha).2⟩

theorem gate_weight (w x : ℝ) (bs : List Branch) :
    weight (gate w x bs) = w * weight bs := by
  unfold weight gate
  induction bs with
  | nil => simp [total]
  | cons b bs ih => simp [total, ih, mul_add]

theorem gate_mass (w x : ℝ) (bs : List Branch) :
    mass (gate w x bs) = w * x * mass bs := by
  unfold mass gate
  induction bs with
  | nil => simp [total]
  | cons b bs ih =>
    simp only [List.map_cons, total, ih]
    unfold Branch.mass
    ring

theorem weight_append (bs ds : List Branch) :
    weight (bs ++ ds) = weight bs + weight ds := total_append _ _ _

theorem mass_append (bs ds : List Branch) :
    mass (bs ++ ds) = mass bs + mass ds := total_append _ _ _

/-- Baseline split and suffix failure table at a single stage. -/
structure Window where
  X : ℝ
  gain : ℝ
  p : ℕ → ℝ
  c : ℕ → ℝ
  js : List ℕ

def Window.U (w : Window) := pass w.p w.js
def Window.reject (w : Window) := rejection w.p w.c w.js

structure Window.OK (w : Window) (B : ℝ) : Prop where
  split : w.X * w.U = B
  prefixRange : 1/2 ≤ w.X ∧ w.X ≤ 1
  gainRange : 0 < w.gain ∧ w.gain ≤ 1/2
  selector : SelectorOK w.p w.c w.js

/-- Formula (14) is a contract for an external delivery procedure. -/
def Window.prefixChance (w : Window) (s : ℝ) := (w.X + s * w.gain) / 2

def Sign (s : ℝ) : Prop := s = 1 ∨ s = -1

theorem prefix_valid {w : Window} {B s : ℝ} (hw : w.OK B) (hs : Sign s) :
    Prob (w.prefixChance s) := by
  unfold Window.prefixChance
  rcases hs with rfl | rfl <;> constructor <;>
    linarith [hw.prefixRange.1, hw.prefixRange.2, hw.gainRange.1, hw.gainRange.2]

def Change.coin (e : Change) (s : ℝ) := (e.c + s * e.d) / (2 * e.c)

theorem coin_valid {e : Change} {s : ℝ} (he : e.OK) (hs : Sign s) :
    Prob (e.coin s) := by
  have hc : 0 < 2 * e.c := by linarith [he.pos]
  obtain ⟨hl, hu⟩ := abs_le.mp he.bound
  unfold Change.coin
  refine ⟨div_nonneg ?_ hc.le, (div_le_one hc).mpr ?_⟩ <;>
    rcases hs with rfl | rfl <;> linarith

/-- These three branch chances use the actual selection procedure above. -/
def suffix (w : Window) (e : Change) (s : ℝ) : List Branch :=
  [⟨2, w.U * (1 - e.V)⟩,
   ⟨1, e.V * (1 - w.reject)⟩,
   ⟨2, e.V * e.coin s⟩]

theorem suffix_valid {w : Window} {B s : ℝ} {e : Change}
    (hw : w.OK B) (he : e.OK) (hs : Sign s) : Valid (suffix w e s) := by
  have hu : Prob w.U :=
    ⟨by change 0 ≤ pass w.p w.js; linarith [hw.selector.passRange.1], hw.selector.passRange.2⟩
  intro b hb
  simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨by norm_num, hu.mul he.rest.compl⟩
  · exact ⟨zero_le_one, he.rest.mul hw.selector.feasible.compl⟩
  · exact ⟨by norm_num, he.rest.mul (coin_valid he hs)⟩

theorem suffix_weight (w : Window) (e : Change) (s : ℝ) :
    weight (suffix w e s) = 5 := by norm_num [weight, suffix, total]

/-- (15), before dividing by five. This identity holds for any real s. -/
theorem suffix_mass {w : Window} {B : ℝ} {e : Change}
    (hw : w.OK B) (he : e.OK) (s : ℝ) :
    mass (suffix w e s) = 2 * w.U + s * e.delta / e.c := by
  have hr : w.reject = 2 * (1 - w.U) := hw.selector.rejects
  have hc := he.pos.ne'
  simp only [mass, suffix, total, Branch.mass, hr, Change.coin, Change.delta]
  field_simp
  ring

/-! ## Coupling the signs and pooling the changes -/

structure Patch where
  w : Window
  e : Change

def Patch.OK (b : Patch) (B : ℝ) := b.w.OK B ∧ b.e.OK
def Patch.r (b : Patch) := 2 * b.e.c / b.w.gain
def Patch.delta (b : Patch) := b.e.delta

/-- Keep the signs separate in the definition so we can test independence. -/
def Patch.run (b : Patch) (s t : ℝ) :=
  gate (b.r / 2) (b.w.prefixChance s) (suffix b.w b.e t)

def Patch.branches (b : Patch) := b.run 1 1 ++ b.run (-1) (-1)

theorem Patch.r_pos {b : Patch} {B : ℝ} (h : b.OK B) : 0 < b.r :=
  div_pos (mul_pos (by norm_num) h.2.pos) h.1.gainRange.1

theorem patch_valid {b : Patch} {B : ℝ} (h : b.OK B) : Valid b.branches := by
  have hw : 0 ≤ b.r / 2 := by linarith [Patch.r_pos h]
  have hv : ∀ s, Sign s → Valid (b.run s s) :=
    fun _ hs => gate_valid hw (prefix_valid h.1 hs) (suffix_valid h.1 h.2 hs)
  exact valid_append (hv 1 (.inl rfl)) (hv (-1) (.inr rfl))

theorem patch_weight (b : Patch) : weight b.branches = 5 * b.r := by
  rw [Patch.branches, weight_append, Patch.run, Patch.run, gate_weight, gate_weight,
    suffix_weight, suffix_weight]
  ring

theorem run_mass {b : Patch} {B : ℝ} (h : b.OK B) (s t : ℝ) :
    mass (b.run s t) =
      b.r / 2 * ((b.w.X + s * b.w.gain) / 2) * (2 * b.w.U + t * b.delta / b.e.c) := by
  rw [Patch.run, gate_mass, suffix_mass h.1 h.2]
  rfl

/-- A negative delta reduces success mass without a negative branch weight. -/
theorem patch_mass {b : Patch} {B : ℝ} (h : b.OK B) :
    mass b.branches = b.r * B + b.delta := by
  rw [Patch.branches, mass_append, run_mass h, run_mass h, ← h.1.split]
  have hc := h.2.pos.ne'
  have hg := h.1.gainRange.1.ne'
  unfold Patch.r
  field_simp
  ring

/-- Four equally likely sign pairs. Each run already includes one fair sign,
hence the extra factor one half. -/
def independentSuccess (b : Patch) :=
  (mass (b.run 1 1) + mass (b.run 1 (-1)) +
    mass (b.run (-1) 1) + mass (b.run (-1) (-1))) / 2

theorem independent_mass {b : Patch} {B : ℝ} (h : b.OK B) :
    independentSuccess b = b.r * B := by
  simp only [independentSuccess, run_mass h, ← h.1.split]
  ring

def corrections : List Patch → List Branch
  | [] => []
  | b :: bs => b.branches ++ corrections bs

theorem corrections_weight (bs : List Patch) :
    weight (corrections bs) = 5 * total Patch.r bs := by
  induction bs with
  | nil => simp [corrections, weight, total]
  | cons b bs ih => rw [corrections, weight_append, patch_weight, ih, total, mul_add]

theorem corrections_mass (bs : List Patch) (B : ℝ) (h : ∀ b ∈ bs, b.OK B) :
    mass (corrections bs) = total Patch.r bs * B + total Patch.delta bs := by
  induction bs with
  | nil => simp [corrections, mass, total]
  | cons b bs ih =>
    rw [corrections, mass_append, patch_mass (h b (by simp)),
      ih (fun x hx => h x (by simp [hx])), total, total]
    ring

theorem corrections_valid (bs : List Patch) (B : ℝ) (h : ∀ b ∈ bs, b.OK B) :
    Valid (corrections bs) := by
  induction bs with
  | nil => simp [corrections, Valid]
  | cons b bs ih =>
    exact valid_append (patch_valid (h b (by simp))) (ih fun x hx => h x (by simp [hx]))

/-- The baseline and all six-way patches before final scaling. -/
def raw (B : ℝ) (bs : List Patch) : List Branch :=
  ⟨1 - total Patch.r bs, B⟩ :: corrections bs

theorem raw_weight (B : ℝ) (bs : List Patch) :
    weight (raw B bs) = 1 + 4 * total Patch.r bs := by
  change 1 - total Patch.r bs + weight (corrections bs) = _
  rw [corrections_weight]
  ring

theorem raw_mass (B : ℝ) (bs : List Patch) (h : ∀ b ∈ bs, b.OK B) :
    mass (raw B bs) = B + total Patch.delta bs := by
  change (1 - total Patch.r bs) * B + mass (corrections bs) = _
  rw [corrections_mass bs B h]
  ring

def scaled (δ B : ℝ) (bs : List Patch) := gate (1 - δ) 1 (raw B bs)

/-- Include the unused mass explicitly as an always-erasing branch. -/
def lottery (δ B : ℝ) (bs : List Patch) : List Branch :=
  ⟨1 - weight (scaled δ B bs), 0⟩ :: scaled δ B bs

structure Exact (δ : ℝ) (ls : List Branch) : Prop where
  valid : Valid ls
  normalized : weight ls = 1
  success : mass ls = 1 - δ

/-- This composition works for arbitrary lists, including the empty list.
The budget test here is the sharp scaling condition. -/
theorem compose {B δ : ℝ} {bs : List Patch} (hb : Prob B) (hd : Prob δ)
    (h : ∀ b ∈ bs, b.OK B) (ht : B + total Patch.delta bs = 1)
    (hr : total Patch.r bs ≤ 1)
    (hf : (1 - δ) * (1 + 4 * total Patch.r bs) ≤ 1) :
    Exact δ (lottery δ B bs) := by
  have hv : Valid (raw B bs) := by
    intro b hmem
    rcases List.mem_cons.mp hmem with hmem | hmem
    · subst b
      exact ⟨sub_nonneg.mpr hr, hb⟩
    · exact corrections_valid bs B h b hmem
  have hs : weight (scaled δ B bs) ≤ 1 := by
    rw [scaled, gate_weight, raw_weight]
    exact hf
  constructor
  · intro b hmem
    rcases List.mem_cons.mp hmem with hmem | hmem
    · subst b
      exact ⟨sub_nonneg.mpr hs, ⟨le_rfl, zero_le_one⟩⟩
    · exact gate_valid hd.compl.1 prob_one hv b hmem
  · change 1 - weight (scaled δ B bs) + weight (scaled δ B bs) = 1
    ring
  · change (1 - weight (scaled δ B bs)) * 0 + mass (scaled δ B bs) = _
    rw [scaled, gate_mass, raw_mass B bs h, ht]
    ring

/-! ## The allowances of (11) and the geometric estimate of (16) -/

def K (t : ℕ) : ℕ := 2 ^ t
def half (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
def alpha : ℝ := 9 / 20

theorem K_pos (t : ℕ) : 0 < K t := pow_pos (by decide) _

theorem K_succ (t : ℕ) : K (t + 1) = 2 * K t := by
  rw [K, K, pow_succ, Nat.mul_comm]

theorem half_pos (n : ℕ) : 0 < half n := pow_pos (by norm_num) _

theorem half_add (m n : ℕ) : half (m + n) = half m * half n := pow_add _ _ _

theorem half_anti {m n : ℕ} (h : m ≤ n) : half n ≤ half m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Groups t+1 through t+n in increasing order. -/
def after (t : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (t + 1) :: after (t + 1) n

theorem after_gt {t n j : ℕ} (h : j ∈ after t n) : t < j := by
  induction n generalizing t with
  | zero => simp [after] at h
  | succ n ih =>
    rw [after, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · exact Nat.lt_trans (Nat.lt_succ_self t) (ih h)

/-- Stage index first, group index second throughout. -/
def cap (t j : ℕ) : ℝ :=
  if j - t < 18 then 0 else half (8 * K t + (j - t - 17))

theorem cap_nonneg (t j : ℕ) : 0 ≤ cap t j := by
  unfold cap
  split
  · exact le_rfl
  · exact (half_pos _).le

theorem cap_le_one (t j : ℕ) : cap t j ≤ 1 := by
  unfold cap
  split
  · exact zero_le_one
  · exact (half_anti (Nat.zero_le _)).trans_eq (by simp [half])

/-- The next failure can be larger even though the envelope never grows. -/
theorem cap_step (t j : ℕ) : cap (t + 1) j ≤ cap t j := by
  by_cases h : j - (t + 1) < 18
  · simpa only [cap, if_pos h] using cap_nonneg t j
  · have h' : ¬ j - t < 18 := by omega
    rw [cap, if_neg h, cap, if_neg h', K_succ]
    apply half_anti
    have := K_pos t
    omega

/-- A geometric tail bound, including suffixes beginning beyond the cutoff. -/
theorem cap_tail (t b n : ℕ) (ht : t ≤ b) :
    total (cap t) (after b n) ≤ half (8 * K t + (b - t - 17)) := by
  induction n generalizing b with
  | zero => exact (half_pos _).le
  | succ n ih =>
    have hi := ih (b + 1) (by omega)
    rw [after, total, cap]
    split
    next h =>
      rw [zero_add]
      exact hi.trans (half_anti (by omega))
    next h =>
      have he : 8 * K t + (b + 1 - t - 17) = 8 * K t + (b - t - 17) + 1 := by omega
      rw [he, half_add] at hi ⊢
      have h1 : half 1 = 1 / 2 := by simp [half]
      rw [h1] at hi ⊢
      linarith

theorem cap_total (t b n : ℕ) (ht : t ≤ b) :
    total (cap t) (after b n) ≤ half (8 * K t) :=
  (cap_tail t b n ht).trans (half_anti (by omega))

theorem cap_small (t b n : ℕ) (ht : t ≤ b) :
    total (cap t) (after b n) ≤ 1/2 := by
  have hk := K_pos t
  have h1 : half 1 = 1 / 2 := by simp [half]
  exact (cap_total t b n ht).trans ((half_anti (show 1 ≤ 8 * K t by omega)).trans_eq h1)

/-- The finite stage bound uses the lower bound on the gain in (14). -/
theorem row_bound {k : ℕ} (hk : 0 < k) {C g : ℝ}
    (hc : C ≤ half (8 * k)) (hg : half (3 * k - 1) ≤ g) :
    2 * C / g ≤ half (5 * k) := by
  have hp := (half_pos _).trans_le hg
  apply (div_le_iff hp).mpr
  calc
    2 * C ≤ 2 * half (8 * k) := by linarith
    _ = half (5 * k) * half (3 * k - 1) := by
      rw [← half_add, show 8 * k = (5 * k + (3 * k - 1)) + 1 by omega, half_add]
      have h1 : half 1 = 1 / 2 := by simp [half]
      rw [h1]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (half_pos _).le

/-- Closed form of the comparison series starting at k ≥ 1. -/
def tail (k : ℕ) := half (5 * (k - 1)) / 31

theorem tail_pos (k : ℕ) : 0 < tail k := div_pos (half_pos _) (by norm_num)

theorem tail_anti {i j : ℕ} (h : i ≤ j) : tail j ≤ tail i :=
  div_le_div_of_nonneg_right (half_anti (by omega)) (by norm_num)

theorem tail_step {k : ℕ} (hk : 0 < k) : tail (k + 1) = tail k / 32 := by
  unfold tail
  rw [show 5 * (k + 1 - 1) = 5 * (k - 1) + 5 by omega, half_add]
  norm_num [half]
  ring

theorem tail_charge {k : ℕ} (hk : 0 < k) :
    half (5 * k) + tail (k + 1) = tail k := by
  have he := tail_step hk
  have hh : tail (k + 1) = half (5 * k) / 31 := by simp [tail]
  linarith

theorem tail_alpha {k : ℕ} (hk : 0 < k) :
    4 * tail k < alpha ^ (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [tail, half, alpha]
  | succ k hk ih =>
    rw [tail_step hk, Nat.mul_succ, pow_add]
    have ha : (1 : ℝ) / 32 < alpha ^ 2 := by norm_num [alpha]
    have hp : 0 < alpha ^ (2 * k) := pow_pos (by norm_num [alpha]) _
    linarith [mul_lt_mul_of_pos_left ha hp]

/-- The maximality test for k is needed only at k+1 when k < m. -/
theorem threshold {m k : ℕ} {δ : ℝ} (hkm : k < m)
    (hmax : ∀ i ≤ m, δ ≤ alpha ^ i → i ≤ k) :
    alpha ^ (2 * K (Nat.log 2 (max 1 k))) ≤ δ := by
  have hδ : alpha ^ (k + 1) < δ := by
    by_contra! h
    have := hmax (k + 1) hkm h
    omega
  have hl := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (max 1 k)
  rw [pow_succ, Nat.mul_comm] at hl
  apply le_trans _ hδ.le
  apply pow_le_pow_of_le_one (by norm_num [alpha]) (by norm_num [alpha])
  unfold K
  omega

/-! ## From a triangular table of failures to a single list of patches -/

/-- Outside the finite triangle the table can be extended with zeroes. -/
def Trials (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ t j, t ≤ j → 0 ≤ p t j ∧ p t j ≤ cap t j

/-- Numerical interface to the prefix result (14). -/
def Gains (g : ℕ → ℝ) : Prop :=
  ∀ t, half (3 * K t - 1) ≤ g t ∧ g t ≤ 1/2

theorem Trials.prob {p : ℕ → ℕ → ℝ} (hp : Trials p) {t j : ℕ} (ht : t ≤ j) :
    Prob (p t j) := ⟨(hp t j ht).1, (hp t j ht).2.trans (cap_le_one _ _)⟩

theorem Trials.diag {p : ℕ → ℕ → ℝ} (hp : Trials p) (t : ℕ) : p t t = 0 := by
  have h := hp t t le_rfl
  exact le_antisymm (by simpa [cap] using h.2) h.1

theorem Trials.pair {p : ℕ → ℕ → ℝ} (hp : Trials p) (t n : ℕ) :
    PairBounds (p t) (p (t + 1)) (cap t) (after t n) := by
  intro j hj
  have h := after_gt hj
  exact ⟨hp.prob h.le, hp.prob h, (hp t j h.le).2,
    (hp (t + 1) j h).2.trans (cap_step t j)⟩

theorem Trials.selector {p : ℕ → ℕ → ℝ} (hp : Trials p) {a t : ℕ}
    (ha : a ≤ t) (n : ℕ) : SelectorOK (p a) (cap a) (after t n) := by
  apply selector_valid _ _ _ _ (cap_small a t n ha)
  intro j hj
  have h := ha.trans (after_gt hj).le
  exact ⟨hp.prob h, (hp a j h).2⟩

/-- Stage t succeeds on groups through t with certainty. -/
def baseline (p : ℕ → ℕ → ℝ) (t n : ℕ) := pass (p t) (after t n)

theorem baseline_range {p : ℕ → ℕ → ℝ} (hp : Trials p) (t n : ℕ) :
    1/2 ≤ baseline p t n ∧ baseline p t n ≤ 1 := (hp.selector le_rfl (t := t) n).passRange

def bundle (w : Window) (cs : List Change) := cs.map (Patch.mk w)

theorem bundle_delta (w : Window) (cs : List Change) :
    total Patch.delta (bundle w cs) = total Change.delta cs := by
  unfold bundle
  induction cs with
  | nil => rfl
  | cons e cs ih => rw [List.map_cons, total, ih, total]; rfl

theorem bundle_r (w : Window) (cs : List Change) :
    total Patch.r (bundle w cs) = 2 * total Change.c cs / w.gain := by
  unfold bundle
  induction cs with
  | nil => simp [total]
  | cons e cs ih =>
    rw [List.map_cons, total, ih, total, mul_add, add_div]
    rfl

/-- X is the running pass probability of the baseline groups through t.
The same baseline stage a supplies the suffix in every row. -/
def windowAt (p : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (a t n : ℕ) (X : ℝ) : Window :=
  ⟨X, g t, p a, cap a, after t n⟩

def edits (p : ℕ → ℕ → ℝ) (t n : ℕ) :=
  sweep (p t) (p (t + 1)) (cap t) 1 (after t n)

/-- n is the number of groups strictly after t. Within a row, edits go
backwards. Between rows, time advances and the baseline prefix grows. -/
def plan (p : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (a t : ℕ) (X : ℝ) : ℕ → List Patch
  | 0 => []
  | n + 1 =>
    bundle (windowAt p g a t (n + 1) X) (edits p t (n + 1)) ++
      plan p g a (t + 1) (X * (1 - p a (t + 1))) n

theorem edits_delta {p : ℕ → ℕ → ℝ} (hp : Trials p) (t n : ℕ) :
    total Change.delta (edits p t (n + 1)) =
      baseline p (t + 1) n - baseline p t (n + 1) := by
  rw [edits, sweep_delta _ _ _ _ _ (hp.pair _ _), one_mul]
  unfold baseline
  rw [after, pass, hp.diag, sub_zero, one_mul]

/-- Equation (13) from ordered products, including successive rows. -/
theorem telescoping {p : ℕ → ℕ → ℝ} (hp : Trials p)
    (g : ℕ → ℝ) (a t n : ℕ) (X : ℝ) :
    baseline p t n + total Patch.delta (plan p g a t X n) = 1 := by
  induction n generalizing t X with
  | zero => simp [plan, baseline, after, pass, total]
  | succ n ih =>
    rw [plan, total_append, bundle_delta, edits_delta hp]
    linarith only [ih (t + 1) (X * (1 - p a (t + 1)))]

theorem plan_valid {p : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hp : Trials p) (hg : Gains g)
    {a t n : ℕ} {X B : ℝ} (ha : a ≤ t) (hx : Prob X) (hb : 1/2 ≤ B)
    (hs : X * pass (p a) (after t n) = B) :
    ∀ b ∈ plan p g a t X n, b.OK B := by
  induction n generalizing t X with
  | zero => simp [plan]
  | succ n ih =>
    intro b h
    rw [plan, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      have hsel := hp.selector ha (n + 1)
      have hxl : 1/2 ≤ X :=
        hb.trans (hs ▸ mul_le_of_le_one_right hx.1 hsel.passRange.2)
      have hgain := (half_pos _).trans_le (hg t).1
      exact ⟨⟨hs, ⟨hxl, hx.2⟩, ⟨hgain, (hg t).2⟩, hsel⟩,
        sweep_valid _ _ _ _ _ (hp.pair t (n + 1)) prob_one e he⟩
    · have ha' := ha.trans (Nat.le_succ t)
      rw [after, pass, ← mul_assoc] at hs
      exact ih ha' (hx.mul (hp.prob ha').compl) hs b h

/-- This charge depends only on the stage gains and public group sizes. -/
def charge (g : ℕ → ℝ) (t : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    2 * total (cap t) (after t (n + 1)) / g t + charge g (t + 1) n

theorem plan_charge (p : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (a t n : ℕ) (X : ℝ) :
    total Patch.r (plan p g a t X n) = charge g t n := by
  induction n generalizing t X with
  | zero => rfl
  | succ n ih =>
    rw [plan, total_append, bundle_r, edits, sweep_cost, ih, charge]
    rfl

theorem charge_bound {g : ℕ → ℝ} (hg : Gains g) (t n : ℕ) :
    charge g t n ≤ tail (K t) := by
  induction n generalizing t with
  | zero => exact (tail_pos _).le
  | succ n ih =>
    have hk := K_pos t
    have hs : K t + 1 ≤ K (t + 1) := by rw [K_succ]; omega
    have hr := row_bound hk (cap_total t t (n + 1) le_rfl) (hg t).1
    rw [charge]
    exact (add_le_add hr ((ih (t + 1)).trans (tail_anti hs))).trans_eq (tail_charge hk)

/-- Equation (16) with a closed-form upper bound for the entire finite list. -/
theorem budget {g : ℕ → ℝ} (hg : Gains g) (p : ℕ → ℕ → ℝ) (a n : ℕ) :
    let R := total Patch.r (plan p g a a 1 n)
    4 * R ≤ 4 * tail (K a) ∧ 4 * tail (K a) < alpha ^ (2 * K a) := by
  dsimp only
  rw [plan_charge]
  exact ⟨mul_le_mul_of_nonneg_left (charge_bound hg a n) (by norm_num), tail_alpha (K_pos _)⟩

/-! ## A normalized lottery with input-independent weights -/

def sampler (p : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (a n : ℕ) (δ : ℝ) :=
  lottery δ (baseline p a n) (plan p g a a 1 n)

/-- Erasure includes both failed attempts and any unused weight. -/
theorem Exact.erasure {δ : ℝ} {ls : List Branch} (h : Exact δ ls) :
    total (fun b => b.weight * (1 - b.chance)) ls = δ := by
  have he : total (fun b => b.weight * (1 - b.chance)) ls = weight ls - mass ls := by
    clear h
    unfold weight mass
    induction ls with
    | nil => simp [total]
    | cons b ls ih =>
      rw [total, total, total, ih, Branch.mass]
      ring
  rw [he, h.normalized, h.success]
  ring

theorem Exact.weights {δ : ℝ} {ls : List Branch} (h : Exact δ ls) :
    ∀ b ∈ ls, Prob b.weight := by
  have hb : ∀ xs : List Branch, Valid xs →
      0 ≤ weight xs ∧ ∀ b ∈ xs, b.weight ≤ weight xs := by
    intro xs hv
    unfold weight
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      have ht := ih (fun b hmem => hv b (by simp [hmem]))
      have hx := (hv x (by simp)).1
      rw [total]
      refine ⟨add_nonneg hx ht.1, ?_⟩
      intro b hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact le_add_of_nonneg_right ht.1
      · exact (ht.2 b hmem).trans (le_add_of_nonneg_left hx)
  exact fun b hmem => ⟨(h.valid b hmem).1, ((hb ls h.valid).2 b hmem).trans_eq h.normalized⟩

theorem sampler_exact {p : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {δ : ℝ}
    (hp : Trials p) (hg : Gains g) (hd : Prob δ) (a n : ℕ)
    (hδ : alpha ^ (2 * K a) ≤ δ) : Exact δ (sampler p g a n δ) := by
  have hb := baseline_range hp a n
  have hw := budget hg p a n
  have hr : 4 * total Patch.r (plan p g a a 1 n) ≤ δ :=
    hw.1.trans (hw.2.le.trans hδ)
  have hf : (1 - δ) * (1 + 4 * total Patch.r (plan p g a a 1 n)) ≤ 1 := by
    calc
      _ ≤ (1 - δ) * (1 + δ) := mul_le_mul_of_nonneg_left (by linarith) hd.compl.1
      _ ≤ 1 := by nlinarith [sq_nonneg δ]
  apply compose ⟨by linarith [hb.1], hb.2⟩ hd _ (telescoping hp g a a n 1) _ hf
  · exact plan_valid hp hg le_rfl prob_one hb.1 (one_mul _)
  · linarith [hd.2]

/-- The k < m case of §6. No upper restriction on δ beyond being a probability.
The maximality clause is sufficient even without δ ≤ α^k. -/
theorem one_draw {p : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {m k : ℕ} {δ : ℝ}
    (hp : Trials p) (hg : Gains g) (hd : Prob δ)
    (hkm : k < m) (hmax : ∀ i ≤ m, δ ≤ alpha ^ i → i ≤ k) :
    let a := Nat.log 2 (max 1 k)
    let L := Nat.log 2 m
    a ≤ L ∧ Exact δ (sampler p g a (L - a) δ) := by
  refine ⟨Nat.log_mono_right (by omega), ?_⟩
  exact sampler_exact hp hg hd _ _ (threshold hkm hmax)

/-- Public weights must also agree entry by entry across inputs. In particular
the baseline pass probability must not be used to choose a patch. -/
theorem sweep_caps (p q p' q' c : ℕ → ℝ) (z z' : ℝ) (js : List ℕ) :
    (sweep p q c z js).map Change.c = (sweep p' q' c z' js).map Change.c := by
  induction js generalizing z z' with
  | nil => rfl
  | cons j js ih =>
    rw [sweep, sweep, List.map_append, List.map_append,
      ih _ (z' * (1 - p' j))]
    split <;> rfl

theorem bundle_weights {w w' : Window} (hw : w.gain = w'.gain)
    {cs ds : List Change} (h : cs.map Change.c = ds.map Change.c) :
    (corrections (bundle w cs)).map Branch.weight =
      (corrections (bundle w' ds)).map Branch.weight := by
  unfold bundle
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => rfl
    | cons => simp at h
  | cons e cs ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.map_cons, List.map_cons, corrections, corrections,
        List.map_append, List.map_append, ih h.2]
      simp only [Patch.branches, Patch.run, gate, suffix, List.map_append,
        List.map_cons, List.map_nil, Patch.r, hw, h.1]

theorem corrections_append (bs ds : List Patch) :
    corrections (bs ++ ds) = corrections bs ++ corrections ds := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [corrections, ih, List.append_assoc]

theorem plan_weights (p q : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (a t n : ℕ) (X Y : ℝ) :
    (corrections (plan p g a t X n)).map Branch.weight =
    (corrections (plan q g a t Y n)).map Branch.weight := by
  induction n generalizing t X Y with
  | zero => rfl
  | succ n ih =>
    rw [plan, plan, corrections_append, corrections_append, List.map_append, List.map_append]
    apply congrArg₂ List.append
    · apply bundle_weights
      · rfl
      · exact sweep_caps (p t) (p (t + 1)) (q t) (q (t + 1)) (cap t) 1 1 _
    · exact ih _ _ _

/-- Even two completely different tables have the same ordered outer lottery.
The inner tests may still use probabilities obtained after reading a group. -/
theorem sampler_weights (p q : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (a n : ℕ) (δ : ℝ) :
    (sampler p g a n δ).map Branch.weight = (sampler q g a n δ).map Branch.weight := by
  unfold sampler lottery scaled
  rw [gate_weight, gate_weight, raw_weight, raw_weight, plan_charge, plan_charge]
  have he :
      (raw (baseline p a n) (plan p g a a 1 n)).map Branch.weight =
        (raw (baseline q a n) (plan q g a a 1 n)).map Branch.weight := by
    simp only [raw, List.map_cons, plan_charge, plan_weights p q g a a n 1 1]
  rw [List.map_cons, List.map_cons]
  congr 1
  simpa only [gate, List.map_map, Function.comp_def] using
    congrArg (List.map (fun x => (1 - δ) * x)) he

/-! ## Falsification checks -/

/-- Replacing the shared sign by independent signs in every patch leaves
exactly the scaled baseline. This is a strict loss when B and δ are below one. -/
theorem independent_loss {B δ : ℝ} (bs : List Patch) (h : ∀ b ∈ bs, b.OK B)
    (hb : B < 1) (hd : δ < 1) :
    let delivered := (1 - δ) * ((1 - total Patch.r bs) * B + total independentSuccess bs)
    delivered = (1 - δ) * B ∧ delivered < 1 - δ := by
  have he : total independentSuccess bs = total Patch.r bs * B := by
    induction bs with
    | nil => simp [total]
    | cons b bs ih =>
      rw [total, total, independent_mass (h b (by simp)),
        ih (fun x hx => h x (by simp [hx])), add_mul]
  dsimp only
  rw [he, show (1 - total Patch.r bs) * B + total Patch.r bs * B = B by ring]
  exact ⟨rfl, mul_lt_of_lt_one_right (sub_pos.mpr hd) hb⟩

/-- A single nonzero failure entry at stage s, group J. -/
def spike (s J t j : ℕ) := if t = s ∧ j = J then cap t j else 0

theorem spike_trials (s J : ℕ) : Trials (spike s J) := by
  intro t j _
  unfold spike
  split
  · exact ⟨cap_nonneg _ _, le_rfl⟩
  · exact ⟨le_rfl, cap_nonneg _ _⟩

theorem spike_off {s t : ℕ} (hne : t ≠ s) (J n : ℕ) :
    baseline (spike s J) t n = 1 := by
  unfold baseline
  generalize after t n = js
  induction js with
  | nil => rfl
  | cons j js ih => simp [pass, spike, hne, ih]

theorem spike_last (s t J n : ℕ) (hend : J = t + (n + 1)) :
    pass (spike s J s) (after t (n + 1)) = 1 - cap s J := by
  induction n generalizing t with
  | zero =>
    subst J
    simp [after, pass, spike]
  | succ n ih =>
    have hne : t + 1 ≠ J := by omega
    rw [after, pass, ih (t + 1) (by omega)]
    simp [spike, hne]

/-- For every stage and every sufficiently long suffix, two successive rows
can cancel exactly. Even shrinking caps permit a strictly negative first row. -/
theorem signed_rows (t n : ℕ) (hn : 18 ≤ n) :
    let J := t + 1 + n
    let p := spike (t + 1) J
    let d := cap (t + 1) J
    Trials p ∧ 0 < d ∧
      total Change.delta (edits p t (n + 1)) = -d ∧
      total Change.delta (edits p (t + 1) n) = d := by
  cases n with
  | zero => omega
  | succ n =>
    dsimp only
    have hp := spike_trials (t + 1) (t + 1 + (n + 1))
    refine ⟨hp, ?_, ?_⟩
    · rw [cap, if_neg (by omega)]
      exact half_pos _
    · rw [edits_delta hp, edits_delta hp, spike_off (by omega : t ≠ t + 1),
        spike_off (by omega : t + 1 + 1 ≠ t + 1)]
      unfold baseline
      rw [spike_last _ _ _ _ rfl]
      constructor <;> ring

end

#print axioms sweep_focus
#print axioms sweep_delta
#print axioms rejection_eq
#print axioms selector_valid
#print axioms suffix_mass
#print axioms patch_mass
#print axioms compose
#print axioms independent_loss
#print axioms telescoping
#print axioms plan_valid
#print axioms budget
#print axioms sampler_weights
#print axioms one_draw
#print axioms Exact.erasure
#print axioms Exact.weights
#print axioms signed_rows

end Zen.EPPatch
