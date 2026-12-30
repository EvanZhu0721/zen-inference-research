import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Nested centered scales, equation (10)

Level i in this file adds atoms ±a i to P i, producing P (i+1).
The book numbers this pair i+1. A reader first chooses a deterministic tree
with a finite random seed. Every read uses a fresh copy of the same law.
-/

noncomputable section
namespace CSNest
open Finset

/-- Finite sample space with explicit weights. Distinct outcomes may have the same value. -/
structure Law (α : Type) where
  Ω : Type
  [finite : Fintype Ω]
  w : Ω → ℝ
  val : Ω → α
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

attribute [instance] Law.finite

abbrev Rate := Set.Icc (0 : ℝ) 1

namespace Law
variable {α β : Type}

def E (P : Law α) (f : α → ℝ) : ℝ := ∑ x, P.w x * f (P.val x)

def pure (x : α) : Law α where
  Ω := Unit
  w := fun _ => 1
  val := fun _ => x
  nonneg := fun _ => zero_le_one
  total := by simp

def map (P : Law α) (g : α → β) : Law β where
  Ω := P.Ω
  w := P.w
  val := fun x => g (P.val x)
  nonneg := P.nonneg
  total := P.total

/-- The joint weight is that of the first outcome times the conditional weight. -/
def bind (P : Law α) (K : α → Law β) : Law β where
  Ω := Σ x : P.Ω, (K (P.val x)).Ω
  w := fun x => P.w x.1 * (K (P.val x.1)).w x.2
  val := fun x => (K (P.val x.1)).val x.2
  nonneg := fun x => mul_nonneg (P.nonneg _) ((K _).nonneg _)
  total := by
    rw [← univ_sigma_univ, sum_sigma]
    simp only [← mul_sum, total, mul_one]

/-- Use a fresh Bernoulli choice to replace a draw from P by a draw from Q. -/
def mix (r : Rate) (P Q : Law α) : Law α where
  Ω := P.Ω ⊕ Q.Ω
  w := Sum.elim (fun x => (1 - r.val) * P.w x) (fun y => r.val * Q.w y)
  val := Sum.elim P.val Q.val
  nonneg := by
    rintro (x | y)
    · exact mul_nonneg (sub_nonneg.mpr r.property.2) (P.nonneg x)
    · exact mul_nonneg r.property.1 (Q.nonneg y)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, total, mul_one, sub_add_cancel]

@[simp] theorem E_pure (x : α) (f : α → ℝ) : (pure x).E f = f x := by
  simp [E, pure]

theorem E_map (P : Law α) (g : α → β) (f : β → ℝ) :
    (P.map g).E f = P.E (fun x => f (g x)) := rfl

theorem E_bind (P : Law α) (K : α → Law β) (f : β → ℝ) :
    (P.bind K).E f = P.E (fun x => (K x).E f) := by
  unfold E
  change (∑ x : Σ x : P.Ω, (K (P.val x)).Ω,
    P.w x.1 * (K (P.val x.1)).w x.2 * f ((K (P.val x.1)).val x.2)) = _
  rw [← univ_sigma_univ, sum_sigma]
  simp only [mul_assoc, mul_sum]

theorem E_mix (r : Rate) (P Q : Law α) (f : α → ℝ) :
    (mix r P Q).E f = (1 - r.val) * P.E f + r.val * Q.E f := by
  unfold E mix
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_sum]

theorem E_mono (P : Law α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    P.E f ≤ P.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (P.nonneg x)

theorem E_nonneg (P : Law α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ P.E f :=
  sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (h _)

@[simp] theorem E_zero (P : Law α) : P.E (fun _ => 0) = 0 := by simp [E]

theorem E_mul (P : Law α) (c : ℝ) (f : α → ℝ) :
    P.E (fun x => c * f x) = c * P.E f := by
  simp only [E, mul_sum, mul_left_comm c]

theorem E_sub (P : Law α) (f g : α → ℝ) :
    P.E (fun x => f x - g x) = P.E f - P.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_sum (P : Law α) (s : Finset ℕ) (f : ℕ → α → ℝ) :
    P.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.E (f i) := by
  simp only [E, mul_sum]
  exact sum_comm

end Law

/-- Some true and some false encode the two signed answers. None encodes zero. -/
structure Result where
  n : ℕ
  peak : ℝ
  answer : Option Bool

def Result.tick (z : Result) : Result := { z with n := z.n + 1 }

/-- Well-founded stopping rules. A read can use the entire preceding history
through its continuation. Only finitely many branches are reached under a finite law. -/
inductive Tree where
  | stop (answer : Option Bool)
  | read (next : ℝ → Tree)

namespace Tree

/-- m is the largest magnitude so far. The count records the remaining reads. -/
def run (P : Law ℝ) : Tree → ℝ → Law Result
  | .stop b, m => Law.pure ⟨0, m, b⟩
  | .read next, m => P.bind fun x => (run P (next x) (max m |x|)).map Result.tick

theorem E_read (P : Law ℝ) (next : ℝ → Tree) (m : ℝ) (f : Result → ℝ) :
    (run P (.read next) m).E f =
      P.E (fun x => (run P (next x) (max m |x|)).E (fun z => f z.tick)) := by
  simp only [run, Law.E_bind, Law.E_map]

/-- Once the maximum exceeds a it cannot drop back to a. -/
theorem E_high (P : Law ℝ) (t : Tree) {m a : ℝ} (hm : a < m)
    (f : Result → ℝ) (hf : ∀ z, a < z.peak → f z = 0) :
    (run P t m).E f = 0 := by
  induction t generalizing m f with
  | stop b => rw [run, Law.E_pure]; exact hf _ hm
  | read next ih =>
    rw [E_read]
    have hz (x : ℝ) := ih x (lt_of_lt_of_le hm (le_max_left m |x|))
      (fun z => f z.tick) (fun z h => hf z.tick h)
    simp only [hz, Law.E_zero]

/-- At every visited node, the replacement branch contributes exactly zero.
The exponent is the actual stopping count on the original tree. -/
theorem E_replace (P Q : Law ℝ) (r : Rate) (t : Tree) (m : ℝ) {a : ℝ}
    (hQ : ∀ y, a < |Q.val y|) (f : Result → ℝ) (hf : ∀ z, a < z.peak → f z = 0) :
    (run (Law.mix r P Q) t m).E f =
      (run P t m).E (fun z => (1 - r.val) ^ z.n * f z) := by
  induction t generalizing m f with
  | stop b => simp [run]
  | read next ih =>
    let g (x : ℝ) := (run (Law.mix r P Q) (next x) (max m |x|)).E (fun z => f z.tick)
    have hzero : Q.E g = 0 := by
      apply sum_eq_zero
      intro y _
      have hz : g (Q.val y) = 0 :=
        E_high _ _ (lt_of_lt_of_le (hQ y) (le_max_right m |Q.val y|))
          (fun z => f z.tick) (fun z h => hf z.tick h)
      rw [hz, mul_zero]
    rw [E_read, E_read, Law.E_mix, hzero, mul_zero, add_zero, ← Law.E_mul]
    apply congrArg P.E
    funext x
    rw [ih x _ (fun z => f z.tick) (fun z h => hf z.tick h), ← Law.E_mul]
    simp only [Result.tick, pow_succ', mul_assoc]

end Tree

/-- The law of the seed, including the tree selected by each seed,
is shared across all input laws. -/
abbrev Reader := Law Tree

def play (D : Reader) (P : Law ℝ) : Law Result :=
  D.bind fun t => Tree.run P t 0

theorem play_replace (D : Reader) (P Q : Law ℝ) (r : Rate) {a : ℝ}
    (hQ : ∀ y, a < |Q.val y|) (f : Result → ℝ) (hf : ∀ z, a < z.peak → f z = 0) :
    (play D (Law.mix r P Q)).E f =
      (play D P).E (fun z => (1 - r.val) ^ z.n * f z) := by
  simp only [play, Law.E_bind, Tree.E_replace P Q r _ _ hQ f hf]

/-- A symmetric pair of atoms with total mass one. -/
def pair (b : ℝ) : Law ℝ where
  Ω := Bool
  w := fun _ => 1 / 2
  val := fun s => if s then b else -b
  nonneg := by intro _; norm_num
  total := by rw [Fintype.sum_bool]; norm_num

theorem pair_abs {b : ℝ} (hb : 0 ≤ b) (y : (pair b).Ω) : |(pair b).val y| = b := by
  cases y <;> simp [pair, abs_of_nonneg hb]

theorem pair_centered (b : ℝ) : (pair b).E id = 0 := by
  simp [Law.E, pair, Fintype.sum_bool]

def G (z : Result) : ℝ := if z.answer = none then 0 else 1

/-- Indicator of a nonzero answer with final maximum exactly b. -/
def hit (b : ℝ) (z : Result) : ℝ := if z.peak = b then G z else 0

theorem G_nonneg (z : Result) : 0 ≤ G z := by unfold G; split <;> norm_num

theorem hit_bounds (b : ℝ) (z : Result) : 0 ≤ hit b z ∧ hit b z ≤ G z ∧ hit b z ≤ 1 := by
  unfold hit G
  split_ifs <;> norm_num

theorem hit_high (b : ℝ) (z : Result) (hz : b < z.peak) : hit b z = 0 :=
  if_neg (ne_of_gt hz)

/-- Only the answer budget in (1) is used. No symmetry promise is given to D. -/
def Budget (D : Reader) (ε : ℝ) : Prop :=
  ∀ P : Law ℝ, (∀ x, |P.val x| ≤ 1) → (play D P).E G ≤ |P.E id| + ε

structure Scales where
  a : ℕ → ℝ
  r : ℕ → Rate
  pos : ∀ i, 0 < a i
  inc : StrictMono a

namespace Scales
variable (S : Scales) (D : Reader)

def P : ℕ → Law ℝ
  | 0 => Law.pure 0
  | k + 1 => Law.mix (S.r k) (P k) (pair (S.a k))

def Fits (h : ℕ) : Prop := ∀ j < h, S.a j ≤ 1

theorem centered (h : ℕ) : (S.P h).E id = 0 := by
  induction h with
  | zero => simp [P]
  | succ k ih => simp only [P, Law.E_mix, ih, pair_centered, mul_zero, add_zero]

theorem bounded {h : ℕ} (fit : S.Fits h) : ∀ x, |(S.P h).val x| ≤ 1 := by
  induction h with
  | zero => simp [P, Law.pure]
  | succ k ih =>
    rw [P]
    rintro (x | y)
    · exact ih (fun j hj => fit j (Nat.lt_succ_of_lt hj)) x
    · change |(pair (S.a k)).val y| ≤ 1
      rw [pair_abs (S.pos k).le]
      exact fit k (Nat.lt_succ_self k)

theorem allowance {ε : ℝ} {h : ℕ} (fit : S.Fits h) (budget : Budget D ε) :
    (play D (S.P h)).E G ≤ ε := by
  simpa only [S.centered, abs_zero, zero_add] using budget (S.P h) (S.bounded fit)

def localLaw (i : ℕ) := play D (S.P (i + 1))

def q (i : ℕ) := (S.localLaw D i).E (hit (S.a i))

def carried (h i : ℕ) := (play D (S.P h)).E (hit (S.a i))

/-- Probability that one observation escapes all layers strictly after i. -/
def keep (h i : ℕ) := ∏ j ∈ Ico (i + 1) h, (1 - (S.r j).val)

def tail (h i : ℕ) := ∑ j ∈ Ico (i + 1) h, (S.r j).val

/-- Exact change of law for every statistic vanishing above the chosen peak. -/
theorem transport {i h : ℕ} (hi : i < h) (f : Result → ℝ)
    (hf : ∀ z, S.a i < z.peak → f z = 0) :
    (play D (S.P h)).E f =
      (S.localLaw D i).E (fun z => S.keep h i ^ z.n * f z) := by
  change i + 1 ≤ h at hi
  induction h, hi using Nat.le_induction generalizing f with
  | base => simp [keep, localLaw]
  | succ k hk ih =>
    have later (y : (pair (S.a k)).Ω) : S.a i < |(pair (S.a k)).val y| := by
      rw [pair_abs (S.pos k).le]
      exact S.inc hk
    rw [P, play_replace D _ _ _ later f hf]
    rw [ih (fun z => (1 - (S.r k).val) ^ z.n * f z)
      (fun z hz => by simp only [hf z hz, mul_zero])]
    simp only [keep, prod_Ico_succ_top hk, mul_pow, mul_assoc]

theorem survival {i h : ℕ} (hi : i < h) :
    S.carried D h i =
      (S.localLaw D i).E (fun z => S.keep h i ^ z.n * hit (S.a i) z) :=
  S.transport D hi _ (hit_high (S.a i))

/-- Exact integral of lost mass, including the empty tail at the last level. -/
theorem exact_loss {i h : ℕ} (hi : i < h) :
    S.q D i - S.carried D h i =
      (S.localLaw D i).E (fun z => (1 - S.keep h i ^ z.n) * hit (S.a i) z) := by
  rw [q, S.survival D hi, ← Law.E_sub]
  simp only [sub_mul, one_mul]

theorem keep_bounds {i h : ℕ} (hi : i < h) :
    0 ≤ S.keep h i ∧ S.keep h i ≤ 1 ∧ 1 - S.keep h i ≤ S.tail h i := by
  change i + 1 ≤ h at hi
  induction h, hi using Nat.le_induction with
  | base => simp [keep, tail]
  | succ k hk ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hr := (S.r k).property
    have prod : S.keep (k+1) i = S.keep k i * (1 - (S.r k).val) :=
      prod_Ico_succ_top hk _
    have add : S.tail (k+1) i = S.tail k i + (S.r k).val :=
      sum_Ico_succ_top hk _
    rw [prod, add]
    have h3 := mul_le_mul_of_nonneg_right h1 hr.1
    have h4 := mul_nonneg h0 hr.1
    exact ⟨mul_nonneg h0 (sub_nonneg.mpr hr.2), by linarith, by linarith⟩

theorem loss_at_count {i h : ℕ} (hi : i < h) (n : ℕ) :
    1 - S.keep h i ^ n ≤ S.tail h i * n := by
  obtain ⟨h0, _, h2⟩ := S.keep_bounds hi
  have hB := one_add_mul_le_pow (a := S.keep h i - 1) (by linarith) n
  rw [add_sub_cancel] at hB
  linarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) n)]

def restricted (i : ℕ) :=
  (S.localLaw D i).E (fun z => (z.n : ℝ) * hit (S.a i) z)

/-- First inequality of (10), without geometric spacing or a moment assumption. -/
theorem retention {i h : ℕ} (hi : i < h) :
    S.q D i - S.tail h i * S.restricted D i ≤ S.carried D h i := by
  rw [sub_le_comm, S.exact_loss D hi, restricted, ← Law.E_mul]
  apply Law.E_mono
  intro z
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (S.loss_at_count hi z.n) (hit_bounds _ z).1

theorem disjoint {i j : ℕ} (hij : i ≠ j) (z : Result) :
    hit (S.a i) z * hit (S.a j) z = 0 := by
  by_cases hi : z.peak = S.a i
  · have hj : z.peak ≠ S.a j := fun h => hij (S.inc.injective (hi.symm.trans h))
    simp [hit, hj]
  · simp [hit, hi]

/-- The maximum selects at most one index, including on outcomes with no reads. -/
theorem hit_sum_le (h : ℕ) (z : Result) :
    ∑ i ∈ range h, hit (S.a i) z ≤ G z := by
  by_cases hex : ∃ i ∈ range h, z.peak = S.a i
  · obtain ⟨i, hi, heq⟩ := hex
    rw [sum_eq_single_of_mem i hi]
    · exact (hit_bounds _ _).2.1
    · intro j _ hji
      exact if_neg (fun hj => hji (S.inc.injective (hj.symm.trans heq)))
  · have hz (i) (hi : i ∈ range h) : hit (S.a i) z = 0 :=
      if_neg (fun heq => hex ⟨i, hi, heq⟩)
    rw [sum_eq_zero hz]
    exact G_nonneg z

theorem carried_sum {h : ℕ} {ε : ℝ} (fit : S.Fits h) (budget : Budget D ε) :
    ∑ i ∈ range h, S.carried D h i ≤ ε := by
  unfold carried
  rw [← Law.E_sum _ _ (fun i => hit (S.a i))]
  exact (Law.E_mono _ (S.hit_sum_le h)).trans (S.allowance D fit budget)

theorem q_le {h i : ℕ} {ε : ℝ} (hi : i < h) (fit : S.Fits h) (budget : Budget D ε) :
    S.q D i ≤ ε := by
  have hfit : S.Fits (i + 1) := fun j hj => fit j (lt_of_lt_of_le hj hi)
  exact (Law.E_mono _ (fun z => (hit_bounds (S.a i) z).2.1)).trans
    (S.allowance D hfit budget)

/-- A single pressure level, with its own loss term. -/
theorem pressure {h : ℕ} {ε : ℝ} (hh : 0 < h) (fit : S.Fits h) (budget : Budget D ε) :
    ∃ i < h, S.q D i ≤ ε / h + S.tail h i * S.restricted D i := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have havg : ∑ i ∈ range h, S.carried D h i ≤ ∑ _i ∈ range h, ε / h := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
    exact S.carried_sum D fit budget
  obtain ⟨i, hi, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hh.ne') havg
  exact ⟨i, mem_range.mp hi, sub_le_iff_le_add.mp ((S.retention D (mem_range.mp hi)).trans hle)⟩

end Scales

/-- Weighted Hölder on a finite experiment. The weight need not be an indicator.
In particular this proof does not divide by the probability of an event. -/
theorem Law.restricted_holder {α : Type} (P : Law α) (u n : α → ℝ)
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hn : ∀ x, 0 ≤ n x)
    {p ε B : ℝ} (hp : 1 < p) (mass : P.E u ≤ ε)
    (moment : P.E (fun x => n x ^ p) ≤ B) :
    P.E (fun x => n x * u x) ≤ ε ^ (1 - p⁻¹) * B ^ p⁻¹ := by
  let w := fun x => P.w x * u (P.val x)
  have hw (x) : 0 ≤ w x := mul_nonneg (P.nonneg x) (hu _).1
  have hm : ∑ x, w x * n (P.val x) ^ p ≤ B := by
    refine le_trans ?_ moment
    apply sum_le_sum
    intro x _
    have hw' : w x ≤ P.w x := mul_le_of_le_one_right (P.nonneg x) (hu _).2
    exact mul_le_mul_of_nonneg_right hw' (Real.rpow_nonneg (hn _) _)
  have hp0 : 0 < p := by linarith
  have hi : 0 ≤ 1 - p⁻¹ := by
    rw [sub_nonneg, inv_eq_one_div, div_le_iff hp0, one_mul]
    exact hp.le
  calc
    P.E (fun x => n x * u x) = ∑ x, w x * n (P.val x) := by
      apply sum_congr rfl
      intro x _
      unfold w
      ring
    _ ≤ (∑ x, w x) ^ (1 - p⁻¹) * (∑ x, w x * n (P.val x) ^ p) ^ p⁻¹ :=
      Real.inner_le_weight_mul_Lp_of_nonneg univ hp.le w (fun x => n (P.val x)) hw
        (fun _ => hn _)
    _ ≤ _ := by
      have hw0 : 0 ≤ ∑ x, w x := sum_nonneg (fun x _ => hw x)
      have hw1 := sum_nonneg (s := univ) (fun x _ =>
        mul_nonneg (hw x) (Real.rpow_nonneg (hn (P.val x)) p))
      exact mul_le_mul (Real.rpow_le_rpow hw0 mass hi)
        (Real.rpow_le_rpow hw1 hm (inv_nonneg.mpr hp0.le))
        (Real.rpow_nonneg hw1 _) (Real.rpow_nonneg (hw0.trans mass) _)

/-- In the normalization of §5 the two powers of ε cancel exactly. -/
theorem scale_identity {p ε a R : ℝ} (hp : 1 < p) (he : 0 < ε)
    (ha : 0 < a) (hR : 0 ≤ R) :
    ε ^ (1 - p⁻¹) * (R * (ε * (a / ε) ^ p)) ^ p⁻¹ = a * R ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hd := (div_pos ha he).le
  have ht := Real.rpow_nonneg hd p
  rw [Real.mul_rpow hR (mul_nonneg he.le ht), Real.mul_rpow he.le ht,
    Real.rpow_rpow_inv hd hp0.ne']
  have heq : ε ^ (1 - p⁻¹) * ε ^ p⁻¹ = ε := by
    rw [← Real.rpow_add he, sub_add_cancel, Real.rpow_one]
  calc
    _ = (ε ^ (1 - p⁻¹) * ε ^ p⁻¹) * (a / ε) * R ^ p⁻¹ := by ring
    _ = _ := by rw [heq, mul_div_cancel₀ a he.ne']

namespace Scales
variable (S : Scales) (D : Reader)

def moment (p : ℝ) (i : ℕ) : ℝ := (S.localLaw D i).E (fun z => (z.n : ℝ) ^ p)

def ratio (p ε : ℝ) (i : ℕ) := S.moment D p i / (ε * (S.a i / ε) ^ p)

/-- The actual finite maximum in §5. -/
def worst (p ε : ℝ) (h : ℕ) (hh : 0 < h) :=
  (range h).sup' (nonempty_range_iff.mpr hh.ne') (S.ratio D p ε)

theorem worst_nonneg {ε : ℝ} (p : ℝ) (he : 0 < ε) {h : ℕ} (hh : 0 < h) :
    0 ≤ S.worst D p ε h hh := by
  have hm : 0 ≤ S.moment D p 0 :=
    Law.E_nonneg _ (fun z => Real.rpow_nonneg (Nat.cast_nonneg z.n) _)
  have ht := Real.rpow_nonneg (div_pos (S.pos 0) he).le p
  have hr : 0 ≤ S.ratio D p ε 0 := div_nonneg hm (mul_nonneg he.le ht)
  exact hr.trans (le_sup' _ (mem_range.mpr hh))

theorem restricted_le {p ε : ℝ} {h i : ℕ} (hp : 1 < p) (he : 0 < ε)
    (hh : 0 < h) (hi : i < h) (fit : S.Fits h) (budget : Budget D ε) :
    S.restricted D i ≤ S.a i * (S.worst D p ε h hh) ^ p⁻¹ := by
  have hr : S.ratio D p ε i ≤ S.worst D p ε h hh :=
    le_sup' _ (mem_range.mpr hi)
  have ht := mul_pos he (Real.rpow_pos_of_pos (div_pos (S.pos i) he) p)
  have hm := (div_le_iff ht).mp hr
  rw [← scale_identity hp he (S.pos i) (S.worst_nonneg D p he hh)]
  exact Law.restricted_holder (S.localLaw D i) (hit (S.a i)) (fun z => z.n)
    (fun z => ⟨(hit_bounds _ _).1, (hit_bounds _ _).2.2⟩)
    (fun z => Nat.cast_nonneg _) hp (S.q_le D hi fit budget) hm

/-- The starting scale is arbitrary, subject to legality of rates and observations. -/
def Geometric (ε L : ℝ) : Prop :=
  2 ≤ L ∧ (∀ j, S.a (j+1) = S.a j * L) ∧ (∀ j, (S.r j).val = 32 * ε / S.a j)

theorem rate_step {ε L : ℝ} (geo : S.Geometric ε L) (j : ℕ) :
    (S.r (j+1)).val * L = (S.r j).val := by
  obtain ⟨hL, ha, hr⟩ := geo
  have hL0 : 0 < L := by linarith
  rw [hr, hr, ha, div_mul_eq_div_div, div_mul_cancel₀ _ hL0.ne']

/-- Telescope r_j ≤ 2(r_j - r_{j+1}) before dropping the endpoint term. -/
theorem tail_telescopes {ε L : ℝ} (geo : S.Geometric ε L) {h i : ℕ} (hi : i < h) :
    S.tail h i ≤ 2 * ((S.r (i+1)).val - (S.r h).val) := by
  change i + 1 ≤ h at hi
  induction h, hi using Nat.le_induction with
  | base => simp [tail]
  | succ k hk ih =>
    have ht : S.tail (k+1) i = S.tail k i + (S.r k).val := sum_Ico_succ_top hk _
    have hstep := mul_le_mul_of_nonneg_left geo.1 (S.r (k+1)).property.1
    rw [S.rate_step geo k] at hstep
    rw [ht]
    linarith

theorem tail_le {ε L : ℝ} (geo : S.Geometric ε L) {h i : ℕ} (hi : i < h) :
    S.tail h i * S.a i ≤ 64 * ε / L := by
  have hL : 0 < L := by linarith [geo.1]
  have ht : S.tail h i ≤ 2 * (S.r (i+1)).val := by
    linarith [S.tail_telescopes geo hi, (S.r h).property.1]
  apply (le_div_iff hL).mpr
  calc
    S.tail h i * S.a i * L ≤ 2 * (S.r (i+1)).val * S.a i * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (S.pos i).le) hL.le
    _ = 2 * ((S.r (i+1)).val * L) * S.a i := by ring
    _ = 64 * ε := by
      rw [S.rate_step geo i, geo.2.2 i, mul_assoc, div_mul_cancel₀ _ (S.pos i).ne']
      ring

theorem loss_le {p ε L : ℝ} {h i : ℕ} (hp : 1 < p) (he : 0 < ε)
    (hh : 0 < h) (hi : i < h) (fit : S.Fits h) (budget : Budget D ε)
    (geo : S.Geometric ε L) :
    S.tail h i * S.restricted D i ≤ 64 * ε * (S.worst D p ε h hh) ^ p⁻¹ / L := by
  have hn : 0 ≤ S.tail h i := sum_nonneg (fun j _ => (S.r j).property.1)
  have hr := Real.rpow_nonneg (S.worst_nonneg D p he hh) p⁻¹
  calc
    _ ≤ S.tail h i * (S.a i * (S.worst D p ε h hh) ^ p⁻¹) :=
      mul_le_mul_of_nonneg_left (S.restricted_le D hp he hh hi fit budget) hn
    _ = S.tail h i * S.a i * (S.worst D p ε h hh) ^ p⁻¹ := by rw [mul_assoc]
    _ ≤ 64 * ε / L * (S.worst D p ε h hh) ^ p⁻¹ :=
      mul_le_mul_of_nonneg_right (S.tail_le geo hi) hr
    _ = _ := div_mul_eq_mul_div _ _ _

/-- Both comparisons in (10), with the maximum taken over these very trees and laws. -/
theorem equation10 {p ε L : ℝ} {h i : ℕ} (hp : 1 < p) (he : 0 < ε)
    (hh : 0 < h) (hi : i < h) (fit : S.Fits h) (budget : Budget D ε)
    (geo : S.Geometric ε L) :
    S.carried D h i ≥ S.q D i - S.tail h i * S.restricted D i ∧
    S.q D i - S.tail h i * S.restricted D i ≥
      S.q D i - 64 * ε * (S.worst D p ε h hh) ^ p⁻¹ / L :=
  ⟨S.retention D hi, sub_le_sub_left (S.loss_le D hp he hh hi fit budget geo) _⟩

theorem small_root {p ε : ℝ} {h : ℕ} (hp : 1 < p) (he : 0 < ε) (hh : 0 < h)
    (hR : S.worst D p ε h hh ≤ (h : ℝ) ^ (2 * p - 1)) :
    (S.worst D p ε h hh) ^ p⁻¹ ≤ (h : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h from hh)
  have h0 := (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  apply (Real.rpow_inv_le_iff_of_pos (S.worst_nonneg D p he hh)
    (sq_nonneg _) (by linarith : 0 < p)).mpr
  refine le_trans hR ?_
  rw [← Real.rpow_two, ← Real.rpow_mul h0]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

/-- The low-moment branch with the explicit sufficient threshold h ≥ 64. -/
theorem small_q {p ε : ℝ} {h : ℕ} (hp : 1 < p) (he : 0 < ε)
    (hh : 64 ≤ h) (fit : S.Fits h) (budget : Budget D ε)
    (geo : S.Geometric ε ((h : ℝ) ^ 4))
    (hR : S.worst D p ε h (by omega) ≤ (h : ℝ) ^ (2 * p - 1)) :
    ∃ i < h, S.q D i ≤ 2 * ε / h := by
  have hpos : 0 < h := by omega
  have hh' : (64 : ℝ) ≤ h := by exact_mod_cast hh
  have h0 : (0 : ℝ) < h := by exact_mod_cast hpos
  obtain ⟨i, hi, hq⟩ := S.pressure D hpos fit budget
  have hroot := S.small_root D hp he hpos hR
  have hcost : S.tail h i * S.restricted D i ≤ ε / h := by
    refine le_trans (S.loss_le D hp he hpos hi fit budget geo) ?_
    apply (div_le_div_iff (pow_pos h0 4) h0).mpr
    calc
      _ ≤ 64 * ε * (h : ℝ) ^ 2 * h :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hroot (by positivity)) h0.le
      _ = 64 * (ε * (h : ℝ) ^ 3) := by ring
      _ ≤ (h : ℝ) * (ε * (h : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hh' (by positivity)
      _ = _ := by ring
  refine ⟨i, hi, hq.trans ?_⟩
  rw [two_mul, add_div]
  exact add_le_add_left hcost _

/-- A high normalized moment or a small probability of answering at a scale. -/
theorem dichotomy {p ε : ℝ} {h : ℕ} (hp : 1 < p) (he : 0 < ε)
    (hh : 64 ≤ h) (fit : S.Fits h) (budget : Budget D ε)
    (geo : S.Geometric ε ((h : ℝ) ^ 4)) :
    (∃ i < h, (h : ℝ) ^ (2 * p - 1) ≤ S.ratio D p ε i) ∨
    (∃ i < h, S.q D i ≤ 2 * ε / h) := by
  have hpos : 0 < h := by omega
  rcases le_total (S.worst D p ε h hpos) ((h : ℝ) ^ (2 * p - 1)) with hR | hR
  · exact Or.inr (S.small_q D hp he hh fit budget geo hR)
  · obtain ⟨i, hi, hmax⟩ := exists_mem_eq_sup'
      (nonempty_range_iff.mpr hpos.ne') (S.ratio D p ε)
    exact Or.inl ⟨i, mem_range.mp hi, hR.trans_eq hmax⟩

end Scales

/-! ## The specific parameters of §5 -/

/-- Natural index zero corresponds to the first positive magnitude. -/
def start (p ε : ℝ) := ε ^ ((p - 1) / p)

def magnitude (p ε : ℝ) (h j : ℕ) := start p ε * ((h : ℝ) ^ 4) ^ j

/-- Only the finite numerical conditions used in the proof. -/
structure Legal (p ε : ℝ) (h : ℕ) : Prop where
  hp : 1 < p
  he : 0 < ε
  hh : 64 ≤ h
  first : 32 * ε ≤ start p ε
  last : magnitude p ε h (h - 1) ≤ 1

namespace Legal
variable {p ε : ℝ} {h : ℕ} (H : Legal p ε h)

theorem spacing : 2 ≤ (h : ℝ) ^ 4 := by
  have hh : (64 : ℝ) ≤ h := by exact_mod_cast H.hh
  exact le_trans (by norm_num : (2 : ℝ) ≤ 64 ^ 4) (pow_le_pow_left (by norm_num) hh _)

theorem positive (j : ℕ) : 0 < magnitude p ε h j := by
  have hs := Real.rpow_pos_of_pos H.he ((p - 1) / p)
  have hL : 0 < (h : ℝ) ^ 4 := by linarith [H.spacing]
  exact mul_pos hs (pow_pos hL _)

theorem increasing : StrictMono (magnitude p ε h) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hs : magnitude p ε h (j+1) = magnitude p ε h j * (h : ℝ) ^ 4 := by
    rw [magnitude, magnitude, pow_succ, mul_assoc]
  rw [hs]
  exact lt_mul_of_one_lt_right (H.positive j) (by linarith [H.spacing])

theorem legal_rate (j : ℕ) : 32 * ε / magnitude p ε h j ∈ Set.Icc (0 : ℝ) 1 := by
  have hj := H.increasing.monotone (Nat.zero_le j)
  have he := H.he
  rw [magnitude, pow_zero, mul_one] at hj
  exact ⟨div_nonneg (by positivity) (H.positive j).le,
    (div_le_one (H.positive j)).mpr (H.first.trans hj)⟩

def scales : Scales where
  a := magnitude p ε h
  r := fun j => ⟨32 * ε / magnitude p ε h j, H.legal_rate j⟩
  pos := H.positive
  inc := H.increasing

theorem geometric : H.scales.Geometric ε ((h : ℝ) ^ 4) := by
  refine ⟨H.spacing, ?_, fun _ => rfl⟩
  intro j
  change magnitude p ε h (j+1) = magnitude p ε h j * (h : ℝ) ^ 4
  rw [magnitude, magnitude, pow_succ, mul_assoc]

theorem fits : H.scales.Fits h := by
  intro j hj
  exact (H.increasing.monotone (show j ≤ h - 1 by omega)).trans H.last

/-- The book's first scale, rates, spacing and normalized maximum, with
no extra conditions on the reader beyond the second part of (1). -/
theorem book_pressure (D : Reader) (budget : Budget D ε) :
    (∃ i < h, (h : ℝ) ^ (2 * p - 1) ≤ H.scales.ratio D p ε i) ∨
    (∃ i < h, H.scales.q D i ≤ 2 * ε / h) :=
  H.scales.dichotomy D H.hp H.he H.hh H.fits budget H.geometric

end Legal

/-! ## Stress test: correct marginals without independent draws

At the second layer direct all the new mass to paths whose first
observation has the old nonzero magnitude. This preserves each one-draw
law but invalidates even the first inequality in (10).
-/

theorem Law.E_const {α : Type} (P : Law α) (c : ℝ) : P.E (fun _ => c) = c := by
  rw [Law.E, ← sum_mul, P.total, one_mul]

namespace Dependence
variable (S : Scales)

/-- The mass of the old nonzero magnitude after the second layer. -/
def μ := (1 - (S.r 1).val) * (S.r 0).val

theorem first_split (c d : ℝ) :
    (S.P 1).E (fun x => if |x| = S.a 0 then c else d) =
      (S.r 0).val * c + (1 - (S.r 0).val) * d := by
  have hz := (S.pos 0).ne'
  simp only [Scales.P, Law.E_mix, Law.E_pure, abs_zero, if_neg (Ne.symm hz)]
  have hpair : (pair (S.a 0)).E (fun x => if |x| = S.a 0 then c else d) = c := by
    simp [pair, Law.E, Fintype.sum_bool, abs_of_pos (S.pos 0)]
    ring
  rw [hpair, add_comm]

theorem second_split (c d : ℝ) :
    (S.P 2).E (fun x => if |x| = S.a 0 then c else d) =
      μ S * c + (1 - μ S) * d := by
  have hne := (S.inc (show 0 < 1 by decide)).ne'
  have hpair : (pair (S.a 1)).E (fun x => if |x| = S.a 0 then c else d) = d := by
    simp [pair, Law.E, Fintype.sum_bool, abs_of_pos (S.pos 1), hne]
    ring
  rw [Scales.P, Law.E_mix, first_split, hpair]
  unfold μ
  ring

/-- Sample the first coordinate normally. Only a previous hit can trigger
the second replacement, whose conditional probability is u. -/
def after (u : Rate) (x : ℝ) :=
  if |x| = S.a 0 then Law.mix u (S.P 1) (pair (S.a 1)) else S.P 1

def joint (u : Rate) : Law (ℝ × ℝ) :=
  (S.P 2).bind fun x => (after S u x).map fun y => (x, y)

theorem marginals (u : Rate) (hu : μ S * u.val = (S.r 1).val) (f : ℝ → ℝ) :
    (joint S u).E (fun xy => f xy.1) = (S.P 2).E f ∧
    (joint S u).E (fun xy => f xy.2) = (S.P 2).E f := by
  constructor
  · simp only [joint, Law.E_bind, Law.E_map, Law.E_const]
  · simp only [joint, Law.E_bind, Law.E_map, after, apply_ite (fun P : Law ℝ => P.E f)]
    have h2 : S.P 2 = Law.mix (S.r 1) (S.P 1) (pair (S.a 1)) := by rw [Scales.P]
    rw [second_split, Law.E_mix, h2, Law.E_mix]
    rw [← hu]
    ring

/-- Read exactly twice. The answer depends on the first read. The maximum
used in the event is taken over both. -/
def answer (x : ℝ) : Option Bool := if |x| = S.a 0 then some true else none

def active : Tree := .read fun x => .read fun _ => .stop (answer S x)

def observed (xy : ℝ × ℝ) : Result :=
  ⟨2, max |xy.1| |xy.2|, answer S xy.1⟩

theorem two_reads (P : Law ℝ) (f : Result → ℝ) :
    (Tree.run P (active S) 0).E f =
      P.E (fun x => P.E (fun y => f (observed S (x, y)))) := by
  have hmax (x : ℝ) : max 0 |x| = |x| := max_eq_right (abs_nonneg x)
  simp only [active, Tree.E_read, hmax]
  simp only [Tree.run, Law.E_pure, Result.tick, observed]

/-- Thinning gives this test reader the universal answer budget, for any δ.
It need not be mean-correct. -/
def trial (δ : Rate) : Reader :=
  Law.mix δ (Law.pure (.stop none)) (Law.pure (active S))

def resultLaw (δ u : Rate) : Law Result :=
  Law.mix δ (Law.pure ⟨0, 0, none⟩) ((joint S u).map (observed S))

theorem trial_E (δ : Rate) (P : Law ℝ) (f : Result → ℝ) (hf : f ⟨0, 0, none⟩ = 0) :
    (play (trial S δ) P).E f =
      δ.val * P.E (fun x => P.E (fun y => f (observed S (x, y)))) := by
  simp only [play, trial, Law.E_bind, Law.E_mix, Law.E_pure, two_reads]
  rw [Tree.run, Law.E_pure, hf, mul_zero, zero_add]

theorem budget (δ : Rate) : Budget (trial S δ) δ.val := by
  intro P _
  rw [trial_E S δ P G (by simp [G])]
  have h1 : ∀ z, G z ≤ 1 := by intro z; unfold G; split <;> norm_num
  have h2 (x : ℝ) : P.E (fun y => G (observed S (x, y))) ≤ 1 :=
    (P.E_mono (g := fun _ => 1) (fun _ => h1 _)).trans_eq (P.E_const 1)
  have h3 := (P.E_mono (g := fun _ => 1) h2).trans_eq (P.E_const 1)
  exact (mul_le_of_le_one_right δ.property.1 h3).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem old_hit (x : ℝ) :
    (S.P 1).E (fun y => hit (S.a 0) (observed S (x, y))) =
      if |x| = S.a 0 then 1 else 0 := by
  have hy : ∀ y, |(S.P 1).val y| ≤ S.a 0 := by
    rw [Scales.P]
    rintro (y | y)
    · change |(S.P 0).val y| ≤ S.a 0
      simp [Scales.P, Law.pure, (S.pos 0).le]
    · exact (pair_abs (S.pos 0).le y).le
  apply Eq.trans _ ((S.P 1).E_const _)
  apply sum_congr rfl
  intro y _
  by_cases hx : |x| = S.a 0
  · simp [observed, answer, hit, G, hx, max_eq_left (hy y)]
  · simp [observed, answer, hit, G, hx]

theorem old_cost (δ : Rate) :
    S.q (trial S δ) 0 = δ.val * (S.r 0).val ∧
    S.restricted (trial S δ) 0 = δ.val * (2 * (S.r 0).val) := by
  have hzero : hit (S.a 0) ⟨0, 0, none⟩ = 0 := by simp [hit, G]
  constructor
  · unfold Scales.q Scales.localLaw
    rw [trial_E _ _ _ _ hzero]
    simp only [Nat.zero_add, old_hit, first_split, mul_one, mul_zero, add_zero]
  · unfold Scales.restricted Scales.localLaw
    rw [trial_E _ _ _ _ (by simp)]
    have hn (x y : ℝ) : ((observed S (x, y)).n : ℝ) = 2 := by simp [observed]
    simp only [Nat.zero_add, hn, Law.E_mul, old_hit, first_split, mul_one, mul_zero, add_zero]

theorem filtered_hit (u : Rate) (x : ℝ) :
    (after S u x).E (fun y => hit (S.a 0) (observed S (x, y))) =
      if |x| = S.a 0 then 1 - u.val else 0 := by
  have hzero : (pair (S.a 1)).E (fun y => hit (S.a 0) (observed S (x, y))) = 0 := by
    apply sum_eq_zero
    intro y _
    have hh : S.a 0 < |(pair (S.a 1)).val y| := by
      rw [pair_abs (S.pos 1).le]
      exact S.inc (by decide)
    exact mul_eq_zero_of_right _ (hit_high _ _ (lt_of_lt_of_le hh (le_max_right |x| _)))
  unfold after
  by_cases hx : |x| = S.a 0 <;> simp [hx, Law.E_mix, old_hit, hzero]

theorem dependent_mass (δ u : Rate) (hu : μ S * u.val = (S.r 1).val) :
    (resultLaw S δ u).E (hit (S.a 0)) = δ.val * (μ S - (S.r 1).val) := by
  have hzero : hit (S.a 0) ⟨0, 0, none⟩ = 0 := by simp [hit, G]
  simp only [resultLaw, Law.E_mix, Law.E_pure, hzero, mul_zero, zero_add,
    joint, Law.E_map, Law.E_bind, filtered_hit, second_split, add_zero, mul_sub, mul_one, hu]

/-- Both coordinate laws are exactly P₂. The fixed tree still respects
the universal budget, but dependent observations defeat linear retention.
The rate condition holds for every geometric schedule with positive ε
and a strictly subunit first rate, including those in §5. -/
theorem marginals_insufficient {ε L : ℝ} (he : 0 < ε) (geo : S.Geometric ε L)
    (hfirst : (S.r 0).val < 1) (δ : Rate) (hd : 0 < δ.val) :
    Budget (trial S δ) δ.val ∧
    ∃ u : Rate,
      (∀ f : ℝ → ℝ, (joint S u).E (fun xy => f xy.1) = (S.P 2).E f ∧
        (joint S u).E (fun xy => f xy.2) = (S.P 2).E f) ∧
      (resultLaw S δ u).E (hit (S.a 0)) <
        S.q (trial S δ) 0 - S.tail 2 0 * S.restricted (trial S δ) 0 := by
  have hr : 0 < (S.r 1).val := by
    rw [geo.2.2]
    exact div_pos (by positivity) (S.pos 1)
  have hhalf : 2 * (S.r 1).val ≤ (S.r 0).val := by
    have h := mul_le_mul_of_nonneg_left geo.1 hr.le
    rw [S.rate_step geo 0, mul_comm] at h
    exact h
  have hmu : (S.r 1).val ≤ μ S := by
    have h := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ≤ 1 - (S.r 1).val by linarith) (S.r 0).property.1
    exact le_trans (by linarith) h
  have hm := lt_of_lt_of_le hr hmu
  let u : Rate := ⟨(S.r 1).val / μ S,
    (div_pos hr hm).le, (div_le_one hm).mpr hmu⟩
  have hu : μ S * u.val = (S.r 1).val := mul_div_cancel₀ _ hm.ne'
  refine ⟨budget S δ, u, marginals S u hu, ?_⟩
  have ht : S.tail 2 0 = (S.r 1).val := by
    rw [Scales.tail, sum_Ico_succ_top (show 0+1 ≤ 1 by decide)]
    simp
  rw [dependent_mass S δ u hu, (old_cost S δ).1, (old_cost S δ).2, ht]
  have gap := mul_pos (mul_pos hd hr) (sub_pos.mpr hfirst)
  unfold μ
  linarith

end Dependence

end CSNest
end

#print axioms CSNest.Tree.E_replace
#print axioms CSNest.Scales.transport
#print axioms CSNest.Scales.survival
#print axioms CSNest.Scales.exact_loss
#print axioms CSNest.Scales.disjoint
#print axioms CSNest.Scales.carried_sum
#print axioms CSNest.Scales.retention
#print axioms CSNest.Scales.pressure
#print axioms CSNest.Law.restricted_holder
#print axioms CSNest.Scales.equation10
#print axioms CSNest.Scales.small_q
#print axioms CSNest.Scales.dichotomy
#print axioms CSNest.Legal.book_pressure
#print axioms CSNest.Dependence.marginals_insufficient
