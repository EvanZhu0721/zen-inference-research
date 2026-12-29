import Mathlib.Data.Real.Sign
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The critical tilt and fixed edge marginals

All measures are weights on finite types. The sign tilt is left unnormalized
until the path law is formed. A symmetric affine coupling replaces the circle
shift. This keeps the proof in finite sums, including at vertices of mass zero.
-/

noncomputable section
namespace CriticalTilt

open Finset

section Tilt

variable {E : Type*}

/-- The sign is zero at a tie. -/
def tilt (w c : E → ℝ) (e : E) : ℝ := w e * (1 + Real.sign (c e) / 4)

theorem tilt_bounds {w c : E → ℝ} (hw : ∀ e, 0 ≤ w e) (e : E) :
    3 * w e / 4 ≤ tilt w c e ∧ tilt w c e ≤ 5 * w e / 4 := by
  unfold tilt
  rcases Real.sign_apply_eq (c e) with h | h | h <;> rw [h] <;>
    constructor <;> linarith [hw e]

theorem tilt_nonneg {w c : E → ℝ} (hw : ∀ e, 0 ≤ w e) (e : E) :
    0 ≤ tilt w c e := by
  linarith [(tilt_bounds (c := c) hw e).1, hw e]

theorem tilt_pos_iff {w c : E → ℝ} (hw : ∀ e, 0 ≤ w e) (e : E) :
    0 < tilt w c e ↔ 0 < w e := by
  obtain ⟨lo, hi⟩ := tilt_bounds (c := c) hw e
  constructor <;> intro h <;> linarith

variable [Fintype E]

/-- No centering or normalization is needed for the change in score. -/
theorem tilt_integral (w c : E → ℝ) :
    ∑ e, tilt w c e * c e = (∑ e, w e * c e) + (∑ e, w e * |c e|) / 4 := by
  rw [sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold tilt
  rcases lt_trichotomy (c e) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · rw [h, abs_zero]
    ring
  · rw [Real.sign_of_pos h, abs_of_pos h]
    ring

theorem centered_integral {w c : E → ℝ} (hc : ∑ e, w e * c e = 0) :
    ∑ e, tilt w c e * c e = (∑ e, w e * |c e|) / 4 := by
  rw [tilt_integral, hc, zero_add]

theorem tilt_mass {w c : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    3 * (∑ e, w e) / 4 ≤ ∑ e, tilt w c e ∧
      ∑ e, tilt w c e ≤ 5 * (∑ e, w e) / 4 := by
  simp only [mul_sum, sum_div]
  exact ⟨sum_le_sum fun e _ => (tilt_bounds hw e).1,
    sum_le_sum fun e _ => (tilt_bounds hw e).2⟩

end Tilt

/-- A joint finite measure with the two prescribed marginals, supported on R. -/
structure Couples {E : Type*} [Fintype E] (a b : E → ℝ) (R : E → E → Prop)
    (C : E → E → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ C i j
  row : ∀ i, ∑ j, C i j = a i
  col : ∀ j, ∑ i, C i j = b j
  support : ∀ i j, 0 < C i j → R i j

section Colors

variable {L : Type*} [Fintype L]

open Classical in
/-- A symmetric, hollow matrix. Its row sums are a even for signed data. -/
def hollow (a : L → ℝ) (i j : L) : ℝ :=
  if i = j then 0 else
    (a i + a j - (∑ l, a l) / (Fintype.card L - 1 : ℝ)) / (Fintype.card L - 2 : ℝ)

theorem hollow_symm (a : L → ℝ) (i j : L) : hollow a i j = hollow a j i := by
  by_cases h : i = j
  · rw [h]
  · rw [hollow, hollow, if_neg h, if_neg (Ne.symm h), add_comm (a i) (a j)]

theorem hollow_diag (a : L → ℝ) (i : L) : hollow a i i = 0 := by
  simp [hollow]

private theorem card_bound (hk : 3 ≤ Fintype.card L) :
    (3 : ℝ) ≤ Fintype.card L := by
  exact_mod_cast hk

theorem hollow_row (hk : 3 ≤ Fintype.card L) (a : L → ℝ) (i : L) :
    ∑ j, hollow a i j = a i := by
  classical
  let k : ℝ := Fintype.card L
  have hk' : 3 ≤ k := card_bound hk
  have h₁ : k - 1 ≠ 0 := by linarith
  have h₂ : k - 2 ≠ 0 := by linarith
  let A := ∑ l, a l
  let g := fun j => a i + a j - A / (k - 1)
  calc
    _ = ∑ j ∈ univ.erase i, g j / (k - 2) := by
      rw [← sum_erase_add _ (hollow a i) (mem_univ i), hollow_diag, add_zero]
      refine sum_congr rfl fun j hj => ?_
      rw [hollow, if_neg (mem_erase.mp hj).1.symm]
    _ = a i := by
      rw [← sum_div, sum_erase_eq_sub (mem_univ i), div_eq_iff h₂]
      dsimp only [g]
      rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul,
        nsmul_eq_mul]
      change k * a i + A - k * (A / (k - 1)) - (a i + a i - A / (k - 1)) =
        a i * (k - 2)
      linarith only [mul_div_cancel₀ A h₁]

/-- Each third mass fits under the sum of the two selected masses.
The two selected terms together account for one further copy of that sum. -/
theorem hollow_nonneg (hk : 3 ≤ Fintype.card L) {a : L → ℝ}
    (htri : ∀ i j, i ≠ j → ∀ l, l ≠ i → l ≠ j → a l ≤ a i + a j)
    (i j : L) : 0 ≤ hollow a i j := by
  classical
  by_cases hij : i = j
  · rw [hij, hollow_diag]
  have hk' := card_bound hk
  rw [hollow, if_neg hij]
  refine div_nonneg (sub_nonneg.mpr ((div_le_iff (by linarith :
      (0 : ℝ) < Fintype.card L - 1)).mpr ?_)) (by linarith)
  have hj : j ∈ (univ : Finset L).erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ _⟩
  have hs : ∑ l ∈ (univ.erase i).erase j, a l ≤
      ∑ _l ∈ (univ.erase i).erase j, (a i + a j) := by
    refine sum_le_sum fun l hl => ?_
    exact htri i j hij l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1
  rw [sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i), sum_const, nsmul_eq_mul,
    card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card L - 1),
    Nat.cast_sub (by omega : 1 ≤ Fintype.card L), Nat.cast_one] at hs
  linarith only [hs]

theorem hollow_couples (hk : 3 ≤ Fintype.card L) {a : L → ℝ}
    (htri : ∀ i j, i ≠ j → ∀ l, l ≠ i → l ≠ j → a l ≤ a i + a j) :
    Couples a a (· ≠ ·) (hollow a) where
  nonneg := hollow_nonneg hk htri
  row := hollow_row hk a
  col := fun j => by
    rw [← hollow_row hk a j]
    exact sum_congr rfl fun i _ => hollow_symm a i j
  support := fun i j h hij => by
    rw [hij, hollow_diag] at h
    exact (lt_irrefl _ h)

end Colors

namespace Couples

variable {E : Type*} [Fintype E] {a b : E → ℝ} {R : E → E → Prop}
  {C : E → E → ℝ} (h : Couples a b R C)

theorem le_row (i j : E) : C i j ≤ a i := by
  rw [← h.row i]
  exact single_le_sum (f := C i) (fun l _ => h.nonneg i l) (mem_univ j)

theorem le_col (i j : E) : C i j ≤ b j := by
  rw [← h.col j]
  exact single_le_sum (f := fun l => C l j) (fun l _ => h.nonneg l j) (mem_univ i)

/-- Conditioning on a null atom is harmless because its entire column vanishes. -/
theorem recover (i j : E) : b j * (C i j / b j) = C i j := by
  by_cases hj : b j = 0
  · have hz := le_antisymm ((h.le_col i j).trans_eq hj) (h.nonneg i j)
    rw [hz, zero_div, mul_zero]
  · exact mul_div_cancel₀ _ hj

end Couples

section Paths

variable {E : Type*} [Fintype E]

private theorem split_head {n : ℕ} (g : E → (Fin n → E) → ℝ) :
    ∑ p : Fin (n + 1) → E, g (p 0) (fun i => p i.succ) =
      ∑ q : Fin n → E, ∑ e, g e q := by
  rw [sum_comm (f := fun q e => g e q)]
  have h := Equiv.sum_comp (Equiv.piFinSucc n E)
    (fun p : E × (Fin n → E) => g p.1 p.2)
  rw [Fintype.sum_prod_type] at h
  exact h

/-- A finite measure on complete tuples. Every coordinate has measure a.
Every positive atom is composed of positive edges with admissible neighbors. -/
structure PathLaw {n : ℕ} (a : E → ℝ) (R : E → E → Prop)
    (P : (Fin n → E) → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ P p
  total : ∑ p, P p = ∑ e, a e
  supported : ∀ p, 0 < P p → (∀ i, 0 < a (p i)) ∧
    (∀ i j : Fin n, j.val = i.val + 1 → R (p i) (p j))
  marginal : ∀ (i : Fin n) (g : E → ℝ),
    ∑ p, P p * g (p i) = ∑ e, a e * g e

variable {a : E → ℝ} {R : E → E → Prop} {C : E → E → ℝ} {n : ℕ}
  {P : (Fin (n + 1) → E) → ℝ}

/-- Append in reverse time by conditioning on the first edge of the old tuple. -/
def prepend (a : E → ℝ) (C : E → E → ℝ) (P : (Fin (n + 1) → E) → ℝ)
    (p : Fin (n + 1 + 1) → E) : ℝ :=
  P (fun i => p i.succ) * (C (p 0) (p (Fin.succ 0)) / a (p (Fin.succ 0)))

private theorem prepend_tail (hC : Couples a a R C) (hP : PathLaw a R P)
    (g : (Fin (n + 1) → E) → ℝ) :
    ∑ p, prepend a C P p * g (fun i => p i.succ) = ∑ q, P q * g q := by
  calc
    _ = ∑ q, ∑ e, P q * (C e (q 0) / a (q 0)) * g q :=
      split_head (fun e q => P q * (C e (q 0) / a (q 0)) * g q)
    _ = _ := by
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_mul, ← mul_sum, ← sum_div, hC.col]
      rcases (hP.nonneg q).eq_or_lt with hz | hq
      · rw [← hz, zero_mul, zero_mul]
      · rw [div_self ((hP.supported q hq).1 0).ne', mul_one]

private theorem prepend_head (hC : Couples a a R C) (hP : PathLaw a R P)
    (g : E → ℝ) :
    ∑ p, prepend a C P p * g (p 0) = ∑ e, a e * g e := by
  calc
    _ = ∑ q, ∑ e, P q * (C e (q 0) / a (q 0) * g e) := by
      simp only [← mul_assoc]
      exact split_head (fun e q => P q * (C e (q 0) / a (q 0)) * g e)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [hP.marginal 0 (fun d => C e d / a d * g e)]
      simp only [← mul_assoc, hC.recover, ← sum_mul, hC.row]

theorem prepend_law (ha : ∀ e, 0 ≤ a e) (hC : Couples a a R C)
    (hP : PathLaw a R P) : PathLaw a R (prepend a C P) where
  nonneg := fun p => mul_nonneg (hP.nonneg _) (div_nonneg (hC.nonneg _ _) (ha _))
  total := by
    have ht := prepend_tail hC hP (fun _ => 1)
    simp only [mul_one] at ht
    exact ht.trans hP.total
  supported := by
    intro p hp
    let q : Fin (n + 1) → E := fun i => p i.succ
    have hn : P q ≠ 0 ∧ C (p 0) (q 0) / a (q 0) ≠ 0 := mul_ne_zero_iff.mp hp.ne'
    obtain ⟨hq, hr⟩ := hP.supported q (lt_of_le_of_ne (hP.nonneg q) hn.1.symm)
    have he : 0 < C (p 0) (q 0) :=
      lt_of_le_of_ne (hC.nonneg _ _) (div_ne_zero_iff.mp hn.2).1.symm
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact he.trans_le (hC.le_row _ _)
      | succ i => exact hq i
    · intro i j hij
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          have hj : j = 0 := Fin.ext (by simpa using hij)
          subst j
          exact hC.support _ _ he
        | succ i => exact hr i j (Nat.succ.inj hij)
  marginal := by
    intro i g
    cases i using Fin.cases with
    | zero => exact prepend_head hC hP g
    | succ j => exact (prepend_tail hC hP (fun q => g (q j))).trans (hP.marginal j g)

private theorem single_law (ha : ∀ e, 0 ≤ a e) (R : E → E → Prop) :
    PathLaw a R (fun p : Fin 1 → E => a (p 0)) where
  nonneg := fun p => ha _
  total := by
    simpa only [Fintype.sum_unique] using split_head (n := 0) (fun e _ => a e)
  supported := by
    intro p hp
    constructor
    · intro i
      rw [Subsingleton.elim i 0]
      exact hp
    · intro i j hij
      omega
  marginal := by
    intro i g
    rw [Subsingleton.elim i 0]
    simpa only [Fintype.sum_unique] using split_head (n := 0) (fun e _ => a e * g e)

/-- Any finite self-coupling can be glued for any number of steps, including zero. -/
theorem paths_of_coupling (ha : ∀ e, 0 ≤ a e) (hC : Couples a a R C) (T : ℕ) :
    ∃ Q : (Fin T → E) → ℝ, PathLaw a R Q := by
  cases T with
  | zero =>
    refine ⟨fun _ => ∑ e, a e, fun _ => sum_nonneg fun e _ => ha e, ?_, ?_, ?_⟩
    · rw [Fintype.sum_unique]
    · exact fun _ _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · exact fun i => Fin.elim0 i
  | succ T =>
    induction T with
    | zero => exact ⟨_, single_law ha R⟩
    | succ T ih =>
      obtain ⟨Q, hQ⟩ := ih
      exact ⟨_, prepend_law ha hC hQ⟩

/-- Point masses give the usual fixed-marginal statement, even for zero atoms. -/
theorem PathLaw.atom {T : ℕ} {Q : (Fin T → E) → ℝ} (h : PathLaw a R Q)
    [DecidableEq E] (i : Fin T) (e : E) :
    ∑ p, (if p i = e then Q p else 0) = a e := by
  simpa only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq'] using
    h.marginal i (fun d => if d = e then 1 else 0)

def normalize (a : E → ℝ) (e : E) : ℝ := a e / ∑ d, a d

theorem normalize_total (hF : 0 < ∑ e, a e) : ∑ e, normalize a e = 1 := by
  unfold normalize
  rw [← sum_div, div_self hF.ne']

theorem PathLaw.normalized {T : ℕ} {Q : (Fin T → E) → ℝ}
    (h : PathLaw a R Q) (hF : 0 < ∑ e, a e) :
    PathLaw (normalize a) R (fun p => Q p / ∑ e, a e) where
  nonneg := fun p => div_nonneg (h.nonneg p) hF.le
  total := by
    unfold normalize
    rw [← sum_div, ← sum_div, h.total]
  supported := by
    intro p hp
    have hp' : 0 < Q p := by simpa only [zero_mul] using (lt_div_iff hF).mp hp
    obtain ⟨hpos, hr⟩ := h.supported p hp'
    exact ⟨fun i => div_pos (hpos i) hF, hr⟩
  marginal := by
    intro i g
    simp only [normalize, div_mul_eq_mul_div, ← sum_div, h.marginal i g]

/-- Additive edge statistics require only coordinate marginals. -/
theorem PathLaw.score {T : ℕ} {Q : (Fin T → E) → ℝ} (h : PathLaw a R Q)
    (g : E → ℝ) :
    ∑ p, Q p * (∑ i, g (p i)) = T * (∑ e, a e * g e) := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [h.marginal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]


/-- Scaling back to finite-measure units recovers each original marginal. -/
theorem PathLaw.scaled_marginal {E : Type*} [Fintype E] {a : E → ℝ}
    {R : E → E → Prop} {T : ℕ} {P : (Fin T → E) → ℝ}
    (h : PathLaw (normalize a) R P) (hF : 0 < ∑ e, a e) (i : Fin T) (g : E → ℝ) :
    (∑ e, a e) * (∑ p, P p * g (p i)) = ∑ e, a e * g e := by
  rw [h.marginal]
  simp only [normalize, div_mul_eq_mul_div, ← sum_div, mul_div_cancel₀ _ hF.ne']

end Paths

/-- An oriented edge contains the two endpoint values and its label. -/
abbrev Edge (X L : Type*) := X × L × X

section Edges

variable {X L : Type*}

def reverse (e : Edge X L) : Edge X L := (e.2.2, e.2.1, e.1)

def SymmetricWeight (w : Edge X L → ℝ) : Prop := ∀ e, w (reverse e) = w e

def Follows (e d : Edge X L) : Prop := e.2.2 = d.1 ∧ e.2.1 ≠ d.2.1

theorem tilt_symmetric {w c : Edge X L → ℝ} (hw : SymmetricWeight w)
    (hc : SymmetricWeight c) : SymmetricWeight (tilt w c) := by
  intro e
  rw [tilt, tilt, hw e, hc e]

variable [Fintype X]

def outgoing (f : Edge X L → ℝ) (x : X) (i : L) : ℝ := ∑ v, f (x, i, v)

def incoming (f : Edge X L → ℝ) (x : X) (i : L) : ℝ := ∑ u, f (u, i, x)

variable {f w c : Edge X L → ℝ}

theorem incoming_eq (hf : SymmetricWeight f) (x : X) : incoming f x = outgoing f x := by
  funext i
  exact sum_congr rfl fun u _ => hf (x, i, u)

theorem outgoing_nonneg (hf : ∀ e, 0 ≤ f e) (x : X) (i : L) :
    0 ≤ outgoing f x i := sum_nonneg fun _ _ => hf _

variable [Fintype L] {μ : X → ℝ}

def UniformLabels (w : Edge X L → ℝ) (μ : X → ℝ) : Prop :=
  ∀ x i, outgoing w x i = μ x / Fintype.card L

/-- Integrate a test of the left endpoint and its label by grouping edges. -/
theorem outgoing_test (f : Edge X L → ℝ) (g : X → L → ℝ) :
    ∑ e, f e * g e.1 e.2.1 = ∑ x, ∑ i, outgoing f x i * g x i := by
  simp only [Fintype.sum_prod_type, outgoing, sum_mul]

theorem endpoint_eq (hf : SymmetricWeight f) (g : X → L → ℝ) :
    ∑ e, f e * g e.1 e.2.1 = ∑ e, f e * g e.2.2 e.2.1 := by
  let r : Edge X L ≃ Edge X L := ⟨reverse, reverse, fun _ => rfl, fun _ => rfl⟩
  have he := Equiv.sum_comp r (fun e => f e * g e.2.2 e.2.1)
  refine Eq.trans ?_ he
  refine sum_congr rfl fun e _ => ?_
  change f e * g e.1 e.2.1 = f (reverse e) * g e.1 e.2.1
  rw [hf e]

/-- Center any slack table over labels at a fixed position. -/
def center (z : X → L → ℝ) (x : X) (i : L) : ℝ :=
  z x i - (∑ j, z x j) / Fintype.card L

def slackScore (z : X → L → ℝ) (e : Edge X L) : ℝ :=
  center z e.1 e.2.1 + center z e.2.2 e.2.1

theorem slack_symmetric (z : X → L → ℝ) : SymmetricWeight (slackScore z) :=
  fun _ => add_comm _ _

/-- For the score in the text, centering follows solely from uniform labels
and reversal symmetry. No complementary slackness hypotheses enter here. -/
theorem slack_mean (hk : 0 < Fintype.card L) (hs : SymmetricWeight w)
    (hm : UniformLabels w μ) (z : X → L → ℝ) :
    ∑ e, w e * slackScore z e = 0 := by
  have h : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hz : ∑ e, w e * center z e.1 e.2.1 = 0 := by
    rw [outgoing_test w (center z)]
    refine sum_eq_zero fun x _ => ?_
    unfold UniformLabels at hm
    simp only [hm, ← mul_sum, center, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_div_cancel₀ _ h, sub_self, mul_zero]
  simp only [slackScore, mul_add, sum_add_distrib]
  rw [← endpoint_eq hs (center z), hz, add_zero]

theorem uniform_total (hk : 3 ≤ Fintype.card L) (hm : UniformLabels w μ)
    (hμ : ∑ x, μ x = 1) : ∑ e, w e = 1 := by
  rw [Fintype.sum_prod_type, ← hμ]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  change ∑ i, outgoing w x i = μ x
  unfold UniformLabels at hm
  simp only [hm, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ (μ x) (by linarith [card_bound hk])

theorem tilt_outgoing (hw : ∀ e, 0 ≤ w e) (hm : UniformLabels w μ) (x : X) (i : L) :
    3 * (μ x / Fintype.card L) / 4 ≤ outgoing (tilt w c) x i ∧
      outgoing (tilt w c) x i ≤ 5 * (μ x / Fintype.card L) / 4 := by
  rw [← hm x i]
  exact tilt_mass (w := fun v => w (x, i, v)) (c := fun v => c (x, i, v))
    (fun _ => hw _)

theorem tilt_total (hk : 3 ≤ Fintype.card L) (hw : ∀ e, 0 ≤ w e)
    (hm : UniformLabels w μ) (hμ : ∑ x, μ x = 1) :
    3 / 4 ≤ ∑ e, tilt w c e ∧ ∑ e, tilt w c e ≤ 5 / 4 := by
  simpa only [uniform_total hk hm hμ, mul_one] using tilt_mass (c := c) hw

/-- The tilt leaves enough mass even in any two other labels. -/
theorem tilt_triangle (hw : ∀ e, 0 ≤ w e) (hm : UniformLabels w μ) (x : X)
    (i j l : L) :
    outgoing (tilt w c) x l ≤ outgoing (tilt w c) x i + outgoing (tilt w c) x j := by
  have hb := outgoing_nonneg hw x l
  rw [hm x l] at hb
  linarith only [hb, (tilt_outgoing (c := c) hw hm x i).1,
    (tilt_outgoing (c := c) hw hm x j).1, (tilt_outgoing (c := c) hw hm x l).2]

/-- Actual joint masses of incoming and outgoing colors at each vertex. -/
theorem tilt_colors (hk : 3 ≤ Fintype.card L) (hw : ∀ e, 0 ≤ w e)
    (hm : UniformLabels w μ) (hs : SymmetricWeight w) (hc : SymmetricWeight c) (x : X) :
    Couples (incoming (tilt w c) x) (outgoing (tilt w c) x) (· ≠ ·)
      (hollow (outgoing (tilt w c) x)) := by
  rw [incoming_eq (tilt_symmetric hs hc)]
  exact hollow_couples hk fun i j _ l _ _ => tilt_triangle hw hm x i j l

/-- In particular no individual color exceeds the mass of its complement. -/
theorem tilt_complement [DecidableEq L] (hk : 3 ≤ Fintype.card L)
    (hw : ∀ e, 0 ≤ w e) (hm : UniformLabels w μ) (x : X) (i : L) :
    outgoing (tilt w c) x i ≤ ∑ j ∈ univ.erase i, outgoing (tilt w c) x j := by
  have h : Couples (outgoing (tilt w c) x) (outgoing (tilt w c) x) (· ≠ ·)
      (hollow (outgoing (tilt w c) x)) :=
    hollow_couples hk fun j l _ r _ _ => tilt_triangle hw hm x j l r
  calc
    _ = ∑ j ∈ univ.erase i, hollow (outgoing (tilt w c) x) i j := by
      rw [sum_erase_eq_sub (mem_univ i), h.row, hollow_diag, sub_zero]
    _ ≤ _ := sum_le_sum fun j _ => h.le_col i j

end Edges

section Lift

/-- Split a submass proportionally. If the available mass is zero, so is the
submass. There is no normalization requirement at inaccessible states. -/
private theorem split_mass {X : Type*} [Fintype X] {b : ℝ} {a : X → ℝ}
    (hb : 0 ≤ b) (hle : b ≤ ∑ x, a x) :
    ∑ x, b * (a x / ∑ y, a y) = b := by
  rw [← mul_sum, ← sum_div]
  by_cases h : ∑ y, a y = 0
  · rw [le_antisymm (hle.trans_eq h) hb, zero_mul]
  · rw [div_self h, mul_one]

private theorem cancel_atom {X : Type*} [Fintype X] {a : X → ℝ}
    (ha : ∀ x, 0 ≤ a x) (v : X) :
    (a v / ∑ x, a x) * (∑ x, a x) = a v := by
  by_cases h : ∑ x, a x = 0
  · have hz := (sum_eq_zero_iff_of_nonneg (fun x _ => ha x)).mp h v (mem_univ v)
    rw [h, mul_zero, hz]
  · exact div_mul_cancel₀ _ h

variable {X L : Type*} [Fintype X] [Fintype L]

open Classical in
/-- At a fixed middle vertex, condition both outer endpoints on their colors. -/
def link (f : Edge X L → ℝ) (C : X → L → L → ℝ) (e d : Edge X L) : ℝ :=
  if e.2.2 = d.1 then
    f e / incoming f e.2.2 e.2.1 *
      (C e.2.2 e.2.1 d.2.1 * (f d / outgoing f d.1 d.2.1))
  else 0

variable {f : Edge X L → ℝ} {C : X → L → L → ℝ}

private theorem link_row (hf : ∀ e, 0 ≤ f e)
    (hC : ∀ x, Couples (incoming f x) (outgoing f x) (· ≠ ·) (C x)) (e : Edge X L) :
    ∑ d, link f C e d = f e := by
  classical
  obtain ⟨u, i, x⟩ := e
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    simp only [link, if_true, ← mul_sum]
    have hs (j : L) : ∑ v, C x i j * (f (x, j, v) / outgoing f x j) = C x i j :=
      split_mass (a := fun v => f (x, j, v)) ((hC x).nonneg _ _) ((hC x).le_col _ _)
    simp only [← mul_sum] at hs
    simp only [hs, (hC x).row]
    exact cancel_atom (a := fun v => f (v, i, x)) (fun v => hf _) u
  · intro v hv
    simp [link, Ne.symm hv]

private theorem link_col (hf : ∀ e, 0 ≤ f e)
    (hC : ∀ x, Couples (incoming f x) (outgoing f x) (· ≠ ·) (C x)) (d : Edge X L) :
    ∑ e, link f C e d = f d := by
  classical
  obtain ⟨x, j, v⟩ := d
  simp only [Fintype.sum_prod_type, link, Fintype.sum_ite_eq']
  rw [sum_comm]
  have hs (i : L) : ∑ u, f (u, i, x) / incoming f x i *
      (C x i j * (f (x, j, v) / outgoing f x j)) =
        C x i j * (f (x, j, v) / outgoing f x j) := by
    have ht := split_mass (a := fun u => f (u, i, x))
      ((hC x).nonneg i j) ((hC x).le_row i j)
    simp only [← mul_sum] at ht
    rw [← sum_mul, ← mul_assoc, mul_comm _ (C x i j)]
    exact congrArg (· * (f (x, j, v) / outgoing f x j)) ht
  simp only [hs, ← sum_mul, (hC x).col]
  rw [mul_comm]
  exact cancel_atom (a := fun u => f (x, j, u)) (fun u => hf _) v

/-- Local color couplings lift to a self-coupling on edges, without symmetry
or uniformity assumptions on the input to this lemma. -/
theorem link_couples (hf : ∀ e, 0 ≤ f e)
    (hC : ∀ x, Couples (incoming f x) (outgoing f x) (· ≠ ·) (C x)) :
    Couples f f Follows (link f C) where
  nonneg := by
    intro e d
    unfold link
    split
    · exact mul_nonneg (div_nonneg (hf e) (sum_nonneg fun _ _ => hf _))
        (mul_nonneg ((hC _).nonneg _ _) (div_nonneg (hf d) (outgoing_nonneg hf _ _)))
    · exact le_rfl
  row := link_row hf hC
  col := link_col hf hC
  support := by
    intro e d hp
    unfold link at hp
    split at hp
    · rename_i h
      refine ⟨h, (hC e.2.2).support _ _ (lt_of_le_of_ne ((hC e.2.2).nonneg _ _) ?_)⟩
      intro hz
      rw [← hz, zero_mul, mul_zero] at hp
      exact lt_irrefl _ hp
    · exact (lt_irrefl _ hp).elim

end Lift

section Critical

variable {X L : Type*} [Fintype X] [Fintype L]
  {w c : Edge X L → ℝ} {μ : X → ℝ}

/-- An unnormalized measure of mass F, with marginal f in every position. -/
theorem tilt_paths (hk : 3 ≤ Fintype.card L) (hw : ∀ e, 0 ≤ w e)
    (hm : UniformLabels w μ) (hs : SymmetricWeight w) (hc : SymmetricWeight c) (T : ℕ) :
    ∃ P : (Fin T → Edge X L) → ℝ, PathLaw (tilt w c) Follows P :=
  paths_of_coupling (tilt_nonneg hw) (link_couples (tilt_nonneg hw)
    (tilt_colors hk hw hm hs hc)) T

/-- In units of F times probability, the two orientations together earn TM/2. -/
theorem traversal_score {T : ℕ} {P : (Fin T → Edge X L) → ℝ}
    (hc : SymmetricWeight c) (hzero : ∑ e, w e * c e = 0)
    (hF : 0 < ∑ e, tilt w c e) (hP : PathLaw (normalize (tilt w c)) Follows P) :
    (∑ e, tilt w c e) * (∑ p, P p * (∑ i, (c (p i) + c (reverse (p i))))) =
      T * (∑ e, w e * |c e|) / 2 := by
  rw [hP.score (fun e => c e + c (reverse e))]
  unfold SymmetricWeight at hc
  simp only [hc, mul_add, sum_add_distrib, normalize, div_mul_eq_mul_div,
    ← sum_div, centered_integral hzero]
  have h := mul_div_cancel₀ ((∑ e, w e * |c e|) / 4) hF.ne'
  rw [mul_left_comm (∑ e, tilt w c e) (T : ℝ), h]
  ring

/-- A probability distribution on the entire edge tuple. Its atoms are legal
paths in the original support. Every coordinate has the normalized tilted law.
The score identity refers to the same probability distribution. -/
theorem critical_tilt (hk : 3 ≤ Fintype.card L) (hw : ∀ e, 0 ≤ w e)
    (hm : UniformLabels w μ) (hμ : ∑ x, μ x = 1)
    (hs : SymmetricWeight w) (hc : SymmetricWeight c)
    (hzero : ∑ e, w e * c e = 0) (T : ℕ) :
    ∃ P : (Fin T → Edge X L) → ℝ,
      (∑ p, P p = 1) ∧ PathLaw (normalize (tilt w c)) Follows P ∧
      (∀ p, 0 < P p → ∀ i, 0 < w (p i)) ∧
      (∑ e, tilt w c e) * (∑ p, P p * (∑ i, (c (p i) + c (reverse (p i))))) =
        T * (∑ e, w e * |c e|) / 2 := by
  obtain ⟨Q, hQ⟩ := tilt_paths hk hw hm hs hc T
  have hF : 0 < ∑ e, tilt w c e := by
    linarith only [(tilt_total (c := c) hk hw hm hμ).1]
  have hP := hQ.normalized hF
  refine ⟨_, hP.total.trans (normalize_total hF), hP, ?_,
    traversal_score hc hzero hF hP⟩
  intro p hp i
  have hp' : 0 < Q p := by simpa only [zero_mul] using (lt_div_iff hF).mp hp
  exact (tilt_pos_iff (c := c) hw _).mp ((hQ.supported p hp').1 i)

/-- Both endpoints with their incident label have the same measure. In
F-scaled units it is bounded above by 5ν/4 and below by 3ν/4, tested against
any nonnegative function. This also applies at interior coordinates. -/
theorem endpoint_bounds {T : ℕ} {P : (Fin T → Edge X L) → ℝ}
    (hk : 3 ≤ Fintype.card L) (hw : ∀ e, 0 ≤ w e)
    (hm : UniformLabels w μ) (hμ : ∑ x, μ x = 1)
    (hs : SymmetricWeight w) (hc : SymmetricWeight c)
    (hP : PathLaw (normalize (tilt w c)) Follows P)
    (i : Fin T) (g : X → L → ℝ) (hg : ∀ x l, 0 ≤ g x l) :
    let B := ∑ x, ∑ l, μ x / Fintype.card L * g x l
    let left := ∑ p, P p * g (p i).1 (p i).2.1
    let right := ∑ p, P p * g (p i).2.2 (p i).2.1
    left = right ∧ 3 * B / 4 ≤ (∑ e, tilt w c e) * left ∧
      (∑ e, tilt w c e) * left ≤ 5 * B / 4 := by
  have hF : 0 < ∑ e, tilt w c e := by
    linarith only [(tilt_total (c := c) hk hw hm hμ).1]
  have hl := hP.scaled_marginal hF i (fun e => g e.1 e.2.1)
  have hr := hP.scaled_marginal hF i (fun e => g e.2.2 e.2.1)
  dsimp only
  constructor
  · apply mul_left_cancel₀ hF.ne'
    rw [hl, hr]
    exact endpoint_eq (tilt_symmetric hs hc) g
  · rw [hl, outgoing_test (tilt w c) g]
    simp only [mul_sum, sum_div]
    constructor
    · refine sum_le_sum fun x _ => sum_le_sum fun l _ => ?_
      linarith only [mul_le_mul_of_nonneg_right
        (tilt_outgoing (c := c) hw hm x l).1 (hg x l)]
    · refine sum_le_sum fun x _ => sum_le_sum fun l _ => ?_
      linarith only [mul_le_mul_of_nonneg_right
        (tilt_outgoing (c := c) hw hm x l).2 (hg x l)]

end Critical

section Obstruction

/-- An observable that changes sign on every allowed step must have mean
zero if just two adjacent coordinates have the same law. -/
theorem PathLaw.flip_mean {E : Type*} [Fintype E] {a : E → ℝ} {R : E → E → Prop}
    {T : ℕ} {P : (Fin T → E) → ℝ} (h : PathLaw a R P) (ht : 2 ≤ T)
    (g : E → ℝ) (hg : ∀ e d, R e d → g e + g d = 0) :
    ∑ e, a e * g e = 0 := by
  let i : Fin T := ⟨0, by omega⟩
  let j : Fin T := ⟨1, by omega⟩
  have hh : (∑ p, P p * g (p i)) + (∑ p, P p * g (p j)) = 0 := by
    rw [← sum_add_distrib]
    refine sum_eq_zero fun p _ => ?_
    rcases (h.nonneg p).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul, add_zero]
    · rw [← mul_add, hg _ _ ((h.supported p hp).2 i j rfl), mul_zero]
  rw [h.marginal, h.marginal] at hh
  linarith only [hh]

namespace Binary

def coin (_ : Edge Unit Bool) : ℝ := 1 / 2
def bias (e : Edge Unit Bool) : ℝ := if e.2.1 then 1 else -1

/-- A single vertex gives a counterexample under the abstract two-label hypotheses.
Adjacency would force the signed mean to vanish, while the tilt gives 1/4. -/
theorem counterexample (T : ℕ) (ht : 2 ≤ T) :
    Fintype.card Bool = 2 ∧ (∀ e, 0 ≤ coin e) ∧
    UniformLabels coin (fun _ => 1) ∧ (∑ _x : Unit, (1 : ℝ)) = 1 ∧
    SymmetricWeight coin ∧ SymmetricWeight bias ∧
    (∑ e, coin e * bias e) = 0 ∧
    (∑ e, normalize (tilt coin bias) e * bias e) = 1 / 4 ∧
    ¬ ∃ P : (Fin T → Edge Unit Bool) → ℝ, PathLaw (normalize (tilt coin bias)) Follows P := by
  have h0 : ∑ e, coin e * bias e = 0 := by
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, coin, bias]
  have hm : ∑ e, normalize (tilt coin bias) e * bias e = 1 / 4 := by
    simp only [normalize, div_mul_eq_mul_div, ← sum_div, centered_integral h0]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, coin, bias,
      tilt, Real.sign_neg]
  refine ⟨by simp, fun _ => by norm_num [coin], ?_, by simp, fun _ => rfl, fun _ => rfl,
    h0, hm, ?_⟩
  · intro x i
    simp [outgoing, Fintype.sum_unique, coin]
  · rintro ⟨P, hP⟩
    have hflip : ∀ e d : Edge Unit Bool, Follows e d → bias e + bias d = 0 := by
      rintro ⟨_, i, _⟩ ⟨_, j, _⟩
      cases i <;> cases j <;> simp [Follows, bias]
    linarith only [hm, hP.flip_mean ht bias hflip]

end Binary
end Obstruction

#print axioms tilt_bounds
#print axioms centered_integral
#print axioms hollow_couples
#print axioms paths_of_coupling
#print axioms PathLaw.atom
#print axioms slack_mean
#print axioms tilt_total
#print axioms tilt_colors
#print axioms tilt_complement
#print axioms link_couples
#print axioms tilt_paths
#print axioms traversal_score
#print axioms critical_tilt
#print axioms endpoint_bounds
#print axioms Binary.counterexample

end CriticalTilt
