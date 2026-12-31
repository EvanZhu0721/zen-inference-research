import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sharp common coordinate under bounded Hilbert diameter

The label type is finite. The family of laws need not be finite or closed.
The proof uses all subset inequalities, Abel summation and the supporting
lines of the exponential. The extremal family consists of softmaxes of
convex combinations of cyclic shifts of one logit vector.
-/

noncomputable section

open Finset Real

namespace OddsFloor

variable {ι Ω : Type*}

/-! ## From subset sums to exponential sums -/

/-- Apply the tangent at each left entry. Abel summation pairs the
nonnegative prefix gaps with successive drops in the tangent slopes. -/
theorem sum_exp_le_of_prefix (n : ℕ) (x y : ℕ → ℝ)
    (hx : ∀ k, k + 1 < n → x (k + 1) ≤ x k)
    (h : ∀ m ≤ n, ∑ k ∈ range m, x k ≤ ∑ k ∈ range m, y k) :
    ∑ k ∈ range n, exp (x k) ≤ ∑ k ∈ range n, exp (y k) := by
  have gap (m : ℕ) (hm : m ≤ n) : 0 ≤ ∑ k ∈ range m, (y k - x k) := by
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (h m hm)
  have weighted : 0 ≤ ∑ k ∈ range n, exp (x k) * (y k - x k) := by
    have abel := sum_range_by_parts (fun k => exp (x k)) (fun k => y k - x k) n
    simp only [smul_eq_mul] at abel
    rw [abel]
    refine sub_nonneg.mpr (le_trans (sum_nonpos ?_) (mul_nonneg
      (exp_pos _).le (gap n le_rfl)))
    intro k hk
    have hk' := mem_range.mp hk
    have hkn : k + 1 < n := by omega
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (exp_le_exp.mpr (hx k hkn))) (gap _ hkn.le)
  calc
    _ ≤ (∑ k ∈ range n, exp (x k)) +
        ∑ k ∈ range n, exp (x k) * (y k - x k) := le_add_of_nonneg_right weighted
    _ ≤ _ := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      calc
        _ = exp (x k) * (y k - x k + 1) := by ring
        _ ≤ exp (x k) * exp (y k - x k) :=
          mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
        _ = _ := by rw [← exp_add, add_sub_cancel]

/-- No chosen ordering of the labels is needed. The comparator is specified
by its prefix sums, including the full sum, which can be strictly larger. -/
theorem sum_exp_le_of_subsets [Fintype ι] (x : ι → ℝ) (y : ℕ → ℝ)
    (h : ∀ S : Finset ι, ∑ j ∈ S, x j ≤ ∑ k ∈ range S.card, y k) :
    ∑ j, exp (x j) ≤ ∑ k ∈ range (Fintype.card ι), exp (y k) := by
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let z := fun j => -x (e j)
  let σ := (Tuple.sort z).trans e
  let f (k : ℕ) := if hk : k < n then x (σ ⟨k, hk⟩) else 0
  have descending (k : ℕ) (hk : k + 1 < n) : f (k + 1) ≤ f k := by
    dsimp only [f]
    rw [dif_pos hk, dif_pos (Nat.lt_of_succ_lt hk)]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort z
      (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ≤ ⟨k + 1, hk⟩ from Nat.le_succ k))
  have hprefix (m : ℕ) (hm : m ≤ n) : ∑ k ∈ range m, f k ≤ ∑ k ∈ range m, y k := by
    let u := (Fin.castLEEmb hm).trans σ.toEmbedding
    have hs := h (univ.map u)
    rw [sum_map, card_map, card_univ, Fintype.card_fin] at hs
    rw [← Fin.sum_univ_eq_sum_range f]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hs
    intro k _
    exact dif_pos (lt_of_lt_of_le k.isLt hm)
  calc
    _ = ∑ k ∈ range n, exp (f k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => exp (f k)), ← σ.sum_comp (fun j => exp (x j))]
      refine sum_congr rfl fun k _ => ?_
      simp only [f, dif_pos k.isLt]
    _ ≤ _ := sum_exp_le_of_prefix n f y descending hprefix

/-! ## The ramp and the double sum in (2) -/

/-- The descending logit ramp, used only at indices below n. -/
def ramp (n : ℕ) (D : ℝ) (k : ℕ) : ℝ :=
  ((n : ℝ) - 1 - k) * (D / n)

/-- The normalizer in (1), in increasing order. -/
def normalizer (n : ℕ) (D : ℝ) : ℝ :=
  ∑ k ∈ range n, exp ((k : ℝ) * (D / n))

def b (n : ℕ) (D : ℝ) : ℝ := 1 / normalizer n D

theorem ramp_sum (n m : ℕ) (D : ℝ) :
    ∑ k ∈ range m, ramp n D k =
      ((m : ℝ) * (n - (m : ℝ)) + m * ((m : ℝ) - 1) / 2) * (D / n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, ramp, Nat.cast_succ]
    ring

theorem sum_exp_ramp (n : ℕ) (D : ℝ) :
    ∑ k ∈ range n, exp (ramp n D k) = normalizer n D := by
  unfold normalizer
  rw [← sum_range_reflect (fun k => exp ((k : ℝ) * (D / n))) n]
  refine sum_congr rfl fun k hk => ?_
  have hkn := mem_range.mp hk
  rw [ramp, Nat.cast_sub (show k ≤ n - 1 by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]

/-- Triangle slack for a directed array. -/
def slack (w : ι → ι → ℝ) (i j k : ι) := w i j + w j k - w i k

/-- Reversing the last two labels cancels the dependence on the first. -/
theorem slack_swap (w : ι → ι → ℝ) (i j k : ι) :
    slack w i j k + slack w i k j = w j k + w k j := by
  unfold slack
  ring

theorem slack_bounds {w : ι → ι → ℝ} {D : ℝ}
    (pair : ∀ j k, w j k + w k j ≤ D)
    (tri : ∀ i j k, w i k ≤ w i j + w j k) (i j k : ι) :
    0 ≤ slack w i j k ∧ slack w i j k ≤ D := by
  have hlo (u v : ι) : 0 ≤ slack w i u v := sub_nonneg.mpr (tri i u v)
  refine ⟨hlo j k, le_trans (le_add_of_nonneg_right (hlo k j)) ?_⟩
  rw [slack_swap]
  exact pair j k

/-- Internal pairs cost at most D together. Removing the diagonal is
essential even when the subset is the whole label set. -/
theorem internal_sum_le {w : ι → ι → ℝ} {D : ℝ}
    (diag : ∀ j, w j j = 0) (pair : ∀ j k, w j k + w k j ≤ D)
    (i : ι) (S : Finset ι) :
    ∑ j ∈ S, ∑ k ∈ S, slack w i j k ≤
      (S.card : ℝ) * (S.card - (1 : ℝ)) / 2 * D := by
  classical
  have hrow (j : ι) (hj : j ∈ S) :
      ∑ k ∈ S, (slack w i j k + slack w i k j) ≤ (S.card : ℝ) * D - D := by
    calc
      _ ≤ ∑ k ∈ S, (D - if j = k then D else 0) := by
        refine sum_le_sum fun k _ => ?_
        rw [slack_swap]
        by_cases he : j = k
        · subst k
          simp [diag]
        · rw [if_neg he, sub_zero]
          exact pair j k
      _ = _ := by
        rw [sum_sub_distrib, sum_ite_eq, if_pos hj, sum_const, nsmul_eq_mul]
  have h := sum_le_sum hrow
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at h
  rw [sum_comm (s := S) (t := S) (f := fun j k => slack w i k j)] at h
  linarith only [h]

section Rows

variable [Fintype ι]

def rowMean (w : ι → ι → ℝ) (i : ι) :=
  (∑ k, w i k) / Fintype.card ι

/-- Minimality of the row mean pays for all entries of a selected row
using sums of triangle slacks. -/
theorem row_le_slack (w : ι → ι → ℝ) {i : ι}
    (hmin : ∀ j, rowMean w i ≤ rowMean w j) (j : ι) :
    (Fintype.card ι : ℝ) * w i j ≤ ∑ k, slack w i j k := by
  have hn : 0 < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hij : ∑ k, w i k ≤ ∑ k, w j k := (div_le_div_right hn).mp (hmin j)
  simp only [slack, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact le_sub_iff_add_le.mpr (add_le_add_left hij _)

/-- Equation (2) for any directed array satisfying the three metric
conditions. This is simultaneous in all subsets, with a single minimizer. -/
theorem subset_bound {w : ι → ι → ℝ} {D : ℝ}
    (diag : ∀ j, w j j = 0) (pair : ∀ j k, w j k + w k j ≤ D)
    (tri : ∀ i j k, w i k ≤ w i j + w j k)
    {i : ι} (hmin : ∀ j, rowMean w i ≤ rowMean w j) (S : Finset ι) :
    ∑ j ∈ S, w i j ≤ ∑ k ∈ range S.card, ramp (Fintype.card ι) D k := by
  classical
  have hn : 0 < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have outside :
      ∑ j ∈ S, ∑ k ∈ Sᶜ, slack w i j k ≤
        (S.card : ℝ) * ((Fintype.card ι : ℝ) - S.card) * D := by
    calc
      _ ≤ ∑ _j ∈ S, ∑ _k ∈ Sᶜ, D :=
        sum_le_sum fun j _ => sum_le_sum fun k _ => (slack_bounds pair tri i j k).2
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub S.card_le_univ,
          mul_assoc]
  rw [ramp_sum, ← mul_div_assoc, le_div_iff hn, mul_comm, mul_sum]
  calc
    _ ≤ ∑ j ∈ S, ∑ k, slack w i j k :=
      sum_le_sum fun j _ => row_le_slack w hmin j
    _ = (∑ j ∈ S, ∑ k ∈ S, slack w i j k) + ∑ j ∈ S, ∑ k ∈ Sᶜ, slack w i j k := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => (sum_add_sum_compl S (slack w i j)).symm
    _ ≤ _ := by
      rw [add_mul, add_comm]
      exact add_le_add outside (internal_sum_le diag pair i S)

/-- Exponentiating the subset bounds gives the geometric normalizer. -/
theorem sum_exp_row_le {w : ι → ι → ℝ} {D : ℝ}
    (diag : ∀ j, w j j = 0) (pair : ∀ j k, w j k + w k j ≤ D)
    (tri : ∀ i j k, w i k ≤ w i j + w j k)
    {i : ι} (hmin : ∀ j, rowMean w i ≤ rowMean w j) :
    ∑ j, exp (w i j) ≤ normalizer (Fintype.card ι) D := by
  rw [← sum_exp_ramp]
  exact sum_exp_le_of_subsets _ _ (subset_bound diag pair tri hmin)

end Rows

/-! ## Supremal log odds of a concrete family -/

/-- A law is a vector in the open probability simplex. -/
structure PositiveLaws [Fintype ι] (P : Ω → ι → ℝ) : Prop where
  pos : ∀ s i, 0 < P s i
  total : ∀ s, ∑ i, P s i = 1

/-- The pointwise form of the Hilbert diameter bound. -/
def DiameterLE (P : Ω → ι → ℝ) (D : ℝ) : Prop :=
  ∀ s t i j, log (P s j * P t i / (P s i * P t j)) ≤ D

/-- The inner maximum over ordered label pairs, for a fixed pair of laws. -/
def pairMax (P : Ω → ι → ℝ) (st : Ω × Ω) :=
  ⨆ ij : ι × ι, log (P st.1 ij.2 * P st.2 ij.1 / (P st.1 ij.1 * P st.2 ij.2))

/-- A real supremum by itself cannot express an infinite diameter in Lean.
The pointwise test is equivalent to boundedness *and* the displayed
supremum inequality. Boundedness is derived in the forward direction. -/
theorem diameter_iff_sup [Fintype ι] [Nonempty ι] [Nonempty Ω] {P : Ω → ι → ℝ} {D : ℝ} :
    DiameterLE P D ↔ BddAbove (Set.range (pairMax P)) ∧ (⨆ st, pairMax P st) ≤ D := by
  constructor
  · intro hd
    have h (st : Ω × Ω) : pairMax P st ≤ D :=
      ciSup_le fun ij => hd st.1 st.2 ij.1 ij.2
    refine ⟨⟨D, ?_⟩, ciSup_le h⟩
    rintro _ ⟨st, rfl⟩
    exact h st
  · rintro ⟨hb, hu⟩ s t i j
    have hst := (le_ciSup hb (s, t)).trans hu
    let f := fun ij : ι × ι => log (P s ij.2 * P t ij.1 / (P s ij.1 * P t ij.2))
    exact (le_ciSup (Set.finite_range f).bddAbove (i, j)).trans hst

def logOdds (P : Ω → ι → ℝ) (s : Ω) (i j : ι) :=
  log (P s j / P s i)

/-- No assumption that an extremal law exists. -/
def w (P : Ω → ι → ℝ) (i j : ι) := ⨆ s, logOdds P s i j

section Odds

variable {P : Ω → ι → ℝ} {D : ℝ}

theorem logOdds_eq (hp : ∀ s i, 0 < P s i) (s : Ω) (i j : ι) :
    logOdds P s i j = log (P s j) - log (P s i) :=
  log_div (hp s j).ne' (hp s i).ne'

theorem log_cross_eq (hp : ∀ s i, 0 < P s i) (s t : Ω) (i j : ι) :
    log (P s j * P t i / (P s i * P t j)) =
      logOdds P s i j + logOdds P t j i := by
  rw [log_div (mul_pos (hp s j) (hp t i)).ne' (mul_pos (hp s i) (hp t j)).ne',
    log_mul (hp s j).ne' (hp t i).ne', log_mul (hp s i).ne' (hp t j).ne',
    logOdds_eq hp, logOdds_eq hp]
  ring

theorem diameter_iff (hp : ∀ s i, 0 < P s i) :
    DiameterLE P D ↔ ∀ s t i j, logOdds P s i j + logOdds P t j i ≤ D := by
  unfold DiameterLE
  simp only [log_cross_eq hp]

variable [Nonempty Ω]

/-- A single fixed reference law supplies a finite upper bound on each
log-odds range. This discharges the side condition for the real supremum. -/
theorem odds_bddAbove (hp : ∀ s i, 0 < P s i) (hd : DiameterLE P D) (i j : ι) :
    BddAbove (Set.range fun s => logOdds P s i j) := by
  obtain ⟨t⟩ := ‹Nonempty Ω›
  refine ⟨D - logOdds P t j i, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact le_sub_iff_add_le.mpr ((diameter_iff hp).mp hd s t i j)

theorem logOdds_le_w (hp : ∀ s i, 0 < P s i) (hd : DiameterLE P D)
    (s : Ω) (i j : ι) : logOdds P s i j ≤ w P i j :=
  le_ciSup (odds_bddAbove hp hd i j) s

theorem w_diag (hp : ∀ s i, 0 < P s i) (i : ι) : w P i i = 0 := by
  simp only [w, logOdds_eq hp, sub_self, ciSup_const]

theorem w_pair (hp : ∀ s i, 0 < P s i) (hd : DiameterLE P D)
    (i j : ι) : w P i j + w P j i ≤ D := by
  refine le_sub_iff_add_le.mp (ciSup_le fun s => ?_)
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  exact ciSup_le fun t => le_sub_iff_add_le'.mpr ((diameter_iff hp).mp hd s t i j)

/-- The hypothesis itself forces nonnegative diameter. -/
theorem diameter_nonneg [Nonempty ι] (hp : ∀ s i, 0 < P s i) (hd : DiameterLE P D) :
    0 ≤ D := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa only [w_diag hp, add_zero] using w_pair hp hd i i

theorem w_triangle (hp : ∀ s i, 0 < P s i) (hd : DiameterLE P D)
    (i j k : ι) : w P i k ≤ w P i j + w P j k := by
  refine ciSup_le fun s => ?_
  calc
    logOdds P s i k = logOdds P s i j + logOdds P s j k := by
      simp only [logOdds_eq hp]
      ring
    _ ≤ _ := add_le_add (logOdds_le_w hp hd s i j) (logOdds_le_w hp hd s j k)

end Odds

/-! ## The common coordinate in (1) -/

section Floor

variable [Fintype ι] [Nonempty Ω] {P : Ω → ι → ℝ} {D : ℝ}

/-- Normalization converts the odds sum of one law into a reciprocal. -/
theorem reciprocal_le (hp : PositiveLaws P) (hd : DiameterLE P D) (s : Ω) (i : ι) :
    1 / P s i ≤ ∑ j, exp (w P i j) := by
  calc
    _ = ∑ j, P s j / P s i := by rw [← sum_div, hp.total]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      have h := exp_le_exp.mpr (logOdds_le_w hp.pos hd s i j)
      rw [logOdds, exp_log (div_pos (hp.pos s j) (hp.pos s i))] at h
      exact h

theorem floor_of_min (hp : PositiveLaws P) (hd : DiameterLE P D)
    {i : ι} (hmin : ∀ j, rowMean (w P) i ≤ rowMean (w P) j) (s : Ω) :
    b (Fintype.card ι) D ≤ P s i := by
  have h := (reciprocal_le hp hd s i).trans
    (sum_exp_row_le (w_diag hp.pos) (w_pair hp.pos hd) (w_triangle hp.pos hd) hmin)
  have h' := one_div_le_one_div_of_le (one_div_pos.mpr (hp.pos s i)) h
  rw [one_div_one_div] at h'
  exact h'

variable [Nonempty ι]

/-- One and the same minimizer certifies every subset in (2) and every
law in (1). Neither nonnegativity of D nor a lower bound of two on the
label count is needed as an extra assumption. -/
theorem common_floor (hp : PositiveLaws P) (hd : DiameterLE P D) :
    ∃ i, (∀ j, rowMean (w P) i ≤ rowMean (w P) j) ∧
      (∀ S : Finset ι, ∑ j ∈ S, w P i j ≤ ∑ k ∈ range S.card, ramp (Fintype.card ι) D k) ∧
      ∀ s, b (Fintype.card ι) D ≤ P s i := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ (rowMean (w P)) univ_nonempty
  have hmin := fun j => hi j (mem_univ j)
  exact ⟨i, hmin, subset_bound (w_diag hp.pos) (w_pair hp.pos hd)
    (w_triangle hp.pos hd) hmin, floor_of_min hp hd hmin⟩

/-- The maximum (expressed as a finite supremum) of the coordinate infima. -/
def bestFloor (P : Ω → ι → ℝ) := ⨆ i, ⨅ s, P s i

theorem bestFloor_ge (hp : PositiveLaws P) (hd : DiameterLE P D) :
    b (Fintype.card ι) D ≤ bestFloor P := by
  obtain ⟨i, _, _, hi⟩ := common_floor hp hd
  have h : b (Fintype.card ι) D ≤ ⨅ s, P s i := le_ciInf hi
  exact h.trans (le_ciSup (Set.finite_range (fun j => ⨅ s, P s j)).bddAbove i)

end Floor

/-! ## Affine logits on the simplex

For a directed array L with zero diagonal and the triangle inequality,
the family generated by mixing *logits* has precisely L as its matrix
of supremal log odds. Vertex i realizes the entire i-th row at once.
-/

section Hull

variable [Fintype ι]

structure Simplex (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

def vertex [DecidableEq ι] (i : ι) : Simplex ι where
  weight k := if i = k then 1 else 0
  nonneg k := by by_cases h : i = k <;> simp [h]
  total := by simp

instance [DecidableEq ι] [Nonempty ι] : Nonempty (Simplex ι) :=
  Nonempty.map vertex ‹Nonempty ι›

def softmax (z : ι → ℝ) (j : ι) : ℝ := exp (z j) / ∑ k, exp (z k)

def mixedLogits (L : ι → ι → ℝ) (p : Simplex ι) (j : ι) :=
  ∑ k, p.weight k * L k j

def hullLaw (L : ι → ι → ℝ) (p : Simplex ι) := softmax (mixedLogits L p)

theorem mixed_vertex [DecidableEq ι] (L : ι → ι → ℝ) (i : ι) :
    mixedLogits L (vertex i) = L i := by
  funext j
  simp [mixedLogits, vertex, ite_mul]

variable [Nonempty ι]

theorem partition_pos (z : ι → ℝ) : 0 < ∑ j, exp (z j) :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem hull_positive (L : ι → ι → ℝ) : PositiveLaws (hullLaw L) where
  pos p i := div_pos (exp_pos _) (partition_pos (mixedLogits L p))
  total p := by
    unfold hullLaw softmax
    rw [← sum_div, div_self (partition_pos _).ne']

theorem hull_logOdds (L : ι → ι → ℝ) (p : Simplex ι) (i j : ι) :
    logOdds (hullLaw L) p i j = mixedLogits L p j - mixedLogits L p i := by
  rw [logOdds_eq (hull_positive L).pos]
  unfold hullLaw softmax
  rw [log_div (exp_pos _).ne' (partition_pos _).ne',
    log_div (exp_pos _).ne' (partition_pos _).ne', log_exp, log_exp]
  ring

variable {L : ι → ι → ℝ}

/-- The triangle inequality bounds each logit difference at every vertex.
A convex combination of the rows preserves that linear inequality. -/
theorem hull_logOdds_le (tri : ∀ i j k, L i k ≤ L i j + L j k)
    (p : Simplex ι) (i j : ι) : logOdds (hullLaw L) p i j ≤ L i j := by
  rw [hull_logOdds, mixedLogits, mixedLogits, ← sum_sub_distrib]
  calc
    _ ≤ ∑ k, p.weight k * L i j := by
      refine sum_le_sum fun k _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (tri k i j)) (p.nonneg k)
    _ = _ := by rw [← sum_mul, p.total, one_mul]

theorem hull_diameter {D : ℝ} (pair : ∀ i j, L i j + L j i ≤ D)
    (tri : ∀ i j k, L i k ≤ L i j + L j k) : DiameterLE (hullLaw L) D := by
  apply (diameter_iff (hull_positive L).pos).mpr
  exact fun p q i j => (add_le_add (hull_logOdds_le tri p i j)
    (hull_logOdds_le tri q j i)).trans (pair i j)

variable [DecidableEq ι]

theorem vertex_logOdds (diag : ∀ i, L i i = 0) (i j : ι) :
    logOdds (hullLaw L) (vertex i) i j = L i j := by
  rw [hull_logOdds, mixed_vertex, diag, sub_zero]

theorem hull_w (diag : ∀ i, L i i = 0) (tri : ∀ i j k, L i k ≤ L i j + L j k) :
    w (hullLaw L) = L := by
  funext i j
  have hb : BddAbove (Set.range fun p => logOdds (hullLaw L) p i j) := by
    refine ⟨L i j, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hull_logOdds_le tri p i j
  refine le_antisymm (ciSup_le fun p => hull_logOdds_le tri p i j) ?_
  exact (vertex_logOdds diag i j).symm.le.trans (le_ciSup hb (vertex i))

theorem hull_vertex (diag : ∀ i, L i i = 0) (i : ι) :
    hullLaw L (vertex i) i = 1 / ∑ j, exp (L i j) := by
  rw [hullLaw, mixed_vertex, softmax, diag, exp_zero]

end Hull

/-! ## Cyclic sharpness, including all mixtures of the cyclic logits -/

section Cyclic

variable {n : ℕ} [NeZero n] {D : ℝ}

/-- Row i starts at zero in column i. The other columns advance cyclically. -/
def cyclic (n : ℕ) [NeZero n] (D : ℝ) (i j : Fin n) :=
  ((j - i).val : ℝ) * (D / n)

theorem cyclic_diag (D : ℝ) (i : Fin n) : cyclic n D i i = 0 := by
  simp [cyclic]

theorem cyclic_triangle (hD : 0 ≤ D) (i j k : Fin n) :
    cyclic n D i k ≤ cyclic n D i j + cyclic n D j k := by
  have hv : (k - i).val ≤ (j - i).val + (k - j).val := by
    rw [← sub_add_sub_cancel k j i, Fin.val_add, Nat.add_comm (j - i).val]
    exact Nat.mod_le _ _
  unfold cyclic
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (div_nonneg hD (Nat.cast_nonneg _))

theorem cyclic_pair_eq {i j : Fin n} (hne : i ≠ j) (D : ℝ) :
    cyclic n D i j + cyclic n D j i = D := by
  have hp : 0 < (j - i).val := (Fin.pos_iff_ne_zero' _).mpr (sub_ne_zero.mpr hne.symm)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hv : (i - j).val + (j - i).val = n := by
    rw [← neg_sub, Fin.coe_neg, Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos n) hp),
      Nat.sub_add_cancel (j - i).isLt.le]
  unfold cyclic
  rw [← add_mul, ← Nat.cast_add, Nat.add_comm, hv, mul_div_cancel₀ _ hn]

theorem cyclic_pair (hD : 0 ≤ D) (i j : Fin n) :
    cyclic n D i j + cyclic n D j i ≤ D := by
  by_cases h : i = j
  · subst j
    rwa [cyclic_diag, add_zero]
  · exact (cyclic_pair_eq h D).le

theorem cyclic_normalizer (D : ℝ) (i : Fin n) :
    ∑ j, exp (cyclic n D i j) = normalizer n D := by
  unfold normalizer
  rw [← Fin.sum_univ_eq_sum_range (fun k => exp ((k : ℝ) * (D / n)))]
  exact (Equiv.subRight i).sum_comp (fun k => exp ((k.val : ℝ) * (D / n)))

theorem cyclic_diameter (hD : 0 ≤ D) :
    DiameterLE (hullLaw (cyclic n D)) D :=
  hull_diameter (cyclic_pair hD) (cyclic_triangle hD)

/-- For any two distinct labels the corresponding vertices exhibit the
full diameter in the original cross-ratio expression. -/
theorem cyclic_diameter_attained (D : ℝ) {i j : Fin n} (hne : i ≠ j) :
    let P := hullLaw (cyclic n D)
    log (P (vertex i) j * P (vertex j) i / (P (vertex i) i * P (vertex j) j)) = D := by
  dsimp only
  rw [log_cross_eq (hull_positive _).pos, vertex_logOdds (cyclic_diag D),
    vertex_logOdds (cyclic_diag D), cyclic_pair_eq hne]

/-- The parameter is the actual diameter once two distinct labels exist. -/
theorem cyclic_exact_diameter (n : ℕ) [NeZero n] (hn : 2 ≤ n) (hD : 0 ≤ D) :
    (⨆ st, pairMax (hullLaw (cyclic n D)) st) = D := by
  let P := hullLaw (cyclic n D)
  obtain ⟨hb, hu⟩ := diameter_iff_sup.mp (show DiameterLE P D from cyclic_diameter hD)
  have hd : DiameterLE P (⨆ st, pairMax P st) := diameter_iff_sup.mpr ⟨hb, le_rfl⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  have hne : i ≠ j := by simp [i, j]
  exact le_antisymm hu ((cyclic_diameter_attained D hne).symm.le.trans
    (hd (vertex i) (vertex j) i j))

/-- The same expression is both an attained value at vertex i and a
lower bound throughout the simplex, separately for every coordinate i. -/
theorem cyclic_minimum (hD : 0 ≤ D) (i : Fin n) :
    hullLaw (cyclic n D) (vertex i) i = b n D ∧
    ∀ p, b n D ≤ hullLaw (cyclic n D) p i := by
  constructor
  · rw [hull_vertex (cyclic_diag D), cyclic_normalizer, b]
  intro p
  have hp := hull_positive (cyclic n D)
  have h := reciprocal_le hp (cyclic_diameter hD) p i
  rw [hull_w (cyclic_diag D) (cyclic_triangle hD), cyclic_normalizer] at h
  have h' := one_div_le_one_div_of_le (one_div_pos.mpr (hp.pos p i)) h
  rw [one_div_one_div] at h'
  exact h'

/-- The full affine simplex family is admissible and attains (1). -/
theorem cyclic_sharp (n : ℕ) [NeZero n] (hD : 0 ≤ D) :
    PositiveLaws (hullLaw (cyclic n D)) ∧ DiameterLE (hullLaw (cyclic n D)) D ∧
      bestFloor (hullLaw (cyclic n D)) = b n D := by
  have hp := hull_positive (cyclic n D)
  have hd : DiameterLE (hullLaw (cyclic n D)) D := cyclic_diameter hD
  refine ⟨hp, hd, le_antisymm (ciSup_le fun i => ?_) ?_⟩
  · have hb : BddBelow (Set.range fun p => hullLaw (cyclic n D) p i) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨p, rfl⟩
      exact (hp.pos p i).le
    exact (ciInf_le hb (vertex i)).trans (cyclic_minimum hD i).1.le
  · simpa only [Fintype.card_fin] using bestFloor_ge hp hd

end Cyclic

#print axioms sum_exp_le_of_subsets
#print axioms ramp_sum
#print axioms subset_bound
#print axioms diameter_iff_sup
#print axioms diameter_nonneg
#print axioms common_floor
#print axioms bestFloor_ge
#print axioms hull_w
#print axioms cyclic_diameter_attained
#print axioms cyclic_exact_diameter
#print axioms cyclic_minimum
#print axioms cyclic_sharp

end OddsFloor
