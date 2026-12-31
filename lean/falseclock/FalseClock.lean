import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
A single public history. All masses may be unnormalised. The first index of a
three-way table is a future answer. Only the sum over that index is capped.
-/

open Finset Real

noncomputable section
namespace FalseClock

variable {X O Y : Type*} [Fintype X] [Fintype O] [Fintype Y]

abbrev Table (X O : Type*) := X → O → ℝ

def Valid (w : Table X O) : Prop := ∀ x o, 0 ≤ w x o
def row (w : Table X O) (x : X) := ∑ o, w x o
def col (w : Table X O) (o : O) := ∑ x, w x o
def mass (w : Table X O) := ∑ x, row w x
def law (w : Table X O) (x : X) (o : O) := w x o / row w x

/-- Pairwise likelihood restriction on the physical call, on prior support. -/
def Cap (w : Table X O) (b : ℝ) : Prop :=
  ∀ x z, 0 < row w x → 0 < row w z → ∀ o, law w x o ≤ b * law w z o

def pl (p : ℝ) := p * log p

/-- Mass times mutual information, with zero cells contributing zero. -/
def info (w : Table X O) :=
  (∑ x, ∑ o, pl (w x o)) - (∑ x, pl (row w x)) -
    (∑ o, pl (col w o)) + pl (mass w)

def pool (a : Y → Table X O) (x : X) (o : O) := ∑ y, a y x o

def dropInfo (a : Y → Table X O) := info (pool a) - ∑ y, info (a y)

def gain (w f : Table X O) (g : O → ℝ) :=
  ∑ x, ∑ o, w x o * (log (f x o) - log (g o))

/-- Mix the original channel using the input marginal of a reference slice. -/
def mix (a f : Table X O) (o : O) := (∑ x, row a x * f x o) / mass a

section Support

variable {w a : Table X O}

lemma Valid.row0 (hw : Valid w) (x : X) : 0 ≤ row w x :=
  sum_nonneg (fun o _ => hw x o)

lemma Valid.col0 (hw : Valid w) (o : O) : 0 ≤ col w o :=
  sum_nonneg (fun x _ => hw x o)

lemma Valid.mass0 (hw : Valid w) : 0 ≤ mass w :=
  sum_nonneg (fun x _ => hw.row0 x)

lemma Valid.cell_row (hw : Valid w) (x : X) (o : O) : w x o ≤ row w x :=
  single_le_sum (f := w x) (fun i _ => hw x i) (mem_univ o)

lemma Valid.cell_col (hw : Valid w) (x : X) (o : O) : w x o ≤ col w o :=
  single_le_sum (f := fun i => w i o) (fun i _ => hw i o) (mem_univ x)

lemma Valid.row_mass (hw : Valid w) (x : X) : row w x ≤ mass w :=
  single_le_sum (f := row w) (fun i _ => hw.row0 i) (mem_univ x)

lemma sum_col (w : Table X O) : ∑ o, col w o = mass w := by
  unfold col mass row
  exact sum_comm

lemma row_mono (h : ∀ x o, a x o ≤ w x o) (x : X) : row a x ≤ row w x :=
  sum_le_sum fun o _ => h x o

lemma mass_mono (h : ∀ x o, a x o ≤ w x o) : mass a ≤ mass w :=
  sum_le_sum fun x _ => row_mono h x

lemma Valid.law0 (hw : Valid w) : Valid (law w) :=
  fun x o => div_nonneg (hw x o) (hw.row0 x)

lemma Valid.law_pos (hw : Valid w) {x : X} {o : O} (h : 0 < w x o) :
    0 < law w x o := div_pos h (h.trans_le (hw.cell_row x o))

lemma law_sum {x : X} (h : 0 < row w x) : ∑ o, law w x o = 1 := by
  unfold law
  rw [← sum_div, show ∑ o, w x o = row w x from rfl, div_self h.ne']

lemma pool_valid {t : Y → Table X O} (ht : ∀ y, Valid (t y)) : Valid (pool t) :=
  fun x o => sum_nonneg fun y _ => ht y x o

lemma le_pool {t : Y → Table X O} (ht : ∀ y, Valid (t y)) (y : Y) (x : X) (o : O) :
    t y x o ≤ pool t x o :=
  single_le_sum (f := fun i => t i x o) (fun i _ => ht i x o) (mem_univ y)

lemma row_pool (t : Y → Table X O) (x : X) : row (pool t) x = ∑ y, row (t y) x :=
  sum_comm

lemma mass_pool (t : Y → Table X O) : mass (pool t) = ∑ y, mass (t y) := by
  unfold mass
  simp_rw [row_pool]
  exact sum_comm

lemma Valid.zero (hw : Valid w) (h : mass w = 0) : w = fun _ _ => 0 := by
  funext x o
  exact le_antisymm (((hw.cell_row x o).trans (hw.row_mass x)).trans h.le) (hw x o)

end Support



section Information

variable {a w f : Table X O}

/-- Pointwise log inequality including the zero numerator case. -/
lemma log_charge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) :
    p * (log q - log p) ≤ q - p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simpa using hq
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hs h) h)) hp
  rw [log_div (hs h).ne' h.ne', mul_sub p (q / p), mul_div_cancel₀ _ h.ne', mul_one] at hh
  exact hh

lemma sum_rows (w : Table X O) (r : X → ℝ) :
    (∑ x, ∑ o, w x o * r x) = ∑ x, row w x * r x := by
  simp only [row, sum_mul]

lemma sum_cols (w : Table X O) (r : O → ℝ) :
    (∑ x, ∑ o, w x o * r o) = ∑ o, col w o * r o := by
  rw [sum_comm]
  simp only [col, sum_mul]

lemma info_cells (w : Table X O) :
    info w = ∑ x, ∑ o, w x o *
      (log (w x o) - log (row w x) - log (col w o) + log (mass w)) := by
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [sum_rows w (fun x => log (row w x)), sum_cols w (fun o => log (col w o)),
    sum_rows w (fun _ => log (mass w)), ← sum_mul]
  rfl

/-- Hence the cell expression really is mass times the usual log ratio. -/
theorem info_ratio (hw : Valid w) :
    info w = ∑ x, ∑ o, w x o * log (w x o * mass w / (row w x * col w o)) := by
  rw [info_cells]
  refine sum_congr rfl fun x _ => sum_congr rfl fun o _ => ?_
  rcases (hw x o).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  have hr := h.trans_le (hw.cell_row x o)
  have hc := h.trans_le (hw.cell_col x o)
  have hm := hr.trans_le (hw.row_mass x)
  rw [log_div (mul_pos h hm).ne' (mul_pos hr hc).ne', log_mul h.ne' hm.ne',
    log_mul hr.ne' hc.ne']
  ring

/-- A conditional variational test. No row normalisation of f is needed here.
For each o the tilted masses q sum to at most the observed column mass. -/
theorem gain_le_info (ha : Valid a) (hf : Valid f)
    (hs : ∀ x o, 0 < a x o → 0 < f x o) :
    gain a f (mix a f) ≤ info a := by
  let z (o : O) := ∑ x, row a x * f x o
  let q (x : X) (o : O) := row a x * f x o * col a o / z o
  have hz (o : O) : 0 ≤ z o :=
    sum_nonneg fun x _ => mul_nonneg (ha.row0 x) (hf x o)
  have hq (x : X) (o : O) : 0 ≤ q x o :=
    div_nonneg (mul_nonneg (mul_nonneg (ha.row0 x) (hf x o)) (ha.col0 o)) (hz o)
  have hsum (o : O) : (∑ x, q x o) ≤ col a o := by
    dsimp only [q]
    rw [← sum_div, ← sum_mul, show ∑ x, row a x * f x o = z o from rfl]
    rcases (hz o).eq_or_lt with h | h
    · rw [← h, div_zero]
      exact ha.col0 o
    rw [mul_div_cancel_left₀ _ h.ne']
  rw [← sub_nonpos, info_cells, gain]
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_nonpos fun o _ => le_trans (b := ∑ x, (q x o - a x o)) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    rcases (ha x o).eq_or_lt with h | h
    · simpa only [← h, zero_mul, sub_zero] using hq x o
    have hr := h.trans_le (ha.cell_row x o)
    have hc := h.trans_le (ha.cell_col x o)
    have hm := hr.trans_le (ha.row_mass x)
    have hp := hs x o h
    have hzo : 0 < z o := (mul_pos hr hp).trans_le
      (single_le_sum (f := fun i => row a i * f i o)
        (fun i _ => mul_nonneg (ha.row0 i) (hf i o)) (mem_univ x))
    have hqo : 0 < q x o := div_pos (mul_pos (mul_pos hr hp) hc) hzo
    apply le_trans _ (log_charge h.le hqo.le (fun _ => hqo))
    change a x o * (log (f x o) - log (z o / mass a)) - _ ≤
      a x o * (log (row a x * f x o * col a o / z o) - _)
    rw [log_div hzo.ne' hm.ne', log_div (mul_pos (mul_pos hr hp) hc).ne' hzo.ne',
      log_mul (mul_pos hr hp).ne' hc.ne', log_mul hr.ne' hp.ne']
    exact le_of_eq (by ring)
  · rw [sum_sub_distrib]
    exact sub_nonpos.mpr (hsum o)

theorem info_nonneg (ha : Valid a) : 0 ≤ info a := by
  by_cases hm : mass a = 0
  · rw [ha.zero hm]
    simp [info, row, col, mass, pl]
  have h := gain_le_info ha (f := fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ _ => zero_lt_one)
  have hg (o : O) : mix a (fun _ _ => 1) o = 1 := by
    simp only [mix, mul_one]
    exact div_self hm
  simpa [gain, hg] using h

/-- Extra nonnegative marginal divergence in the re-centred upper bound. -/
def penalty (w : Table X O) (g : O → ℝ) :=
  ∑ o, col w o * (log (col w o) - log (mass w) - log (g o))

lemma gain_eq (hw : Valid w) (g : O → ℝ) :
    gain w (law w) g = info w + penalty w g := by
  rw [info_cells, penalty, ← sum_cols w (fun o => log (col w o) - log (mass w) - log (g o)),
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun o _ => ?_
  rcases (hw x o).eq_or_lt with h | h
  · simp only [← h, zero_mul, add_zero]
  rw [law, log_div h.ne' (h.trans_le (hw.cell_row x o)).ne']
  ring

lemma penalty_nonneg (hw : Valid w) {g : O → ℝ} (hg : ∀ o, 0 ≤ g o)
    (hsum : ∑ o, g o = 1) (hs : ∀ o, 0 < col w o → 0 < g o) :
    0 ≤ penalty w g := by
  have hc (o : O) : col w o ≤ mass w := by
    rw [← sum_col]
    exact single_le_sum (f := col w) (fun i _ => hw.col0 i) (mem_univ o)
  calc
    0 = ∑ o, (col w o - mass w * g o) := by
      rw [sum_sub_distrib, sum_col, ← mul_sum, hsum, mul_one, sub_self]
    _ ≤ penalty w g := by
      refine sum_le_sum fun o _ => ?_
      have hq := mul_nonneg hw.mass0 (hg o)
      rcases (hw.col0 o).eq_or_lt with h | h
      · simpa only [← h, zero_mul, zero_sub, neg_nonpos] using hq
      have hm := h.trans_le (hc o)
      have hh := log_charge h.le hq (fun _ => mul_pos hm (hs o h))
      rw [log_mul hm.ne' (hs o h).ne'] at hh
      linarith

end Information

section CapBound

variable {w a : Table X O} {t : Y → Table X O} {b : ℝ}

lemma mix_nonneg (ha : Valid a) (hw : Valid w) (o : O) :
    0 ≤ mix a (law w) o :=
  div_nonneg (sum_nonneg fun x _ => mul_nonneg (ha.row0 x) (hw.law0 x o)) ha.mass0

lemma mix_sum (ha : Valid a) (hsub : ∀ x o, a x o ≤ w x o) (hm : 0 < mass a) :
    ∑ o, mix a (law w) o = 1 := by
  unfold mix
  rw [← sum_div, sum_comm, div_eq_iff hm.ne', one_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  rcases (ha.row0 x).eq_or_lt with h | h
  · rw [← h, zero_mul]
  rw [law_sum (h.trans_le (row_mono hsub x)), mul_one]

/-- Even the row of a different slice is controlled by the same centre. -/
lemma cap_mix (ha : Valid a) (hsub : ∀ x o, a x o ≤ w x o) (hm : 0 < mass a)
    (hc : Cap w b) {x : X} (hx : 0 < row w x) (o : O) :
    law w x o ≤ b * mix a (law w) o := by
  rw [mix, ← mul_div_assoc, le_div_iff hm, mul_comm (law w x o)]
  unfold mass
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rcases (ha.row0 z).eq_or_lt with h | h
  · simp only [← h, zero_mul, mul_zero, le_refl]
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (hc x z hx (h.trans_le (row_mono hsub z)) o) h.le

lemma mix_penalty (ha : Valid a) (hw : Valid w) (hsub : ∀ x o, a x o ≤ w x o)
    (hm : 0 < mass a) (hb : 0 < b) (hc : Cap w b) :
    0 ≤ penalty w (mix a (law w)) := by
  apply penalty_nonneg hw (mix_nonneg ha hw) (mix_sum ha hsub hm)
  intro o ho
  by_contra! hn
  apply not_le.mpr ho
  refine sum_nonpos fun x _ => ?_
  by_contra! hx
  have hu := cap_mix ha hsub hm hc (hx.trans_le (hw.cell_row x o)) o
  exact (not_le.mpr (hw.law_pos hx)) (hu.trans (mul_nonpos_of_nonneg_of_nonpos hb.le hn))

lemma gain_le_rate {s : Table X O} (hs : Valid s) (hw : Valid w)
    (hle : ∀ x o, s x o ≤ w x o) (ha : Valid a) (hsub : ∀ x o, a x o ≤ w x o)
    (hm : 0 < mass a) (hb : 0 < b) (hc : Cap w b) :
    gain s (law w) (mix a (law w)) ≤ mass s * log b := by
  unfold gain mass row
  simp_rw [sum_mul]
  refine sum_le_sum fun x _ => sum_le_sum fun o _ => ?_
  rcases (hs x o).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  have hx := h.trans_le (hle x o)
  have hu := cap_mix ha hsub hm hc (hx.trans_le (hw.cell_row x o)) o
  have hp := hw.law_pos hx
  have hg := pos_of_mul_pos_right (hp.trans_le hu) hb.le
  have hl := log_le_log hp hu
  rw [log_mul hb.ne' hg.ne'] at hl
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hl) h.le

lemma gain_pool (t : Y → Table X O) (f : Table X O) (g : O → ℝ) :
    gain (pool t) f g = ∑ y, gain (t y) f g := by
  unfold gain pool
  simp_rw [sum_mul]
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]

/-- Use the whole table only if the predicted letter is impossible. -/
def reference (t : Y → Table X O) (y : Y) :=
  if mass (t y) = 0 then pool t else t y

def centre (t : Y → Table X O) (y : Y) :=
  mix (reference t y) (law (pool t))

lemma ref_props (ht : ∀ y, Valid (t y)) (y : Y) (hp : 0 < mass (pool t)) :
    Valid (reference t y) ∧ (∀ x o, reference t y x o ≤ pool t x o) ∧
      0 < mass (reference t y) := by
  unfold reference
  split
  · exact ⟨pool_valid ht, fun _ _ => le_rfl, hp⟩
  · exact ⟨ht y, le_pool ht y, (ht y).mass0.lt_of_ne (Ne.symm (by assumption))⟩

lemma predicted_gain (ht : ∀ y, Valid (t y)) (y : Y) :
    gain (t y) (law (pool t)) (centre t y) ≤ info (t y) := by
  unfold centre reference
  split
  · rename_i h
    rw [(ht y).zero h]
    simp [gain, info, row, col, mass, pl]
  exact gain_le_info (ht y) (pool_valid ht).law0
    (fun x o h => (pool_valid ht).law_pos (h.trans_le (le_pool ht y x o)))

/-- Retain both the marginal divergence and all nonpredicted slice informations.
No likelihood restriction on any t y appears. -/
theorem centred_bound (ht : ∀ y, Valid (t y)) (y : Y)
    (hb : 0 < b) (hc : Cap (pool t) b) :
    dropInfo t + penalty (pool t) (centre t y) +
      ((∑ z, info (t z)) - info (t y)) ≤
      (mass (pool t) - mass (t y)) * log b := by
  classical
  rcases (pool_valid ht).mass0.eq_or_lt with h | h
  · have hy := (ht y).zero (le_antisymm ((mass_mono (le_pool ht y)).trans h.ge)
      (ht y).mass0)
    unfold dropInfo
    rw [(pool_valid ht).zero h.symm, hy]
    simp [penalty, info, mass, row, col, pl]
  obtain ⟨ha, hle, hm⟩ := ref_props ht y h
  let G := fun z => gain (t z) (law (pool t)) (centre t y)
  have hrest : ∑ z ∈ univ.erase y, G z ≤
      ∑ z ∈ univ.erase y, mass (t z) * log b :=
    sum_le_sum fun z _ => gain_le_rate (ht z) (pool_valid ht) (le_pool ht z)
      ha hle hm hb hc
  have h1 : (∑ z ∈ univ.erase y, G z) + G y =
      info (pool t) + penalty (pool t) (centre t y) := by
    rw [sum_erase_add _ _ (mem_univ y)]
    dsimp only [G]
    rw [← gain_pool, gain_eq (pool_valid ht)]
  have h2 : (∑ z ∈ univ.erase y, mass (t z) * log b) + mass (t y) * log b =
      mass (pool t) * log b := by
    rw [sum_erase_add _ (fun z => mass (t z) * log b) (mem_univ y), ← sum_mul, mass_pool]
  have h3 : G y ≤ info (t y) := predicted_gain ht y
  unfold dropInfo
  linarith only [hrest, h1, h2, h3]

theorem drop_le_info (ht : ∀ y, Valid (t y)) : dropInfo t ≤ info (pool t) :=
  sub_le_self _ (sum_nonneg fun y _ => info_nonneg (ht y))

/-- Main local converse. With total mass one and b = exp ρ this is ρ times
the error probability of any public prediction. -/
theorem drop_le_error (ht : ∀ y, Valid (t y)) (y : Y)
    (hb : 0 < b) (hc : Cap (pool t) b) :
    dropInfo t ≤ (mass (pool t) - mass (t y)) * log b := by
  have hr := centred_bound ht y hb hc
  have hn : 0 ≤ (∑ z, info (t z)) - info (t y) :=
    sub_nonneg.mpr (single_le_sum (f := fun z => info (t z))
      (fun z _ => info_nonneg (ht z)) (mem_univ y))
  have hd : 0 ≤ penalty (pool t) (centre t y) := by
    rcases (pool_valid ht).mass0.eq_or_lt with h | h
    · rw [(pool_valid ht).zero h.symm]
      simp [penalty, col]
    obtain ⟨ha, hle, hm⟩ := ref_props ht y h
    exact mix_penalty ha (pool_valid ht) hle hm hb hc
  exact (le_add_of_nonneg_right hd).trans ((le_add_of_nonneg_right hn).trans hr)

end CapBound

section Remaining

/-- The future answer, with the current physical observation forgotten. -/
def before (t : Y → Table X O) (x : X) (y : Y) := row (t y) x

/-- The unnormalised child at observation o, still carrying all future answers. -/
def after (t : Y → Table X O) (o : O) (x : X) (y : Y) := t y x o

lemma info_before (t : Y → Table X O) :
    info (before t) = (∑ y, ∑ x, pl (row (t y) x)) -
      (∑ x, pl (row (pool t) x)) - (∑ y, pl (mass (t y))) + pl (mass (pool t)) := by
  have hr (x : X) : row (before t) x = row (pool t) x := (row_pool t x).symm
  have hm : mass (before t) = mass (pool t) := by simp only [mass, hr]
  rw [info, hm, sum_comm]
  simp_rw [hr]
  rfl

lemma info_after (t : Y → Table X O) :
    (∑ o, info (after t o)) = (∑ y, ∑ x, ∑ o, pl (t y x o)) -
      (∑ x, ∑ o, pl (pool t x o)) - (∑ y, ∑ o, pl (col (t y) o)) +
      ∑ o, pl (col (pool t) o) := by
  have hr (o : O) (x : X) : row (after t o) x = pool t x o := rfl
  have hc (o : O) (y : Y) : col (after t o) y = col (t y) o := rfl
  have hm (o : O) : mass (after t o) = col (pool t) o := rfl
  have h1 : (∑ o, ∑ x, ∑ y, pl (after t o x y)) = ∑ y, ∑ x, ∑ o, pl (t y x o) := by
    rw [sum_comm, sum_comm (f := fun y x => ∑ o, pl (t y x o))]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [info, hr, hc, hm, sum_add_distrib, sum_sub_distrib, h1]
  rw [sum_comm (f := fun o x => pl (pool t x o)),
    sum_comm (f := fun o y => pl (col (t y) o))]

/-- Signed chain rule, including null histories. -/
theorem remaining (t : Y → Table X O) :
    dropInfo t = info (before t) - ∑ o, info (after t o) := by
  rw [info_before, info_after]
  simp only [dropInfo, info, sum_add_distrib, sum_sub_distrib]
  ring

/-- Prefix accounting keeps the conditional information already spent. -/
theorem prefix_split (t : Y → Table X O) :
    info (pool t) + (∑ o, info (after t o)) = info (before t) + ∑ y, info (t y) := by
  have h := remaining t
  unfold dropInfo at h
  linarith

end Remaining

section Failure

/-- A single positive cell that differs from independence certifies strict MI. -/
theorem info_strict {w : Table X O} (hw : Valid w) (i : X) (j : O)
    (hp : 0 < w i j) (hd : row w i * col w j ≠ w i j * mass w) : 0 < info w := by
  have hm := (hp.trans_le (hw.cell_row i j)).trans_le (hw.row_mass i)
  let q (x : X) (o : O) := row w x * col w o / mass w
  have hq (x : X) (o : O) (h : 0 < w x o) : 0 < q x o :=
    div_pos (mul_pos (h.trans_le (hw.cell_row x o)) (h.trans_le (hw.cell_col x o))) hm
  have hn (x : X) (o : O) : 0 ≤ q x o :=
    div_nonneg (mul_nonneg (hw.row0 x) (hw.col0 o)) hm.le
  let d (x : X) (o : O) := w x o * (log (q x o) - log (w x o))
  have hle (x : X) (o : O) : d x o ≤ q x o - w x o :=
    log_charge (hw x o) (hn x o) (hq x o)
  have hlt : d i j < q i j - w i j := by
    have hne : q i j / w i j ≠ 1 := by
      intro he
      apply hd
      exact (div_eq_iff hm.ne').mp ((div_eq_one_iff_eq hp.ne').mp he)
    have hk := mul_lt_mul_of_pos_left
      (log_lt_sub_one_of_pos (div_pos (hq i j hp) hp) hne) hp
    rw [log_div (hq i j hp).ne' hp.ne', mul_sub _ (q i j / w i j),
      mul_div_cancel₀ _ hp.ne', mul_one] at hk
    exact hk
  have hs : (∑ x, ∑ o, d x o) < ∑ x, ∑ o, (q x o - w x o) :=
    sum_lt_sum (fun x _ => sum_le_sum fun o _ => hle x o)
      ⟨i, mem_univ i, sum_lt_sum (fun o _ => hle i o) ⟨j, mem_univ j, hlt⟩⟩
  have hzero (x : X) : ∑ o, (q x o - w x o) = 0 := by
    simp only [q, sum_sub_distrib, ← sum_div, ← mul_sum, sum_col,
      mul_div_cancel_right₀ _ hm.ne']
    exact sub_self _
  have he : (∑ x, ∑ o, d x o) = -info w := by
    rw [info_cells]
    simp_rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun o _ => ?_
    rcases (hw x o).eq_or_lt with h | h
    · simp only [d, ← h, zero_mul, neg_zero]
    have hr := h.trans_le (hw.cell_row x o)
    have hc := h.trans_le (hw.cell_col x o)
    dsimp only [d, q]
    rw [log_div (mul_pos hr hc).ne' hm.ne', log_mul hr.ne' hc.ne']
    ring
  simpa only [hzero, sum_const_zero, he, neg_lt_zero] using hs

namespace Boundary

/-- The prefix review's table. Columns are the rare trigger and its complement.
On a trigger the two answer probabilities are 27/32 and 5/32. -/
def trigger (y x o : Bool) : ℝ :=
  if o then (if y = x then 27 else 5) / 6400 else if y then 0 else 99 / 200

theorem trigger_valid (y : Bool) : Valid (trigger y) := by
  intro x o
  cases y <;> cases x <;> cases o <;> norm_num [trigger]

theorem trigger_stats : mass (pool trigger) = 1 ∧ mass (trigger false) = 199 / 200 ∧
    law (trigger false) false true / law (trigger false) true true = 9519 / 1775 := by
  norm_num [law, mass, row, pool, trigger, Fintype.sum_bool]

theorem trigger_cap : Cap (pool trigger) 3 ∧ ¬ Cap (trigger false) 3 := by
  constructor
  · intro x z _ _ o
    cases x <;> cases z <;> cases o <;> norm_num [law, row, pool, trigger, Fintype.sum_bool]
  · intro hc
    have hh := hc false true (by norm_num [row, trigger, Fintype.sum_bool])
      (by norm_num [row, trigger, Fintype.sum_bool]) true
    norm_num [law, row, trigger, Fintype.sum_bool] at hh

theorem trigger_negative : dropInfo trigger < 0 := by
  have h0 : info (pool trigger) = 0 := by
    rw [info_ratio (pool_valid trigger_valid)]
    norm_num [mass, row, col, pool, trigger, Fintype.sum_bool]
  have h1 := info_strict (trigger_valid false) false true
    (by norm_num [trigger]) (by norm_num [mass, row, col, trigger, Fintype.sum_bool])
  rw [dropInfo, h0, Fintype.sum_bool]
  exact sub_neg.mpr (add_pos_of_nonneg_of_pos (info_nonneg (trigger_valid true)) h1)

/-- At unit cap the call cannot reduce remaining information. -/
theorem unit_cap {t : Y → Table X O} (ht : ∀ y, Valid (t y)) (y : Y)
    (hc : Cap (pool t) 1) : dropInfo t ≤ 0 := by
  simpa using drop_le_error ht y zero_lt_one hc

theorem known_answer (w : Table X O) : dropInfo (fun _ : Unit => w) = 0 := by
  have hp : pool (fun _ : Unit => w) = w := by funext x o; simp [pool]
  simp [dropInfo, hp]

end Boundary
end Failure

namespace Sharp

/- Split off e units from one cell of a binary physical channel. Bounds on
the four changes of p log p certify sharpness without differentiating a limit. -/

def channel (b r : ℝ) (x o : Bool) : ℝ :=
  (if x then r else 1 - r) * (if x = o then b else 1) / (b + 1)

def atom (e : ℝ) (x o : Bool) : ℝ := if x && o then e else 0

def splitTable (b r e : ℝ) (y : Bool) : Table Bool Bool :=
  if y then atom e else fun x o => channel b r x o - atom e x o

variable {b r e : ℝ}

lemma combine (b r e : ℝ) : pool (splitTable b r e) = channel b r := by
  funext x o
  simp [pool, splitTable, Fintype.sum_bool]

lemma chan_row (hb : 1 < b) (r : ℝ) (x : Bool) :
    row (channel b r) x = if x then r else 1 - r := by
  have h : b + 1 ≠ 0 := by linarith
  cases x <;> simp [channel, row, Fintype.sum_bool] <;> field_simp <;> ring

lemma chan_mass (hb : 1 < b) (r : ℝ) : mass (channel b r) = 1 := by
  simp [mass, Fintype.sum_bool, chan_row hb]

lemma chan_col (b r : ℝ) : col (channel b r) true = (1 + (b - 1) * r) / (b + 1) := by
  simp only [col, Fintype.sum_bool, channel, if_true, Bool.false_eq_true, if_false]
  ring

lemma chan_cap (hb : 1 < b) (hr : 0 < r) (hr' : r < 1) : Cap (channel b r) b := by
  have h : 0 < b + 1 := by linarith
  have hu : 0 < 1 - r := by linarith
  have hl (x o : Bool) : law (channel b r) x o = (if x = o then b else 1) / (b+1) := by
    rw [law, chan_row hb, channel, mul_div_assoc]
    have hn : (if x then r else 1 - r) ≠ 0 := by split <;> positivity
    rw [mul_div_cancel_left₀ _ hn]
  intro x z _ _ o
  rw [hl, hl, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ h.le
  split <;> split <;> nlinarith

lemma split_valid (hb : 1 < b) (hr : 0 < r) (hr' : r < 1)
    (he : 0 < e) (he' : e < r * b / (b + 1)) : ∀ y, Valid (splitTable b r e y) := by
  have hu : 0 < 1 - r := by linarith
  intro y x o
  cases y <;> cases x <;> cases o <;>
    simp [splitTable, channel, atom] <;> first | positivity | linarith

lemma split_mass (hb : 1 < b) (r e : ℝ) : mass (splitTable b r e false) = 1 - e := by
  have h := mass_pool (splitTable b r e)
  rw [combine, chan_mass hb, Fintype.sum_bool] at h
  have ht : mass (splitTable b r e true) = e := by
    simp [mass, row, splitTable, atom, Fintype.sum_bool]
  linarith

lemma split_drop (hb : 1 < b) (r e : ℝ) :
    dropInfo (splitTable b r e) =
    (pl (r * b / (b + 1)) - pl (r * b / (b + 1) - e)) -
    (pl r - pl (r - e)) -
    (pl ((1 + (b - 1) * r) / (b + 1)) - pl ((1 + (b - 1) * r) / (b + 1) - e)) +
    (pl 1 - pl (1 - e)) := by
  let w := channel b r
  let t := splitTable b r e
  have hi : info (t true) = 0 := by
    simp [info, t, mass, col, row, splitTable, atom, Fintype.sum_bool, pl]
  have hr (x : Bool) : row (t false) x = row w x - (if x then e else 0) := by
    cases x <;> simp [t, w, row, splitTable, atom, Fintype.sum_bool]
  have hc (o : Bool) : col (t false) o = col w o - (if o then e else 0) := by
    cases o <;> simp [t, w, col, splitTable, atom, Fintype.sum_bool]
  rw [dropInfo, combine, Fintype.sum_bool, hi, zero_add, info, info,
    chan_mass hb, split_mass hb]
  simp only [Fintype.sum_bool, hr, hc, if_true, Bool.false_eq_true, if_false, sub_zero]
  simp only [w, chan_row hb, chan_col, if_true, Bool.false_eq_true, if_false]
  simp [splitTable, atom, channel]
  ring

lemma pl_lower {p : ℝ} (hp : 0 < p) (hq : 0 < p-e) :
    e * (log (p-e) + 1) ≤ pl p - pl (p-e) := by
  unfold pl
  linarith only [log_charge hp.le hq.le (fun _ => hq)]

lemma pl_upper {p : ℝ} (hp : 0 < p) (hq : 0 < p-e) :
    pl p - pl (p-e) ≤ e * (log p + 1) := by
  unfold pl
  linarith only [log_charge hq.le hp.le (fun _ => hp)]

lemma split_lower (hb : 1 < b) (hr : 0 < r) (hr' : r < 1)
    (he : 0 < e) (hp : e < r * b / (b + 1)) (c : ℝ)
    (h : exp c * (1 + (b - 1) * r) < (b - r) * (1 - e))
    (heq : e = r * r / (b + 1)) : e * c < dropInfo (splitTable b r e) := by
  let p := r * b / (b + 1)
  let m := (1 + (b - 1) * r) / (b + 1)
  have hd : 0 < b + 1 := by linarith
  have hp' : p < r := by
    apply (div_lt_iff hd).mpr
    linarith
  have hm : p < m := by
    exact div_lt_div_of_pos_right (by linarith) hd
  have hpr : 0 < p - e := sub_pos.mpr hp
  have hu : 0 < 1 - e := sub_pos.mpr (hp.trans (hp'.trans hr'))
  have hm' : 0 < m := (he.trans hp).trans hm
  have hl : exp c < (p-e) * (1-e) / (r * m) := by
    rw [lt_div_iff (mul_pos hr hm')]
    calc
      _ = (exp c * (1 + (b - 1) * r)) * (r / (b+1)) := by dsimp only [m]; ring
      _ < (b - r) * (1 - e) * (r / (b+1)) :=
        mul_lt_mul_of_pos_right h (div_pos hr hd)
      _ = _ := by rw [heq]; dsimp only [p]; ring
  have hk := log_lt_log (exp_pos c) hl
  rw [log_exp, log_div (mul_pos hpr hu).ne' (mul_pos hr hm').ne',
    log_mul hpr.ne' hu.ne', log_mul hr.ne' hm'.ne'] at hk
  rw [split_drop hb]
  change e * c < (pl p - pl (p-e)) - (pl r - pl (r-e)) - (pl m - pl (m-e)) +
    (pl 1 - pl (1-e))
  linarith only [mul_lt_mul_of_pos_left hk he, pl_lower (he.trans hp) hpr,
    pl_upper hr (sub_pos.mpr (hp.trans hp')), pl_upper hm' (sub_pos.mpr (hp.trans hm)),
    pl_lower zero_lt_one hu]

/-- No smaller linear coefficient works, even with two inputs, two physical
outcomes, two answers, and an arbitrarily small positive prediction error. -/
theorem optimal (hb : 1 < b) {c δ : ℝ} (hc : c < log b) (hδ : 0 < δ) :
    ∃ t : Bool → Table Bool Bool, (∀ y, Valid (t y)) ∧ mass (pool t) = 1 ∧
      Cap (pool t) b ∧ 0 < 1 - mass (t false) ∧ 1 - mass (t false) < δ ∧
      (1 - mass (t false)) * c < dropInfo t := by
  have hb0 : 0 < b := by linarith
  have hd : 0 < b + 1 := by linarith
  have hq : exp c < b := by
    simpa only [exp_log hb0] using exp_lt_exp.mpr hc
  let k := 1 + b + exp c * (b - 1)
  have hk : 0 < k := add_pos (add_pos zero_lt_one hb0) (mul_pos (exp_pos c) (sub_pos.mpr hb))
  obtain ⟨r, hr, h⟩ := exists_between
    (lt_min zero_lt_one (lt_min hδ (div_pos (sub_pos.mpr hq) hk)))
  obtain ⟨hr1, hrδ, hrk⟩ := (lt_min_iff.mp h).imp_right lt_min_iff.mp
  let e := r * r / (b+1)
  have he : 0 < e := div_pos (mul_pos hr hr) hd
  have her : e < r := by
    apply (div_lt_iff hd).mpr
    exact mul_lt_mul_of_pos_left (by linarith) hr
  have hep : e < r * b / (b+1) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hr1.trans hb) hr) hd
  have hsmall := (lt_div_iff hk).mp hrk
  dsimp only [k] at hsmall
  have hl : exp c * (1 + (b - 1) * r) < (b - r) * (1 - e) := by
    linarith only [hsmall, mul_pos hr he, mul_lt_mul_of_pos_left her hb0]
  refine ⟨splitTable b r e, split_valid hb hr hr1 he hep,
    by rw [combine, chan_mass hb], by rw [combine]; exact chan_cap hb hr hr1, ?_⟩
  rw [split_mass hb, sub_sub_cancel]
  exact ⟨he, her.trans hrδ, split_lower hb hr hr1 he hep c hl rfl⟩

end Sharp

namespace Feedback

/- A common construction for the two clipping rules. The upper branch is
h minus A times negative binary entropy, with its tangent removed at t.
The earlier rule has A = 0. -/

def raw (p : ℝ) := p * (log p - log (1-p))
def ent (p : ℝ) := p * log p + (1-p) * log (1-p)
def curve (k a p : ℝ) := k * raw p - a * ent p
def slope (k a p : ℝ) := (k-a) * (log p - log (1-p)) + k / (1-p)
def phi (a t p : ℝ) :=
  if t < p then curve 1 a p - curve 1 a t - slope 1 a t * (p-t) else 0

def Interior (p : ℝ) : Prop := 0 < p ∧ p < 1

lemma curve_deriv (k a : ℝ) {p : ℝ} (hp : Interior p) :
    HasDerivAt (curve k a) (slope k a p) p := by
  have hx := hasDerivAt_id' p
  have hq := hx.const_sub 1
  have hl := hx.log hp.1.ne'
  have hr := hq.log (sub_pos.mpr hp.2).ne'
  have h := ((hx.mul (hl.sub hr)).const_mul k).sub
    (((hx.mul hl).add (hq.mul hr)).const_mul a)
  convert h using 1
  dsimp [slope]
  have h1 := hp.1.ne'
  have h2 := (sub_pos.mpr hp.2).ne'
  field_simp
  ring

lemma slope_deriv (k a : ℝ) {p : ℝ} (hp : Interior p) :
    HasDerivAt (slope k a) ((k - a*(1-p)) / (p*(1-p)^2)) p := by
  have hx := hasDerivAt_id' p
  have hq := hx.const_sub 1
  have h1 := hp.1.ne'
  have h2 := (sub_pos.mpr hp.2).ne'
  have h := (((hx.log h1).sub (hq.log h2)).const_mul (k-a)).add
    ((hasDerivAt_const p k).div hq h2)
  convert h using 1
  dsimp
  field_simp
  ring

/-- The mean value theorem twice, on a closed interval inside (0,1). -/
lemma secant {k a u v : ℝ} (hu : Interior u) (hv : Interior v)
    (huv : u ≤ v) (hc : ∀ p ∈ Set.Icc u v, 0 ≤ k-a*(1-p)) :
    slope k a u * (v-u) ≤ curve k a v - curve k a u ∧
    curve k a v - curve k a u ≤ slope k a v * (v-u) := by
  have hi (p : ℝ) (hp : p ∈ Set.Icc u v) : Interior p :=
    ⟨hu.1.trans_le hp.1, hp.2.trans_lt hv.2⟩
  have mono : MonotoneOn (slope k a) (Set.Icc u v) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with h | h
    · rw [h]
    have hsub (z : ℝ) (hz : z ∈ Set.Icc x y) : z ∈ Set.Icc u v :=
      ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    obtain ⟨z, hz, hd⟩ := exists_hasDerivAt_eq_slope (slope k a)
      (fun p => (k-a*(1-p))/(p*(1-p)^2)) h
      (fun p hp => (slope_deriv k a (hi p (hsub p hp))).continuousAt.continuousWithinAt)
      (fun p hp => slope_deriv k a (hi p (hsub p (Set.Ioo_subset_Icc_self hp))))
    have hz' := hsub z (Set.Ioo_subset_Icc_self hz)
    have hn := div_nonneg (hc z hz') (mul_nonneg (hi z hz').1.le (sq_nonneg (1-z)))
    rw [hd] at hn
    exact sub_nonneg.mp ((le_div_iff (sub_pos.mpr h)).mp hn |>.trans' (by simp))
  rcases huv.eq_or_lt with h | h
  · simp [h]
  obtain ⟨p, hp, hd⟩ := exists_hasDerivAt_eq_slope (curve k a) (slope k a) h
    (fun p hp => (curve_deriv k a (hi p hp)).continuousAt.continuousWithinAt)
    (fun p hp => curve_deriv k a (hi p (Set.Ioo_subset_Icc_self hp)))
  have hp' := Set.Ioo_subset_Icc_self hp
  have hl := mono (Set.left_mem_Icc.mpr h.le) hp' hp.1.le
  have hr := mono hp' (Set.right_mem_Icc.mpr h.le) hp.2.le
  rw [hd] at hl hr
  exact ⟨(le_div_iff (sub_pos.mpr h)).mp hl, (div_le_iff (sub_pos.mpr h)).mp hr⟩

/-- The comparison is valid even when the update crosses the clipping point. -/
def tilt (k a t p : ℝ) :=
  if t < p then slope (k-1) (-a) p + slope 1 a t else slope k 0 p

lemma compare {k a t u v L : ℝ} (hu : Interior u) (hv : Interior v) (ht : Interior t)
    (hlu : L ≤ 1-u) (hlv : L ≤ 1-v)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hka : 1-k ≤ a*L) :
    phi a t v - phi a t u ≤ k * (raw v - raw u) - tilt k a t u * (v-u) := by
  have low {x y : ℝ} (hx : Interior x) (hy : Interior y) (hxy : x ≤ y) :=
    secant (k := k) (a := 0) hx hy hxy (fun _ _ => by simpa using hk)
  have high {x y : ℝ} (hx : Interior x) (hy : Interior y) (hxy : x ≤ y)
      (hly : L ≤ 1-y) :=
    secant (k := k-1) (a := -a) hx hy hxy (fun p hp => by
      linarith only [hka, mul_le_mul_of_nonneg_left
        (hly.trans (sub_le_sub_left hp.2 1)) ha])
  have join : slope (k-1) (-a) t + slope 1 a t = slope k 0 t := by
    unfold slope
    ring
  unfold phi tilt
  by_cases h1 : t < u <;> by_cases h2 : t < v <;>
    simp only [h1, h2, if_true, if_false]
  · rcases le_total u v with h | h
    · have hg := (high hu hv h hlv).1
      unfold curve at *
      linarith only [hg]
    · have hg := (high hv hu h hlu).2
      unfold curve at *
      linarith only [hg]
  · have hg := high ht hu h1.le hlu
    have hf := (low hv ht (le_of_not_gt h2)).2
    have hs : slope (k-1) (-a) t ≤ slope (k-1) (-a) u :=
      le_of_mul_le_mul_right (hg.1.trans hg.2) (sub_pos.mpr h1)
    have hh := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (le_of_not_gt h2))
    rw [← join] at hf
    unfold curve at hg hf ⊢
    linarith only [hg.2, hf, hh]
  · have hg := (high ht hv h2.le hlv).1
    have hf := low hu ht (le_of_not_gt h1)
    have hs : slope k 0 u ≤ slope k 0 t := by
      rcases (le_of_not_gt h1).eq_or_lt with he | he
      · rw [he]
      exact le_of_mul_le_mul_right (hf.1.trans hf.2) (sub_pos.mpr he)
    rw [← join] at hs
    have hh := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h2.le)
    unfold curve at hg hf ⊢
    linarith only [hg, hf.1, hh]
  · rcases le_total u v with h | h
    · have hg := (low hu hv h).1
      unfold curve at hg
      linarith only [hg]
    · have hg := (low hv hu h).2
      unfold curve at hg
      linarith only [hg]



def J (b : ℝ) := (b - 1) / (b + 1) * log b
def coef (b : ℝ) := 2 * b * log b / (b^2 - 1)

lemma J_nonneg {b : ℝ} (hb : 1 < b) : 0 ≤ J b :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hb.le) (by linarith)) (log_nonneg hb.le)

lemma chord {b r : ℝ} (hb : 1 < b) (hr : b⁻¹ ≤ r) (hr' : r ≤ b) :
    r * log r ≤ J b * r + coef b * (r-1) := by
  have hp : 0 < b := by linarith
  have hd : 0 < b - b⁻¹ :=
    sub_pos.mpr (by rw [inv_eq_one_div, div_lt_iff hp]; nlinarith)
  let s := (r - b⁻¹) / (b - b⁻¹)
  let t := 1 - s
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hr) hd.le
  have ht : 0 ≤ t := sub_nonneg.mpr
    ((div_le_iff hd).mpr (by linarith))
  have hst : s + t = 1 := by dsimp only [t]; ring
  have hm : s * b + t * b⁻¹ = r := by
    have hh : s * (b - b⁻¹) = r - b⁻¹ := div_mul_cancel₀ _ hd.ne'
    dsimp only [t]
    linarith
  have h := convexOn_mul_log.2 (show b ∈ Set.Ici (0 : ℝ) from hp.le)
    (show b⁻¹ ∈ Set.Ici (0 : ℝ) from (inv_pos.mpr hp).le) hs ht hst
  simp only [smul_eq_mul, hm] at h
  have h1 : b + 1 ≠ 0 := by linarith
  have h2 : b^2 - 1 ≠ 0 := by nlinarith
  have hu : b * log b = J b * b + coef b * (b-1) := by
    unfold J coef
    field_simp
    ring
  have hl : b⁻¹ * log b⁻¹ = J b * b⁻¹ + coef b * (b⁻¹-1) := by
    rw [log_inv]
    unfold J coef
    field_simp
    ring
  rw [hu, hl] at h
  apply h.trans
  rw [← hm]
  dsimp only [t]
  exact le_of_eq (by ring)

lemma chord_mass {b u v : ℝ} (hb : 1 < b) (hu : 0 < u) (hv : 0 < v)
    (hl : v ≤ b*u) (hr : u ≤ b*v) :
    u * (log u - log v) ≤ J b * u + coef b * (u-v) := by
  have hp : 0 < b := by linarith
  have h := chord hb (r := u/v)
    (by rw [inv_eq_one_div, div_le_div_iff hp hv, one_mul, mul_comm]; exact hl)
    ((div_le_iff hv).mpr hr)
  rw [log_div hu.ne' hv.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hv.le
  rw [mul_right_comm (u/v), div_mul_cancel₀ _ hv.ne', add_mul, mul_assoc,
    div_mul_cancel₀ _ hv.ne', mul_assoc, sub_mul, div_mul_cancel₀ _ hv.ne', one_mul] at hh
  exact hh

/-- The sharp two-sided chord after updating from u to v.
The coefficient of (v-u) vanishes on averaging. -/
lemma raw_step {b u v : ℝ} (hb : 1 < b) (hu : Interior u) (hv : Interior v)
    (hl : (1-v)/(1-u) ≤ b*(v/u)) (hr : v/u ≤ b*((1-v)/(1-u))) :
    raw v - raw u ≤ J b * v + (coef b / (1-u) + log u - log (1-u)) * (v-u) := by
  have hu' := sub_pos.mpr hu.2
  have hv' := sub_pos.mpr hv.2
  have h := chord_mass hb (div_pos hv.1 hu.1) (div_pos hv' hu') hl hr
  rw [log_div hv.1.ne' hu.1.ne', log_div hv'.ne' hu'.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hu.1.le
  rw [← mul_assoc, mul_div_cancel₀ _ hu.1.ne', mul_add, mul_left_comm u (J b),
    mul_div_cancel₀ _ hu.1.ne', mul_left_comm u (coef b), mul_sub u (v/u),
    mul_div_cancel₀ _ hu.1.ne'] at hh
  have he : coef b * (v - u * ((1-v)/(1-u))) = coef b / (1-u) * (v-u) := by
    have hid : v - u * ((1-v)/(1-u)) = (v-u)/(1-u) := by
      field_simp
      ring
    rw [hid]
    ring
  rw [he] at hh
  unfold raw
  linarith only [hh]

section Projection

variable {w : Table X O} {b : ℝ}

def part (w : Table X O) (S : X → Prop) [DecidablePred S] (x : X) (o : O) :=
  if S x then w x o else 0

def post (w : Table X O) (S : X → Prop) [DecidablePred S] (o : O) :=
  col (part w S) o / col w o

variable (S T : X → Prop) [DecidablePred S] [DecidablePred T]

lemma part_valid (hw : Valid w) : Valid (part w S) := by
  intro x o
  unfold part
  split
  · exact hw x o
  · exact le_rfl

lemma part_le (hw : Valid w) (x : X) (o : O) : part w S x o ≤ w x o := by
  unfold part
  split
  · exact le_rfl
  · exact hw x o

lemma row_part (w : Table X O) (x : X) :
    row (part w S) x = if S x then row w x else 0 := by
  by_cases h : S x <;> simp [row, part, h]

lemma mass_compl (w : Table X O) :
    mass (part w (fun x => ¬ S x)) = mass w - mass (part w S) := by
  unfold mass
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : S x <;> simp [row_part, h]

lemma col_compl (w : Table X O) (o : O) :
    col (part w (fun x => ¬ S x)) o = col w o - col (part w S) o := by
  unfold col
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : S x <;> simp [part, h]

lemma post_compl {o : O} (ho : 0 < col w o) :
    post w (fun x => ¬ S x) o = 1 - post w S o := by
  rw [post, col_compl, sub_div, div_self ho.ne', post]

lemma post_mean (hw : Valid w) :
    ∑ o, col w o * post w S o = mass (part w S) := by
  rw [← sum_col]
  refine sum_congr rfl fun o _ => ?_
  rcases (hw.col0 o).eq_or_lt with h | h
  · have hl : col (part w S) o ≤ col w o := sum_le_sum fun x _ => part_le S hw x o
    rw [← h, zero_mul]
    exact le_antisymm (part_valid S hw |>.col0 o) (hl.trans h.ge)
  rw [post, mul_div_cancel₀ _ h.ne']

lemma mix_part (hw : Valid w) (o : O) :
    (∑ x, row (part w S) x * law w x o) = col (part w S) o := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hs : S x
  · simp only [row_part, hs, if_true, part, law]
    rcases (hw.row0 x).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact le_antisymm (hw x o) ((hw.cell_row x o).trans h.ge)
    rw [mul_div_cancel₀ _ h.ne']
  simp [row_part, part, hs]

lemma project_cap (hw : Valid w) (hc : Cap w b) (hs : 0 < mass (part w S))
    (ht : 0 < mass (part w T)) (o : O) :
    col (part w S) o / mass (part w S) ≤ b * (col (part w T) o / mass (part w T)) := by
  rw [← mix_part S hw, ← mix_part T hw, div_le_iff hs, mul_comm _ (mass _)]
  change _ ≤ mass (part w S) * (b * mix (part w T) (law w) o)
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rcases ((part_valid S hw).row0 x).eq_or_lt with h | h
  · simp only [← h, zero_mul, le_refl]
  exact mul_le_mul_of_nonneg_left
    (cap_mix (part_valid T hw) (part_le T hw) ht hc
      (h.trans_le (row_mono (part_le S hw) x)) o) h.le

lemma post_floor (hw : Valid w) (hn : mass w = 1) (hc : Cap w b) (hb : 1 < b)
    (hs : 0 < mass (part w S)) {o : O} (ho : 0 < col w o) :
    mass (part w S) / b ≤ post w S o := by
  have he : part w (fun _ => True) = w := by funext x z; simp [part]
  have h := project_cap (fun _ => True) S hw hc (by rw [he, hn]; exact zero_lt_one) hs o
  rw [he, hn, div_one, ← mul_div_assoc, le_div_iff hs] at h
  rw [post, div_le_div_iff (by linarith : 0 < b) ho, mul_comm _ (col w o),
    mul_comm _ b]
  exact h

lemma post_ratio (hw : Valid w) (hc : Cap w b) (hs : 0 < mass (part w S))
    (ht : 0 < mass (part w T)) {o : O} (ho : 0 < col w o) :
    post w S o / mass (part w S) ≤ b * (post w T o / mass (part w T)) := by
  have h := div_le_div_of_nonneg_right (project_cap S T hw hc hs ht o) ho.le
  rw [post, post, div_right_comm, div_right_comm (col (part w T) o), ← mul_div_assoc]
  exact h

/-- A proxy is a fixed function of the input at this history. Its posterior
odds are bounded using the pooled physical channel only. -/
lemma proxy_update (hw : Valid w) (hn : mass w = 1) (hc : Cap w b) (hb : 1 < b)
    (hp : Interior (mass (part w S))) {o : O} (ho : 0 < col w o) :
    let u := mass (part w S)
    let v := post w S o
    Interior v ∧ (1-u)/b ≤ 1-v ∧
      (1-v)/(1-u) ≤ b*(v/u) ∧ v/u ≤ b*((1-v)/(1-u)) := by
  have hq : 0 < mass (part w (fun x => ¬ S x)) := by
    rw [mass_compl, hn]
    exact sub_pos.mpr hp.2
  have hl := post_floor S hw hn hc hb hp.1 ho
  have hr := post_floor (fun x => ¬ S x) hw hn hc hb hq ho
  have h1 := post_ratio (fun x => ¬ S x) S hw hc hq hp.1 ho
  have h2 := post_ratio S (fun x => ¬ S x) hw hc hp.1 hq ho
  rw [mass_compl, hn, post_compl S ho] at hr h1 h2
  have hb0 : 0 < b := by linarith
  exact ⟨⟨(div_pos hp.1 hb0).trans_le hl,
    sub_pos.mp ((div_pos (sub_pos.mpr hp.2) hb0).trans_le hr)⟩, hr, h1, h2⟩

end Projection

section Capacity

def factor (b : ℝ) := b * log b / (b-1)
def capacity (b : ℝ) := factor b - 1 - log (factor b)

lemma column_chord {b r : ℝ} (hb : 1 < b) (hl : 1 ≤ r) (hu : r ≤ b) :
    r * log r ≤ factor b * (r-1) := by
  let s := (r-1)/(b-1)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb.le)
  have ht : 0 ≤ 1-s := sub_nonneg.mpr
    ((div_le_iff (sub_pos.mpr hb)).mpr (by linarith))
  have hm : s*b + (1-s)*1 = r := by
    have he : s*(b-1) = r-1 := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
    linarith
  have h := convexOn_mul_log.2 (show b ∈ Set.Ici (0 : ℝ) from by change 0 ≤ b; linarith)
    (show (1 : ℝ) ∈ Set.Ici 0 from (zero_le_one : (0 : ℝ) ≤ 1)) hs ht (by ring)
  simp only [smul_eq_mul, hm, log_one, mul_zero, add_zero] at h
  apply h.trans
  dsimp only [s, factor]
  exact le_of_eq (by ring)

lemma capacity_column {w : Table X O} {b : ℝ} (hw : Valid w) (hn : mass w = 1)
    (hb : 1 < b) (hc : Cap w b) (o : O) :
    (∑ x, w x o * (log (law w x o) - log (col w o))) ≤ col w o * capacity b := by
  classical
  rcases (hw.col0 o).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact sum_nonpos fun x _ => by
      have he := le_antisymm ((hw.cell_col x o).trans h.ge) (hw x o)
      rw [he, zero_mul]
  have hx : ∃ x, 0 < w x o := by
    by_contra! h0
    exact not_le.mpr h (sum_nonpos fun x _ => h0 x)
  obtain ⟨i, hi⟩ := hx
  let S := univ.filter (fun x => 0 < row w x)
  have hs : S.Nonempty :=
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi.trans_le (hw.cell_row i o)⟩⟩
  obtain ⟨z, hz, hmin⟩ := exists_min_image S (fun x => law w x o) hs
  have hz' := (mem_filter.mp hz).2
  let v := law w z o
  have hb0 : 0 < b := by linarith
  have hv : 0 < v := pos_of_mul_pos_right ((hw.law_pos hi).trans_le
    (hc i z (hi.trans_le (hw.cell_row i o)) hz' o)) hb0.le
  have he (x : X) : w x o * (log (law w x o) - log (col w o)) ≤
      factor b * (w x o - row w x * v) + w x o * (log v - log (col w o)) := by
    rcases (hw.row0 x).eq_or_lt with hx | hx
    · have hx' := le_antisymm ((hw.cell_row x o).trans hx.ge) (hw x o)
      simp [← hx, hx']
    have hl : v ≤ law w x o := hmin x (mem_filter.mpr ⟨mem_univ _, hx⟩)
    have hu : law w x o ≤ b*v := hc x z hx hz' o
    have hh := column_chord hb ((one_le_div hv).mpr hl) ((div_le_iff hv).mpr hu)
    rw [log_div (hv.trans_le hl).ne' hv.ne'] at hh
    have ht := mul_le_mul_of_nonneg_right hh hv.le
    rw [mul_right_comm (law w x o/v), div_mul_cancel₀ _ hv.ne', mul_assoc,
      sub_mul, div_mul_cancel₀ _ hv.ne', one_mul] at ht
    have hk := mul_le_mul_of_nonneg_left ht hx.le
    have hcell : row w x * law w x o = w x o := mul_div_cancel₀ _ hx.ne'
    rw [← mul_assoc, hcell, mul_left_comm _ (factor b), mul_sub (row w x), hcell] at hk
    linarith only [hk]
  apply (sum_le_sum (fun x _ => he x)).trans
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, ← sum_mul]
  change factor b * (col w o - mass w * v) + col w o * _ ≤ _
  rw [hn, one_mul]
  have hf : 0 < factor b := div_pos (mul_pos hb0 (log_pos hb)) (sub_pos.mpr hb)
  have hh := log_le_sub_one_of_pos (div_pos (mul_pos hf hv) h)
  rw [log_div (mul_pos hf hv).ne' h.ne', log_mul hf.ne' hv.ne'] at hh
  have hg := mul_le_mul_of_nonneg_left hh h.le
  rw [mul_sub _ (_ / col w o), mul_div_cancel₀ _ h.ne'] at hg
  unfold capacity
  linarith only [hg]

theorem info_capacity {w : Table X O} {b : ℝ} (hw : Valid w) (hn : mass w = 1)
    (hb : 1 < b) (hc : Cap w b) : info w ≤ capacity b := by
  have he : penalty w (col w) = 0 := by simp [penalty, hn]
  have h := gain_eq hw (col w)
  rw [he, add_zero, gain, sum_comm] at h
  rw [← h]
  apply (sum_le_sum fun o _ => capacity_column hw hn hb hc o).trans
  rw [← sum_mul, sum_col, hn, one_mul]

end Capacity

section Drift

variable {w : Table X O} {b a t k : ℝ}

def delta (w : Table X O) (S : X → Prop) [DecidablePred S] (a t : ℝ) :=
  (∑ o, col w o * phi a t (post w S o)) - phi a t (mass (part w S))

/-- The comparison tangent and the affine chord both integrate out. -/
lemma drift_one (S : X → Prop) [DecidablePred S]
    (hw : Valid w) (hn : mass w = 1) (hb : 1 < b) (hc : Cap w b)
    (hp : Interior (mass (part w S))) (ht : Interior t) (ha : 0 ≤ a)
    (hk : 0 ≤ k) (hka : 1-k ≤ a*((1-mass (part w S))/b)) :
    delta w S a t ≤ k * J b := by
  let u := mass (part w S)
  let d := k * (coef b / (1-u) + log u - log (1-u)) - tilt k a t u
  have hlu : (1-u)/b ≤ 1-u := by
    rw [div_le_iff (by linarith : 0 < b)]
    exact le_mul_of_one_le_right (sub_nonneg.mpr hp.2.le) hb.le
  have step (o : O) : col w o * phi a t (post w S o) ≤
      col w o * phi a t u + (k*J b) * (col w o * post w S o) +
      d * (col w o * post w S o - col w o * u) := by
    rcases (hw.col0 o).eq_or_lt with ho | ho
    · simp [← ho]
    obtain ⟨hv, hlv, hl, hr⟩ := proxy_update S hw hn hc hb hp ho
    have h1 := compare hp hv ht hlu hlv ha hk hka
    have h2 := mul_le_mul_of_nonneg_left (raw_step hb hp hv hl hr) hk
    have h : phi a t (post w S o) ≤
        phi a t u + k*J b * post w S o + d*(post w S o-u) := by
      dsimp only [d, u]
      linarith only [h1, h2]
    exact (mul_le_mul_of_nonneg_left h ho.le).trans (le_of_eq (by ring))
  have hsum := sum_le_sum (s := univ) fun o _ => step o
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum,
    sum_sub_distrib, ← sum_mul, post_mean S hw, sum_col, hn, one_mul, one_mul] at hsum
  change _ ≤ phi a t u + k * J b * u + d * (u-u) at hsum
  rw [sub_self, mul_zero, add_zero] at hsum
  have hle := mul_le_of_le_one_right (mul_nonneg hk (J_nonneg hb)) hp.2.le
  unfold delta
  dsimp only [u] at hsum
  linarith only [hsum, hle]

lemma inactive (S : X → Prop) [DecidablePred S]
    (hw : Valid w) (hn : mass w = 1) (hb : 1 < b) (hc : Cap w b) (ht : Interior t)
    (h : b*(1-t) < 1-mass (part w S)) : delta w S a t = 0 := by
  have hl := le_mul_of_one_le_left (sub_nonneg.mpr ht.2.le) hb.le
  have hp : ¬ t < mass (part w S) := by linarith
  have hq : 0 < mass (part w (fun x => ¬ S x)) := by
    rw [mass_compl, hn]
    linarith [ht.2]
  have he (o : O) : col w o * phi a t (post w S o) = 0 := by
    rcases (hw.col0 o).eq_or_lt with ho | ho
    · rw [← ho, zero_mul]
    have hh := post_floor (fun x => ¬ S x) hw hn hc hb hq ho
    rw [mass_compl, hn, post_compl S ho, div_le_iff (by linarith : 0 < b)] at hh
    have hv : ¬ t < post w S o := by
      intro hv
      have hu := mul_lt_mul_of_pos_left (sub_lt_sub_left hv 1) (by linarith : 0 < b)
      linarith only [hh, h, hu]
    simp [phi, hv]
  simp only [delta, he, sum_const_zero]
  rw [phi, if_neg hp, sub_zero]

variable [DecidableEq Y]

def prior (w : Table X O) (F : X → Y) (y : Y) :=
  mass (part w (fun x => F x = y))

def drift (w : Table X O) (F : X → Y) (a t : ℝ) :=
  ∑ y, delta w (fun x => F x = y) a t

/-- This is a difference of actual potential values on the posterior vector. -/
theorem vector_drift (w : Table X O) (F : X → Y) (a t : ℝ) :
    drift w F a t =
      (∑ o, col w o * ∑ y, phi a t (post w (fun x => F x = y) o)) -
      ∑ y, phi a t (prior w F y) := by
  simp only [drift, delta, prior, sum_sub_distrib, mul_sum]
  rw [sum_comm]

lemma disjoint_prior (hw : Valid w) (F : X → Y) {i j : Y} (h : i ≠ j) :
    prior w F i + prior w F j ≤ mass w := by
  unfold prior mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hi : F x = i
  · simp [row_part, hi, h]
  · by_cases hj : F x = j <;> simp [row_part, hi, hj, Ne.symm h, hw.row0]

lemma active_drift (hw : Valid w) (hn : mass w = 1) (hb : 1 < b) (hc : Cap w b)
    (F : X → Y) (hF : ∀ y, prior w F y < 1) (ht : Interior t) (ha : 0 ≤ a)
    (hs : b*(1-t) < 1/2) {i : Y} (hi : 1-prior w F i ≤ b*(1-t))
    (hk : 0 ≤ k) (hka : 1-k ≤ a*((1-prior w F i)/b)) :
    drift w F a t ≤ k * J b := by
  have hp : Interior (prior w F i) := ⟨by linarith, hF i⟩
  rw [drift, sum_eq_single_of_mem i (mem_univ i)]
  · exact drift_one (fun x => F x = i) hw hn hb hc hp ht ha hk hka
  intro j _ hj
  apply inactive _ hw hn hb hc ht
  have he := disjoint_prior hw F hj
  change b * (1-t) < 1 - prior w F j
  linarith only [he, hn, hs, hi]

/-- The mismatch is measured in the actual joint table, including dependence
of the answer on the physical observation. -/
def mismatch (z : Y → Table X O) (F : X → Y) :=
  ∑ y, mass (part (z y) (fun x => F x ≠ y))

lemma proxy_error {z : Y → Table X O} (hz : ∀ y, Valid (z y)) (F : X → Y) (i : Y) :
    prior (pool z) F i ≤ mass (z i) + mismatch z F := by
  let S := fun x => F x = i
  have he : part (pool z) S = pool (fun y => part (z y) S) := by
    funext x o
    by_cases h : F x = i <;> simp [pool, part, S, h]
  change mass (part (pool z) S) ≤ _
  rw [he, mass_pool]
  have hsum : mass (z i) = ∑ y, if y = i then mass (z y) else 0 := by simp
  rw [hsum, mismatch, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases h : y = i
  · rw [if_pos h]
    exact (mass_mono (part_le S (hz y))).trans
      (le_add_of_nonneg_right (part_valid _ (hz y)).mass0)
  rw [if_neg h, zero_add]
  apply mass_mono
  intro x o
  by_cases hx : F x = i
  · simp [part, S, hx, Ne.symm h]
  · simpa only [part, S, if_neg hx] using
      (part_valid (fun x => F x ≠ y) (hz y) x o)

end Drift

section Accounting

variable [DecidableEq Y] {z : Y → Table X O} {b a t D ε : ℝ}

lemma capacity_pos (hb : 1 < b) : 0 < capacity b := by
  have hb0 : 0 < b := by linarith
  have h := log_lt_sub_one_of_pos (inv_pos.mpr hb0)
    (show b⁻¹ ≠ 1 from by rw [inv_eq_one_div, ne_eq, div_eq_one_iff_eq hb0.ne']; linarith)
  rw [log_inv] at h
  have he := mul_lt_mul_of_pos_left h hb0
  rw [mul_sub, mul_inv_cancel hb0.ne'] at he
  have hf : 1 < factor b := (one_lt_div (sub_pos.mpr hb)).mpr (by linarith)
  exact sub_pos.mpr (log_lt_sub_one_of_pos (zero_lt_one.trans hf) hf.ne')

def g (b : ℝ) := J b / capacity b

/-- A single parent decision. All children count on a live step. -/
def counted (w : Table X O) (F : X → Y) (a t : ℝ) (live : Bool) :=
  if live then drift w F a t else 0

lemma idle (hz : ∀ y, Valid (z y)) (hn : mass (pool z) = 1)
    (hb : 1 < b) (hc : Cap (pool z) b) :
    0 ≤ J b - g b * dropInfo z := by
  have hg : 0 ≤ g b := div_nonneg (J_nonneg hb) (capacity_pos hb).le
  have h := mul_le_mul_of_nonneg_left
    ((drop_le_info hz).trans (info_capacity (pool_valid hz) hn hb hc)) hg
  rw [show g b * capacity b = J b from div_mul_cancel₀ _ (capacity_pos hb).ne'] at h
  exact sub_nonneg.mpr h

/-- The three scalar inequalities concern only the parameters and a gap q.
The drift, the prediction error and the information budget are derived. -/
theorem charge (hz : ∀ y, Valid (z y)) (hn : mass (pool z) = 1)
    (hb : 1 < b) (hc : Cap (pool z) b) (F : X → Y) (live : Bool)
    (hon : live = true → mismatch z F ≤ ε ∧ ∀ y, prior (pool z) F y < 1)
    (ht : Interior t) (ha : 0 ≤ a) (hs : b*(1-t) < 1/2) (hD : D ≤ capacity b)
    (budget : ∀ q : ℝ, 0 < q → q ≤ b*(1-t) →
      ∃ k : ℝ, 0 ≤ k ∧ 1-k ≤ a*(q/b) ∧
        log b * (q+ε) ≤ capacity b * (1-k) + D*k) :
    (1-D/capacity b) * counted (pool z) F a t live ≤ J b - g b * dropInfo z := by
  have hw := pool_valid hz
  have hidle := idle hz hn hb hc
  unfold counted
  split
  · rename_i hl
    obtain ⟨hm, hF⟩ := hon hl
    by_cases hex : ∃ i, 1-prior (pool z) F i ≤ b*(1-t)
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨k, hk, hka, hprice⟩ := budget _ (sub_pos.mpr (hF i)) hi
      have hd := active_drift hw hn hb hc F hF ht ha hs hi hk hka
      have hle := drop_le_error hz i (zero_lt_one.trans hb) hc
      rw [hn, mul_comm] at hle
      have herr : 1-mass (z i) ≤ 1-prior (pool z) F i + ε := by
        linarith only [proxy_error hz F i, hm]
      have hr := hle.trans ((mul_le_mul_of_nonneg_left herr (log_pos hb).le).trans hprice)
      have hp := capacity_pos hb
      have hfac : 0 ≤ 1-D/capacity b := sub_nonneg.mpr ((div_le_one hp).mpr hD)
      have hg : 0 ≤ g b := div_nonneg (J_nonneg hb) hp.le
      apply (mul_le_mul_of_nonneg_left hd hfac).trans
      apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_left hr hg) (J b))
      exact le_of_eq (by unfold g; field_simp; ring)
    · push_neg at hex
      have hzero : drift (pool z) F a t = 0 :=
        sum_eq_zero fun i _ => inactive _ hw hn hb hc ht (hex i)
      rwa [hzero, mul_zero]
  · rwa [mul_zero]

/-- Earlier odds threshold b²/δ. Any d at least log b works, including b+log b. -/
theorem principal (hz : ∀ y, Valid (z y)) (hn : mass (pool z) = 1)
    (hb : 1 < b) (hc : Cap (pool z) b) (F : X → Y) (live : Bool)
    {d δ : ℝ} (hd : log b ≤ d) (hδ : 0 < δ) (hsmall : δ < 1/2)
    (hD : 2*d*δ ≤ capacity b)
    (hon : live = true → mismatch z F ≤ δ ∧ ∀ y, prior (pool z) F y < 1) :
    (1-2*d*δ/capacity b) * counted (pool z) F 0 (b^2/(b^2+δ)) live ≤
      J b - g b * dropInfo z := by
  have hp : 0 < b^2+δ := by positivity
  have ht : Interior (b^2/(b^2+δ)) :=
    ⟨by positivity, (div_lt_one hp).mpr (by linarith)⟩
  have hl : b*(1-b^2/(b^2+δ)) ≤ δ := by
    rw [show 1-b^2/(b^2+δ) = δ/(b^2+δ) from by field_simp,
      ← mul_div_assoc, div_le_iff hp, mul_comm b]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hδ.le
  apply charge hz hn hb hc F live hon ht le_rfl (hl.trans_lt hsmall) hD
  intro q hq hq'
  refine ⟨1, zero_le_one, by simp, ?_⟩
  have hh := mul_le_mul hd (add_le_add (hq'.trans hl) (le_refl δ))
    (add_pos hq hδ).le ((log_pos hb).le.trans hd)
  linarith only [hh]

/-- Fixed threshold and varying curvature. Set ε = 1/K. The coefficient d
can again be reduced to log b. The slope parameter can be any sufficiently
large ℓ, including max 1 (d / capacity b). -/
theorem price (hz : ∀ y, Valid (z y)) (hn : mass (pool z) = 1)
    (hb : 1 < b) (hc : Cap (pool z) b) (F : X → Y) (live : Bool)
    {d ℓ : ℝ} (hd : log b ≤ d) (hε : 0 ≤ ε) (hℓ : 1 ≤ ℓ) (hℓ' : d ≤ capacity b * ℓ)
    (hD : 2*d*ε ≤ capacity b)
    (hon : live = true → mismatch z F ≤ ε ∧ ∀ y, prior (pool z) F y < 1) :
    (1-2*d*ε/capacity b) * counted (pool z) F (4*b*ℓ) (1-1/(4*b*ℓ)) live ≤
      J b - g b * dropInfo z := by
  have hb0 := zero_lt_one.trans hb
  have hl0 := zero_lt_one.trans_le hℓ
  have hp : 0 < 4*b*ℓ := by positivity
  have ht : Interior (1-1/(4*b*ℓ)) := by
    refine ⟨sub_pos.mpr ((div_lt_one hp).mpr ?_), sub_lt_self _ (by positivity)⟩
    nlinarith
  have he : ℓ*(b*(1-(1-1/(4*b*ℓ)))) = 1/4 := by
    rw [sub_sub_cancel]
    field_simp
    ring
  have hs : b*(1-(1-1/(4*b*ℓ))) < 1/2 := by
    have hu := le_mul_of_one_le_left
      (mul_nonneg hb0.le (sub_nonneg.mpr ht.2.le)) hℓ
    linarith only [hu, he]
  apply charge hz hn hb hc F live hon ht hp.le hs hD
  intro q hq hq'
  have hsmall := (mul_le_mul_of_nonneg_left hq' hl0.le).trans he.le
  refine ⟨1-ℓ*q, by linarith, ?_, ?_⟩
  · rw [sub_sub_cancel, mul_assoc (4*b), mul_assoc 4, mul_left_comm b, mul_div_cancel₀ _ hb0.ne']
    linarith only [mul_pos hl0 hq]
  have h1 := mul_le_mul_of_nonneg_right (hd.trans hℓ') hq.le
  have h2 := mul_le_mul_of_nonneg_right hd hε
  have h3 := mul_le_mul_of_nonneg_left hsmall
    (mul_nonneg ((log_pos hb).le.trans hd) hε)
  linarith only [h1, h2, h3, mul_nonneg ((log_pos hb).le.trans hd) hε]

end Accounting

section Tree

variable [DecidableEq Y]

/-- Bayes normalisation at an observation. A null child is the zero table. -/
def child (z : Y → Table X O) (o : O) (x : X) (y : Y) :=
  z y x o / col (pool z) o

lemma info_child {z : Y → Table X O} (hz : ∀ y, Valid (z y)) (o : O) :
    col (pool z) o * info (child z o) = info (after z o) := by
  let c := col (pool z) o
  have hw : Valid (after z o) := fun x y => hz y x o
  have hm : mass (after z o) = c := rfl
  rcases (pool_valid hz |>.col0 o).eq_or_lt with ho | ho
  · rw [← ho, zero_mul, hw.zero (hm.trans ho.symm)]
    simp [info, row, col, mass, pl]
  have hc : Valid (child z o) := fun x y => div_nonneg (hz y x o) ho.le
  have hr (x : X) : row (child z o) x = row (after z o) x / c := by
    simp only [row, child, after, c, sum_div]
  have hd (y : Y) : col (child z o) y = col (after z o) y / c := by
    simp only [col, child, after, c, sum_div]
  have hn : mass (child z o) = mass (after z o) / c := by
    simp only [mass, hr, sum_div]
  rw [info_ratio hc, info_ratio hw, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, hr, hd, hn, show child z o x y = after z o x y / c from rfl]
  have hcp : c ≠ 0 := ho.ne'
  rw [show col (pool z) o = c from rfl, mul_div_cancel₀ _ hcp]
  rcases (hw x y).eq_or_lt with h | h
  · simp [← h]
  have h1 := (h.trans_le (hw.cell_row x y)).ne'
  have h2 := (h.trans_le (hw.cell_col x y)).ne'
  congr 2
  field_simp

lemma prior_before (z : Y → Table X O) (F : X → Y) (i : Y) :
    prior (before z) F i = prior (pool z) F i := by
  have h (x : X) : row (before z) x = row (pool z) x := (row_pool z x).symm
  simp only [prior, mass, row_part, h]

lemma prior_child (z : Y → Table X O) (F : X → Y) (i : Y) (o : O) :
    prior (child z o) F i = post (pool z) (fun x => F x = i) o := by
  unfold prior mass post col
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : F x = i <;> simp [row_part, part, h, row, child, pool, sum_div, col]

lemma child_support {z : Y → Table X O} {b : ℝ} (hz : ∀ y, Valid (z y))
    (hn : mass (pool z) = 1) (hb : 1 < b) (hc : Cap (pool z) b)
    (F : X → Y) {o : O} (ho : 0 < col (pool z) o) {i : Y}
    (hi : prior (before z) F i < 1) : prior (child z o) F i < 1 := by
  rw [prior_before, prior] at hi
  rw [prior_child]
  have hp : 0 < mass (part (pool z) (fun x => ¬ F x = i)) := by
    rw [mass_compl, hn]
    exact sub_pos.mpr hi
  have h := post_floor _ (pool_valid hz) hn hc hb hp ho
  rw [post_compl _ ho] at h
  exact sub_pos.mp ((div_pos hp (zero_lt_one.trans hb)).trans_le h)

def value (w : Table X Y) (F : X → Y) (A : ℝ) :=
  ∑ i, phi A (1-1/A) (prior w F i)

lemma counted_value (z : Y → Table X O) (F : X → Y) (A : ℝ) (live : Bool) :
    counted (pool z) F A (1-1/A) live =
      (if live then ∑ o, col (pool z) o * value (child z o) F A
       else value (before z) F A) - value (before z) F A := by
  cases live <;> simp [counted, vector_drift, value, prior_child, prior_before]

universe uObs

/-- Finite confirmation intervals. The indices record the current law of
(X,Y), expected number of calls, expected residual information and expected
final (possibly frozen) potential. Stopping need not reveal Y. -/
inductive Run (O : Type uObs) [Fintype O] (F : X → Y) (b ε A : ℝ) :
    Bool → Table X Y → ℝ → ℝ → ℝ → Prop
  | stop (onPath : Bool) (w : Table X Y) :
      Run O F b ε A onPath w 0 (info w) (value w F A)
  | step (z : Y → Table X O) (onPath live : Bool) (n r v : O → ℝ)
      (hz : ∀ y, Valid (z y)) (hn : mass (pool z) = 1) (hc : Cap (pool z) b)
      (check : live = true → onPath = true ∧ mismatch z F ≤ ε)
      (next : ∀ o, Run O F b ε A live (child z o) (n o) (r o) (v o)) :
      Run O F b ε A onPath (before z)
        (1 + ∑ o, col (pool z) o * n o) (∑ o, col (pool z) o * r o)
        (if live then ∑ o, col (pool z) o * v o else value (before z) F A)

lemma frozen {F : X → Y} {b ε A n r v : ℝ} {w : Table X Y} {onPath : Bool}
    (h : Run O F b ε A onPath w n r v) (hoff : onPath = false) :
    v = value w F A := by
  cases h with
  | stop => rfl
  | step z e l n r v hz hn hc check next =>
    have h0 : l ≠ true := fun hl => by have := (check hl).1; simp_all
    rw [if_neg h0]

/-- Finite telescoping through arbitrary deadlines and predictable freezing. -/
theorem interval {F : X → Y} {b ε d ℓ n r v : ℝ} {w : Table X Y} {onPath : Bool}
    (hb : 1 < b) (hd : log b ≤ d) (hε : 0 ≤ ε) (hℓ : 1 ≤ ℓ)
    (hℓ' : d ≤ capacity b * ℓ) (hD : 2*d*ε ≤ capacity b)
    (run : Run O F b ε (4*b*ℓ) onPath w n r v)
    (start : onPath = true → ∀ i, prior w F i < 1) :
    g b * (info w - r) + (1-2*d*ε/capacity b) * (v-value w F (4*b*ℓ)) ≤ J b * n := by
  induction run with
  | stop => simp
  | step z onPath live n r v hz hn hc check next ih =>
    let A := 4*b*ℓ
    let α := 1-2*d*ε/capacity b
    let p := col (pool z)
    have hon (hl : live = true) :
        mismatch z F ≤ ε ∧ ∀ y, prior (pool z) F y < 1 := by
      refine ⟨(check hl).2, fun y => ?_⟩
      rw [← prior_before]
      exact start (check hl).1 y
    have node := price hz hn hb hc F live hd hε hℓ hℓ' hD hon
    rw [remaining, counted_value] at node
    have edge (o : O) :
        g b * (info (after z o) - p o * r o) +
        α * (p o * v o - p o * value (child z o) F A) ≤ J b * (p o * n o) := by
      rw [← info_child hz]
      change g b * (p o * _ - _) + _ ≤ _
      rcases ((pool_valid hz).col0 o).eq_or_lt with ho | ho
      · simp [p, ← ho]
      have hi := ih o (fun hl i =>
        child_support hz hn hb hc F ho (start (check hl).1 i))
      apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left hi ho.le) (le_of_eq (by
        dsimp only [p]
        ring)))
      dsimp only [α, p, A]
      exact le_of_eq (by ring)
    have hs := sum_le_sum (s := univ) fun o _ => edge o
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_sub_distrib, sum_sub_distrib] at hs
    dsimp only [α, p, A] at hs
    cases live with
    | true =>
      simp only [if_true] at node ⊢
      linarith only [node, hs]
    | false =>
      have hzv (o : O) := frozen (next o) rfl
      simp only [hzv, sub_self, mul_zero, add_zero] at hs
      simp only [Bool.false_eq_true, if_false, sub_self, mul_zero, add_zero] at node ⊢
      linarith only [node, hs]

/-- Glue a public prefix U to one finite interval per outcome. The prefix
has its actual information cost here. No likelihood cap is imposed on U. -/
theorem prefix_interval {U : Type*} [Fintype U] {b ε d ℓ : ℝ}
    (hb : 1 < b) (hd : log b ≤ d) (hε : 0 ≤ ε) (hℓ : 1 ≤ ℓ)
    (hℓ' : d ≤ capacity b * ℓ) (hD : 2*d*ε ≤ capacity b)
    (z : Y → Table X U) (hz : ∀ y, Valid (z y))
    (F : U → X → Y) (flag : U → Bool) (n r v : U → ℝ)
    (runs : ∀ u, Run O (F u) b ε (4*b*ℓ) (flag u) (child z u) (n u) (r u) (v u))
    (start : ∀ u, 0 < col (pool z) u → flag u = true → ∀ i, prior (child z u) (F u) i < 1) :
    g b * (info (before z) + (∑ y, info (z y)) - ∑ u, col (pool z) u * r u) +
      (1-2*d*ε/capacity b) * (∑ u, col (pool z) u *
        (v u - value (child z u) (F u) (4*b*ℓ))) ≤
      g b * info (pool z) + J b * (∑ u, col (pool z) u * n u) := by
  let p := col (pool z)
  have edge (u : U) :
      g b * (info (after z u) - p u * r u) +
        (1-2*d*ε/capacity b) * (p u * (v u - value (child z u) (F u) (4*b*ℓ))) ≤
        J b * (p u * n u) := by
    rw [← info_child hz]
    rcases ((pool_valid hz).col0 u).eq_or_lt with hu | hu
    · simp [p, ← hu]
    have h := interval hb hd hε hℓ hℓ' hD (runs u) (start u hu)
    dsimp only [p]
    linarith only [mul_le_mul_of_nonneg_left h hu.le]
  have hs := sum_le_sum (s := univ) fun u _ => edge u
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib] at hs
  dsimp only [p] at hs
  rw [← prefix_split z]
  linarith only [hs]

/-- A public answer makes the terminal information exactly zero. -/
lemma public_end {w : Table X Y} (hw : Valid w) (i : Y)
    (hs : ∀ x y, y ≠ i → w x y = 0) : info w = 0 := by
  have hr (x : X) : row w x = w x i := sum_eq_single_of_mem i (mem_univ i)
    (fun j _ hj => hs x j hj)
  have hm : mass w = col w i := by simp only [mass, col, hr]
  rw [info_ratio hw]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases h : y = i
  · subst y
    rw [hr, hm]
    rcases (hw x i).eq_or_lt with hp | hp
    · rw [← hp, zero_mul]
    rw [div_self (mul_pos hp (hp.trans_le (hw.cell_col x i))).ne', log_one, mul_zero]
  rw [hs x y h, zero_mul]

lemma start_zero (w : Table X Y) (F : X → Y) {A : ℝ} (ha : 2 ≤ A)
    (hs : ∀ i, prior w F i ≤ 1/2) : value w F A = 0 := by
  have h : 1/A ≤ 1/2 := (div_le_iff (by linarith : 0 < A)).mpr (by linarith)
  refine sum_eq_zero fun i _ => ?_
  rw [phi, if_neg (by linarith [hs i])]

end Tree
end Feedback

/-- The future-conditioned channel uses a new table for each letter.
On an impossible letter this table is zero and its weight is zero. -/
def conditional (z : Y → Table X O) (y : Y) (x : X) (o : O) :=
  z y x o / mass (z y)

lemma conditional_mass (z : Y → Table X O) {y : Y} (hy : 0 < mass (z y)) :
    mass (conditional z y) = 1 := by
  simp only [mass, row, conditional, ← sum_div]
  exact div_self hy.ne'

lemma weighted_info {z : Y → Table X O} (hz : ∀ y, Valid (z y)) (y : Y) :
    mass (z y) * info (conditional z y) = info (z y) := by
  let swap (o : O) (x : X) (i : Y) := z i x o
  have hs (o : O) : Valid (swap o) := fun x i => hz i x o
  exact Feedback.info_child hs y

/-- Explicit conditional MI version with an arbitrary upper bound η on error.
In particular, ρ = 0 and impossible predictions are allowed. -/
theorem conditional_bound {z : Y → Table X O} (hz : ∀ y, Valid (z y))
    (hn : mass (pool z) = 1) (i : Y) {ρ η : ℝ} (hρ : 0 ≤ ρ)
    (hc : Cap (pool z) (exp ρ)) (hη : 1 - mass (z i) ≤ η) :
    info (pool z) - ∑ y, mass (z y) * info (conditional z y) ≤ ρ * η := by
  simp_rw [weighted_info hz]
  have h := drop_le_error hz i (exp_pos ρ) hc
  rw [hn, log_exp, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left hη hρ)

/-- A null answer, null input and null physical column can coexist. -/
theorem Boundary.null_axes :
    let z : Bool → Table Bool Bool := fun y x o =>
      if y || x || o then 0 else 1
    (∀ y, Valid (z y)) ∧ mass (pool z) = 1 ∧ Cap (pool z) 1 ∧
      mass (z true) = 0 ∧ row (pool z) true = 0 ∧ col (pool z) true = 0 ∧
      dropInfo z = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y x o
    cases y <;> cases x <;> cases o <;> norm_num
  · norm_num [mass, row, pool, Fintype.sum_bool]
  · intro x i hx hi o
    cases x <;> cases i <;> cases o <;>
      norm_num [law, row, pool, Fintype.sum_bool] at *
  all_goals norm_num [dropInfo, info, mass, row, col, pool, Fintype.sum_bool, pl]

end FalseClock

#print axioms FalseClock.info_ratio
#print axioms FalseClock.weighted_info
#print axioms FalseClock.conditional_bound
#print axioms FalseClock.Boundary.null_axes
#print axioms FalseClock.centred_bound
#print axioms FalseClock.drop_le_error
#print axioms FalseClock.remaining
#print axioms FalseClock.prefix_split
#print axioms FalseClock.Boundary.trigger_stats
#print axioms FalseClock.Boundary.trigger_cap
#print axioms FalseClock.Boundary.trigger_negative
#print axioms FalseClock.Boundary.known_answer
#print axioms FalseClock.Boundary.unit_cap
#print axioms FalseClock.Sharp.optimal
#print axioms FalseClock.Feedback.compare
#print axioms FalseClock.Feedback.info_capacity
#print axioms FalseClock.Feedback.vector_drift
#print axioms FalseClock.Feedback.charge
#print axioms FalseClock.Feedback.principal
#print axioms FalseClock.Feedback.price
#print axioms FalseClock.Feedback.interval
#print axioms FalseClock.Feedback.prefix_interval
#print axioms FalseClock.Feedback.public_end
#print axioms FalseClock.Feedback.start_zero
