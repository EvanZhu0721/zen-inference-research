import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A common partition for two coding conventions

Proposition 6 of *A message before the question*. We project the full real
feasibility system (4), (5), (9) onto the two budgets. Neither individual
optimality nor a construction at the free optimum is assumed.
-/

noncomputable section
open scoped BigOperators

namespace LateBudget

/-- The eight numbers in (1), with A, B, C denoting inputs 1, 2, 3. -/
structure Stats where
  b : ℝ
  u : ℝ
  dA : ℝ
  dB : ℝ
  dC : ℝ
  hA : ℝ
  hB : ℝ
  hC : ℝ

namespace Stats
variable (t : Stats)

def s := t.dA + t.dB + t.dC
def d := max t.dA (max t.dB t.dC)
def h := max t.hA (max t.hB t.hC)
def H := t.hA + t.hB + t.hC
def H₂ := max (t.hA + t.hB) (max (t.hA + t.hC) (t.hB + t.hC))

theorem top_two : t.H₂ = t.H - min t.hA (min t.hB t.hC) := by
  unfold H₂ H
  rw [← max_sub_sub_left, ← max_sub_sub_left, max_comm (t.hA + t.hB),
    max_comm (t.hA + t.hC) (t.hB + t.hC), max_assoc]
  congr 1
  · linarith
  · congr 1 <;> linarith

def Y := max t.b (max t.u (max (t.s / 2) (max (t.s - 1)
    (max (t.dA + t.hA) (max (t.dB + t.hB) (max (t.dC + t.hC) ((t.b + t.H) / 2)))))))

def BEnd := max (t.Y / 3) (max (t.d / 2) (max ((t.b + t.h) / 4) ((t.b + t.H₂) / 5)))
def BPre := max (t.Y + t.s) (2 * t.Y + t.b) / 3

/-- Only these inequalities on (1) are used for the projection. -/
structure Regular : Prop where
  b_le : t.b ≤ 1
  u_le : t.u ≤ 2 * t.b
  d_le : t.d ≤ t.b
  hAB : t.hA ≤ t.dB
  hAC : t.hA ≤ t.dC
  hBA : t.hB ≤ t.dA
  hBC : t.hB ≤ t.dC
  hCA : t.hC ≤ t.dA
  hCB : t.hC ≤ t.dB
  b_nonneg : 0 ≤ t.b

theorem d_bounds : t.dA ≤ t.d ∧ t.dB ≤ t.d ∧ t.dC ≤ t.d := by
  simpa only [d, max_le_iff] using (le_refl t.d)

theorem h_bounds : t.hA ≤ t.h ∧ t.hB ≤ t.h ∧ t.hC ≤ t.h := by
  simpa only [h, max_le_iff] using (le_refl t.h)

theorem pair_bounds : t.hA + t.hB ≤ t.H₂ ∧ t.hA + t.hC ≤ t.H₂ ∧
    t.hB + t.hC ≤ t.H₂ := by
  simpa only [H₂, max_le_iff] using (le_refl t.H₂)

theorem Y_bounds :
    t.b ≤ t.Y ∧ t.u ≤ t.Y ∧ t.s / 2 ≤ t.Y ∧ t.s - 1 ≤ t.Y ∧
    t.dA + t.hA ≤ t.Y ∧ t.dB + t.hB ≤ t.Y ∧ t.dC + t.hC ≤ t.Y ∧
    (t.b + t.H) / 2 ≤ t.Y := by
  simpa only [Y, max_le_iff] using (le_refl t.Y)

theorem end_le (F : ℝ) : t.BEnd ≤ F ↔
    t.Y ≤ 3 * F ∧ t.d ≤ 2 * F ∧ t.b + t.h ≤ 4 * F ∧ t.b + t.H₂ ≤ 5 * F := by
  simp only [BEnd, max_le_iff, div_le_iff (by norm_num : (0 : ℝ) < 3),
    div_le_iff (by norm_num : (0 : ℝ) < 2), div_le_iff (by norm_num : (0 : ℝ) < 4),
    div_le_iff (by norm_num : (0 : ℝ) < 5), mul_comm F]

theorem pre_le (P : ℝ) : t.BPre ≤ P ↔
    t.Y + t.s ≤ 3 * P ∧ 2 * t.Y + t.b ≤ 3 * P := by
  rw [BPre, div_le_iff (by norm_num : (0 : ℝ) < 3), max_le_iff, mul_comm P]

variable {t}

theorem Regular.h_le (r : t.Regular) : t.h ≤ t.d := by
  obtain ⟨da, db, _⟩ := t.d_bounds
  exact max_le (r.hAB.trans db) (max_le (r.hBA.trans da) (r.hCA.trans da))

theorem Regular.pair_le (r : t.Regular) : t.H₂ ≤ t.Y := by
  obtain ⟨_, _, _, _, ya, yb, _⟩ := t.Y_bounds
  simp only [H₂, max_le_iff]
  exact ⟨by linarith only [ya, r.hBA], by linarith only [ya, r.hCA],
    by linarith only [yb, r.hCB]⟩

theorem Regular.pair_le_twice (r : t.Regular) : t.H₂ ≤ 2 * t.d := by
  obtain ⟨ha, hb, hc⟩ := t.h_bounds
  have hd := r.h_le
  simp only [H₂, max_le_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem Regular.Y_le (r : t.Regular) : t.Y ≤ 2 * t.b := by
  obtain ⟨da, db, dc⟩ := t.d_bounds
  obtain ⟨ha, hb, hc⟩ := t.h_bounds
  have hd := r.h_le
  have db' := r.d_le
  have b0 := r.b_nonneg
  have b1 := r.b_le
  have hu := r.u_le
  simp only [Y, s, H, max_le_iff]
  repeat' apply And.intro
  all_goals linarith

/-- If the free budget controls d, all three terms of s can be charged
against two diagonal bounds and the one remaining d. -/
theorem pair_plus_sum {F : ℝ} (hd : t.d ≤ 2 * F) : t.H₂ + t.s ≤ 2 * t.Y + 2 * F := by
  obtain ⟨_, _, _, _, ya, yb, yc, _⟩ := t.Y_bounds
  obtain ⟨da, db, dc⟩ := t.d_bounds
  rw [← le_sub_iff_add_le, H₂, s, max_le_iff, max_le_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

end Stats

/-! ## The projection problem -/

/-- The five coordinates in (4). D counts nontrivial tapes, y is D plus
the all-isolated mass, and xA is the probability of separating B and C. -/
structure Law where
  D : ℝ
  y : ℝ
  xA : ℝ
  xB : ℝ
  xC : ℝ

/-- Exactly the right side of LatePrice.Law.coordinates. -/
def Law.Valid (q : Law) : Prop :=
  q.D ≤ 1 ∧ q.D ≤ q.y ∧ q.xA ≤ q.D ∧ q.xB ≤ q.D ∧ q.xC ≤ q.D ∧
  q.xA + q.xB + q.xC = q.D + q.y

/-- Proposition 3 is the interface to the decoder. -/
def Covers (t : Stats) (q : Law) : Prop :=
  t.b ≤ q.D ∧ t.u ≤ q.y ∧ t.dA ≤ q.xA ∧ t.dB ≤ q.xB ∧ t.dC ≤ q.xC ∧
  t.hA ≤ q.y - q.xA ∧ t.hB ≤ q.y - q.xB ∧ t.hC ≤ q.y - q.xC

/-- The right sides of LatePrice.free_feasible and LatePrice.prefix_feasible
share a single law. Only the assignment of codewords may change. -/
def Law.Within (q : Law) (F P : ℝ) : Prop :=
  (q.y ≤ 3 * F ∧ q.xA ≤ 2 * F ∧ q.xB ≤ 2 * F ∧ q.xC ≤ 2 * F) ∧
  2 * q.y + q.D ≤ 3 * P

def Meets (t : Stats) (F P : ℝ) : Prop :=
  ∃ q : Law, q.Valid ∧ Covers t q ∧ q.Within F P

variable {t : Stats} {F P : ℝ}

/-- Every feasible law has at least 1 + Y expected blocks. -/
theorem least_blocks {q : Law} (v : q.Valid) (c : Covers t q) : t.Y ≤ q.y := by
  obtain ⟨v1, dy, _, _, _, total⟩ := v
  obtain ⟨b, u, da, db, dc, ha, hb, hc⟩ := c
  simp only [Stats.Y, Stats.s, Stats.H, max_le_iff]
  exact ⟨b.trans dy, u, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- Necessity requires no regularity hypothesis on the eight numbers. -/
theorem Meets.lower (m : Meets t F P) :
    t.BEnd ≤ F ∧ t.BPre ≤ P ∧ 3 * t.b + 2 * t.H₂ ≤ 4 * F + 3 * P := by
  obtain ⟨q, v, c, ⟨yf, fa, fb, fc⟩, pre⟩ := m
  have yy := least_blocks v c
  obtain ⟨_, _, _, _, _, total⟩ := v
  obtain ⟨b, _, da, db, dc, ha, hb, hc⟩ := c
  have dx : t.d ≤ 2 * F :=
    max_le (da.trans fa) (max_le (db.trans fb) (dc.trans fc))
  have single : t.h ≤ 4 * F - q.D := by
    simp only [Stats.h, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have pair : t.H₂ ≤ q.y + 2 * F - q.D := by
    simp only [Stats.H₂, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  rw [Stats.end_le, Stats.pre_le, Stats.s]
  exact ⟨⟨yy.trans yf, dx, by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by linarith⟩

/-! ## Filling a box cut by a sum constraint -/

/-- Construct a point of the three intervals by reserving enough mass
for the future upper bounds at each step. Degenerate intervals are allowed. -/
private theorem fill {a b c A B C T : ℝ}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (lo : a + b + c ≤ T) (hi : T ≤ A + B + C) :
    ∃ x z w : ℝ, a ≤ x ∧ x ≤ A ∧ b ≤ z ∧ z ≤ B ∧ c ≤ w ∧ w ≤ C ∧ x + z + w = T := by
  let x := max a (T - B - C)
  have ax : a ≤ x := le_max_left _ _
  have xa : x ≤ A := max_le ha (by linarith)
  have low : x ≤ T - b - c := max_le (by linarith) (by linarith)
  have high : T - B - C ≤ x := le_max_right _ _
  let z := max b (T - x - C)
  have bz : b ≤ z := le_max_left _ _
  have zb : z ≤ B := max_le hb (by linarith)
  have low' : z ≤ T - x - c := max_le (by linarith) (by linarith)
  have high' : T - x - C ≤ z := le_max_right _ _
  exact ⟨x, z, T - x - z, ax, xa, bz, zb, by linarith, by linarith, by linarith⟩

/-- Expand the eight choices of upper endpoint in the case D = b.
The parameter k is the common cap on each x, including the free budget. -/
private theorem upper_sum {y k : ℝ}
    (zero : t.b + y ≤ 3 * k) (one : t.b + t.h ≤ 2 * k)
    (two : t.b + t.H₂ ≤ y + k) (three : t.b + t.H ≤ 2 * y) :
    t.b + y ≤ min k (y - t.hA) + min k (y - t.hB) + min k (y - t.hC) := by
  obtain ⟨ha, hb, hc⟩ := t.h_bounds
  obtain ⟨ab, ac, bc⟩ := t.pair_bounds
  unfold Stats.H at three
  rcases min_choice k (y - t.hA) with a | a <;>
    rcases min_choice k (y - t.hB) with b | b <;>
    rcases min_choice k (y - t.hC) with c | c <;> rw [a, b, c] <;> linarith

/-- At any suitable y use D = max(b,s-y), as in (11). When D = s-y
the lower endpoints already have the required sum. Otherwise cap the
three upper endpoints at 2F and fill. -/
private theorem shared_at (r : t.Regular) {y : ℝ} (hy : t.Y ≤ y) (yb : y ≤ 2 * t.b)
    (yf : y ≤ 3 * F) (df : t.d ≤ 2 * F) (hf : t.b + t.h ≤ 4 * F)
    (pf : t.b + t.H₂ ≤ y + 2 * F)
    (ps : y + t.s ≤ 3 * P) (pb : 2 * y + t.b ≤ 3 * P) : Meets t F P := by
  obtain ⟨by', uy, sy, s1, ya, yb', yc, yh⟩ := t.Y_bounds
  obtain ⟨da, db, dc⟩ := t.d_bounds
  have d_le := r.d_le
  rcases le_total t.b (t.s - y) with large | small
  · refine ⟨⟨t.s - y, y, t.dA, t.dB, t.dC⟩, ?_, ?_,
      ⟨yf, da.trans df, db.trans df, dc.trans df⟩, ?_⟩
    · exact ⟨by change t.s - y ≤ 1; linarith only [s1, hy],
        by change t.s - y ≤ y; linarith only [sy, hy],
        da.trans (d_le.trans large), db.trans (d_le.trans large), dc.trans (d_le.trans large),
        by change t.s = t.s - y + y; rw [sub_add_cancel]⟩
    · refine ⟨large, uy.trans hy, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_⟩ <;>
        dsimp <;> linarith
    · change 2 * y + (t.s - y) ≤ 3 * P
      linarith only [ps]
  · let k := min t.b (2 * F)
    have dk : t.d ≤ k := le_min d_le df
    have cap : k = t.b ∨ k = 2 * F := min_choice _ _
    have upper : t.b + y ≤ min k (y - t.hA) + min k (y - t.hB) + min k (y - t.hC) := by
      apply upper_sum
      · rcases cap with e | e <;> rw [e] <;> linarith
      · rcases cap with e | e <;> rw [e]
        · linarith only [r.h_le, d_le]
        · linarith only [hf]
      · rcases cap with e | e <;> rw [e]
        · linarith only [r.pair_le, hy]
        · exact pf
      · linarith only [yh, hy]
    have low : t.s ≤ t.b + y := sub_le_iff_le_add.mp small
    obtain ⟨x, z, w, ax, xa, bz, zb, cw, wc, total⟩ :=
      fill (le_min (da.trans dk) (by linarith only [ya, hy]))
        (le_min (db.trans dk) (by linarith only [yb', hy]))
        (le_min (dc.trans dk) (by linarith only [yc, hy])) low upper
    simp only [k, le_min_iff] at xa zb wc
    refine ⟨⟨t.b, y, x, z, w⟩, ⟨r.b_le, by'.trans hy, xa.1.1, zb.1.1, wc.1.1, total⟩,
      ⟨le_rfl, uy.trans hy, ax, bz, cw, ?_, ?_, ?_⟩,
      ⟨yf, xa.1.2, zb.1.2, wc.1.2⟩, pb⟩ <;> dsimp <;> linarith

/-- Sufficiency with the actual budgets, including slack. The upper bound
on y+s follows directly from pair_plus_sum even on the branch y > Y. -/
theorem joint (r : t.Regular) (e : t.BEnd ≤ F) (p : t.BPre ≤ P)
    (line : 3 * t.b + 2 * t.H₂ ≤ 4 * F + 3 * P) : Meets t F P := by
  obtain ⟨yf, df, hf, jf⟩ := (t.end_le F).mp e
  obtain ⟨ps, pb⟩ := (t.pre_le P).mp p
  let y := max t.Y (t.b + t.H₂ - 2 * F)
  have hy : t.Y ≤ y := le_max_left _ _
  have pf : t.b + t.H₂ ≤ y + 2 * F := sub_le_iff_le_add.mp (le_max_right _ _)
  apply shared_at r hy _ _ df hf pf
  · dsimp only [y]
    rw [← le_sub_iff_add_le, max_le_iff]
    exact ⟨by linarith only [ps], by linarith only [Stats.pair_plus_sum df, pb]⟩
  · dsimp only [y]
    rcases max_choice t.Y (t.b + t.H₂ - 2 * F) with h | h <;>
      rw [h] <;> linarith
  · exact max_le r.Y_le (by linarith only [r.pair_le_twice, df, r.d_le])
  · exact max_le yf (by linarith only [jf])

/-- Proposition 6, equation (13), at the level of the eight tests. -/
theorem eq13 (r : t.Regular) (F P : ℝ) :
    Meets t F P ↔ t.BEnd ≤ F ∧ t.BPre ≤ P ∧ 3 * t.b + 2 * t.H₂ ≤ 4 * F + 3 * P :=
  ⟨Meets.lower, fun ⟨e, p, l⟩ => joint r e p l⟩

/-- The marginal minima in (3) are attained, each with some budget
for the other convention. This follows from the projection itself. -/
theorem individual (r : t.Regular) :
    IsLeast {f | ∃ p, Meets t f p} t.BEnd ∧ IsLeast {p | ∃ f, Meets t f p} t.BPre := by
  let L := 3 * t.b + 2 * t.H₂
  constructor
  · refine ⟨⟨max t.BPre ((L - 4 * t.BEnd) / 3), joint r le_rfl (le_max_left _ _) ?_⟩, ?_⟩
    · have h := le_max_right t.BPre ((L - 4 * t.BEnd) / 3)
      change L ≤ _
      linarith only [h]
    · rintro f ⟨p, m⟩
      exact m.lower.1
  · refine ⟨⟨max t.BEnd ((L - 3 * t.BPre) / 4), joint r (le_max_left _ _) le_rfl ?_⟩, ?_⟩
    · have h := le_max_right t.BEnd ((L - 3 * t.BPre) / 4)
      change L ≤ _
      linarith only [h]
    · rintro p ⟨f, m⟩
      exact m.lower.2.1

/-! ## Uniform relative and additive bounds -/

/-- The two affine bounds meet at b = H₂. Keeping their slack explicit
also gives a necessary condition for equality. -/
theorem slack (r : t.Regular) :
    26 * (t.b - t.H₂) ≤ 25 * (4 * t.BEnd + 3 * t.BPre) - 23 * (3 * t.b + 2 * t.H₂) ∧
    24 * (t.H₂ - t.b) ≤ 25 * (4 * t.BEnd + 3 * t.BPre) - 23 * (3 * t.b + 2 * t.H₂) ∧
    3 * t.b + 2 * t.H₂ - (4 * t.BEnd + 3 * t.BPre) ≤ 2 * t.b / 5 := by
  have e := ((t.end_le _).mp le_rfl).2.2.2
  have p := ((t.pre_le _).mp le_rfl).2
  have b := t.Y_bounds.1
  have h := r.pair_le
  exact ⟨by linarith, by linarith, by linarith⟩

theorem tight_iff (r : t.Regular) :
    25 * (4 * t.BEnd + 3 * t.BPre) = 23 * (3 * t.b + 2 * t.H₂) ↔
      t.b = t.H₂ ∧ t.BEnd = 2 * t.b / 5 ∧ t.BPre = t.b := by
  obtain ⟨l, u, _⟩ := slack r
  have e := ((t.end_le _).mp le_rfl).2.2.2
  have p := ((t.pre_le _).mp le_rfl).2
  have b := t.Y_bounds.1
  constructor
  · intro h
    have eq : t.b = t.H₂ := by linarith
    exact ⟨eq, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    linarith

/-- No division by either individual price, including the zero-price menu. -/
theorem factor (r : t.Regular) : Meets t (25 / 23 * t.BEnd) (25 / 23 * t.BPre) := by
  obtain ⟨l, u, _⟩ := slack r
  have e := ((t.end_le _).mp le_rfl).1
  have p := ((t.pre_le _).mp le_rfl).2
  have b := t.Y_bounds.1
  have b0 := r.b_nonneg
  exact joint r (by linarith) (by linarith) (by linarith)

/-- The two endpoints discussed directly after Proposition 6. -/
theorem additive (r : t.Regular) :
    Meets t (t.BEnd + t.b / 10) t.BPre ∧ Meets t t.BEnd (t.BPre + 2 * t.b / 15) := by
  have h := (slack r).2.2
  have b := r.b_nonneg
  exact ⟨joint r (by linarith) le_rfl (by linarith), joint r le_rfl (by linarith) (by linarith)⟩

/-! ## From finite probability laws to the hypotheses

Each leaf may use a different finite alphabet. Joining two menus takes
the eight componentwise maxima, so the tree represents a nonempty list
with arbitrary bracketing. No ordering of letters is needed.
-/

structure Row (α : Type) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Row
variable {α : Type} [Fintype α] (a b c : Row α)

def tv := (∑ i, |a.mass i - b.mass i|) / 2
def excess := ∑ i, max (a.mass i - (b.mass i + c.mass i)) 0
def common (i : α) := min (a.mass i) (min (b.mass i) (c.mass i))
def high (i : α) := max (a.mass i) (max (b.mass i) (c.mass i))

def stats : Stats :=
  ⟨1 - ∑ i, common a b c i, (∑ i, high a b c i) - 1,
    tv b c, tv a c, tv a b, excess a b c, excess b a c, excess c a b⟩

private theorem tv_bound {m : α → ℝ} (l : ∀ i, m i ≤ a.mass i) (r : ∀ i, m i ≤ b.mass i) :
    tv a b ≤ 1 - ∑ i, m i := by
  have bound : ∀ i, |a.mass i - b.mass i| ≤ a.mass i + b.mass i - 2 * m i := by
    intro i
    rw [abs_le]
    exact ⟨by linarith only [l i], by linarith only [r i]⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, a.total, b.total] at h
  unfold tv
  linarith only [h]

private theorem excess_bound : excess a b c ≤ tv a c := by
  have bound : ∀ i, 2 * max (a.mass i - (b.mass i + c.mass i)) 0 ≤
      |a.mass i - c.mass i| + (a.mass i - c.mass i) := by
    intro i
    rcases max_choice (a.mass i - (b.mass i + c.mass i)) 0 with h | h <;> rw [h]
    · linarith only [le_abs_self (a.mass i - c.mass i), b.nonneg i]
    · linarith only [neg_le_abs (a.mass i - c.mass i)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, a.total, c.total] at h
  unfold excess tv
  linarith only [h]

private theorem excess_left : excess a b c ≤ tv a b := by
  simpa only [excess, add_comm (c.mass _) (b.mass _)] using excess_bound a c b

private theorem swap : tv a b = tv b a := by
  unfold tv
  simp only [abs_sub_comm (a.mass _) (b.mass _)]

/-- Derive all inequalities used for a single question, including u ≤ 2b. -/
theorem regular : (stats a b c).Regular := by
  have ma : ∀ i, common a b c i ≤ a.mass i := fun _ => min_le_left _ _
  have mb : ∀ i, common a b c i ≤ b.mass i :=
    fun _ => (min_le_right _ _).trans (min_le_left _ _)
  have mc : ∀ i, common a b c i ≤ c.mass i :=
    fun _ => (min_le_right _ _).trans (min_le_right _ _)
  have m0 : 0 ≤ ∑ i, common a b c i :=
    Finset.sum_nonneg fun i _ => le_min (a.nonneg i) (le_min (b.nonneg i) (c.nonneg i))
  have m1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ma i)
  rw [a.total] at m1
  have high_bound : ∀ i, high a b c i ≤
      a.mass i + b.mass i + c.mass i - 2 * common a b c i := by
    intro i
    simp only [high, max_le_iff]
    exact ⟨by linarith only [mb i, mc i], by linarith only [ma i, mc i],
      by linarith only [ma i, mb i]⟩
  have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ => high_bound i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    a.total, b.total, c.total] at u
  refine ⟨?_, ?_, max_le (tv_bound b c mb mc) (max_le (tv_bound a c ma mc)
      (tv_bound a b ma mb)), excess_bound a b c, excess_left a b c, excess_bound b a c,
      (excess_left b a c).trans_eq (swap b a), (excess_bound c a b).trans_eq (swap c b),
      (excess_left c a b).trans_eq (swap c a), sub_nonneg.mpr m1⟩
  · dsimp only [stats]
    linarith only [m0]
  · dsimp only [stats]
    linarith only [u]

end Row

def Stats.combine (a b : Stats) : Stats :=
  ⟨max a.b b.b, max a.u b.u, max a.dA b.dA, max a.dB b.dB, max a.dC b.dC,
    max a.hA b.hA, max a.hB b.hB, max a.hC b.hC⟩

theorem Stats.Regular.combine {a b : Stats} (r : a.Regular) (s : b.Regular) :
    (a.combine b).Regular := by
  have ab := le_max_left a.b b.b
  have bb := le_max_right a.b b.b
  obtain ⟨da, db, dc⟩ := a.d_bounds
  obtain ⟨ea, eb, ec⟩ := b.d_bounds
  have ac := r.d_le.trans ab
  have bc := s.d_le.trans bb
  refine ⟨max_le r.b_le s.b_le, ?_, ?_, max_le_max r.hAB s.hAB, max_le_max r.hAC s.hAC,
    max_le_max r.hBA s.hBA, max_le_max r.hBC s.hBC, max_le_max r.hCA s.hCA,
    max_le_max r.hCB s.hCB, r.b_nonneg.trans ab⟩
  · dsimp only [Stats.combine]
    exact max_le (by linarith only [ab, r.u_le]) (by linarith only [bb, s.u_le])
  · exact max_le (max_le (da.trans ac) (ea.trans bc))
      (max_le (max_le (db.trans ac) (eb.trans bc)) (max_le (dc.trans ac) (ec.trans bc)))

inductive Menu where
  | ask {α : Type} [Fintype α] (a b c : Row α)
  | join (left right : Menu)

namespace Menu

def stats : Menu → Stats
  | @Menu.ask α inst a b c => @Row.stats α inst a b c
  | .join l r => l.stats.combine r.stats

theorem regular (m : Menu) : m.stats.Regular := by
  induction m with
  | ask a b c => exact Row.regular a b c
  | join _ _ l r => exact l.combine r

/-- Apply the tests of (5) separately at every leaf, always to the same law. -/
def tests : Menu → Law → Prop
  | @Menu.ask α inst a b c, q => Covers (@Row.stats α inst a b c) q
  | .join l r, q => l.tests q ∧ r.tests q

theorem tests_iff (m : Menu) (q : Law) : m.tests q ↔ Covers m.stats q := by
  induction m with
  | ask _ _ _ => rfl
  | join l r hl hr =>
    rw [tests, hl, hr, stats]
    simp only [Covers, Stats.combine, max_le_iff, and_assoc, and_left_comm, and_comm]

def Budget (m : Menu) (F P : ℝ) : Prop :=
  ∃ q : Law, q.Valid ∧ m.tests q ∧ q.Within F P

theorem budget_iff (m : Menu) (F P : ℝ) : m.Budget F P ↔ Meets m.stats F P := by
  simp only [Budget, Meets, tests_iff]

theorem projection (m : Menu) (F P : ℝ) :
    m.Budget F P ↔ m.stats.BEnd ≤ F ∧ m.stats.BPre ≤ P ∧
      3 * m.stats.b + 2 * m.stats.H₂ ≤ 4 * F + 3 * P :=
  (m.budget_iff F P).trans (eq13 m.regular F P)

theorem optima (m : Menu) :
    IsLeast {f | ∃ p, m.Budget f p} m.stats.BEnd ∧
    IsLeast {p | ∃ f, m.Budget f p} m.stats.BPre := by
  simp only [budget_iff]
  exact individual m.regular

theorem simultaneous (m : Menu) :
    m.Budget (25 / 23 * m.stats.BEnd) (25 / 23 * m.stats.BPre) :=
  (m.budget_iff _ _).mpr (factor m.regular)

end Menu

/-! ## Sharpness from the three actual questions -/

namespace Example

private theorem fin3_ne : (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 ∧
    (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 := by decide

/-- Uniform on the two answers different from the input. -/
def exclusion (j : Fin 3) : Row (Fin 3) where
  mass i := if i = j then 0 else 1 / 2
  nonneg i := by dsimp only; split <;> norm_num
  total := by
    have h : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases h j with rfl | rfl | rfl <;> norm_num [Fin.sum_univ_three, fin3_ne]

def fair : Row (Fin 2) where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num [Fin.sum_univ_two]

def zeroBit : Row (Fin 2) where
  mass i := if i = 0 then 1 else 0
  nonneg i := by dsimp only; split <;> norm_num
  total := by norm_num [Fin.sum_univ_two]

def exclude := Menu.ask (exclusion 0) (exclusion 1) (exclusion 2)
def coinA := Menu.ask fair zeroBit zeroBit
def coinB := Menu.ask zeroBit fair zeroBit
def witness := exclude.join (coinA.join coinB)

theorem exclude_stats : exclude.stats = ⟨1, 1/2, 1/2, 1/2, 1/2, 0, 0, 0⟩ := by
  norm_num [exclude, Menu.stats, Row.stats, Row.tv, Row.excess, Row.common, Row.high,
    Fin.sum_univ_three, exclusion, fin3_ne, max_def, min_def]

theorem coinA_stats : coinA.stats = ⟨1/2, 1/2, 0, 1/2, 1/2, 1/2, 0, 0⟩ := by
  norm_num [coinA, Menu.stats, Row.stats, Row.tv, Row.excess, Row.common, Row.high,
    Fin.sum_univ_two, fair, zeroBit, max_def, min_def]

theorem coinB_stats : coinB.stats = ⟨1/2, 1/2, 1/2, 0, 1/2, 0, 1/2, 0⟩ := by
  norm_num [coinB, Menu.stats, Row.stats, Row.tv, Row.excess, Row.common, Row.high,
    Fin.sum_univ_two, fair, zeroBit, max_def, min_def]

theorem witness_stats : witness.stats = ⟨1, 1/2, 1/2, 1/2, 1/2, 1/2, 1/2, 0⟩ := by
  rw [witness, Menu.stats, Menu.stats, exclude_stats, coinA_stats, coinB_stats]
  norm_num [Stats.combine, max_def]

theorem values : witness.stats.b = 1 ∧ witness.stats.H₂ = 1 ∧ witness.stats.Y = 1 ∧
    witness.stats.BEnd = 2/5 ∧ witness.stats.BPre = 1 := by
  rw [witness_stats]
  norm_num [Stats.BEnd, Stats.BPre, Stats.Y, Stats.s, Stats.d, Stats.h, Stats.H, Stats.H₂, max_def]

theorem frontier (F P : ℝ) :
    witness.Budget F P ↔ 2/5 ≤ F ∧ 1 ≤ P ∧ 5 ≤ 4 * F + 3 * P := by
  obtain ⟨b, h, _, e, p⟩ := values
  rw [Menu.projection, b, h, e, p]
  norm_num

theorem endpoints :
    (∀ F, witness.Budget F 1 ↔ 1/2 ≤ F) ∧
    (∀ P, witness.Budget (2/5) P ↔ 17/15 ≤ P) := by
  constructor <;> intro x <;> rw [frontier] <;> constructor
  · rintro ⟨_, _, h⟩
    linarith
  · intro h
    exact ⟨by linarith, le_rfl, by linarith⟩
  · rintro ⟨_, _, h⟩
    linarith
  · intro h
    exact ⟨le_rfl, by linarith, by linarith⟩

theorem relative (k : ℝ) :
    witness.Budget (k * witness.stats.BEnd) (k * witness.stats.BPre) ↔ 25/23 ≤ k := by
  obtain ⟨_, _, _, e, p⟩ := values
  rw [frontier, e, p]
  constructor
  · rintro ⟨_, _, h⟩
    linarith
  · intro h
    exact ⟨by linarith, by linarith, by linarith⟩

/-- One binary question that separates C perfectly. -/
def oneBit : Row (Fin 2) where
  mass i := if i = 0 then 0 else 1
  nonneg i := by dsimp only; split <;> norm_num
  total := by norm_num [Fin.sum_univ_two]

def separator := Menu.ask zeroBit zeroBit oneBit

/-- Equality at the kink of the last affine estimate alone does not
force the worst ratio, even with Y and the prefix minimum unchanged. -/
theorem separator_check :
    separator.stats.b = 1 ∧ separator.stats.H₂ = 1 ∧ separator.stats.Y = 1 ∧
    separator.stats.BEnd = 1/2 ∧ separator.stats.BPre = 1 ∧
    separator.Budget separator.stats.BEnd separator.stats.BPre := by
  have st : separator.stats = ⟨1, 1, 1, 1, 0, 0, 0, 1⟩ := by
    norm_num [separator, Menu.stats, Row.stats, Row.tv, Row.excess, Row.common, Row.high,
      Fin.sum_univ_two, zeroBit, oneBit, max_def, min_def]
  rw [Menu.projection, st]
  norm_num [Stats.BEnd, Stats.BPre, Stats.Y, Stats.s, Stats.d, Stats.h, Stats.H, Stats.H₂, max_def]

end Example

/-- The least universal factor relative to the two attained marginal minima.
The statement does not mention the formulas for those minima. -/
theorem sharp :
    IsLeast {k : ℝ | ∀ m : Menu, ∃ f p : ℝ,
      IsLeast {x | ∃ y, m.Budget x y} f ∧ IsLeast {y | ∃ x, m.Budget x y} p ∧
      m.Budget (k * f) (k * p)} (25/23) := by
  constructor
  · intro m
    exact ⟨_, _, m.optima.1, m.optima.2, m.simultaneous⟩
  · intro k hk
    obtain ⟨f, p, hf, hp, budget⟩ := hk Example.witness
    rw [hf.unique Example.witness.optima.1, hp.unique Example.witness.optima.2] at budget
    exact (Example.relative k).mp budget

end LateBudget

#print axioms LateBudget.Stats.top_two
#print axioms LateBudget.eq13
#print axioms LateBudget.individual
#print axioms LateBudget.tight_iff
#print axioms LateBudget.additive
#print axioms LateBudget.Menu.projection
#print axioms LateBudget.Menu.optima
#print axioms LateBudget.Menu.simultaneous
#print axioms LateBudget.Example.values
#print axioms LateBudget.Example.endpoints
#print axioms LateBudget.Example.relative
#print axioms LateBudget.Example.separator_check
#print axioms LateBudget.sharp
