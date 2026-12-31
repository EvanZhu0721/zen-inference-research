import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Chapter 5 (5d)–(5e). All coordinates, costs and distances are in units
of 1/152. Report probabilities are ordinary real probabilities.
-/
noncomputable section
open Finset
namespace ReportGap

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

abbrev Vec := Four ℝ
abbrev Channel (ι : Type) := Four (ι → ℝ)
variable {ι : Type}

def total (r : Vec) := r.a + r.b + r.c + r.d
def dot (r h : Vec) := r.a*h.a + r.b*h.b + r.c*h.c + r.d*h.d
def mix (t : ℝ) (r s : Vec) : Vec :=
  ⟨t*r.a + (1-t)*s.a, t*r.b + (1-t)*s.b,
   t*r.c + (1-t)*s.c, t*r.d + (1-t)*s.d⟩

def m : Vec := ⟨4, 4, 36, 108⟩
def x : Vec := ⟨0, 0, 27, -27⟩
def yes : Vec := ⟨1, 1, 36, 0⟩
def spare : Vec := ⟨3, 3, 0, 108⟩

theorem task :
    total m = 152 ∧ total x = 0 ∧
    yes = (⟨m.a/4+x.a, m.b/4+x.b, m.c/4+x.c, m.d/4+x.d⟩ : Vec) ∧
    spare = (⟨m.a-yes.a, m.b-yes.b, m.c-yes.c, m.d-yes.d⟩ : Vec) ∧
    (1+(1:ℝ)/4)/2 = 5/8 ∧ (1-(1:ℝ)/4)/2 = 3/8 := by
  norm_num [total, m, x, yes, spare]

def pos (v : ℝ) := max v 0
def mass (r : Vec) := pos r.a + pos r.b + pos r.c + pos r.d
def half (r : Vec) := (|r.a| + |r.b| + |r.c| + |r.d|) / 2

def Box (r : Vec) : Prop :=
  (-spare.a ≤ r.a ∧ r.a ≤ m.a + yes.a) ∧
  (-spare.b ≤ r.b ∧ r.b ≤ m.b + yes.b) ∧
  (-spare.c ≤ r.c ∧ r.c ≤ m.c + yes.c) ∧
  (-spare.d ≤ r.d ∧ r.d ≤ m.d + yes.d)

def charge (r : Vec) :=
  pos (r.a - 2*yes.a) + pos (r.b - 2*yes.b) +
  pos (r.c - 2*yes.c) + pos (r.d - 2*yes.d)
def cost (r : Vec) := mass r + charge r

def col (E : Channel ι) (z : ι) : Vec := ⟨E.a z, E.b z, E.c z, E.d z⟩
def Reports (E : Channel ι) (r : Vec) : Prop :=
  ∀ z, dot r (col E z) = dot x (col E z)
def Law [Fintype ι] (w : ι → ℝ) : Prop := (∀ z, 0 ≤ w z) ∧ ∑ z, w z = 1
def Valid [Fintype ι] (E : Channel ι) : Prop :=
  Law E.a ∧ Law E.b ∧ Law E.c ∧ Law E.d

theorem conserved [Fintype ι] {E : Channel ι} (he : Valid E) {r : Vec}
    (hr : Reports E r) : total r = 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := he
  have h := sum_congr (s₁ := (univ : Finset ι)) rfl (fun z _ => hr z)
  simp only [dot, col, sum_add_distrib, ← mul_sum, ha.2, hb.2, hc.2, hd.2, mul_one] at h
  exact h.trans task.2.1

/-! Positive mass, half distance and the two feasible value sets. -/

lemma pos_nonneg (s : ℝ) : 0 ≤ pos s := le_max_right _ _
lemma le_pos (s : ℝ) : s ≤ pos s := le_max_left _ _
lemma pos_of_nonneg {s : ℝ} (h : 0 ≤ s) : pos s = s := max_eq_left h
lemma pos_of_nonpos {s : ℝ} (h : s ≤ 0) : pos s = 0 := max_eq_right h
lemma pos_abs (s : ℝ) : 2 * pos s = |s| + s := by
  rcases le_total 0 s with h|h
  · rw [pos_of_nonneg h, abs_of_nonneg h]; ring
  · rw [pos_of_nonpos h, abs_of_nonpos h]; ring

lemma half_eq {r : Vec} (h : total r = 0) : half r = mass r := by
  unfold total at h
  unfold half mass
  linarith [pos_abs r.a, pos_abs r.b, pos_abs r.c, pos_abs r.d]

lemma mass_nonneg (r : Vec) : 0 ≤ mass r :=
  add_nonneg (add_nonneg (add_nonneg (pos_nonneg _) (pos_nonneg _))
    (pos_nonneg _)) (pos_nonneg _)

lemma charge_nonneg (r : Vec) : 0 ≤ charge r :=
  add_nonneg (add_nonneg (add_nonneg (pos_nonneg _) (pos_nonneg _))
    (pos_nonneg _)) (pos_nonneg _)

def distances (E : Channel ι) : Set ℝ := {v | ∃ r, Reports E r ∧ half r = v}
def prices (E : Channel ι) : Set ℝ := {v | ∃ r, Reports E r ∧ Box r ∧ cost r = v}
def distance (E : Channel ι) := sInf (distances E)
def price (E : Channel ι) := sInf (prices E)
def gap (E : Channel ι) := price E - distance E

/-- In both directions, convert between a kernel vector v and r = x-v. -/
def residual (v : Vec) : Vec := ⟨x.a-v.a, x.b-v.b, x.c-v.c, x.d-v.d⟩

theorem kernel_values (E : Channel ι) :
    distances E = {v | ∃ w, (∀ z, dot w (col E z) = 0) ∧ half (residual w) = v} := by
  ext v
  constructor
  · rintro ⟨r,hr,rfl⟩
    refine ⟨residual r, ?_, ?_⟩
    · intro z
      have hz := hr z
      simp only [residual, dot] at hz ⊢
      linarith
    · simp [residual]
  · rintro ⟨w,hw,rfl⟩
    refine ⟨residual w, ?_, rfl⟩
    intro z
    have hz := hw z
    simp only [residual, dot] at hz ⊢
    linarith

def localCost (v a : ℝ) := pos (-v) + pos (v-2*a)

theorem cost_eq_local {r : Vec} (hz : total r = 0) :
    cost r = localCost r.a yes.a + localCost r.b yes.b +
      localCost r.c yes.c + localCost r.d yes.d := by
  have h (v : ℝ) : pos (-v) = pos v - v := by
    have hn := pos_abs (-v)
    rw [abs_neg] at hn
    linarith [pos_abs v]
  unfold total at hz
  simp only [cost, mass, charge, localCost, h]
  linarith

/-! The channel is a matrix of four rows. Splitting preserves all
report equations, even on vectors outside the price box. -/

def pairRow (w : ℝ) (z : Bool) := if z then w else 1-w
def splitRow (w : ℝ) : Option Bool → ℝ
  | none => 1-w
  | some _ => w/2

def binary (h : Vec) : Channel Bool :=
  ⟨pairRow h.a, pairRow h.b, pairRow h.c, pairRow h.d⟩
def split (h : Vec) : Channel (Option Bool) :=
  ⟨splitRow h.a, splitRow h.b, splitRow h.c, splitRow h.d⟩
def u : Vec := ⟨0, 1, 1, 2/3⟩
def p : Vec := ⟨0, 1, 2/3, 1/3⟩

theorem valid_examples : Valid (binary u) ∧ Valid (binary p) ∧ Valid (split p) := by
  norm_num [Valid, Law, Fintype.sum_option, Fintype.sum_bool, binary, split,
    u, p, pairRow, splitRow, Bool.forall_bool, Option.forall]

theorem binary_eq (h r : Vec) :
    Reports (binary h) r ↔ total r = 0 ∧ dot r h = dot x h := by
  simp only [Reports, Bool.forall_bool, binary, col, pairRow, if_true,
    Bool.false_eq_true, if_false, total, dot, x]
  constructor
  · rintro ⟨hc,hf⟩
    exact ⟨by linarith, hf⟩
  · rintro ⟨ht,hf⟩
    exact ⟨by linarith, hf⟩

theorem split_iff (h r : Vec) : Reports (split h) r ↔ Reports (binary h) r := by
  simp only [Reports, Option.forall, Bool.forall_bool, split, binary, col,
    pairRow, splitRow, if_true, Bool.false_eq_true, if_false, dot]
  constructor
  · rintro ⟨hc,hf,_⟩
    exact ⟨hc, by linarith⟩
  · rintro ⟨hc,hf⟩
    exact ⟨hc, by linarith, by linarith⟩

theorem split_sets (h : Vec) :
    distances (split h) = distances (binary h) ∧ prices (split h) = prices (binary h) := by
  simp [distances, prices, split_iff]

theorem targets : dot x u = 9 ∧ dot x p = 9 := by norm_num [dot, x, u, p]

theorem equation_u (r : Vec) :
    Reports (binary u) r ↔ total r = 0 ∧ dot r u = 9 := by rw [binary_eq, targets.1]
theorem equation_p (r : Vec) :
    Reports (binary p) r ↔ total r = 0 ∧ dot r p = 9 := by rw [binary_eq, targets.2]

/-! Lower bounds for all real remainders, then attainment. -/
lemma weighted_le (s w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) : s*w ≤ pos s := by
  calc
    _ ≤ pos s*w := mul_le_mul_of_nonneg_right (le_pos _) h0
    _ ≤ pos s := mul_le_of_le_one_right (pos_nonneg _) h1

theorem distance_bound {h r : Vec} (ht : total r = 0)
    (ha : 0 ≤ h.a ∧ h.a ≤ 1) (hb : 0 ≤ h.b ∧ h.b ≤ 1)
    (hc : 0 ≤ h.c ∧ h.c ≤ 1) (hd : 0 ≤ h.d ∧ h.d ≤ 1) :
    dot r h ≤ half r := by
  rw [half_eq ht]
  exact add_le_add (add_le_add (add_le_add (weighted_le _ _ ha.1 ha.2)
    (weighted_le _ _ hb.1 hb.2)) (weighted_le _ _ hc.1 hc.2))
    (weighted_le _ _ hd.1 hd.2)

theorem nine_u {r : Vec} (h : Reports (binary u) r) : 9 ≤ half r := by
  obtain ⟨ht,he⟩ := (equation_u r).mp h
  rw [← he]
  apply distance_bound ht <;> norm_num [u]

theorem nine_p {r : Vec} (h : Reports (binary p) r) : 9 ≤ half r := by
  obtain ⟨ht,he⟩ := (equation_p r).mp h
  rw [← he]
  apply distance_bound ht <;> norm_num [p]

lemma negative_ad {r : Vec} (ht : total r = 0) : -r.a-r.d ≤ mass r := by
  unfold total at ht
  unfold mass
  linarith [le_pos r.b, le_pos r.c, pos_nonneg r.a, pos_nonneg r.d]

theorem five_e {r : Vec} (h : Reports (binary p) r) (b : Box r) :
    27 = -2*r.a+r.b-r.d ∧ -2*r.a+r.b-r.d ≤ mass r + 3 + 2 + pos (r.b-2) := by
  obtain ⟨ht,he⟩ := (equation_p r).mp h
  have hmin : -3 ≤ r.a := b.1.1
  have hn := negative_ad ht
  unfold total at ht
  simp only [dot, p] at he
  constructor <;> linarith [le_pos (r.b-2)]

theorem price_p_bound {r : Vec} (h : Reports (binary p) r) (b : Box r) :
    22 ≤ cost r := by
  obtain ⟨he,hl⟩ := five_e h b
  unfold cost charge
  simp only [yes, mul_one]
  linarith [pos_nonneg (r.a-2), pos_nonneg (r.c-2*36), pos_nonneg (r.d-2*0)]

theorem five_e_u {r : Vec} (h : Reports (binary u) r) (b : Box r) :
    27 = -3*r.a-r.d ∧ -3*r.a-r.d ≤ mass r + 6 := by
  obtain ⟨ht,he⟩ := (equation_u r).mp h
  have hmin : -3 ≤ r.a := b.1.1
  have hn := negative_ad ht
  unfold total at ht
  simp only [dot, u] at he
  constructor <;> linarith

theorem price_u_bound {r : Vec} (h : Reports (binary u) r) (b : Box r) :
    21 ≤ cost r := by
  obtain ⟨he,hl⟩ := five_e_u h b
  unfold cost
  linarith [charge_nonneg r]

def nearest : Vec := ⟨-9,9,0,0⟩
def paidU : Vec := ⟨-3,0,21,-18⟩
def paidP : Vec := ⟨-3,2,20,-19⟩

theorem near_witness :
    Reports (binary u) nearest ∧ Reports (binary p) nearest ∧
    half nearest = 9 ∧ ¬Box nearest := by
  rw [equation_u, equation_p]
  norm_num [dot, total, nearest, u, p, half, Box, m, yes, spare]

theorem paid_u_witness : Reports (binary u) paidU ∧ Box paidU ∧ cost paidU = 21 := by
  rw [equation_u]
  norm_num [dot, total, u, paidU, Box, m, yes, spare, cost, mass, charge, pos,
    max_def]

theorem paid_p_witness : Reports (binary p) paidP ∧ Box paidP ∧ cost paidP = 22 := by
  rw [equation_p]
  norm_num [dot, total, p, paidP, Box, m, yes, spare, cost, mass, charge, pos,
    max_def]

theorem minima_u :
    IsLeast (distances (binary u)) 9 ∧ IsLeast (prices (binary u)) 21 := by
  refine ⟨⟨⟨nearest, near_witness.1, near_witness.2.2.1⟩, ?_⟩,
    ⟨⟨paidU, paid_u_witness⟩, ?_⟩⟩
  · rintro _ ⟨r,h,rfl⟩
    exact nine_u h
  · rintro _ ⟨r,h,b,rfl⟩
    exact price_u_bound h b

theorem minima_p :
    IsLeast (distances (binary p)) 9 ∧ IsLeast (prices (binary p)) 22 := by
  refine ⟨⟨⟨nearest, near_witness.2.1, near_witness.2.2.1⟩, ?_⟩,
    ⟨⟨paidP, paid_p_witness⟩, ?_⟩⟩
  · rintro _ ⟨r,h,rfl⟩
    exact nine_p h
  · rintro _ ⟨r,h,b,rfl⟩
    exact price_p_bound h b

theorem minima_split :
    IsLeast (distances (split p)) 9 ∧ IsLeast (prices (split p)) 22 := by
  rw [(split_sets p).1, (split_sets p).2]
  exact minima_p

theorem table :
    (distance (binary u) = 9 ∧ price (binary u) = 21 ∧ gap (binary u) = 12) ∧
    (distance (binary p) = 9 ∧ price (binary p) = 22 ∧ gap (binary p) = 13) ∧
    (distance (split p) = 9 ∧ price (split p) = 22 ∧ gap (split p) = 13) := by
  norm_num [gap, price, distance, minima_u.1.csInf_eq, minima_u.2.csInf_eq,
    minima_p.1.csInf_eq, minima_p.2.csInf_eq, minima_split.1.csInf_eq, minima_split.2.csInf_eq]

/-! Report labels, distinct row laws and a column basis certificate. -/
open scoped Classical in
def rows (E : Channel ι) := ( {E.a, E.b, E.c, E.d} : Finset (ι → ℝ) ).card

lemma four_rows {E : Channel ι}
    (ab : E.a ≠ E.b) (ac : E.a ≠ E.c) (ad : E.a ≠ E.d)
    (bc : E.b ≠ E.c) (bd : E.b ≠ E.d) (cd : E.c ≠ E.d) :
    rows E = 4 := by
  classical
  unfold rows
  rw [card_insert_of_not_mem (by simp [ab, ac, ad]),
      card_insert_of_not_mem (by simp [bc, bd]),
      card_insert_of_not_mem (by simp [cd]), card_singleton]

lemma three_rows {E : Channel ι} (bc : E.b = E.c)
    (ab : E.a ≠ E.b) (ad : E.a ≠ E.d) (bd : E.b ≠ E.d) : rows E = 3 := by
  classical
  unfold rows
  rw [← bc, insert_idem, card_insert_of_not_mem (by simp [ab,ad]),
      card_insert_of_not_mem (by simp [bd]), card_singleton]

theorem counts :
    Fintype.card Bool = 2 ∧ Fintype.card (Option Bool) = 3 ∧
    rows (binary u) = 3 ∧ rows (binary p) = 4 ∧ rows (split p) = 4 := by
  classical
  refine ⟨Fintype.card_bool, by simp, ?_, ?_, ?_⟩
  · apply three_rows (E := binary u) rfl <;> intro h <;> have := congrFun h true <;>
      norm_num [binary, u, pairRow] at this
  · apply four_rows <;> intro h <;> have := congrFun h true <;>
      norm_num [binary, p, pairRow] at this
  · apply four_rows <;> intro h <;> have := congrFun h none <;>
      norm_num [split, p, splitRow] at this

def combination (v w : Vec) (s t : ℝ) : Vec :=
  ⟨s*v.a+t*w.a, s*v.b+t*w.b, s*v.c+t*w.c, s*v.d+t*w.d⟩

def ColumnBasis (E : Channel ι) (i j : ι) : Prop :=
  (∀ s t, combination (col E i) (col E j) s t = ⟨0,0,0,0⟩ → s = 0 ∧ t = 0) ∧
  ∀ z, ∃ s t, col E z = combination (col E i) (col E j) s t

lemma binary_basis {h : Vec} (ha : h.a = 0) (hb : h.b = 1) :
    ColumnBasis (binary h) true false := by
  constructor
  · intro s t e
    have ea := congrArg Four.a e
    have eb := congrArg Four.b e
    simp [combination, col, binary, pairRow, ha, hb] at ea eb
    exact ⟨eb,ea⟩
  · intro z
    cases z
    · exact ⟨0,1, by simp [combination, col]⟩
    · exact ⟨1,0, by simp [combination, col]⟩

theorem bases : ColumnBasis (binary u) true false ∧ ColumnBasis (binary p) true false ∧
    ColumnBasis (split p) (some true) none := by
  refine ⟨binary_basis rfl rfl, binary_basis rfl rfl, ?_, ?_⟩
  · intro s t e
    have ea := congrArg Four.a e
    have eb := congrArg Four.b e
    norm_num [combination, col, split, p, splitRow] at ea eb
    exact ⟨by linarith, ea⟩
  · intro z
    cases z
    · exact ⟨0,1, by simp [combination, col]⟩
    · exact ⟨1,0, by simp [combination, col, split, splitRow]⟩

/-!
A direct upper bound, independent of the score reduction in the appendix.
For any report-preserving remainder r, mix r with x. Limit the retained
positive mass to either 3 or 5. Keeping at most two thirds of r protects
the last two coordinates even if r lies far outside the box.
-/
lemma pos_add_le (s t : ℝ) : pos (s+t) ≤ pos s + pos t :=
  max_le (add_le_add (le_pos s) (le_pos t)) (add_nonneg (pos_nonneg _) (pos_nonneg _))

lemma pos_scale {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : pos (t*s) ≤ t * pos s :=
  max_le (mul_le_mul_of_nonneg_left (le_pos s) ht) (mul_nonneg ht (pos_nonneg s))

lemma pos_mix {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (s v : ℝ) :
    pos (t*s + (1-t)*v) ≤ t*pos s + (1-t)*pos v :=
  (pos_add_le _ _).trans (add_le_add (pos_scale ht _) (pos_scale (sub_nonneg.mpr ht') _))

lemma mix_mass {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (r s : Vec) :
    mass (mix t r s) ≤ t*mass r + (1-t)*mass s := by
  unfold mass mix
  dsimp only
  linarith only [pos_mix ht ht' r.a s.a, pos_mix ht ht' r.b s.b,
    pos_mix ht ht' r.c s.c, pos_mix ht ht' r.d s.d]

lemma mix_reports {E : Channel ι} {r : Vec} (hr : Reports E r) (t : ℝ) :
    Reports E (mix t r x) := by
  intro z
  calc
    _ = t * dot r (col E z) + (1-t) * dot x (col E z) := by
      simp only [dot, mix]; ring
    _ = _ := by rw [hr z]; ring

lemma component_bounds {r : Vec} (h : total r = 0) :
    (-mass r ≤ r.a ∧ r.a ≤ mass r) ∧ (-mass r ≤ r.b ∧ r.b ≤ mass r) ∧
    (-mass r ≤ r.c ∧ r.c ≤ mass r) ∧ (-mass r ≤ r.d ∧ r.d ≤ mass r) := by
  unfold total at h
  unfold mass
  have ha := le_pos r.a
  have hb := le_pos r.b
  have hc := le_pos r.c
  have hd := le_pos r.d
  have ha' := pos_nonneg r.a
  have hb' := pos_nonneg r.b
  have hc' := pos_nonneg r.c
  have hd' := pos_nonneg r.d
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma scaled_bounds {s t v k : ℝ} (hs : -v ≤ s ∧ s ≤ v)
    (ht : 0 ≤ t) (hk : t*v ≤ k) : -k ≤ t*s ∧ t*s ≤ k := by
  constructor
  · linarith only [hk, mul_le_mul_of_nonneg_left hs.1 ht]
  · exact (mul_le_mul_of_nonneg_left hs.2 ht).trans hk

lemma spill {a b k : ℝ} (hs : pos a + pos b ≤ k) (hk : 2 ≤ k) :
    pos (a-2) + pos (b-2) ≤ k-2 := by
  have ha := le_pos a
  have hb := le_pos b
  have ha' := pos_nonneg a
  have hb' := pos_nonneg b
  unfold pos at *
  rw [max_def (a-2), max_def (b-2)]
  split_ifs <;> linarith

lemma scaled_spill {t k : ℝ} {r : Vec} (ht : 0 ≤ t) (hk : 2 ≤ k)
    (hcap : t*mass r ≤ k) : pos (t*r.a-2) + pos (t*r.b-2) ≤ k-2 := by
  apply spill _ hk
  apply (add_le_add (pos_scale ht _) (pos_scale ht _)).trans
  rw [← mul_add]
  apply le_trans _ hcap
  apply mul_le_mul_of_nonneg_left _ ht
  unfold mass
  linarith [pos_nonneg r.c, pos_nonneg r.d]

lemma mix_box_cost {t fee : ℝ} {r : Vec} (hz : total r = 0)
    (ht : 0 ≤ t) (ht' : t ≤ 2/3) (hcap : t*mass r ≤ 5)
    (ha : -3 ≤ t*r.a) (hb : -3 ≤ t*r.b)
    (hfee : pos (t*r.a-2) + pos (t*r.b-2) ≤ fee) :
    Box (mix t r x) ∧ cost (mix t r x) ≤ t*mass r + (1-t)*27 + fee := by
  obtain ⟨a,b,c,d⟩ := component_bounds hz
  have ua := (scaled_bounds a ht hcap).2
  have ub := (scaled_bounds b ht hcap).2
  obtain ⟨lc,uc⟩ := scaled_bounds c ht hcap
  obtain ⟨ld,ud⟩ := scaled_bounds d ht hcap
  constructor
  · norm_num [Box, mix, x, spare, m, yes]
    exact ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hx : mass x = 27 := by norm_num [mass, x, pos, max_def]
    refine add_le_add ?_ ?_
    · rw [← hx]
      exact mix_mass ht (by linarith) _ _
    · norm_num [charge, mix, x, yes]
      rw [pos_of_nonpos (s := t*r.c+(1-t)*27-72) (by linarith),
          pos_of_nonpos (s := t*r.d + -((1-t)*27)) (by linarith), add_zero, add_zero]
      exact hfee

/-- A uniform quadratic certificate. In the capped branch, multiply by
M and complete the square. No division is needed when M is zero. -/
lemma choose_scale {M k fee B : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ k)
    (hsmall : 9 + fee ≤ B) (hquad : (27+k+fee-B)^2 ≤ 108*k) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2/3 ∧ t*M ≤ k ∧
      t*M + (1-t)*27 + fee ≤ M+B := by
  by_cases h : (2/3)*M ≤ k
  · exact ⟨2/3, by norm_num, le_rfl, h, by linarith⟩
  · have hp : 0 < M := by linarith
    have e : k / M * M = k := div_mul_cancel₀ _ hp.ne'
    refine ⟨k/M, div_nonneg hk hm, (div_le_iff hp).mpr (by linarith), e.le, ?_⟩
    rw [e]
    apply le_of_mul_le_mul_right _ hp
    linarith only [sq_nonneg (2*M-(27+k+fee-B)), hquad, e]

theorem lift_thirteen {E : Channel ι} {r : Vec}
    (hr : Reports E r) (hz : total r = 0) :
    ∃ y, Reports E y ∧ Box y ∧ cost y ≤ mass r + 13 := by
  obtain ⟨t,ht,hu,hcap,hs⟩ := choose_scale (k := 3) (fee := 1) (B := 13)
    (mass_nonneg r) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a,b,_⟩ := component_bounds hz
  have ha := (scaled_bounds a ht hcap).1
  have hb := (scaled_bounds b ht hcap).1
  have hfee := scaled_spill ht (by norm_num) hcap
  obtain ⟨hb',hc⟩ := mix_box_cost (fee := 1) hz ht hu (by linarith) ha hb (by linarith)
  exact ⟨_, mix_reports hr t, hb', hc.trans hs⟩

/-- Once one small coordinate vanishes, the other is either a debit
(no excess charge) or a credit (its upper box endpoint is 5). -/
lemma lift_twelve_one {E : Channel ι} {r : Vec}
    (hr : Reports E r) (hz : total r = 0) (h0 : r.a = 0 ∨ r.b = 0) :
    ∃ y, Reports E y ∧ Box y ∧ cost y ≤ mass r + 12 := by
  have signs : (r.a ≤ 0 ∧ r.b ≤ 0) ∨ (0 ≤ r.a ∧ 0 ≤ r.b) := by
    rcases h0 with h|h
    · rw [h]
      simp [le_total]
    · rw [h]
      simp [le_total]
  rcases signs with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨t,ht,hu,hcap,hs⟩ := choose_scale (k := 3) (fee := 0) (B := 12)
      (mass_nonneg r) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨a,b,_⟩ := component_bounds hz
    have la := (scaled_bounds a ht hcap).1
    have lb := (scaled_bounds b ht hcap).1
    have hfee : pos (t*r.a-2) + pos (t*r.b-2) ≤ 0 := by
      have ua := mul_nonpos_of_nonneg_of_nonpos ht ha
      have ub := mul_nonpos_of_nonneg_of_nonpos ht hb
      rw [pos_of_nonpos (s := t*r.a-2) (by linarith),
          pos_of_nonpos (s := t*r.b-2) (by linarith), add_zero]
    obtain ⟨hbox,hc⟩ := mix_box_cost hz ht hu (by linarith) la lb hfee
    exact ⟨_, mix_reports hr t, hbox, hc.trans hs⟩
  · obtain ⟨t,ht,hu,hcap,hs⟩ := choose_scale (k := 5) (fee := 3) (B := 12)
      (mass_nonneg r) (by norm_num) (by norm_num) (by norm_num)
    have la : -3 ≤ t*r.a := by linarith [mul_nonneg ht ha]
    have lb : -3 ≤ t*r.b := by linarith [mul_nonneg ht hb]
    have hfee := scaled_spill ht (by norm_num) hcap
    obtain ⟨hbox,hc⟩ := mix_box_cost (fee := 3) hz ht hu hcap la lb (by linarith)
    exact ⟨_, mix_reports hr t, hbox, hc.trans hs⟩

lemma duplicate {E : Channel ι} (h : rows E ≤ 3) :
    E.a = E.b ∨ E.a = E.c ∨ E.a = E.d ∨ E.b = E.c ∨ E.b = E.d ∨ E.c = E.d := by
  by_contra hn
  push_neg at hn
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := hn
  rw [four_rows ab ac ad bc bd cd] at h
  exact (by decide : ¬(4:ℕ) ≤ 3) h

/-- Pool the signed coordinates of equal rows. If the two large rows
coincide, the target itself has zero report totals. -/
lemma pool {E : Channel ι} {r : Vec} (hr : Reports E r) (he : rows E ≤ 3) :
    ∃ s : Vec, Reports E s ∧ mass s ≤ mass r ∧ (s.a = 0 ∨ s.b = 0) := by
  have hzero : pos 0 = 0 := pos_of_nonneg le_rfl
  rcases duplicate he with h|h|h|h|h|h
  · refine ⟨⟨0,r.a+r.b,r.c,r.d⟩, ?_, ?_, Or.inl rfl⟩
    · intro z
      rw [← hr z]
      simp only [dot, col, h]; ring
    · simp only [mass, hzero]; linarith [pos_add_le r.a r.b]
  · refine ⟨⟨0,r.b,r.a+r.c,r.d⟩, ?_, ?_, Or.inl rfl⟩
    · intro z
      rw [← hr z]
      simp only [dot, col, h]; ring
    · simp only [mass, hzero]; linarith [pos_add_le r.a r.c]
  · refine ⟨⟨0,r.b,r.c,r.a+r.d⟩, ?_, ?_, Or.inl rfl⟩
    · intro z
      rw [← hr z]
      simp only [dot, col, h]; ring
    · simp only [mass, hzero]; linarith [pos_add_le r.a r.d]
  · refine ⟨⟨r.a,0,r.b+r.c,r.d⟩, ?_, ?_, Or.inr rfl⟩
    · intro z
      rw [← hr z]
      simp only [dot, col, h]; ring
    · simp only [mass, hzero]; linarith [pos_add_le r.b r.c]
  · refine ⟨⟨r.a,0,r.c,r.b+r.d⟩, ?_, ?_, Or.inr rfl⟩
    · intro z
      rw [← hr z]
      simp only [dot, col, h]; ring
    · simp only [mass, hzero]; linarith [pos_add_le r.b r.d]
  · refine ⟨⟨0,0,0,0⟩, ?_, ?_, Or.inl rfl⟩
    · intro z
      simp only [dot, col, h, x]; ring
    · simpa only [mass, hzero, add_zero] using mass_nonneg r

theorem lift_twelve [Fintype ι] {E : Channel ι} (he : Valid E) (h : rows E ≤ 3)
    {r : Vec} (hr : Reports E r) :
    ∃ y, Reports E y ∧ Box y ∧ cost y ≤ mass r + 12 := by
  obtain ⟨s,hs,hle,h0⟩ := pool hr h
  obtain ⟨y,hy,hb,hc⟩ := lift_twelve_one hs (conserved he hs) h0
  exact ⟨y,hy,hb,hc.trans (add_le_add hle le_rfl)⟩

/-! Pass from each real remainder to the infima without requiring an
optimizer for an arbitrary monitor. The two displayed maximizers do
have optimizers by the separate minimum certificates above. -/
lemma price_le {E : Channel ι} {y : Vec} (hy : Reports E y) (hb : Box y) :
    price E ≤ cost y := by
  refine csInf_le (s := prices E) ⟨0, ?_⟩ ⟨y,hy,hb,rfl⟩
  rintro _ ⟨r,_,_,rfl⟩
  exact add_nonneg (mass_nonneg _) (charge_nonneg _)

lemma gap_from_lift [Fintype ι] {E : Channel ι} (he : Valid E) {B : ℝ}
    (lift : ∀ r, Reports E r → ∃ y, Reports E y ∧ Box y ∧ cost y ≤ mass r + B) :
    gap E ≤ B := by
  have h : price E - B ≤ distance E := by
    refine le_csInf (s := distances E) ⟨_,x,fun _ => rfl,rfl⟩ ?_
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨y,hy,hb,hc⟩ := lift r hr
    rw [half_eq (conserved he hr)]
    linarith only [price_le hy hb, hc]
  unfold gap
  linarith

theorem ceiling_three [Fintype ι] {E : Channel ι} (he : Valid E) (h : rows E ≤ 3) :
    gap E ≤ 12 :=
  gap_from_lift he (fun _ hr => lift_twelve he h hr)

theorem ceiling_all [Fintype ι] {E : Channel ι} (he : Valid E) : gap E ≤ 13 :=
  gap_from_lift he (fun _ hr => lift_thirteen hr (conserved he hr))

def gaps (bound : ℕ) : Set ℝ :=
  {v | ∃ (ι : Type) (_ : Fintype ι) (E : Channel ι), Valid E ∧ rows E ≤ bound ∧ gap E = v}

theorem sharp_three : IsGreatest (gaps 3) 12 := by
  refine ⟨⟨Bool, inferInstance, binary u, valid_examples.1, counts.2.2.1.le, table.1.2.2⟩, ?_⟩
  rintro _ ⟨ι,inst,E,hv,hn,rfl⟩
  exact ceiling_three hv hn

theorem sharp_all : IsGreatest
    {v | ∃ (ι : Type) (_ : Fintype ι) (E : Channel ι), Valid E ∧ gap E = v} 13 := by
  refine ⟨⟨Bool, inferInstance, binary p, valid_examples.2.1, table.2.1.2.2⟩, ?_⟩
  rintro _ ⟨ι,inst,E,hv,rfl⟩
  exact ceiling_all hv

/-!
An independent check of the three expressions in appendix (4).
These are evaluated on the unmerged data. The direct ceilings above
did not use the score representation or its reduction to these cases.
-/
namespace Formula

inductive Site where
  | one | two | three | four
  deriving DecidableEq
open Site

def atSite (v : Vec) : Site → ℝ
  | one => v.a
  | two => v.b
  | three => v.c
  | four => v.d

def outside (f : ℝ → ℝ) (k j : Site) : ℝ :=
  let term := fun i => if i = k ∨ i = j then 0 else f (atSite x i)
  term one + term two + term three + term four

def U (k j : Site) := outside pos k j
def V (k j : Site) := outside (fun v => pos (-v)) k j
def P (k : Site) := U k k
def Q (k : Site) := V k k
def C (k : Site) := atSite spare k
def A (k : Site) := C k + atSite x k
def B (k : Site) := 2 * atSite yes k - atSite x k

def H (k : Site) (R : ℝ) := (1-1/R)*Q k - (R-1)*A k
def S (j : Site) (R : ℝ) := (1-1/R)*P j - (R-1)*B j - pos (R-2)*C j
def J (k j : Site) (R : ℝ) :=
  (1-2/R)*V k j + U k j/R - (R-2)*A k - B j

lemma data (k : Site) :
    3 ≤ A k ∧ 2 ≤ B k ∧ 5 ≤ B k + C k ∧ 0 ≤ C k ∧ P k ≤ 27 ∧ Q k ≤ 27 := by
  cases k <;> norm_num [A, B, C, P, Q, U, V, outside, atSite, x, spare, yes, pos, max_def]

lemma outside_le (k j : Site) : U k j ≤ 27 ∧ V k j ≤ 27 := by
  cases k <;> cases j <;> norm_num [U, V, outside, atSite, x, pos, max_def]

theorem H_le (k : Site) {R : ℝ} (hr : 1 ≤ R) : H k R ≤ 12 := by
  obtain ⟨ha,_,_,_,_,hq⟩ := data k
  have hp : 0 < R := by linarith
  have hm := sub_nonneg.mpr hr
  have e : R*H k R = (R-1)*Q k - R*(R-1)*A k := by
    unfold H
    field_simp [hp.ne']
    ring
  apply le_of_mul_le_mul_left _ hp
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left hq hm,
    mul_le_mul_of_nonneg_left ha (mul_nonneg hp.le hm), sq_nonneg (R-3)]

lemma S_scaled (j : Site) {R : ℝ} (hp : 0 < R) :
    R*S j R = (R-1)*P j - R*((R-1)*B j + pos (R-2)*C j) := by
  unfold S
  field_simp [hp.ne']
  ring

theorem S_low (j : Site) {R : ℝ} (hr : 1 ≤ R) (hu : R ≤ 2) :
    S j R ≤ 23/2 := by
  obtain ⟨_,hb,_,_,hP,_⟩ := data j
  have hp : 0 < R := by linarith
  have hm := sub_nonneg.mpr hr
  apply le_of_mul_le_mul_left _ hp
  rw [S_scaled j hp, pos_of_nonpos (sub_nonpos.mpr hu)]
  linarith only [mul_le_mul_of_nonneg_left hP hm,
    mul_le_mul_of_nonneg_left hb (mul_nonneg hp.le hm),
    mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 27-4*R by linarith)]

theorem S_high (j : Site) {R : ℝ} (hr : 2 ≤ R) :
    S j R ≤ 35 - 6*Real.sqrt 15 := by
  obtain ⟨_,hb,hbc,_,hP,_⟩ := data j
  have hp : 0 < R := by linarith
  have hm := sub_nonneg.mpr hr
  have hc : 5*R-8 ≤ (R-1)*B j + (R-2)*C j := by
    linarith only [hb, mul_le_mul_of_nonneg_left hbc hm]
  apply le_of_mul_le_mul_left _ hp
  rw [S_scaled j hp, pos_of_nonneg hm]
  linarith only [mul_le_mul_of_nonneg_left hP (show 0 ≤ R-1 by linarith),
    mul_le_mul_of_nonneg_left hc hp.le, sq_nonneg (5*R-3*Real.sqrt 15),
    Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)]

lemma sqrt_lower : 23 < 6*Real.sqrt 15 := by
  by_contra h
  have hn := Real.sqrt_nonneg 15
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)
  linarith only [hs, mul_nonneg (sub_nonneg.mpr (le_of_not_gt h))
    (show 0 ≤ 23+6*Real.sqrt 15 by linarith)]

theorem S_lt (j : Site) {R : ℝ} (hr : 1 ≤ R) : S j R < 12 := by
  rcases le_total R 2 with hu|hu
  · linarith only [S_low j hr hu]
  · linarith only [S_high j hu, sqrt_lower]

theorem J_le (k j : Site) {R : ℝ} (hr : 2 ≤ R) : J k j R ≤ 13 := by
  obtain ⟨hu,hv⟩ := outside_le k j
  have ha := (data k).1
  have hb := (data j).2.1
  have hp : 0 < R := by linarith
  have hm := sub_nonneg.mpr hr
  have e : R*J k j R = (R-2)*V k j + U k j - R*(R-2)*A k - R*B j := by
    unfold J
    field_simp [hp.ne']
    ring
  apply le_of_mul_le_mul_left _ hp
  rw [e]
  linarith only [hu, mul_le_mul_of_nonneg_left hv hm,
    mul_le_mul_of_nonneg_left ha (mul_nonneg hp.le hm),
    mul_le_mul_of_nonneg_left hb hp.le, sq_nonneg (R-3)]

theorem endpoints :
    H one 3 = 12 ∧ S one 2 = 23/2 ∧ J one two 3 = 13 := by
  norm_num [H, S, J, A, B, C, P, Q, U, V, outside, atSite, x, spare, yes, pos, max_def]

theorem upper_piece_peak :
    ∃ R : ℝ, 2 ≤ R ∧ S one R = 35 - 6*Real.sqrt 15 := by
  let R := 3 * Real.sqrt 15 / 5
  have hr : 2 ≤ R := by dsimp only [R]; linarith [sqrt_lower]
  have hp : 0 < R := by linarith
  refine ⟨R, hr, ?_⟩
  apply mul_left_cancel₀ hp.ne'
  rw [S_scaled one hp, pos_of_nonneg (sub_nonneg.mpr hr)]
  have hP : P one = 27 := by norm_num [P, U, outside, atSite, x, pos, max_def]
  rw [hP, show B one = 2 by norm_num [B, atSite, yes, x], show C one = 3 by rfl]
  dsimp only [R]
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)]

def singles : Set ℝ :=
  {v | v = 0 ∨ ∃ k R, 1 ≤ R ∧ (v = H k R ∨ v = S k R)}
def candidates : Set ℝ :=
  {v | v ∈ singles ∨ ∃ k j R, k ≠ j ∧ 2 ≤ R ∧ v = J k j R}

theorem single_max : IsGreatest singles 12 := by
  refine ⟨Or.inr ⟨one, 3, by norm_num, Or.inl endpoints.1.symm⟩, ?_⟩
  rintro v (rfl | ⟨k,R,hr,rfl|rfl⟩)
  · norm_num
  · exact H_le k hr
  · exact (S_lt k hr).le

theorem joint_max : IsGreatest candidates 13 := by
  refine ⟨Or.inr ⟨one,two,3, by decide, by norm_num, endpoints.2.2.symm⟩, ?_⟩
  rintro v (h | ⟨k,j,R,_,hr,rfl⟩)
  · exact (single_max.2 h).trans (by norm_num)
  · exact J_le k j hr

end Formula

end ReportGap

#print axioms ReportGap.task
#print axioms ReportGap.valid_examples
#print axioms ReportGap.kernel_values
#print axioms ReportGap.cost_eq_local
#print axioms ReportGap.split_iff
#print axioms ReportGap.split_sets
#print axioms ReportGap.counts
#print axioms ReportGap.bases
#print axioms ReportGap.five_e
#print axioms ReportGap.five_e_u
#print axioms ReportGap.minima_u
#print axioms ReportGap.minima_p
#print axioms ReportGap.minima_split
#print axioms ReportGap.table
#print axioms ReportGap.lift_thirteen
#print axioms ReportGap.lift_twelve
#print axioms ReportGap.ceiling_three
#print axioms ReportGap.ceiling_all
#print axioms ReportGap.sharp_three
#print axioms ReportGap.sharp_all
#print axioms ReportGap.Formula.S_low
#print axioms ReportGap.Formula.S_high
#print axioms ReportGap.Formula.upper_piece_peak
#print axioms ReportGap.Formula.single_max
#print axioms ReportGap.Formula.joint_max
