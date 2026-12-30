import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prior certificates for tight repetition

A tagged lottery preserves the two conditional costs and the tariff by
linearity. We first solve the resulting one-dimensional problem for arbitrary
finite families of real bills. We then derive the bills from local tests and
from finite binary purchase trees with full observation of their records.
-/

noncomputable section
namespace TrPrior

/-- Probability of the left branch. Both branches survive. -/
structure Split where
  q : ℝ
  pos : 0 < q
  lt : q < 1

theorem Split.right (t : Split) : 0 < 1 - t.q := sub_pos.mpr t.lt

/-- Conditional bills given the two hidden signs, and the full-record tariff. -/
structure Bill where
  plus : ℝ
  minus : ℝ
  price : ℝ

namespace Bill

def mean (b : Bill) := (b.plus + b.minus) / 2
def d (b : Bill) := (b.plus - b.minus) / 2
def worst (b : Bill) := max b.plus b.minus
def prior (b : Bill) (c : ℝ) := (1+c)/2 * b.plus + (1-c)/2 * b.minus

/-- The lottery tag remains visible in the record. -/
def mix (b e : Bill) (t : Split) : Bill :=
  ⟨t.q * b.plus + (1-t.q) * e.plus,
   t.q * b.minus + (1-t.q) * e.minus,
   t.q * b.price + (1-t.q) * e.price⟩

variable (b e : Bill) (c : ℝ) (t : Split)

theorem affine : b.prior c = b.mean + c * b.d := by
  unfold prior mean d
  ring

theorem prior_one : b.prior 1 = b.plus := by unfold prior; ring
theorem prior_neg_one : b.prior (-1) = b.minus := by unfold prior; ring

theorem prior_le_worst (hl : -1 ≤ c) (hu : c ≤ 1) : b.prior c ≤ b.worst := by
  unfold prior
  have hp : b.plus ≤ b.worst := le_max_left _ _
  have hm : b.minus ≤ b.worst := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+c by linarith),
                 mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hu)]

theorem mix_prior :
    (b.mix e t).prior c = t.q * b.prior c + (1-t.q) * e.prior c := by
  unfold mix prior
  dsimp
  ring

theorem mix_d : (b.mix e t).d = t.q * b.d + (1-t.q) * e.d := by
  unfold mix d
  dsimp
  ring

theorem mix_tight (hb : b.price = b.prior c) (he : e.price = e.prior c) :
    (b.mix e t).price = (b.mix e t).prior c := by
  rw [mix_prior, ← hb, ← he]
  rfl

theorem flat_iff : b.d = 0 ↔ b.plus = b.minus := by
  unfold d
  constructor <;> intro h <;> linarith

theorem flat_worst (h : b.d = 0) : b.prior c = b.worst := by
  unfold worst prior
  rw [(flat_iff b).mp h, max_self]
  ring

/-- The unique balancing probability when the left slope is positive. -/
theorem balance_pos (hb : 0 < b.d) (he : e.d < 0) :
    ∃ t : Split, (b.mix e t).d = 0 ∧
      ∀ u : Split, (b.mix e u).d = 0 → u.q = t.q := by
  have hd : 0 < b.d - e.d := sub_pos.mpr (he.trans hb)
  refine ⟨⟨-e.d / (b.d - e.d), div_pos (neg_pos.mpr he) hd,
    (div_lt_iff hd).mpr (by linarith)⟩, ?_, ?_⟩
  · rw [mix_d]
    dsimp
    linarith only [div_mul_cancel₀ (-e.d) hd.ne']
  · intro u hu
    rw [mix_d] at hu
    exact (eq_div_iff hd.ne').mpr (by linarith)

/-- Preserve the left strategy with positive probability in either orientation. -/
theorem balance (h : (0 < b.d ∧ e.d < 0) ∨ (b.d < 0 ∧ 0 < e.d)) :
    ∃ t : Split, (b.mix e t).d = 0 := by
  rcases h with ⟨hb, he⟩ | ⟨hb, he⟩
  · obtain ⟨u, hu, _⟩ := balance_pos b e hb he
    exact ⟨u, hu⟩
  · obtain ⟨u, hu, _⟩ := balance_pos e b he hb
    refine ⟨⟨1-u.q, u.right, by linarith [u.pos]⟩, ?_⟩
    rw [mix_d] at hu ⊢
    dsimp
    linarith only [hu]

/-- Crossing half-lines. The upper witness is strictly overpriced at the
lower threshold. Balancing makes this strict gap a gap over both signs. -/
theorem cross {l : ℝ} (hb : 0 < b.d) (he : e.d < 0)
    (eq : b.price = b.prior l) (gap : e.prior l < e.price) :
    ∃ u : Split, (b.mix e u).plus = (b.mix e u).minus ∧
      (b.mix e u).worst < (b.mix e u).price := by
  obtain ⟨u, hu, _⟩ := balance_pos b e hb he
  refine ⟨u, (flat_iff _).mp hu, ?_⟩
  rw [← flat_worst _ l hu, mix_prior, ← eq]
  exact add_lt_add_left (mul_lt_mul_of_pos_left gap u.right) _

end Bill

/-- A zero slope is handled separately. -/
def Bill.cut (b : Bill) : ℝ := (b.price - b.mean) / b.d

theorem Bill.lower_iff (b : Bill) (c : ℝ) (h : 0 < b.d) :
    b.price ≤ b.prior c ↔ b.cut ≤ c := by
  rw [Bill.affine, Bill.cut, div_le_iff h, sub_le_iff_le_add']

theorem Bill.upper_iff (b : Bill) (c : ℝ) (h : b.d < 0) :
    b.price ≤ b.prior c ↔ c ≤ b.cut := by
  rw [Bill.affine, Bill.cut, le_div_iff_of_neg h, sub_le_iff_le_add']

theorem Bill.at_cut (b : Bill) (h : b.d ≠ 0) : b.price = b.prior b.cut := by
  rw [Bill.affine, Bill.cut, div_mul_cancel₀ _ h]
  ring

section Family
variable {ι : Type*} (s : Finset ι) (b : ι → Bill)

def Feasible (c : ℝ) : Prop :=
  -1 ≤ c ∧ c ≤ 1 ∧ ∀ i ∈ s, (b i).price ≤ (b i).prior c

def FlatOK : Prop := ∀ i ∈ s, (b i).d = 0 → (b i).price ≤ (b i).mean

def lowers : Finset ℝ := insert (-1) ((s.filter fun i => 0 < (b i).d).image fun i => (b i).cut)
def uppers : Finset ℝ := insert 1 ((s.filter fun i => (b i).d < 0).image fun i => (b i).cut)

def lo : ℝ := (lowers s b).max' ⟨-1, Finset.mem_insert_self _ _⟩
def hi : ℝ := (uppers s b).min' ⟨1, Finset.mem_insert_self _ _⟩

theorem mem_lowers (x : ℝ) : x ∈ lowers s b ↔
    x = -1 ∨ ∃ i ∈ s, 0 < (b i).d ∧ (b i).cut = x := by
  simp [lowers, and_assoc]

theorem mem_uppers (x : ℝ) : x ∈ uppers s b ↔
    x = 1 ∨ ∃ i ∈ s, (b i).d < 0 ∧ (b i).cut = x := by
  simp [uppers, and_assoc]

theorem lo_source : lo s b = -1 ∨ ∃ i ∈ s, 0 < (b i).d ∧ (b i).cut = lo s b :=
  (mem_lowers s b _).mp (Finset.max'_mem _ _)

theorem hi_source : hi s b = 1 ∨ ∃ i ∈ s, (b i).d < 0 ∧ (b i).cut = hi s b :=
  (mem_uppers s b _).mp (Finset.min'_mem _ _)

/-- Exact interval, including flat constraints and the empty family. -/
theorem interval (c : ℝ) :
    Feasible s b c ↔ FlatOK s b ∧ lo s b ≤ c ∧ c ≤ hi s b := by
  unfold lo hi
  rw [Finset.max'_le_iff, Finset.le_min'_iff]
  constructor
  · rintro ⟨hl, hu, h⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi' hz
      simpa [Bill.affine, hz] using h i hi'
    · intro x hx
      rcases (mem_lowers s b x).mp hx with rfl | ⟨i, hi', hp, rfl⟩
      · exact hl
      · exact ((b i).lower_iff c hp).mp (h i hi')
    · intro x hx
      rcases (mem_uppers s b x).mp hx with rfl | ⟨i, hi', hn, rfl⟩
      · exact hu
      · exact ((b i).upper_iff c hn).mp (h i hi')
  · rintro ⟨hf, hl, hu⟩
    refine ⟨hl _ (Finset.mem_insert_self _ _), hu _ (Finset.mem_insert_self _ _), ?_⟩
    intro i h
    rcases lt_trichotomy (b i).d 0 with hn | hz | hp
    · exact ((b i).upper_iff c hn).mpr
        (hu _ ((mem_uppers s b _).mpr (.inr ⟨i, h, hn, rfl⟩)))
    · simpa [Bill.affine, hz] using hf i h hz
    · exact ((b i).lower_iff c hp).mpr
        (hl _ ((mem_lowers s b _).mpr (.inr ⟨i, h, hp, rfl⟩)))

def Sole (c : ℝ) : Prop := ∀ z, Feasible s b z ↔ z = c

theorem sole_iff (c : ℝ) :
    Sole s b c ↔ FlatOK s b ∧ lo s b = c ∧ hi s b = c := by
  constructor
  · intro h
    obtain ⟨hf, hl, hu⟩ := (interval s b _).mp ((h c).mpr rfl)
    exact ⟨hf, (h _).mp ((interval s b _).mpr ⟨hf, le_rfl, hl.trans hu⟩),
      (h _).mp ((interval s b _).mpr ⟨hf, hl.trans hu, le_rfl⟩)⟩
  · rintro ⟨hf, hl, hu⟩ z
    rw [interval, hl, hu]
    exact ⟨fun h => le_antisymm h.2.2 h.2.1, by rintro rfl; exact ⟨hf, le_rfl, le_rfl⟩⟩

/-- At +1 only the first implication is needed. At -1 only the second is needed. -/
theorem active (c : ℝ) (h : Sole s b c) :
    (-1 < c → ∃ i ∈ s, 0 < (b i).d ∧ (b i).price = (b i).prior c) ∧
    (c < 1 → ∃ i ∈ s, (b i).d < 0 ∧ (b i).price = (b i).prior c) := by
  obtain ⟨_, hl, hu⟩ := (sole_iff s b c).mp h
  constructor
  · intro hc
    rcases lo_source s b with e | ⟨i, hi', hd, he⟩
    · exact (hc.ne (e.symm.trans hl)).elim
    · exact ⟨i, hi', hd, by rw [← hl, ← he]; exact (b i).at_cut hd.ne'⟩
  · intro hc
    rcases hi_source s b with e | ⟨i, hi', hd, he⟩
    · exact (hc.ne (hu.symm.trans e)).elim
    · exact ⟨i, hi', hd, by rw [← hu, ← he]; exact (b i).at_cut hd.ne⟩

/-- A certificate consists of one record or a tagged pair with equal bills. -/
def Breaks : Prop :=
  (∃ i ∈ s, (b i).worst < (b i).price) ∨
  (∃ i ∈ s, ∃ j ∈ s, ∃ t : Split,
    ((b i).mix (b j) t).plus = ((b i).mix (b j) t).minus ∧
    ((b i).mix (b j) t).worst < ((b i).mix (b j) t).price)

theorem obstruction (h : ¬ ∃ c, Feasible s b c) : Breaks s b := by
  by_cases hf : FlatOK s b
  · have gap : hi s b < lo s b :=
      lt_of_not_ge fun e => h ⟨_, (interval s b _).mpr ⟨hf, le_rfl, e⟩⟩
    rcases lo_source s b with hl | ⟨i, hi', hp, hl⟩
    · rw [hl] at gap
      rcases hi_source s b with hu | ⟨j, hj, hn, hu⟩
      · linarith only [hu, gap]
      · have bad := lt_of_not_ge (mt ((b j).upper_iff (-1) hn).mp
          (not_le.mpr (show (b j).cut < -1 by rw [hu]; exact gap)))
        rw [Bill.prior_neg_one] at bad
        refine Or.inl ⟨j, hj, ?_⟩
        unfold Bill.d at hn
        exact max_lt (by linarith) bad
    · rcases hi_source s b with hu | ⟨j, hj, hn, hu⟩
      · have bad := lt_of_not_ge (mt ((b i).lower_iff 1 hp).mp
          (not_le.mpr (show 1 < (b i).cut by rw [hl, ← hu]; exact gap)))
        rw [Bill.prior_one] at bad
        refine Or.inl ⟨i, hi', ?_⟩
        unfold Bill.d at hp
        exact max_lt bad (by linarith)
      · have bad : (b j).prior (b i).cut < (b j).price :=
          lt_of_not_ge fun he => (not_le.mpr gap) (by
            rw [← hl, ← hu]
            exact ((b j).upper_iff _ hn).mp he)
        exact Or.inr ⟨i, hi', j, hj, (b i).cross (b j) hp hn ((b i).at_cut hp.ne') bad⟩
  · unfold FlatOK at hf
    push_neg at hf
    obtain ⟨i, hi', hz, bad⟩ := hf
    refine Or.inl ⟨i, hi', ?_⟩
    rw [← Bill.flat_worst _ 0 hz, Bill.affine, hz, mul_zero, add_zero]
    exact bad

theorem no_obstruction {c : ℝ} (h : Feasible s b c) : ¬ Breaks s b := by
  obtain ⟨hl, hu, h⟩ := h
  rintro (⟨i, hi', bad⟩ | ⟨i, hi', j, hj, t, _, bad⟩)
  · exact (not_le.mpr bad) ((h i hi').trans ((b i).prior_le_worst c hl hu))
  · apply (not_le.mpr bad)
    apply le_trans _ (Bill.prior_le_worst _ c hl hu)
    rw [Bill.mix_prior]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i hi') t.pos.le)
      (mul_le_mul_of_nonneg_left (h j hj) t.right.le)

/-- Choosing the first alternative keeps the original record with probability one.
In the second alternative it is literally the left branch, with probability t.q. -/
def Retained (r : Bill) : Prop :=
  r.price = r.worst ∨
  ∃ i ∈ s, ∃ t : Split, (r.mix (b i) t).plus = (r.mix (b i) t).minus ∧
    (r.mix (b i) t).price = (r.mix (b i) t).worst

theorem retain (c : ℝ) (h : Sole s b c) (r : Bill) (hr : r.price = r.prior c) :
    Retained s b r := by
  obtain ⟨hl, hu, _⟩ := (h c).mpr rfl
  obtain ⟨lower, upper⟩ := active s b c h
  by_cases done : r.price = r.worst
  · exact Or.inl done
  have aux : ∃ i ∈ s, ((0 < r.d ∧ (b i).d < 0) ∨ (r.d < 0 ∧ 0 < (b i).d)) ∧
      (b i).price = (b i).prior c := by
    rcases lt_trichotomy r.d 0 with hn | hz | hp
    · have ne : -1 ≠ c := by
        rintro rfl
        apply done
        unfold Bill.d at hn
        rw [hr, Bill.prior_neg_one, Bill.worst, max_eq_right (by linarith)]
      obtain ⟨i, hi', hd, he⟩ := lower (lt_of_le_of_ne hl ne)
      exact ⟨i, hi', .inr ⟨hn, hd⟩, he⟩
    · exact (done (hr.trans (r.flat_worst c hz))).elim
    · have ne : c ≠ 1 := by
        rintro rfl
        apply done
        unfold Bill.d at hp
        rw [hr, Bill.prior_one, Bill.worst, max_eq_left (by linarith)]
      obtain ⟨i, hi', hd, he⟩ := upper (lt_of_le_of_ne hu ne)
      exact ⟨i, hi', .inl ⟨hp, hd⟩, he⟩
  obtain ⟨i, hi', hd, he⟩ := aux
  obtain ⟨t, ht⟩ := r.balance (b i) hd
  exact Or.inr ⟨i, hi', t, (Bill.flat_iff _).mp ht,
    (r.mix_tight (b i) c t hr he).trans (Bill.flat_worst _ c ht)⟩

end Family

/-! ## Local constraints and the two-stage bill -/

/-- The first purchase costs base. A selected reply has fair mass a and
posterior x. The continuation costs p and changes the expected potential by D.
The algebra below only needs positive a. -/
structure Local where
  x : ℝ
  p : ℝ
  D : ℝ
  base : ℝ
  a : ℝ
  mass : 0 < a

namespace Local
variable (r : Local)

def record : Bill :=
  ⟨r.base + r.a * (1+r.x) * r.p,
   r.base + r.a * (1-r.x) * r.p,
   r.base + r.a * r.D⟩

/-- Equation (3). -/
theorem identities :
    r.record.mean = r.base + r.a * r.p ∧
    r.record.d = r.a * r.x * r.p ∧
    r.record.price = r.record.mean + r.a * (r.D - r.p) := by
  unfold record Bill.mean Bill.d
  dsimp
  constructor
  · ring
  · constructor <;> ring

theorem excess (c : ℝ) :
    r.record.price - r.record.prior c = r.a * (r.D - (1+c*r.x) * r.p) := by
  rw [Bill.affine, r.identities.2.2, r.identities.2.1]
  ring

theorem passes (c : ℝ) :
    r.record.price ≤ r.record.prior c ↔ r.D ≤ (1+c*r.x) * r.p := by
  rw [← sub_nonpos, excess, ← mul_zero r.a, mul_le_mul_left r.mass, sub_nonpos]

theorem cut_formula :
    r.record.cut = (r.D - r.p) / (r.x * r.p) := by
  rw [Bill.cut, r.identities.2.2, r.identities.2.1, add_sub_cancel_left, mul_assoc,
      mul_div_mul_left _ _ r.mass.ne']

theorem directions (hp : 0 < r.p) (c : ℝ) :
    (0 < r.x → (r.D ≤ (1+c*r.x)*r.p ↔ (r.D-r.p)/(r.x*r.p) ≤ c)) ∧
    (r.x < 0 → (r.D ≤ (1+c*r.x)*r.p ↔ c ≤ (r.D-r.p)/(r.x*r.p))) := by
  constructor <;> intro hx
  · have hd : 0 < r.record.d := by
      rw [r.identities.2.1]
      exact mul_pos (mul_pos r.mass hx) hp
    rw [← r.passes, r.record.lower_iff _ hd, r.cut_formula]
  · have hd : r.record.d < 0 := by
      rw [r.identities.2.1]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg r.mass hx) hp
    rw [← r.passes, r.record.upper_iff _ hd, r.cut_formula]

end Local

section Tests
variable {ι : Type*} (s : Finset ι) (r : ι → Local)

def Tests (c : ℝ) : Prop :=
  -1 ≤ c ∧ c ≤ 1 ∧ ∀ i ∈ s, (r i).D ≤ (1+c*(r i).x) * (r i).p

theorem tests_iff (c : ℝ) :
    Tests s r c ↔ Feasible s (fun i => (r i).record) c := by
  simp only [Tests, Feasible, Local.passes]

/-- No restriction to rational data or to a particular prior grid. -/
theorem local_certificates :
    (¬ ∃ c, Tests s r c) ↔ Breaks s (fun i => (r i).record) := by
  constructor
  · exact fun h => obstruction s _ fun ⟨c, hc⟩ => h ⟨c, (tests_iff s r c).mpr hc⟩
  · exact fun bad ⟨c, hc⟩ => no_obstruction s _ ((tests_iff s r c).mp hc) bad

theorem local_retain {c : ℝ} (h : ∀ z, Tests s r z ↔ z = c)
    (b : Bill) (hb : b.price = b.prior c) :
    Retained s (fun i => (r i).record) b :=
  retain s _ c (fun z => (tests_iff s r z).symm.trans (h z)) b hb

end Tests

/-- The posterior used here need not be a knot. Endpoint validity at that
posterior is what rules out tightness in the middle of a nontrivial interval. -/
theorem midpoint_rigid {x p D l u : ℝ} (hx : x ≠ 0) (hp : 0 < p)
    (hl : D ≤ (1+l*x)*p) (hu : D ≤ (1+u*x)*p)
    (ht : D = (1+((l+u)/2)*x)*p) : l = u := by
  have e : (l-u) * (x*p) = 0 := by linarith only [hl, hu, ht]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (mul_ne_zero hx hp.ne'))

/-! ## Full-record semantics for finite binary purchase trees -/

/-- A binary experiment with one posterior on each side of zero. -/
structure Item where
  u : ℝ
  w : ℝ
  low : -1 ≤ u
  neg : u < 0
  pos : 0 < w
  high : w ≤ 1

def post (x y : ℝ) := (x+y) / (1+x*y)

theorem post_zero (y : ℝ) : post 0 y = y := by simp [post]

/-- Bayes' rule, also for an impossible reply. At zero denominator both
unnormalized signed masses are zero, so the choice of posterior is immaterial. -/
theorem bayes {x y : ℝ} (xl : -1 ≤ x) (xu : x ≤ 1) (yl : -1 ≤ y) (yu : y ≤ 1) :
    -1 ≤ post x y ∧ post x y ≤ 1 ∧
    (1+x*y)*(1+post x y) = (1+x)*(1+y) ∧
    (1+x*y)*(1-post x y) = (1-x)*(1-y) := by
  have hp : 0 ≤ (1+x)*(1+y) := mul_nonneg (by linarith) (by linarith)
  have hn : 0 ≤ (1-x)*(1-y) := mul_nonneg (by linarith) (by linarith)
  have h : 0 ≤ 1+x*y := by linarith only [hp, hn]
  rcases h.eq_or_lt with hz | hpos
  · have hsum : x+y = 0 := by linarith only [hz, hp, hn]
    have hpost : post x y = 0 := by simp [post, hsum]
    rw [hpost]
    refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> linarith only [hsum]
  · unfold post
    have cancel := mul_div_cancel₀ (x+y) hpos.ne'
    refine ⟨(le_div_iff hpos).mpr (by linarith only [hp]),
            (div_le_iff hpos).mpr (by linarith only [hn]), ?_, ?_⟩ <;>
      linarith only [cancel]

namespace Item
variable (i : Item)

def left := i.w / (i.w - i.u)
def right := -i.u / (i.w - i.u)

theorem span : 0 < i.w - i.u := sub_pos.mpr (i.neg.trans i.pos)
theorem left_pos : 0 < i.left := div_pos i.pos i.span
theorem right_pos : 0 < i.right := div_pos (neg_pos.mpr i.neg) i.span

theorem fair : i.left + i.right = 1 ∧ i.left*i.u + i.right*i.w = 0 := by
  unfold left right
  constructor
  · rw [← add_div, ← sub_eq_add_neg, div_self i.span.ne']
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    ring

theorem row_sum (z : ℝ) : i.left*(1+z*i.u) + i.right*(1+z*i.w) = 1 := by
  linarith only [i.fair.1, congrArg (fun t : ℝ => z*t) i.fair.2]

def price (φ : ℝ → ℝ) := i.left * φ i.u + i.right * φ i.w

/-- Equation (1). Each term includes its predictive mass. -/
def gain (φ : ℝ → ℝ) (x : ℝ) :=
  i.left * (1+x*i.u) * φ (post x i.u) + i.right * (1+x*i.w) * φ (post x i.w) - φ x

theorem gain_zero {φ : ℝ → ℝ} (h : φ 0 = 0) : i.gain φ 0 = i.price φ := by
  simp [gain, post_zero, h, price]

end Item

inductive Tree
  | stop
  | buy (i : Item) (left right : Tree)
  | tag (t : Split) (left right : Tree)

namespace Tree

def once (i : Item) := buy i stop stop

/-- Expected total purchase bill under a fixed sign z = 1 or z = -1. -/
def cost (φ : ℝ → ℝ) (z : ℝ) : Tree → ℝ
  | stop => 0
  | buy i a b => i.price φ + i.left * (1+z*i.u) * cost φ z a +
      i.right * (1+z*i.w) * cost φ z b
  | tag t a b => t.q * cost φ z a + (1-t.q) * cost φ z b

/-- Expected terminal potential of the complete record given current x.
Tags are observed and the posterior is unchanged on a tag. -/
def value (φ : ℝ → ℝ) : Tree → ℝ → ℝ
  | stop, x => φ x
  | buy i a b, x => i.left * (1+x*i.u) * value φ a (post x i.u) +
      i.right * (1+x*i.w) * value φ b (post x i.w)
  | tag t a b, x => t.q * value φ a x + (1-t.q) * value φ b x

def bill (φ : ℝ → ℝ) (a : Tree) : Bill := ⟨cost φ 1 a, cost φ (-1) a, value φ a 0⟩

theorem tagged (φ : ℝ → ℝ) (t : Split) (a b : Tree) :
    (tag t a b).bill φ = (a.bill φ).mix (b.bill φ) t := by
  simp [bill, cost, value, Bill.mix]

theorem cost_once (φ : ℝ → ℝ) (z : ℝ) (i : Item) : cost φ z (once i) = i.price φ := by
  simp [cost, once]

theorem value_once (φ : ℝ → ℝ) (i : Item) (x : ℝ) :
    value φ (once i) x = φ x + i.gain φ x := by
  simp only [once, value, Item.gain]
  ring

end Tree

namespace Tree

/-- Unnormalized prior-weighted continuation cost, relative to the fair
probability of reaching the node. -/
def weighted (c x p m : ℝ) := (1+c)/2 * (1+x) * p + (1-c)/2 * (1-x) * m

theorem shift {x y : ℝ} (xl : -1 ≤ x) (xu : x ≤ 1) (yl : -1 ≤ y) (yu : y ≤ 1)
    (c p m : ℝ) :
    (1+x*y) * weighted c (post x y) p m = weighted c x ((1+y)*p) ((1-y)*m) := by
  obtain ⟨_, _, h1, h2⟩ := bayes xl xu yl yu
  calc
    _ = (1+c)/2 * ((1+x*y)*(1+post x y)) * p +
        (1-c)/2 * ((1+x*y)*(1-post x y)) * m := by unfold weighted; ring
    _ = _ := by rw [h1, h2]; unfold weighted; ring

/-- Excess over the current potential and prior-weighted future purchases. -/
def gap (φ : ℝ → ℝ) (c : ℝ) (t : Tree) (x : ℝ) :=
  t.value φ x - φ x - weighted c x (t.cost φ 1) (t.cost φ (-1))

variable (φ : ℝ → ℝ) (c : ℝ)

theorem gap_stop (x : ℝ) : gap φ c stop x = 0 := by simp [gap, weighted, cost, value]

theorem gap_tag (t : Split) (a b : Tree) (x : ℝ) :
    (tag t a b).gap φ c x = t.q * a.gap φ c x + (1-t.q) * b.gap φ c x := by
  simp only [gap, value, cost, weighted]
  ring

theorem gap_buy (i : Item) (a b : Tree) {x : ℝ} (xl : -1 ≤ x) (xu : x ≤ 1) :
    (buy i a b).gap φ c x = i.gain φ x - (1+c*x)*i.price φ +
      i.left * (1+x*i.u) * a.gap φ c (post x i.u) +
      i.right * (1+x*i.w) * b.gap φ c (post x i.w) := by
  have hl := shift xl xu i.low (i.neg.le.trans zero_le_one) c (a.cost φ 1) (a.cost φ (-1))
  have hr := shift xl xu (le_trans (by linarith : (-1:ℝ) ≤ 0) i.pos.le) i.high c
    (b.cost φ 1) (b.cost φ (-1))
  simp only [gap, value, cost, Item.gain]
  have H : weighted c x
      (i.price φ + i.left * (1+1*i.u) * a.cost φ 1 + i.right * (1+1*i.w) * b.cost φ 1)
      (i.price φ + i.left * (1+ -1*i.u) * a.cost φ (-1) + i.right * (1+ -1*i.w) * b.cost φ (-1)) =
      (1+c*x)*i.price φ +
      i.left * ((1+x*i.u) * weighted c (post x i.u) (a.cost φ 1) (a.cost φ (-1))) +
      i.right * ((1+x*i.w) * weighted c (post x i.w) (b.cost φ 1) (b.cost φ (-1))) := by
    rw [hl, hr]
    unfold weighted
    ring
  rw [H]
  ring

/-- A predicate at every purchase. A stopped impossible branch imposes no test. -/
def All (P : ℝ → Item → Prop) : Tree → ℝ → Prop
  | stop, _ => True
  | buy i a b, x => P x i ∧ All P a (post x i.u) ∧ All P b (post x i.w)
  | tag _ a b, x => All P a x ∧ All P b x

def Tight := All (fun x i => i.gain φ x = (1+c*x)*i.price φ)
def Valid := All (fun x i => i.gain φ x ≤ (1+c*x)*i.price φ)

theorem gap_eq (t : Tree) {x : ℝ} (xl : -1 ≤ x) (xu : x ≤ 1)
    (h : t.Tight φ c x) : t.gap φ c x = 0 := by
  induction t generalizing x with
  | stop => exact gap_stop φ c x
  | tag q a b ha hb =>
    obtain ⟨h1, h2⟩ := h
    rw [gap_tag, ha xl xu h1, hb xl xu h2, mul_zero, mul_zero, add_zero]
  | buy i a b ha hb =>
    obtain ⟨ht, h1, h2⟩ := h
    obtain ⟨al, au, _⟩ := bayes xl xu i.low (i.neg.le.trans zero_le_one)
    obtain ⟨bl, bu, _⟩ := bayes xl xu (le_trans (by linarith : (-1:ℝ) ≤ 0) i.pos.le) i.high
    rw [gap_buy φ c i a b xl xu, ht, ha al au h1, hb bl bu h2]
    ring

theorem gap_le (t : Tree) {x : ℝ} (xl : -1 ≤ x) (xu : x ≤ 1)
    (h : t.Valid φ c x) : t.gap φ c x ≤ 0 := by
  induction t generalizing x with
  | stop => exact (gap_stop φ c x).le
  | tag q a b ha hb =>
    obtain ⟨h1, h2⟩ := h
    rw [gap_tag]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos q.pos.le (ha xl xu h1))
      (mul_nonpos_of_nonneg_of_nonpos q.right.le (hb xl xu h2))
  | buy i a b ha hb =>
    obtain ⟨ht, h1, h2⟩ := h
    obtain ⟨al, au, _⟩ := bayes xl xu i.low (i.neg.le.trans zero_le_one)
    obtain ⟨bl, bu, _⟩ := bayes xl xu (le_trans (by linarith : (-1:ℝ) ≤ 0) i.pos.le) i.high
    have la : 0 ≤ 1+x*i.u := by
      linarith only [mul_le_mul_of_nonpos_right xu i.neg.le, i.low]
    have lb : 0 ≤ 1+x*i.w := by
      linarith only [mul_le_mul_of_nonneg_right xl i.pos.le, i.high]
    rw [gap_buy φ c i a b xl xu]
    exact add_nonpos (add_nonpos (sub_nonpos.mpr ht)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg i.left_pos.le la) (ha al au h1)))
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg i.right_pos.le lb) (hb bl bu h2))

theorem root_gap (t : Tree) (h0 : φ 0 = 0) :
    t.gap φ c 0 = (t.bill φ).price - (t.bill φ).prior c := by
  simp [gap, bill, weighted, Bill.prior, h0]

theorem tight_bill (t : Tree) (h0 : φ 0 = 0) (ht : t.Tight φ c 0) :
    (t.bill φ).price = (t.bill φ).prior c := by
  rw [← sub_eq_zero, ← root_gap φ c t h0]
  exact gap_eq φ c t (by linarith) zero_le_one ht

theorem valid_bill (t : Tree) (h0 : φ 0 = 0) (hl : -1 ≤ c) (hu : c ≤ 1)
    (ht : t.Valid φ c 0) :
    (t.bill φ).price ≤ (t.bill φ).prior c ∧ (t.bill φ).prior c ≤ (t.bill φ).worst := by
  refine ⟨?_, Bill.prior_le_worst _ c hl hu⟩
  rw [← sub_nonpos, ← root_gap φ c t h0]
  exact gap_le φ c t (by linarith) zero_le_one ht

end Tree

/-! ## Realizing the tests by purchases -/

/-- The root constraint uses a single purchase. Otherwise the second item
is bought only on the specified reply of the pilot. -/
inductive Stage
  | root
  | left (pilot : Item)
  | right (pilot : Item)

namespace Stage

def x : Stage → ℝ
  | root => 0
  | left i => i.u
  | right i => i.w

/-- With both poles available, every nonzero knot has a pilot on the grid. -/
def atPoint (z : ℝ) (zl : -1 ≤ z) (zu : z ≤ 1) : Stage :=
  if hn : z < 0 then left ⟨z, 1, zl, hn, zero_lt_one, le_rfl⟩
  else if hp : 0 < z then right ⟨-1, z, le_rfl, by linarith, hp, zu⟩
  else root

theorem atPoint_x (z : ℝ) (zl : -1 ≤ z) (zu : z ≤ 1) :
    (atPoint z zl zu).x = z := by
  unfold atPoint
  split
  · rfl
  · split
    · rfl
    · change (0 : ℝ) = z
      linarith

def mass : Stage → ℝ
  | root => 1
  | left j => j.left
  | right j => j.right

theorem positive (e : Stage) : 0 < e.mass := by
  cases e with
  | root => exact zero_lt_one
  | left j => exact j.left_pos
  | right j => exact j.right_pos

def base (φ : ℝ → ℝ) : Stage → ℝ
  | root => 0
  | left j | right j => j.price φ

def run (i : Item) : Stage → Tree
  | root => .once i
  | left j => .buy j (.once i) .stop
  | right j => .buy j .stop (.once i)

end Stage

structure Test where
  stage : Stage
  item : Item

namespace Test
variable (φ : ℝ → ℝ) (k : Test)

def tree := k.stage.run k.item
def row : Local :=
  ⟨k.stage.x, k.item.price φ, k.item.gain φ k.stage.x,
    k.stage.base φ, k.stage.mass, k.stage.positive⟩

/-- Derive the abstract bill from the actual conditional costs and leaf values. -/
theorem realize (h0 : φ 0 = 0) : k.tree.bill φ = (k.row φ).record := by
  rcases k with ⟨e, i⟩
  cases e <;>
    simp only [tree, row, Stage.run, Stage.x, Stage.base, Stage.mass,
      Tree.bill, Local.record, Tree.cost_once, Tree.value_once, Tree.cost, Tree.value,
      post_zero, h0, Item.price, Item.gain] <;>
    congr 1 <;> ring

theorem formula (h0 : φ 0 = 0) :
    (k.tree.bill φ).d = k.stage.mass * k.stage.x * k.item.price φ ∧
    (k.tree.bill φ).price = (k.tree.bill φ).mean +
      k.stage.mass * (k.item.gain φ k.stage.x - k.item.price φ) := by
  rw [realize φ k h0]
  exact (k.row φ).identities.2

end Test

section Grid
variable (φ : ℝ → ℝ) (s : Finset Test)

/-- Equation (2) for the specified finite family. Different tests may use
different pilots at the same posterior. -/
def Grid (c : ℝ) : Prop :=
  -1 ≤ c ∧ c ≤ 1 ∧ ∀ k ∈ s,
    k.item.gain φ k.stage.x ≤ (1+c*k.stage.x) * k.item.price φ

def bills (k : Test) := k.tree.bill φ

theorem grid_iff (h0 : φ 0 = 0) (c : ℝ) :
    Grid φ s c ↔ Feasible s (bills φ) c := by
  simp only [Feasible, bills, Test.realize φ _ h0, Local.passes, Test.row, Grid]

theorem grid_interval (h0 : φ 0 = 0) (hp : ∀ k ∈ s, 0 < k.item.price φ) (c : ℝ) :
    Grid φ s c ↔ lo s (bills φ) ≤ c ∧ c ≤ hi s (bills φ) := by
  have flat : FlatOK s (bills φ) := by
    intro k hk hz
    unfold bills at hz ⊢
    rw [(k.formula φ h0).1] at hz
    have hx := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (hp k hk).ne')).resolve_left
      k.stage.positive.ne'
    rw [(k.formula φ h0).2, hx, Item.gain_zero _ h0, sub_self, mul_zero, add_zero]
  rw [grid_iff φ s h0, interval, and_iff_right flat]

/-- The active half-lines in the original coordinates. The box can supply
a missing endpoint, so the two implications have different antecedents. -/
theorem grid_active (h0 : φ 0 = 0) (hp : ∀ k ∈ s, 0 < k.item.price φ)
    {c : ℝ} (h : ∀ z, Grid φ s z ↔ z = c) :
    (-1 < c → ∃ k ∈ s, 0 < k.stage.x ∧
      k.item.gain φ k.stage.x = (1+c*k.stage.x)*k.item.price φ) ∧
    (c < 1 → ∃ k ∈ s, k.stage.x < 0 ∧
      k.item.gain φ k.stage.x = (1+c*k.stage.x)*k.item.price φ) := by
  obtain ⟨hl, hu⟩ := active s (bills φ) c (fun z => (grid_iff φ s h0 z).symm.trans (h z))
  have tight (k : Test) (he : (bills φ k).price = (bills φ k).prior c) :
      k.item.gain φ k.stage.x = (1+c*k.stage.x)*k.item.price φ := by
    unfold bills at he
    rw [Test.realize φ k h0, ← sub_eq_zero, Local.excess] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (k.row φ).mass.ne')
  constructor
  · intro hc
    obtain ⟨k, hk, hd, he⟩ := hl hc
    refine ⟨k, hk, ?_, tight k he⟩
    unfold bills at hd
    rw [(k.formula φ h0).1] at hd
    apply lt_of_not_ge
    intro hn
    exact (not_le.mpr hd) (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos k.stage.positive.le hn) (hp k hk).le)
  · intro hc
    obtain ⟨k, hk, hd, he⟩ := hu hc
    refine ⟨k, hk, ?_, tight k he⟩
    unfold bills at hd
    rw [(k.formula φ h0).1] at hd
    apply lt_of_not_ge
    intro hn
    exact (not_le.mpr hd) (mul_nonneg (mul_nonneg k.stage.positive.le hn) (hp k hk).le)

/-- An empty prior set is equivalent to a one-record or two-record attack.
The latter is a genuine tagged tree and balances the two signs exactly. -/
theorem two_records (h0 : φ 0 = 0) :
    (¬ ∃ c, Grid φ s c) ↔
      (∃ i ∈ s, (i.tree.bill φ).worst < (i.tree.bill φ).price) ∨
      (∃ i ∈ s, ∃ j ∈ s, ∃ q : Split,
        let b := (Tree.tag q i.tree j.tree).bill φ
        b.plus = b.minus ∧ b.worst < b.price) := by
  simp only [Tree.tagged]
  change (¬ ∃ c, Grid φ s c) ↔ Breaks s (bills φ)
  constructor
  · exact fun h => obstruction s _ fun ⟨c, hc⟩ => h ⟨c, (grid_iff φ s h0 c).mpr hc⟩
  · exact fun bad ⟨c, hc⟩ => no_obstruction s _ ((grid_iff φ s h0 c).mp hc) bad

/-- Either the tree runs unmodified or the left branch is exactly that tree.
In the latter case its selection probability is strictly positive. -/
def Preserved (t : Tree) : Prop :=
    (t.bill φ).price = (t.bill φ).worst ∨
    ∃ i ∈ s, ∃ q : Split,
      let b := (Tree.tag q t i.tree).bill φ
      b.plus = b.minus ∧ b.price = b.worst

theorem keep_tight (h0 : φ 0 = 0) {c : ℝ} (h : ∀ z, Grid φ s z ↔ z = c)
    (t : Tree) (ht : t.Tight φ c 0) : Preserved φ s t := by
  simp only [Preserved, Tree.tagged]
  exact retain s (bills φ) c (fun z => (grid_iff φ s h0 z).symm.trans (h z))
    (t.bill φ) (t.tight_bill φ c h0 ht)

end Grid

/-! ## Positive probability of reaching a repeated purchase -/

namespace Tree

open Classical in
/-- Conditional probability of at least n purchases of target on the same
path. The count is decremented at purchase, before either reply is seen. -/
def visits (target : Item) (z : ℝ) : Tree → ℕ → ℝ
  | stop, n => if n = 0 then 1 else 0
  | buy i a b, n =>
    let m := if i = target then n-1 else n
    i.left*(1+z*i.u)*visits target z a m + i.right*(1+z*i.w)*visits target z b m
  | tag q a b, n => q.q * visits target z a n + (1-q.q) * visits target z b n

theorem visits_zero (target : Item) (z : ℝ) (t : Tree) : t.visits target z 0 = 1 := by
  induction t with
  | stop => simp [visits]
  | buy i a b ha hb => simpa [visits, ha, hb] using i.row_sum z
  | tag q a b ha hb => rw [visits, ha, hb]; ring

theorem visits_nonneg (target : Item) {z : ℝ} (zl : -1 ≤ z) (zu : z ≤ 1)
    (t : Tree) (n : ℕ) : 0 ≤ t.visits target z n := by
  induction t generalizing n with
  | stop => rw [visits]; split <;> first | exact zero_le_one | exact le_rfl
  | buy i a b ha hb =>
    have l : 0 ≤ 1+z*i.u := by
      linarith only [mul_le_mul_of_nonpos_right zu i.neg.le, i.low]
    have r : 0 ≤ 1+z*i.w := by
      linarith only [mul_le_mul_of_nonneg_right zl i.pos.le, i.high]
    rw [visits]
    exact add_nonneg (mul_nonneg (mul_nonneg i.left_pos.le l) (ha _))
      (mul_nonneg (mul_nonneg i.right_pos.le r) (hb _))
  | tag q a b ha hb =>
    rw [visits]
    exact add_nonneg (mul_nonneg q.pos.le (ha _)) (mul_nonneg q.right.le (hb _))

variable {φ : ℝ → ℝ} {c z : ℝ} {I : Finset Item} {target : Item}

def Listed (I : Finset Item) := All (fun _ i => i ∈ I)

private theorem first_buy (t : Tree) {x : ℝ} {n : ℕ} (hn : n ≠ 0)
    (h : t.visits target z n ≠ 0) (ht : t.Tight φ c x) (hm : t.Listed I x) :
    ∃ i ∈ I, i.gain φ x = (1+c*x)*i.price φ := by
  induction t with
  | stop => simp [visits, hn] at h
  | buy i a b => exact ⟨i, hm.1, ht.1⟩
  | tag q a b ha hb =>
    by_cases h1 : a.visits target z n = 0
    · apply hb _ ht.2 hm.2
      intro h2
      simp [visits, h1, h2] at h
    · exact ha h1 ht.1 hm.1

/-- A positive repeat event supplies a tight test at a first reply, even
when the repeated item occurs much later or tags precede the first purchase. -/
theorem second_buy (t : Tree) (h : t.visits target z 2 ≠ 0)
    (ht : t.Tight φ c 0) (hm : t.Listed I 0) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ x, (x = i.u ∨ x = i.w) ∧
      j.gain φ x = (1+c*x)*j.price φ := by
  induction t with
  | stop => simp [visits] at h
  | tag q a b ha hb =>
    by_cases h1 : a.visits target z 2 = 0
    · apply hb _ ht.2 hm.2
      intro h2
      simp [visits, h1, h2] at h
    · exact ha h1 ht.1 hm.1
  | buy i a b =>
    obtain ⟨hi', ma, mb⟩ := hm
    obtain ⟨_, ta, tb⟩ := ht
    rw [post_zero] at ta tb ma mb
    classical
    let m := if i = target then (2:ℕ)-1 else 2
    have hm' : m ≠ 0 := by dsimp only [m]; split <;> decide
    refine ⟨i, hi', ?_⟩
    by_cases h1 : a.visits target z m = 0
    · have h2 : b.visits target z m ≠ 0 := by
        intro h2
        dsimp only [m] at h1 h2
        simp [visits, h1, h2] at h
      obtain ⟨j, hj, e⟩ := b.first_buy hm' h2 tb mb
      exact ⟨j, hj, i.w, Or.inr rfl, e⟩
    · obtain ⟨j, hj, e⟩ := a.first_buy hm' h1 ta ma
      exact ⟨j, hj, i.u, Or.inl rfl, e⟩

end Tree

section Repetition
variable (φ : ℝ → ℝ) (s : Finset Test)

/-- The pair grid must contain every first-reply / next-item test. -/
def Covers (I : Finset Item) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ x, x = i.u ∨ x = i.w →
    ∃ k ∈ s, k.stage.x = x ∧ k.item = j

def center := (lo s (bills φ) + hi s (bills φ)) / 2

/-- Singleton necessity needs the finite grid only at first replies. -/
theorem singleton_of_repeat (h0 : φ 0 = 0) (hp : ∀ k ∈ s, 0 < k.item.price φ)
    (hne : ∃ c, Grid φ s c) {I : Finset Item} (hc : Covers s I)
    {t : Tree} (hm : t.Listed I 0) (ht : t.Tight φ (center φ s) 0)
    {target : Item} {z : ℝ} (hv : t.visits target z 2 ≠ 0) :
    ∀ c, Grid φ s c ↔ c = center φ s := by
  obtain ⟨i, hi', j, hj, x, hx, he⟩ := t.second_buy hv ht hm
  obtain ⟨k, hk, h1, h2⟩ := hc i hi' j hj x hx
  have hn : x ≠ 0 := by
    rcases hx with rfl | rfl
    · exact i.neg.ne
    · exact i.pos.ne'
  obtain ⟨z', hz⟩ := hne
  have bounds := grid_interval φ s h0 hp
  obtain ⟨hl, hu⟩ := (bounds z').mp hz
  have lower := (bounds _).mpr ⟨le_rfl, hl.trans hu⟩
  have upper := (bounds _).mpr ⟨hl.trans hu, le_rfl⟩
  have hL := lower.2.2 k hk
  have hU := upper.2.2 k hk
  have pos := hp k hk
  rw [h1, h2] at hL hU
  rw [h2] at pos
  have eq := midpoint_rigid hn pos hL hU he
  intro c
  rw [bounds, center, eq]
  constructor
  · rintro ⟨ha, hb⟩
    linarith
  · intro h
    constructor <;> linarith

/-- A common positive factor works simultaneously for every target, every
count and both signs. The second tree can contribute further occurrences. -/
theorem preservation_bound (t : Tree) (h : Preserved φ s t) :
    ∃ u : Tree, (u.bill φ).price = (u.bill φ).worst ∧
      ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧
        ∀ i z n, -1 ≤ z → z ≤ 1 → q * t.visits i z n ≤ u.visits i z n := by
  rcases h with done | ⟨k, _, w, _, he⟩
  · refine ⟨t, done, 1, zero_lt_one, le_rfl, ?_⟩
    intro i z n _ _
    rw [one_mul]
  · refine ⟨Tree.tag w t k.tree, he, w.q, w.pos, w.lt.le, ?_⟩
    intro i z n zl zu
    rw [Tree.visits]
    exact le_add_of_nonneg_right (mul_nonneg w.right.le (k.tree.visits_nonneg i zl zu n))

/-- Combined certificate for a tight tree reaching a repeat on both signs. -/
theorem repeat_worst (h0 : φ 0 = 0) (hp : ∀ k ∈ s, 0 < k.item.price φ)
    (hne : ∃ c, Grid φ s c) {I : Finset Item} (hc : Covers s I)
    {t : Tree} (hm : t.Listed I 0) (ht : t.Tight φ (center φ s) 0)
    {target : Item} (hpos : 0 < t.visits target 1 2) (hneg : 0 < t.visits target (-1) 2) :
    (∀ c, Grid φ s c ↔ c = center φ s) ∧ Preserved φ s t ∧
    ∃ u : Tree, (u.bill φ).price = (u.bill φ).worst ∧
      0 < u.visits target 1 2 ∧ 0 < u.visits target (-1) 2 := by
  have hs := singleton_of_repeat φ s h0 hp hne hc hm ht hpos.ne'
  have keep := keep_tight φ s h0 hs t ht
  obtain ⟨u, hu, q, hq, _, bound⟩ := preservation_bound φ s t keep
  exact ⟨hs, keep, u, hu,
    (mul_pos hq hpos).trans_le (bound target 1 2 (by linarith) le_rfl),
    (mul_pos hq hneg).trans_le (bound target (-1) 2 le_rfl (by linarith))⟩

end Repetition

namespace Tree

open Classical in
/-- A designated path to the nth purchase of target. Intermediate replies
are not poles. No reply or positivity condition is imposed after the last buy. -/
inductive Route (target : Item) : Tree → ℕ → Prop
  | last (a b : Tree) : Route target (.buy target a b) 1
  | left {i : Item} {a b : Tree} {n : ℕ} (live : -1 < i.u)
      (next : Route target a (if i = target then n-1 else n)) :
      Route target (.buy i a b) n
  | right {i : Item} {a b : Tree} {n : ℕ} (live : i.w < 1)
      (next : Route target b (if i = target then n-1 else n)) :
      Route target (.buy i a b) n
  | tagLeft {q : Split} {a b : Tree} {n : ℕ} (next : Route target a n) :
      Route target (.tag q a b) n
  | tagRight {q : Split} {a b : Tree} {n : ℕ} (next : Route target b n) :
      Route target (.tag q a b) n

theorem route_pos {target : Item} {t : Tree} {n : ℕ} (hr : Route target t n)
    {z : ℝ} (zl : -1 ≤ z) (zu : z ≤ 1) : 0 < t.visits target z n := by
  induction hr with
  | last a b => simp [visits, visits_zero, Item.row_sum]
  | @left i a b n live _ ih =>
    have l : 0 < 1+z*i.u := by linarith only [mul_le_mul_of_nonpos_right zu i.neg.le, live]
    have r : 0 ≤ 1+z*i.w := by linarith only [mul_le_mul_of_nonneg_right zl i.pos.le, i.high]
    rw [visits]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos i.left_pos l) ih)
      (mul_nonneg (mul_nonneg i.right_pos.le r) (b.visits_nonneg target zl zu _))
  | @right i a b n live _ ih =>
    have l : 0 ≤ 1+z*i.u := by linarith only [mul_le_mul_of_nonpos_right zu i.neg.le, i.low]
    have r : 0 < 1+z*i.w := by linarith only [mul_le_mul_of_nonneg_right zl i.pos.le, live]
    rw [visits]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg i.left_pos.le l) (a.visits_nonneg target zl zu _))
      (mul_pos (mul_pos i.right_pos r) ih)
  | @tagLeft q a b n _ ih =>
    rw [visits]
    exact add_pos_of_pos_of_nonneg (mul_pos q.pos ih)
      (mul_nonneg q.right.le (b.visits_nonneg target zl zu _))
  | @tagRight q a b n _ ih =>
    rw [visits]
    exact add_pos_of_nonneg_of_pos (mul_nonneg q.pos.le (a.visits_nonneg target zl zu _))
      (mul_pos q.right ih)

end Tree

/-- From a designated tight route to a tree attaining the worst bill,
with the repeat still visible with positive probability under each sign. -/
theorem route_worst (φ : ℝ → ℝ) (s : Finset Test) (h0 : φ 0 = 0)
    (hp : ∀ k ∈ s, 0 < k.item.price φ) (hne : ∃ c, Grid φ s c)
    {I : Finset Item} (hc : Covers s I) {t : Tree} (hm : t.Listed I 0)
    (ht : t.Tight φ (center φ s) 0) {i : Item} (hr : Tree.Route i t 2) :
    (∀ c, Grid φ s c ↔ c = center φ s) ∧ Preserved φ s t ∧
    ∃ u : Tree, (u.bill φ).price = (u.bill φ).worst ∧
      0 < u.visits i 1 2 ∧ 0 < u.visits i (-1) 2 :=
  repeat_worst φ s h0 hp hne hc hm ht
    (Tree.route_pos hr (by linarith) le_rfl) (Tree.route_pos hr le_rfl (by linarith))

/-! ## Sharpness checks at the bill level -/

namespace Sharpness

/-- A single nonflat record priced at its larger sign can pin the prior
to +1 while supplying no negative slope at all. -/
theorem plus_only (p m : ℝ) (h : m < p) :
    let b : Unit → Bill := fun _ => ⟨p, m, p⟩
    Sole {()} b 1 ∧ ¬ ∃ i ∈ ({()} : Finset Unit), (b i).d < 0 := by
  dsimp only
  constructor
  · intro c
    constructor
    · rintro ⟨_, hu, test⟩
      have he := test () (Finset.mem_singleton_self _)
      simp only [Bill.prior] at he
      apply le_antisymm hu
      by_contra! bad
      linarith only [he, mul_pos (sub_pos.mpr bad) (sub_pos.mpr h)]
    · rintro rfl
      exact ⟨by linarith, le_rfl, fun _ _ => (Bill.prior_one ⟨p, m, p⟩).symm.le⟩
  · rintro ⟨_, _, hd⟩
    simp only [Bill.d] at hd
    linarith

theorem minus_only (p m : ℝ) (h : p < m) :
    let b : Unit → Bill := fun _ => ⟨p, m, m⟩
    Sole {()} b (-1) ∧ ¬ ∃ i ∈ ({()} : Finset Unit), 0 < (b i).d := by
  dsimp only
  constructor
  · intro c
    constructor
    · rintro ⟨hl, _, test⟩
      have he := test () (Finset.mem_singleton_self _)
      simp only [Bill.prior] at he
      apply le_antisymm _ hl
      by_contra! bad
      linarith only [he, mul_pos (sub_pos.mpr bad) (sub_pos.mpr h)]
    · rintro rfl
      exact ⟨le_rfl, by linarith, fun _ _ => (Bill.prior_neg_one ⟨p, m, m⟩).symm.le⟩
  · rintro ⟨_, _, hd⟩
    simp only [Bill.d] at hd
    linarith

/-- Neither record exceeds its worst bill. Together they do. -/
theorem pair_needed (p m : ℝ) (h : m < p) :
    let a : Bill := ⟨p, m, p⟩
    let b : Bill := ⟨m, p, p⟩
    a.price = a.worst ∧ b.price = b.worst ∧
      ∃ q : Split, (a.mix b q).plus = (a.mix b q).minus ∧
        (a.mix b q).worst < (a.mix b q).price := by
  dsimp only
  refine ⟨(max_eq_left h.le).symm, (max_eq_right h.le).symm, ?_⟩
  apply Bill.cross (l := 1)
  · simp only [Bill.d]
    linarith
  · simp only [Bill.d]
    linarith
  · exact (Bill.prior_one ⟨p, m, p⟩).symm
  · rw [Bill.prior_one]
    exact h

end Sharpness

#print axioms interval
#print axioms sole_iff
#print axioms active
#print axioms Bill.balance_pos
#print axioms Bill.balance
#print axioms Bill.cross
#print axioms obstruction
#print axioms no_obstruction
#print axioms retain
#print axioms Local.identities
#print axioms Local.directions
#print axioms local_certificates
#print axioms local_retain
#print axioms midpoint_rigid
#print axioms bayes
#print axioms Tree.valid_bill
#print axioms Tree.tight_bill
#print axioms Stage.atPoint_x
#print axioms Test.realize
#print axioms Test.formula
#print axioms grid_interval
#print axioms grid_active
#print axioms two_records
#print axioms keep_tight
#print axioms Tree.second_buy
#print axioms singleton_of_repeat
#print axioms preservation_bound
#print axioms repeat_worst
#print axioms Tree.route_pos
#print axioms route_worst
#print axioms Sharpness.plus_only
#print axioms Sharpness.minus_only
#print axioms Sharpness.pair_needed

end TrPrior
end
