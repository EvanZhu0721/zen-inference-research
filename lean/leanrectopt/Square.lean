import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Second reads on a square

Chapter 4, Theorem 3. The interface to the policy argument is `Admissible`.
All prices are probabilities for individual inputs. A diagonal is indexed by
its corner in row `false`, so diagonal b joins (false, b) to (true, !b).
-/

noncomputable section
open scoped BigOperators
namespace SquareRead

variable {Y : Type} [Fintype Y]

/-! ## The interface and equation (13) -/

structure Law (P : Bool → Bool → Y → ℝ) : Prop where
  nonneg : ∀ i j y, 0 ≤ P i j y
  normalized : ∀ i j, ∑ y, P i j y = 1

/-- The early-answer subprobabilities, before reading a second distinct bit. -/
structure Admissible (P p : Bool → Bool → Y → ℝ) : Prop where
  nonneg : ∀ i j y, 0 ≤ p i j y
  bounded : ∀ i j y, p i j y ≤ P i j y
  diagonal : ∀ y, p false false y + p true true y = p false true y + p true false y

def mass (r : Bool → Bool → Y → ℝ) (i j : Bool) : ℝ := ∑ y, r i j y

def Feasible (P : Bool → Bool → Y → ℝ) (h : Bool → Bool → ℝ) : Prop :=
  ∃ p, Admissible P p ∧ mass (P - p) = h

/-- The signed excess of diagonal b over the other diagonal. -/
def gap (P : Bool → Bool → Y → ℝ) (b : Bool) (y : Y) : ℝ :=
  P false b y + P true (!b) y - P false (!b) y - P true b y

def delta (P : Bool → Bool → Y → ℝ) : Y → ℝ := gap P false

def need (P : Bool → Bool → Y → ℝ) (b : Bool) (y : Y) : ℝ :=
  max (gap P b y) 0

def D (P : Bool → Bool → Y → ℝ) : ℝ := ∑ y, max (delta P y) 0

def L (P : Bool → Bool → Y → ℝ) (i j : Bool) : ℝ :=
  ∑ y, max (P i j y - P (!i) j y - P i (!j) y) 0

variable {P p r : Bool → Bool → Y → ℝ} {h g : Bool → Bool → ℝ}

theorem residual_mass (law : Law P) (p : Bool → Bool → Y → ℝ) (i j : Bool) :
    mass (P - p) i j = 1 - ∑ y, p i j y := by
  simp only [mass, Pi.sub_apply, Finset.sum_sub_distrib, law.normalized]

theorem feasible_bounds (law : Law P) (hf : Feasible P h) (i j : Bool) :
    0 ≤ h i j ∧ h i j ≤ 1 := by
  obtain ⟨p, hp, rfl⟩ := hf
  constructor
  · exact Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hp.bounded i j y)
  · rw [residual_mass law]
    exact sub_le_self _ (Finset.sum_nonneg fun y _ => hp.nonneg i j y)

theorem delta_sum (law : Law P) : ∑ y, delta P y = 0 := by
  simp only [delta, gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, law.normalized]
  norm_num

theorem need_diff (P : Bool → Bool → Y → ℝ) (y : Y) :
    need P false y - need P true y = delta P y := by
  have rev : gap P true y = -delta P y := by
    simp only [delta, gap, Bool.not_true, Bool.not_false]
    linarith
  change max (delta P y) 0 - max (gap P true y) 0 = _
  rw [rev]
  rcases le_total 0 (delta P y) with hp | hn
  · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), sub_zero]
  · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]

theorem need_sum (law : Law P) (b : Bool) : ∑ y, need P b y = D P := by
  cases b
  · rfl
  · have e : ∑ y, (need P false y - need P true y) = 0 := by
      simp only [need_diff, delta_sum law]
    rw [Finset.sum_sub_distrib] at e
    exact (sub_eq_zero.mp e).symm

/-! ## Two capacities, one required removal

For each output the charge x lies in [max (d - b) 0, d - max (d - a) 0].
A single interpolation coefficient suffices for any admissible total.
-/

structure Split (a b d x z : ℝ) : Prop where
  left_nonneg : 0 ≤ x
  left_le : x ≤ a
  right_nonneg : 0 ≤ z
  right_le : z ≤ b
  total : x + z = d

theorem split_interval {a b d x : ℝ} :
    Split a b d x (d - x) ↔ max (d - b) 0 ≤ x ∧ x ≤ d - max (d - a) 0 := by
  rw [le_sub_comm (a := x), max_le_iff, max_le_iff]
  constructor
  · intro hs
    exact ⟨⟨sub_le_comm.mp hs.right_le, hs.left_nonneg⟩,
      ⟨sub_le_sub_left hs.left_le _, hs.right_nonneg⟩⟩
  · rintro ⟨⟨hx, hx'⟩, ⟨hz, hz'⟩⟩
    exact ⟨hx', by linarith, hz', sub_le_comm.mp hx, by linarith⟩

theorem endpoints_ordered {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hc : d ≤ a + b) : max (d - b) 0 ≤ d - max (d - a) 0 := by
  apply max_le
  · rw [le_sub_comm]
    apply max_le <;> linarith
  · exact sub_nonneg.mpr (max_le (sub_le_self _ ha) hd)

/-- The collapsed interval is handled before division. -/
theorem sum_interval {lo hi : Y → ℝ} {s : ℝ} (ord : ∀ y, lo y ≤ hi y)
    (hl : ∑ y, lo y ≤ s) (hu : s ≤ ∑ y, hi y) :
    ∃ x : Y → ℝ, (∀ y, lo y ≤ x y ∧ x y ≤ hi y) ∧ ∑ y, x y = s := by
  rcases (hl.trans hu).eq_or_lt with he | he
  · exact ⟨lo, fun y => ⟨le_rfl, ord y⟩, le_antisymm hl (hu.trans he.ge)⟩
  let w := (∑ y, hi y) - ∑ y, lo y
  have hw : 0 < w := sub_pos.mpr he
  let t := (s - ∑ y, lo y) / w
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hw.le
  have ht' : t ≤ 1 := (div_le_one hw).mpr (sub_le_sub_right hu _)
  refine ⟨fun y => lo y + t * (hi y - lo y), ?_, ?_⟩
  · intro y
    have hy := sub_nonneg.mpr (ord y)
    refine ⟨le_add_of_nonneg_right (mul_nonneg ht hy), ?_⟩
    change lo y + t * (hi y - lo y) ≤ hi y
    linarith only [mul_le_of_le_one_left hy ht']
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    change (∑ y, lo y) + t * w = s
    rw [show t * w = s - ∑ y, lo y from div_mul_cancel₀ _ hw.ne']
    linarith

/-- Exact projection to the two aggregate charges. The two lower bounds
are the masses that cannot fit in the opposite capacities. -/
theorem sum_split_iff {a b d : Y → ℝ} {s t : ℝ}
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y)
    (hd : ∀ y, 0 ≤ d y) (hc : ∀ y, d y ≤ a y + b y) :
    (∃ x z : Y → ℝ, (∀ y, Split (a y) (b y) (d y) (x y) (z y)) ∧
      ∑ y, x y = s ∧ ∑ y, z y = t) ↔
    s + t = ∑ y, d y ∧ ∑ y, max (d y - b y) 0 ≤ s ∧ ∑ y, max (d y - a y) 0 ≤ t := by
  constructor
  · rintro ⟨x, z, H, rfl, rfl⟩
    refine ⟨?_, Finset.sum_le_sum fun y _ => ?_, Finset.sum_le_sum fun y _ => ?_⟩
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => (H y).total
    · exact max_le (by linarith only [(H y).right_le, (H y).total]) (H y).left_nonneg
    · exact max_le (by linarith only [(H y).left_le, (H y).total]) (H y).right_nonneg
  · rintro ⟨htot, hs, ht⟩
    have hu : s ≤ ∑ y, (d y - max (d y - a y) 0) := by
      rw [Finset.sum_sub_distrib]
      linarith only [htot, ht]
    obtain ⟨x, hx, hsum⟩ := sum_interval
      (fun y => endpoints_ordered (ha y) (hb y) (hd y) (hc y)) hs hu
    refine ⟨x, fun y => d y - x y, fun y => split_interval.mpr (hx y), hsum, ?_⟩
    rw [Finset.sum_sub_distrib, hsum]
    linarith only [htot]

/-! ## Minimal removals at each output -/

/-- The residual hits the positive excess on each diagonal, separately at each y. -/
def Tight (P r : Bool → Bool → Y → ℝ) : Prop :=
  ∀ b y, Split (P false b y) (P true (!b) y) (need P b y)
    (r false b y) (r true (!b) y)

theorem need_le (law : Law P) (b : Bool) (y : Y) :
    need P b y ≤ P false b y + P true (!b) y := by
  unfold need gap
  apply max_le
  · exact (sub_le_self _ (law.nonneg true b y)).trans
      (sub_le_self _ (law.nonneg false (!b) y))
  · exact add_nonneg (law.nonneg false b y) (law.nonneg true (!b) y)

theorem forced {u c : ℝ} (hc : 0 ≤ c) :
    max (max u 0 - c) 0 = max (u - c) 0 := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu]
  · rw [max_eq_right hu, max_eq_right (sub_nonpos.mpr hc),
      max_eq_right (sub_nonpos.mpr (hu.trans hc))]

theorem left_forced (law : Law P) (b : Bool) (y : Y) :
    max (need P b y - P true (!b) y) 0 =
    max (P false b y - P true b y - P false (!b) y) 0 := by
  unfold need gap
  rw [forced (law.nonneg true (!b) y)]
  congr 1
  linarith

theorem right_forced (law : Law P) (b : Bool) (y : Y) :
    max (need P b y - P false b y) 0 =
    max (P true (!b) y - P false (!b) y - P true b y) 0 := by
  unfold need gap
  rw [forced (law.nonneg false b y)]
  congr 1
  linarith

theorem diagonal_splits (law : Law P) (b : Bool) (s t : ℝ) :
    (∃ x z : Y → ℝ,
       (∀ y, Split (P false b y) (P true (!b) y) (need P b y) (x y) (z y)) ∧
       ∑ y, x y = s ∧ ∑ y, z y = t) ↔
    s + t = D P ∧ L P false b ≤ s ∧ L P true (!b) ≤ t := by
  rw [sum_split_iff (d := need P b) (law.nonneg false b) (law.nonneg true (!b))
    (fun y => le_max_right _ _) (need_le law b), need_sum law b]
  simp only [left_forced law, right_forced law, L, Bool.not_false, Bool.not_true, Bool.not_not]

/-- Assemble two independent splits without changing their orientation. -/
def assemble (x z : Bool → Y → ℝ) (i j : Bool) : Y → ℝ :=
  if i then z (!j) else x j

theorem Tight.admissible (hr : Tight P r) : Admissible P (P - r) := by
  constructor
  · intro i j y
    apply sub_nonneg.mpr
    cases i
    · exact (hr j y).left_le
    · simpa only [Bool.not_not] using (hr (!j) y).right_le
  · intro i j y
    apply sub_le_self
    cases i
    · exact (hr j y).left_nonneg
    · simpa only [Bool.not_not] using (hr (!j) y).right_nonneg
  · intro y
    have eq := need_diff P y
    rw [← (hr false y).total, ← (hr true y).total] at eq
    simp only [delta, gap, Bool.not_true, Bool.not_false] at eq
    simp only [Pi.sub_apply]
    linarith only [eq]

theorem Tight.feasible (hr : Tight P r) : Feasible P (mass r) := by
  exact ⟨P - r, hr.admissible, by rw [sub_sub_cancel]⟩

/-- Any admissible residual covers the signed excess. Excess beyond this
amount on one diagonal is matched by removal on the other. -/
theorem covers (hp : Admissible P p) (b : Bool) (y : Y) :
    need P b y ≤ (P - p) false b y + (P - p) true (!b) y := by
  apply max_le
  · cases b <;> simp only [gap, Pi.sub_apply, Bool.not_true, Bool.not_false] <;>
      linarith only [hp.diagonal y, hp.bounded false false y, hp.bounded true true y,
        hp.bounded false true y, hp.bounded true false y]
  · exact add_nonneg (sub_nonneg.mpr (hp.bounded false b y))
      (sub_nonneg.mpr (hp.bounded true (!b) y))

/-- Restore early mass without raising the price of any input, even at a
single output. We split the required amount inside the old residual. -/
theorem restore (hp : Admissible P p) : ∃ r, Tight P r ∧ r ≤ P - p := by
  let c := P - p
  let x := fun b y => max (need P b y - c true (!b) y) 0
  let z := fun b y => need P b y - x b y
  have hsplit (b : Bool) (y : Y) :
      Split (c false b y) (c true (!b) y) (need P b y) (x b y) (z b y) := by
    exact split_interval.mpr ⟨le_rfl, endpoints_ordered
      (sub_nonneg.mpr (hp.bounded false b y)) (sub_nonneg.mpr (hp.bounded true (!b) y))
      (le_max_right _ _) (covers hp b y)⟩
  have hc (i j : Bool) (y : Y) : c i j y ≤ P i j y := sub_le_self _ (hp.nonneg i j y)
  refine ⟨assemble x z, ?_, ?_⟩
  · intro b y
    have H := hsplit b y
    simp only [assemble, Bool.false_eq_true, ↓reduceIte, Bool.not_not]
    exact ⟨H.left_nonneg, H.left_le.trans (hc _ _ _), H.right_nonneg,
      H.right_le.trans (hc _ _ _), H.total⟩
  · intro i j y
    change assemble x z i j y ≤ c i j y
    cases i
    · exact (hsplit j y).left_le
    · simpa only [assemble, ↓reduceIte, Bool.not_not] using (hsplit (!j) y).right_le

/-! ## Equation (15) -/

def Frontier (P : Bool → Bool → Y → ℝ) (h : Bool → Bool → ℝ) : Prop :=
  h false false + h true true = D P ∧ h false true + h true false = D P ∧
  ∀ i j, L P i j ≤ h i j

def Dominates (g h : Bool → Bool → ℝ) : Prop :=
  (∀ i j, g i j ≤ h i j) ∧ ∃ i j, g i j < h i j

def Pareto (P : Bool → Bool → Y → ℝ) (h : Bool → Bool → ℝ) : Prop :=
  Feasible P h ∧ ¬∃ g, Feasible P g ∧ Dominates g h

theorem frontier_diagonals : Frontier P h ↔ ∀ b,
    h false b + h true (!b) = D P ∧ L P false b ≤ h false b ∧ L P true (!b) ≤ h true (!b) := by
  constructor
  · rintro ⟨he, ho, hl⟩ b
    exact ⟨by cases b <;> assumption, hl _ _, hl _ _⟩
  · intro H
    refine ⟨(H false).1, (H true).1, ?_⟩
    intro i j
    cases i
    · exact (H j).2.1
    · simpa only [Bool.not_not] using (H (!j)).2.2

/-- Eliminate all per-output variables. Both directions are constructive at
the level of masses, including the endpoints and the zero-width case. -/
theorem tight_iff_frontier (law : Law P) :
    (∃ r, Tight P r ∧ mass r = h) ↔ Frontier P h := by
  rw [frontier_diagonals]
  constructor
  · rintro ⟨r, hr, rfl⟩ b
    exact (diagonal_splits law b _ _).mp ⟨r false b, r true (!b), hr b, rfl, rfl⟩
  · intro H
    have ex := fun b => (diagonal_splits law b _ _).mpr (H b)
    choose x z hz using ex
    refine ⟨assemble x z, ?_, ?_⟩
    · intro b y
      simpa only [assemble, Bool.false_eq_true, ↓reduceIte, Bool.not_not] using (hz b).1 y
    · funext i j
      cases i
      · exact (hz j).2.1
      · simpa only [mass, assemble, ↓reduceIte, Bool.not_not] using (hz (!j)).2.2

theorem Frontier.feasible (hf : Frontier P h) (law : Law P) : Feasible P h := by
  obtain ⟨r, hr, rfl⟩ := (tight_iff_frontier law).mpr hf
  exact hr.feasible

theorem reduce_to_frontier (law : Law P) (hf : Feasible P h) :
    ∃ g, Frontier P g ∧ g ≤ h := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨r, hr, hle⟩ := restore hp
  exact ⟨mass r, (tight_iff_frontier law).mp ⟨r, hr, rfl⟩,
    fun i j => Finset.sum_le_sum fun y _ => hle i j y⟩

/-- These inequalities apply to all feasible prices, even dominated ones. -/
theorem lower_bounds (law : Law P) (hf : Feasible P h) :
    (∀ b, D P ≤ h false b + h true (!b)) ∧ L P ≤ h := by
  obtain ⟨g, hg, hle⟩ := reduce_to_frontier law hf
  refine ⟨fun b => ?_, fun i j => (hg.2.2 i j).trans (hle i j)⟩
  rw [← (frontier_diagonals.mp hg b).1]
  exact add_le_add (hle _ _) (hle _ _)

/-- Equation (15), with strict improvement required on at least one input. -/
theorem pareto_iff (law : Law P) : Pareto P h ↔ Frontier P h := by
  constructor
  · rintro ⟨hf, hmin⟩
    obtain ⟨g, hg, hle⟩ := reduce_to_frontier law hf
    have eq : h = g := by
      funext i j
      exact le_antisymm (le_of_not_gt fun hlt =>
        hmin ⟨g, hg.feasible law, hle, i, j, hlt⟩) (hle i j)
    rw [eq]
    exact hg
  · intro H
    refine ⟨H.feasible law, ?_⟩
    rintro ⟨g, hg, hle, i, j, hlt⟩
    have bound := (lower_bounds law hg).1
    have eq := frontier_diagonals.mp H
    cases i
    · have strict := add_lt_add_of_lt_of_le hlt (hle true (!j))
      exact (not_lt_of_ge ((eq j).1.le.trans (bound j))) strict
    · have strict := add_lt_add_of_le_of_lt (hle false (!j)) hlt
      have ge := (eq (!j)).1.le.trans (bound (!j))
      rw [Bool.not_not] at ge
      exact (not_lt_of_ge ge) strict

/-- In fact every early table realizing an undominated vector removes
exactly the required amount on each diagonal at every output. -/
theorem pareto_iff_tight (law : Law P) (hp : Admissible P p) :
    Pareto P (mass (P - p)) ↔ Tight P (P - p) := by
  rw [pareto_iff law]
  constructor
  · intro H b y
    have hsum : ∑ y, need P b y = ∑ y, ((P - p) false b y + (P - p) true (!b) y) := by
      rw [need_sum law, Finset.sum_add_distrib]
      exact (frontier_diagonals.mp H b).1.symm
    have eq := (Finset.sum_eq_sum_iff_of_le (fun y _ => covers hp b y)).mp hsum
    exact ⟨sub_nonneg.mpr (hp.bounded _ _ _), sub_le_self _ (hp.nonneg _ _ _),
      sub_nonneg.mpr (hp.bounded _ _ _), sub_le_self _ (hp.nonneg _ _ _),
      (eq y (Finset.mem_univ y)).symm⟩
  · intro hr
    exact (tight_iff_frontier law).mp ⟨_, hr, rfl⟩

theorem L_pair_le (law : Law P) (b : Bool) : L P false b + L P true (!b) ≤ D P := by
  have hzero : Admissible P 0 := ⟨fun _ _ _ => le_rfl, law.nonneg, fun _ => rfl⟩
  obtain ⟨r, hr, _⟩ := restore hzero
  have H := (tight_iff_frontier law).mp ⟨r, hr, rfl⟩
  obtain ⟨he, hl, hu⟩ := frontier_diagonals.mp H b
  exact (add_le_add hl hu).trans he.le

/-- Each corner bound is sharp. Both bounds on a chosen row can even be
attained together by putting the remaining diagonal mass on the other row. -/
theorem corner_minimum (law : Law P) (i j : Bool) :
    IsLeast {w : ℝ | ∃ h, Feasible P h ∧ h i j = w} (L P i j) := by
  let edge (k l : Bool) :=
    if k = i then L P k l else D P - L P (!k) (!l)
  have H : Frontier P edge := by
    rw [frontier_diagonals]
    intro b
    have pair := L_pair_le law b
    cases i <;> simp only [edge, Bool.not_true, Bool.not_false, Bool.not_not,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨⟨edge, H.feasible law, if_pos rfl⟩, ?_⟩
  rintro w ⟨h, hf, rfl⟩
  exact (lower_bounds law hf).2 i j

/-! ## Equation (14) -/

/-- Clamp the midpoint to [a, d - b]. -/
def share (d a b : ℝ) : ℝ := max a (min (d / 2) (d - b))

theorem share_sum {d a b : ℝ} (H : a + b ≤ d) :
    share d a b + share d b a = d := by
  unfold share
  rcases le_total (d / 2) a with ha | ha
  · rw [max_eq_left (min_le_of_left_le ha), min_eq_right (by linarith : d - a ≤ d / 2),
      max_eq_right (by linarith : b ≤ d - a)]
    linarith
  · rw [min_eq_left (by linarith : d / 2 ≤ d - a), max_eq_right (by
      apply le_min <;> linarith : a ≤ min (d / 2) (d - b))]
    rcases le_total (d / 2) b with hb | hb
    · rw [max_eq_left hb, min_eq_right (by linarith : d - b ≤ d / 2)]
      linarith
    · rw [max_eq_right hb, min_eq_left (by linarith : d / 2 ≤ d - b)]
      linarith

def balanced (P : Bool → Bool → Y → ℝ) (i j : Bool) : ℝ :=
  share (D P) (L P i j) (L P (!i) (!j))

theorem balanced_pareto (law : Law P) : Pareto P (balanced P) := by
  rw [pareto_iff law, frontier_diagonals]
  intro b
  refine ⟨?_, le_max_left _ _, le_max_left _ _⟩
  simpa only [balanced, Bool.not_true, Bool.not_false, Bool.not_not] using
    share_sum (L_pair_le law b)

/-- Maximum over the four inputs, grouped by diagonal. -/
def worst (h : Bool → Bool → ℝ) : ℝ :=
  max (max (h false false) (h true true)) (max (h false true) (h true false))

def value (P : Bool → Bool → Y → ℝ) : ℝ := max (D P / 2) (worst (L P))

theorem worst_le_iff {w : ℝ} : worst h ≤ w ↔ ∀ i j, h i j ≤ w := by
  simp only [worst, max_le_iff]
  constructor
  · rintro ⟨⟨h00, h11⟩, h01, h10⟩ i j
    cases i <;> cases j <;> assumption
  · intro H
    exact ⟨⟨H _ _, H _ _⟩, H _ _, H _ _⟩

theorem minimax_lower (law : Law P) (hf : Feasible P h) : value P ≤ worst h := by
  obtain ⟨hs, hl⟩ := lower_bounds law hf
  have hw : ∀ i j, h i j ≤ worst h := worst_le_iff.mp le_rfl
  apply max_le
  · have first : D P ≤ h false false + h true true := hs false
    linarith only [first, hw false false, hw true true]
  · exact worst_le_iff.mpr fun i j => (hl i j).trans (hw i j)

/-- Each corner pays at most the larger of its own floor and half the total. -/
theorem balanced_le (P : Bool → Bool → Y → ℝ) (i j : Bool) :
    balanced P i j ≤ max (L P i j) (D P / 2) :=
  max_le_max le_rfl (min_le_left _ _)

theorem balanced_worst (law : Law P) : worst (balanced P) = value P := by
  refine le_antisymm (worst_le_iff.mpr fun i j => ?_)
    (minimax_lower law (balanced_pareto law).1)
  have hl : L P i j ≤ worst (L P) := worst_le_iff.mp le_rfl i j
  exact (balanced_le P i j).trans (max_le (hl.trans (le_max_right _ _)) (le_max_left _ _))

/-- Theorem 3. The least price belongs to the set of achievable worst prices. -/
theorem minimax (law : Law P) :
    IsLeast {w : ℝ | ∃ h, Feasible P h ∧ worst h = w}
      (max (D P / 2) (worst (L P))) := by
  refine ⟨⟨balanced P, (balanced_pareto law).1, balanced_worst law⟩, ?_⟩
  rintro w ⟨h, hf, rfl⟩
  exact minimax_lower law hf

/-! ## Boundary checks from the end of the chapter

Sharing the entire early subdistribution across two inputs restricts the
residual, even when the unrestricted optimum is zero. -/

theorem shared_early_bound (law : Law P) (hp : Admissible P p) {i j k l : Bool}
    (same : p i j = p k l) (y : Y) :
    |P i j y - P k l y| ≤ mass (P - p) i j := by
  have one (a b : Bool) : P a b y - p a b y ≤ mass (P - p) a b :=
    Finset.single_le_sum (f := fun t => P a b t - p a b t)
      (fun t _ => sub_nonneg.mpr (hp.bounded a b t)) (Finset.mem_univ y)
  have eq : mass (P - p) i j = mass (P - p) k l := by
    rw [residual_mass law, residual_mass law, same]
  have at_y : p i j y = p k l y := congrFun same y
  rw [abs_le]
  constructor
  · linarith only [one k l, hp.bounded i j y, eq, at_y]
  · linarith only [one i j, hp.bounded k l y, at_y]

namespace Examples

def coin (q : Bool → Bool → ℝ) (i j y : Bool) : ℝ :=
  if y then q i j else 1 - q i j

theorem coin_law {q : Bool → Bool → ℝ} (hq : ∀ i j, 0 ≤ q i j ∧ q i j ≤ 1) :
    Law (coin q) := by
  constructor
  · intro i j y
    cases y
    · exact sub_nonneg.mpr (hq i j).2
    · exact (hq i j).1
  · intro i j
    rw [Fintype.sum_bool]
    change q i j + (1 - q i j) = 1
    linarith

def conjunction := coin (fun i j => if i && j then 1 else 0)

theorem conjunction_law : Law conjunction := by
  apply coin_law
  intro i j
  cases i <;> cases j <;> norm_num

/-- Half the diagonal total alone would underestimate the optimum. -/
theorem conjunction_prices :
    D conjunction = 1 ∧ L conjunction true true = 1 ∧ value conjunction = 1 := by
  norm_num [value, worst, D, L, delta, gap, Fintype.sum_bool, conjunction, coin, max_def]

def agreement := coin (fun i j => if i = j then 1 / 2 else 2 / 5)

theorem agreement_law : Law agreement := by
  apply coin_law
  intro i j
  cases i <;> cases j <;> norm_num

/-- The corner bounds alone can all vanish at positive cost. -/
theorem agreement_prices :
    D agreement = 1 / 5 ∧ (∀ i j, L agreement i j = 0) ∧ value agreement = 1 / 10 := by
  have hd : D agreement = 1 / 5 := by
    norm_num [D, delta, gap, Fintype.sum_bool, agreement, coin, max_def]
  have hl (i j : Bool) : L agreement i j = 0 := by
    cases i <;> cases j <;> norm_num [L, Fintype.sum_bool, agreement, coin, max_def]
  exact ⟨hd, hl, by norm_num [value, worst, hd, hl, max_def]⟩

def earlyCoin (_ _ y : Bool) : ℝ := if y then 2 / 5 else 1 / 2

theorem agreement_witness :
    Admissible agreement earlyCoin ∧ ∀ i j, mass (agreement - earlyCoin) i j = 1 / 10 := by
  refine ⟨⟨?_, ?_, fun _ => rfl⟩, ?_⟩
  · intro i j y
    cases y <;> norm_num [earlyCoin]
  · intro i j y
    cases i <;> cases j <;> cases y <;> norm_num [agreement, earlyCoin, coin]
  · intro i j
    rw [residual_mass agreement_law, Fintype.sum_bool]
    norm_num [earlyCoin]

def mixture := coin (fun i j => ((if i then 1 else 0) + (if j then 1 else 0)) / 2)

theorem mixture_law : Law mixture := by
  apply coin_law
  intro i j
  cases i <;> cases j <;> norm_num

theorem mixture_prices : Admissible mixture mixture ∧ value mixture = 0 := by
  have hp : Admissible mixture mixture := by
    refine ⟨mixture_law.nonneg, fun _ _ _ => le_rfl, ?_⟩
    intro y
    cases y <;> norm_num [mixture, coin]
  have hf : Feasible mixture 0 :=
    ⟨mixture, hp, by
      funext i j
      simp [mass]⟩
  have hw : worst 0 = 0 := by simp [worst]
  have hn : 0 ≤ D mixture := Finset.sum_nonneg fun _ _ => le_max_right _ _
  exact ⟨hp, le_antisymm ((minimax_lower mixture_law hf).trans hw.le)
    (le_max_of_le_left (div_nonneg hn (by norm_num)))⟩

/-- Fixing either first address forces a half on every input. The hypothesis
says the early table is constant across the completions of that address. -/
theorem mixture_fixed {p : Bool → Bool → Bool → ℝ} (hp : Admissible mixture p)
    (fixed : (∀ i, p i false = p i true) ∨ (∀ j, p false j = p true j)) (i j : Bool) :
    1 / 2 ≤ mass (mixture - p) i j := by
  rcases fixed with hi | hj
  · have H := shared_early_bound mixture_law hp (hi i) true
    rw [residual_mass mixture_law, hi i] at H
    rw [residual_mass mixture_law]
    cases i <;> cases j <;> norm_num [mixture, coin, abs_eq_max_neg, max_def, hi] at H ⊢ <;> exact H
  · have H := shared_early_bound mixture_law hp (hj j) true
    rw [residual_mass mixture_law, hj j] at H
    rw [residual_mass mixture_law]
    cases i <;> cases j <;> norm_num [mixture, coin, abs_eq_max_neg, max_def, hj] at H ⊢ <;> exact H

end Examples

/-! ## Dependency audit -/

#print axioms SquareRead.delta_sum
#print axioms SquareRead.need_sum
#print axioms SquareRead.sum_interval
#print axioms SquareRead.sum_split_iff
#print axioms SquareRead.diagonal_splits
#print axioms SquareRead.restore
#print axioms SquareRead.tight_iff_frontier
#print axioms SquareRead.pareto_iff
#print axioms SquareRead.pareto_iff_tight
#print axioms SquareRead.corner_minimum
#print axioms SquareRead.balanced_pareto
#print axioms SquareRead.balanced_worst
#print axioms SquareRead.minimax
#print axioms SquareRead.Examples.conjunction_prices
#print axioms SquareRead.Examples.agreement_prices
#print axioms SquareRead.Examples.agreement_witness
#print axioms SquareRead.Examples.mixture_prices
#print axioms SquareRead.Examples.mixture_fixed

end SquareRead
