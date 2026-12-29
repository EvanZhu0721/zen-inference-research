import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two hidden addresses, a known table, and exact sampling of the final visible record.
All branch masses are unconditional unless explicitly stored in a kernel.
-/

noncomputable section
open Finset
namespace TwoReads

variable {I J Y W : Type}

def mass [Fintype Y] (f : Y → ℝ) : ℝ := ∑ y, f y

lemma mass_mono [Fintype Y] {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) : mass f ≤ mass g :=
  sum_le_sum fun y _ => h y

section Extrema
variable [Fintype W] [Nonempty W]

private theorem hasMin (f : W → ℝ) : ∃ w, ∀ x, f w ≤ f x := by
  obtain ⟨w, _, h⟩ := exists_min_image univ f univ_nonempty
  exact ⟨w, fun x => h x (mem_univ x)⟩

def low (f : W → ℝ) : ℝ := f (hasMin f).choose

lemma low_le (f : W → ℝ) (w : W) : low f ≤ f w :=
  (hasMin f).choose_spec w

lemma le_low {f : W → ℝ} {a : ℝ} (h : ∀ w, a ≤ f w) : a ≤ low f :=
  h (hasMin f).choose

lemma low_eq {f : W → ℝ} {a : ℝ} (h : ∀ w, a ≤ f w) (w : W) (hw : f w = a) :
    low f = a := le_antisymm ((low_le f w).trans_eq hw) (le_low h)
end Extrema

structure Law (Y : Type) [Fintype Y] where
  p : Y → ℝ
  pos : ∀ y, 0 ≤ p y
  total : mass p = 1

/-- Factor a flow into its total weight and a probability kernel, including zero flow. -/
theorem factor [Fintype Y] (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) (fallback : Law Y) :
    ∃ q : Law Y, ∀ y, mass f * q.p y = f y := by
  by_cases h : mass f = 0
  · refine ⟨fallback, fun y => ?_⟩
    rw [h, zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg (s := univ) (fun x _ => hf x)).mp h y (mem_univ y)).symm
  · have hp : 0 ≤ mass f := sum_nonneg fun y _ => hf y
    refine ⟨⟨fun y => f y / mass f, fun y => div_nonneg (hf y) hp, ?_⟩, ?_⟩
    · unfold mass
      rw [← sum_div]
      exact div_self h
    · exact fun y => mul_div_cancel₀ (f y) h

/-- The whole complement is public. First choose a free output or pay for W.
The paid kernel is the only one allowed to depend on w. -/
structure Group (W Y : Type) [Fintype Y] where
  free : Y → ℝ
  pos : ∀ y, 0 ≤ free y
  pay : ℝ
  pay_pos : 0 ≤ pay
  root : mass free + pay = 1
  paid : W → Law Y

section Overlap
variable [Fintype Y] [Nonempty W] (P : W → Law Y)

def Group.Correct (G : Group W Y) : Prop :=
  ∀ w y, G.free y + G.pay * (G.paid w).p y = (P w).p y

def common (y : Y) : ℝ := sInf (Set.range fun w => (P w).p y)

lemma common_le (w : W) (y : Y) : common P y ≤ (P w).p y := by
  apply csInf_le _ (Set.mem_range_self w)
  exact ⟨0, by rintro _ ⟨x, rfl⟩; exact (P x).pos y⟩

lemma le_common (y : Y) {a : ℝ} (h : ∀ w, a ≤ (P w).p y) : a ≤ common P y := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  exact h x

lemma common_finite [Fintype W] (y : Y) : common P y = low (fun w => (P w).p y) :=
  le_antisymm (le_low fun w => common_le P w y) (le_common P y fun w => low_le _ w)

/-- Section 1, arbitrary nonempty completions and finite outputs. No minimizer
is needed. The infimum is inside the sum over outputs. -/
theorem group_price :
    IsLeast {r | ∃ G : Group W Y, Group.Correct P G ∧ G.pay = r} (1 - mass (common P)) := by
  have sub := common_le P
  constructor
  · let rem := fun w y => (P w).p y - common P y
    have total (w) : mass (rem w) = 1 - mass (common P) := by
      simp only [rem, mass]
      rw [sum_sub_distrib, show ∑ y, (P w).p y = 1 from (P w).total]
    have ker (w) := factor (rem w) (fun y => sub_nonneg.mpr (sub w y)) (P w)
    choose k hk using ker
    have pos : 0 ≤ 1 - mass (common P) := by
      let w := Classical.arbitrary W
      rw [← total w]
      exact sum_nonneg fun y _ => sub_nonneg.mpr (sub w y)
    refine ⟨⟨common P, fun y => le_common P y fun w => (P w).pos y, _, pos, by ring, k⟩, ?_, rfl⟩
    intro w y
    change common P y + (1 - mass (common P)) * (k w).p y = (P w).p y
    rw [← total w, hk]
    dsimp only [rem]
    ring
  · rintro _ ⟨G, h, rfl⟩
    have bound : mass G.free ≤ mass (common P) := by
      apply mass_mono
      intro y
      apply le_common
      intro w
      exact (le_add_of_nonneg_right (mul_nonneg G.pay_pos ((G.paid w).pos y))).trans_eq (h w y)
    linarith [G.root]
end Overlap

/-- z returns at the root, f after I alone, g after J alone. -/
structure Cut (I J Y : Type) where
  z : Y → ℝ
  f : I → Y → ℝ
  g : J → Y → ℝ

abbrev Table (I J Y : Type) [Fintype Y] := I → J → Law Y

section Protocol
variable [Fintype Y]

/-- The two continuations may differ even after both addresses have been read.
At the root there is no private argument. After the first read, none means
read the other address, and some y means return y. -/
structure Tree (I J Y : Type) [Fintype Y] where
  z : Y → ℝ
  a : ℝ
  b : ℝ
  hz : ∀ y, 0 ≤ z y
  ha : 0 ≤ a
  hb : 0 ≤ b
  root : mass z + a + b = 1
  left : I → Law (Option Y)
  right : J → Law (Option Y)
  lr : I → J → Law Y
  rl : I → J → Law Y

def Tree.cut (T : Tree I J Y) : Cut I J Y :=
  ⟨T.z, fun i y => T.a * (T.left i).p (some y), fun j y => T.b * (T.right j).p (some y)⟩

def Tree.both (T : Tree I J Y) (i : I) (j : J) (y : Y) : ℝ :=
  T.a * (T.left i).p none * (T.lr i j).p y + T.b * (T.right j).p none * (T.rl i j).p y

def Tree.Exact (T : Tree I J Y) (P : Table I J Y) : Prop :=
  ∀ i j y, T.z y + T.cut.f i y + T.cut.g j y + T.both i j y = (P i j).p y

def Can (P : Table I J Y) (D : Cut I J Y) : Prop :=
  ∃ T : Tree I J Y, T.Exact P ∧ T.cut = D

structure Fits (P : Table I J Y) (D : Cut I J Y) : Prop where
  hz : ∀ y, 0 ≤ D.z y
  hf : ∀ i y, 0 ≤ D.f i y
  hg : ∀ j y, 0 ≤ D.g j y
  leaf : ∀ i j y, D.z y + D.f i y + D.g j y ≤ (P i j).p y

variable {P : Table I J Y} {D : Cut I J Y}

theorem Can.fits (h : Can P D) : Fits P D := by
  obtain ⟨T, ht, rfl⟩ := h
  refine ⟨T.hz, fun i y => mul_nonneg T.ha ((T.left i).pos _),
    fun j y => mul_nonneg T.hb ((T.right j).pos _), ?_⟩
  intro i j y
  apply LE.le.trans_eq _ (ht i j y)
  exact le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (mul_nonneg T.ha ((T.left i).pos _)) ((T.lr i j).pos _))
    (mul_nonneg (mul_nonneg T.hb ((T.right j).pos _)) ((T.rl i j).pos _)))

private lemma afterFirst (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) (a : ℝ) (ha : mass f ≤ a) :
    ∃ k : Law (Option Y), (∀ y, a * k.p (some y) = f y) ∧ a * k.p none = a - mass f := by
  let q : Option Y → ℝ := fun o => Option.elim o (a - mass f) f
  have tot : mass q = a := by
    unfold mass
    rw [Fintype.sum_option]
    change a - mass f + mass f = a
    ring
  let skip : Law (Option Y) := ⟨fun o => Option.elim o 1 (fun _ => 0),
    by intro o; cases o <;> simp, by simp [mass, Fintype.sum_option]⟩
  obtain ⟨k, hk⟩ := factor q (by
    intro o
    cases o
    · exact sub_nonneg.mpr ha
    · exact hf _) skip
  rw [tot] at hk
  exact ⟨k, fun y => hk (some y), hk none⟩

/-- Maximize f before seeing i. The full rectangle ensures that this fixed budget
leaves room for every g. Unused budget continues to a second read. -/
theorem Fits.can [Fintype I] [Nonempty I] [Nonempty J] (h : Fits P D) : Can P D := by
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun i => mass (D.f i)) univ_nonempty
  let a := mass (D.f m)
  let b := 1 - mass D.z - a
  have capacity (i j) : mass D.z + mass (D.f i) + mass (D.g j) ≤ 1 := by
    have H := (mass_mono (h.leaf i j)).trans_eq (P i j).total
    simpa only [mass, sum_add_distrib] using H
  have room (j) : mass (D.g j) ≤ b := by
    dsimp only [b, a]
    linarith [capacity m j]
  have ha : 0 ≤ a := sum_nonneg fun y _ => h.hf m y
  have hb : 0 ≤ b := by
    obtain ⟨j⟩ := ‹Nonempty J›
    exact (sum_nonneg fun y _ => h.hg j y).trans (room j)
  choose l hl hl' using fun i => afterFirst (D.f i) (h.hf i) a (hm i (mem_univ i))
  choose r hr hr' using fun j => afterFirst (D.g j) (h.hg j) b (room j)
  let rem := fun i j y => (P i j).p y - (D.z y + D.f i y + D.g j y)
  choose k hk using fun i j => factor (rem i j)
    (fun y => sub_nonneg.mpr (h.leaf i j y)) (P i j)
  have root : mass D.z + a + b = 1 := by dsimp only [b]; ring
  let T : Tree I J Y := ⟨D.z, a, b, h.hz, ha, hb, root, l, r, k, k⟩
  have eq : T.cut = D := by
    change Cut.mk D.z _ _ = D
    rw [show (fun i y => a * (l i).p (some y)) = D.f from funext fun i => funext (hl i),
      show (fun j y => b * (r j).p (some y)) = D.g from funext fun j => funext (hr j)]
  refine ⟨T, ?_, eq⟩
  intro i j y
  rw [eq]
  have tot : a - mass (D.f i) + (b - mass (D.g j)) = mass (rem i j) := by
    simp only [rem, mass, sum_sub_distrib, sum_add_distrib]
    unfold mass at root
    have H := (P i j).total
    unfold mass at H
    linarith
  have flow : T.both i j y = rem i j y := by
    change a * (l i).p none * (k i j).p y + b * (r j).p none * (k i j).p y = _
    rw [← add_mul, hl', hr', tot, hk]
  rw [flow]
  change D.z y + D.f i y + D.g j y + ((P i j).p y - _) = _
  ring

theorem can_iff [Fintype I] [Nonempty I] [Nonempty J] :
    Can P D ↔ Fits P D := ⟨Can.fits, Fits.can⟩
end Protocol

/- A hit is counted once per address over the entire run. -/
section Prices
variable [Fintype Y]

def Cut.hitI (D : Cut I J Y) (j : J) := 1 - (mass D.z + mass (D.g j))
def Cut.hitJ (D : Cut I J Y) (i : I) := 1 - (mass D.z + mass (D.f i))
def Cut.anyHit (D : Cut I J Y) := 1 - mass D.z
def Cut.cost (D : Cut I J Y) (i : I) (j : J) := D.hitI j + D.hitJ i

/-- Reconcile the complementary formulas with positive charges on complete branches. -/
theorem tree_charges {P : Table I J Y} {T : Tree I J Y} (h : T.Exact P) (i : I) (j : J) :
    T.cut.hitI j = mass (T.cut.f i) + mass (T.both i j) ∧
    T.cut.hitJ i = mass (T.cut.g j) + mass (T.both i j) ∧
    T.cut.anyHit = mass (T.cut.f i) + mass (T.cut.g j) + mass (T.both i j) ∧
    T.cut.cost i j = mass (T.cut.f i) + mass (T.cut.g j) + 2 * mass (T.both i j) := by
  have tot := congrArg mass (funext (h i j))
  rw [(P i j).total] at tot
  change mass (fun y => T.cut.z y + T.cut.f i y + T.cut.g j y + T.both i j y) = 1 at tot
  simp only [mass, sum_add_distrib] at tot
  simp only [Cut.cost, Cut.hitI, Cut.hitJ, Cut.anyHit, mass]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
end Prices

section Bounds
variable [Fintype Y] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (P : Table I J Y)

def u (i : I) (y : Y) := low fun j => (P i j).p y
def v (j : J) (y : Y) := low fun i => (P i j).p y
def c (y : Y) := low fun i => u P i y
def gap (i : I) (j : J) (y : Y) := max (u P i y + v P j y - c P y - (P i j).p y) 0

def priceI (j : J) := 1 - mass (v P j)
def priceJ (i : I) := 1 - mass (u P i)
def priceAny := 1 - mass (c P)
def optimum (i : I) (j : J) := priceI P j + priceJ P i + mass (gap P i j)

lemma u_le (i j y) : u P i y ≤ (P i j).p y := low_le _ j
lemma v_le (i j y) : v P j y ≤ (P i j).p y := low_le _ i
lemma c_le_u (i y) : c P y ≤ u P i y := low_le _ i
lemma c_le_v (j y) : c P y ≤ v P j y :=
  le_low fun i => (c_le_u P i y).trans (u_le P i j y)
lemma c_pos (y) : 0 ≤ c P y := le_low fun i => le_low fun j => (P i j).pos y

theorem gap_bounds (i j y) :
    0 ≤ gap P i j y ∧ gap P i j y ≤ u P i y - c P y ∧ gap P i j y ≤ v P j y - c P y := by
  unfold gap
  refine ⟨le_max_right _ _, max_le ?_ ?_, max_le ?_ ?_⟩
  · linarith [v_le P i j y]
  · exact sub_nonneg.mpr (c_le_u P i y)
  · linarith [u_le P i j y]
  · exact sub_nonneg.mpr (c_le_v P j y)

theorem min_formula (i j) :
    optimum P i j = 2 - mass (fun y => min (u P i y + v P j y) (c P y + (P i j).p y)) := by
  have eq (y) : min (u P i y + v P j y) (c P y + (P i j).p y) =
      u P i y + v P j y - gap P i j y := by
    unfold gap
    rcases le_total (u P i y + v P j y) (c P y + (P i j).p y) with h|h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring
  simp only [eq, optimum, priceI, priceJ, mass, sum_sub_distrib, sum_add_distrib]
  ring

variable {P} {D : Cut I J Y}

theorem Fits.envelopes (h : Fits P D) (i j y) :
    D.z y ≤ c P y ∧ D.z y + D.f i y ≤ u P i y ∧ D.z y + D.g j y ≤ v P j y := by
  refine ⟨le_low fun a => le_low fun b => ?_, le_low fun b => ?_, le_low fun a => ?_⟩
  · linarith [h.leaf a b y, h.hf a y, h.hg b y]
  · linarith [h.leaf i b y, h.hg b y]
  · linarith [h.leaf a j y, h.hf a y]

theorem Can.bounds (h : Can P D) (i j) :
    priceI P j ≤ D.hitI j ∧ priceJ P i ≤ D.hitJ i ∧ priceAny P ≤ D.anyHit ∧
    optimum P i j ≤ D.cost i j := by
  have a := mass_mono fun y => (h.fits.envelopes i j y).1
  have b := mass_mono fun y => (h.fits.envelopes i j y).2.1
  have d := mass_mono fun y => (h.fits.envelopes i j y).2.2
  have saved (y) : D.z y + D.f i y + (D.z y + D.g j y) ≤
      min (u P i y + v P j y) (c P y + (P i j).p y) := by
    obtain ⟨e, f, g⟩ := h.fits.envelopes i j y
    exact le_min (add_le_add f g) (by linarith [h.fits.leaf i j y])
  have both := mass_mono saved
  rw [min_formula]
  simp only [Cut.cost, Cut.hitI, Cut.hitJ, Cut.anyHit, priceI, priceJ, priceAny,
    mass, sum_add_distrib] at a b d both ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Reductions are prices in lost one-read mass. A row reduction adds to
the price of J, since returning after I alone saves a read of J. -/
structure Cover (P : Table I J Y) (s : I → Y → ℝ) (t : J → Y → ℝ) : Prop where
  row : ∀ i y, 0 ≤ s i y ∧ s i y ≤ u P i y - c P y
  col : ∀ j y, 0 ≤ t j y ∧ t j y ≤ v P j y - c P y
  edge : ∀ i j y, gap P i j y ≤ s i y + t j y

def build (P : Table I J Y) (s : I → Y → ℝ) (t : J → Y → ℝ) : Cut I J Y :=
  ⟨c P, fun i y => u P i y - c P y - s i y, fun j y => v P j y - c P y - t j y⟩

variable {s : I → Y → ℝ} {t : J → Y → ℝ}

theorem Cover.can (h : Cover P s t) : Can P (build P s t) := by
  apply Fits.can
  refine ⟨c_pos P, fun i y => sub_nonneg.mpr (h.row i y).2,
    fun j y => sub_nonneg.mpr (h.col j y).2, ?_⟩
  intro i j y
  have H := (le_max_left _ _).trans (h.edge i j y)
  simp only [build]
  linarith

theorem build_prices (P : Table I J Y) (s : I → Y → ℝ) (t : J → Y → ℝ) (i j) :
    (build P s t).hitI j = priceI P j + mass (t j) ∧
    (build P s t).hitJ i = priceJ P i + mass (s i) ∧
    (build P s t).anyHit = priceAny P := by
  simp only [Cut.hitI, Cut.hitJ, Cut.anyHit, build, priceI, priceJ, priceAny, mass,
    sum_sub_distrib]
  exact ⟨by ring, by ring, trivial⟩

private lemma clip_cover {e x y a b : ℝ} (he0 : 0 ≤ e) (ea : e ≤ a) (eb : e ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : e ≤ x + y) : e ≤ min x a + min y b := by
  rcases le_total x a with h|h <;> rcases le_total y b with k|k
  · rwa [min_eq_left h, min_eq_left k]
  · rw [min_eq_left h, min_eq_right k]; linarith
  · rw [min_eq_right h, min_eq_left k]; linarith
  · rw [min_eq_right h, min_eq_right k]
    linarith

/-- Every exact tree is dominated simultaneously for all three group hits. -/
theorem Can.reduce (h : Can P D) :
    ∃ s t, Cover P s t ∧ (∀ j, priceI P j + mass (t j) ≤ D.hitI j) ∧
      (∀ i, priceJ P i + mass (s i) ≤ D.hitJ i) ∧ priceAny P ≤ D.anyHit := by
  let x := fun i y => u P i y - (D.z y + D.f i y)
  let w := fun j y => v P j y - (D.z y + D.g j y)
  let i₀ := Classical.arbitrary I
  let j₀ := Classical.arbitrary J
  have hx (i y) : 0 ≤ x i y := sub_nonneg.mpr (h.fits.envelopes i j₀ y).2.1
  have hw (j y) : 0 ≤ w j y := sub_nonneg.mpr (h.fits.envelopes i₀ j y).2.2
  let s := fun i y => min (x i y) (u P i y - c P y)
  let t := fun j y => min (w j y) (v P j y - c P y)
  refine ⟨s, t, ⟨?_, ?_, ?_⟩, ?_, ?_, (h.bounds i₀ j₀).2.2.1⟩
  · exact fun i y => ⟨le_min (hx i y) (sub_nonneg.mpr (c_le_u P i y)), min_le_right _ _⟩
  · exact fun j y => ⟨le_min (hw j y) (sub_nonneg.mpr (c_le_v P j y)), min_le_right _ _⟩
  · intro i j y
    obtain ⟨he0, ea, eb⟩ := gap_bounds P i j y
    apply clip_cover he0 ea eb (hx i y) (hw j y)
    refine max_le ?_ (add_nonneg (hx i y) (hw j y))
    dsimp only [x, w]
    linarith [h.fits.leaf i j y, (h.fits.envelopes i j y).1]
  · intro j
    have H : mass (t j) ≤ mass (w j) := mass_mono fun _ => min_le_left _ _
    simp only [priceI, Cut.hitI, mass, w, sum_sub_distrib, sum_add_distrib] at H ⊢
    linarith
  · intro i
    have H : mass (s i) ≤ mass (x i) := mass_mono fun _ => min_le_left _ _
    simp only [priceJ, Cut.hitJ, mass, x, sum_sub_distrib, sum_add_distrib] at H ⊢
    linarith

/-- Simultaneous upper budgets, with no restriction to a single objective. -/
theorem budget_iff (P : Table I J Y) (A : J → ℝ) (B : I → ℝ) (C : ℝ) :
    (∃ D, Can P D ∧ (∀ j, D.hitI j ≤ A j) ∧ (∀ i, D.hitJ i ≤ B i) ∧ D.anyHit ≤ C) ↔
    ∃ s t, Cover P s t ∧ (∀ j, priceI P j + mass (t j) ≤ A j) ∧
      (∀ i, priceJ P i + mass (s i) ≤ B i) ∧ priceAny P ≤ C := by
  constructor
  · rintro ⟨D, hd, ha, hb, hc⟩
    obtain ⟨s, t, h, hi, hj, hu⟩ := hd.reduce
    exact ⟨s, t, h, fun j => (hi j).trans (ha j), fun i => (hj i).trans (hb i), hu.trans hc⟩
  · rintro ⟨s, t, h, ha, hb, hc⟩
    let H := build_prices P s t (Classical.arbitrary I) (Classical.arbitrary J)
    exact ⟨_, h.can, fun j => (build_prices P s t (Classical.arbitrary I) j).1.le.trans (ha j),
      fun i => (build_prices P s t i (Classical.arbitrary J)).2.1.le.trans (hb i), H.2.2.le.trans hc⟩

/-- Fixing just the row suffices. One tree attains the designated optimum on
that entire row, the separate J price there, and the any-hit price everywhere. -/
theorem row_optimal (P : Table I J Y) (i : I) :
    ∃ D, Can P D ∧ D.anyHit = priceAny P ∧ D.hitJ i = priceJ P i ∧
      ∀ j, D.cost i j = optimum P i j := by
  classical
  let s := fun a y => if a = i then (0 : ℝ) else u P a y - c P y
  let t := gap P i
  have cover : Cover P s t := by
    constructor
    · intro a y
      have H := sub_nonneg.mpr (c_le_u P a y)
      dsimp only [s]
      split
      · exact ⟨le_rfl, H⟩
      · exact ⟨H, le_rfl⟩
    · exact fun j y => ⟨(gap_bounds P i j y).1, (gap_bounds P i j y).2.2⟩
    · intro a j y
      by_cases e : a = i
      · subst a
        simp [s, t]
      · simp only [s, if_neg e]
        exact (gap_bounds P a j y).2.1.trans (le_add_of_nonneg_right (gap_bounds P i j y).1)
  have zero : mass (s i) = 0 := by simp [s, mass]
  obtain ⟨_, h, k⟩ := build_prices P s t i (Classical.arbitrary J)
  rw [zero, add_zero] at h
  refine ⟨_, cover.can, k, h, fun j => ?_⟩
  rw [Cut.cost, (build_prices P s t i j).1, h, optimum]
  dsimp only [t]
  ring

/-- The lower bound and its attaining tree quantify over all completions. -/
theorem designated (P : Table I J Y) (i j) :
    IsLeast {r | ∃ D, Can P D ∧ D.cost i j = r} (optimum P i j) := by
  obtain ⟨D, h, _, _, hrow⟩ := row_optimal P i
  exact ⟨⟨D, h, hrow j⟩, by rintro _ ⟨A, ha, rfl⟩; exact (ha.bounds i j).2.2.2⟩

/-- If one tree attains *all* designated optima, each leafwise cover must be
tight. At a minimizing pair the whole row and column of that leaf have zero gap. -/
theorem all_optima_force_zero (h : Can P D) (eq : ∀ i j, D.cost i j = optimum P i j) :
    ∀ i j y, gap P i j y = 0 := by
  obtain ⟨s, t, cover, hi, hj, _⟩ := h.reduce
  have tight (i j y) : s i y + t j y = gap P i j y := by
    have H := eq i j
    unfold Cut.cost optimum at H
    have tot : mass (fun a => s i a + t j a - gap P i j a) = 0 := by
      have pos : 0 ≤ mass (fun a => s i a + t j a - gap P i j a) :=
        sum_nonneg fun a _ => sub_nonneg.mpr (cover.edge i j a)
      have A := hi j
      have B := hj i
      simp only [mass, sum_sub_distrib, sum_add_distrib] at A B H pos ⊢
      linarith
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
      (fun a _ => sub_nonneg.mpr (cover.edge i j a))).mp tot y (mem_univ y))
  intro i j y
  let m := (hasMin (fun a => u P a y)).choose
  let n := (hasMin (fun b => (P m b).p y)).choose
  have hm : u P m y = c P y := rfl
  have hn : (P m n).p y = c P y := rfl
  have hs : s i y ≤ 0 := by
    linarith [tight i n y, (gap_bounds P i n y).2.2, v_le P m n y, (cover.col n y).1]
  have ht : t j y ≤ 0 := by
    linarith [tight m j y, (gap_bounds P m j y).2.1, (cover.row m y).1]
  linarith [tight i j y, (gap_bounds P i j y).1]

def Joint (P : Table I J Y) : Prop :=
  ∃ D, Can P D ∧ (∀ j, D.hitI j = priceI P j) ∧
    (∀ i, D.hitJ i = priceJ P i) ∧ D.anyHit = priceAny P

theorem joint_iff (P : Table I J Y) : Joint P ↔ ∀ i j y, gap P i j y = 0 := by
  constructor
  · rintro ⟨D, h, a, b, _⟩
    apply all_optima_force_zero h
    intro i j
    have lowB := (h.bounds i j).2.2.2
    have pos : 0 ≤ mass (gap P i j) := sum_nonneg fun y _ => (gap_bounds P i j y).1
    apply le_antisymm _ lowB
    rw [Cut.cost, a, b, optimum]
    exact le_add_of_nonneg_right pos
  · intro h
    have cover : Cover P (fun _ _ => 0) (fun _ _ => 0) :=
      ⟨fun i y => ⟨le_rfl, sub_nonneg.mpr (c_le_u P i y)⟩,
       fun j y => ⟨le_rfl, sub_nonneg.mpr (c_le_v P j y)⟩, fun i j y => by simp [h]⟩
    refine ⟨_, cover.can, ?_, ?_, rfl⟩
    · intro j
      simpa [mass] using (build_prices P (fun _ _ => 0) (fun _ _ => 0)
        (Classical.arbitrary I) j).1
    · intro i
      simpa [mass] using (build_prices P (fun _ _ => 0) (fun _ _ => 0)
        i (Classical.arbitrary J)).2.1

theorem all_designated_iff (P : Table I J Y) :
    (∃ D, Can P D ∧ ∀ i j, D.cost i j = optimum P i j) ↔ Joint P := by
  constructor
  · rintro ⟨D, h, eq⟩
    exact (joint_iff P).mpr (all_optima_force_zero h eq)
  · intro h
    have z := (joint_iff P).mp h
    obtain ⟨D, hd, a, b, _⟩ := h
    exact ⟨D, hd, fun i j => by simp [Cut.cost, a, b, optimum, mass, z]⟩

/-- Vanishing mixed differences suffice, including an additive one-row law. -/
theorem additive_joint (P : Table I J Y)
    (add : ∀ i j a b y, (P i b).p y + (P a j).p y = (P i j).p y + (P a b).p y) :
    Joint P := by
  rw [joint_iff]
  intro i j y
  let a := (hasMin (fun k => u P k y)).choose
  let b := (hasMin (fun l => (P a l).p y)).choose
  have eq : (P a b).p y = c P y := rfl
  exact max_eq_right (by linarith [u_le P i b y, v_le P a j y, add i j a b y])

end Bounds

namespace TwoRows

abbrev Word := Bool × Bool
def sign (x : Bool) : ℝ := if x then 1 else -1
def drift (d : ℝ) (i j : Bool) := d * (sign i + sign j) / 2

/-- Two sign observations with row slopes 1 and -1/2. -/
def prob (d : ℝ) (i j : Bool) (w : Word) : ℝ :=
  let t := drift d i j
  (1 + t * sign w.1) * (1 - t * sign w.2 / 2) / 4

def small (d : ℝ) (w : Word) : ℝ :=
  (1 - d) * (1 + (if w.1 = w.2 then d else -d) / 2) / 4
def large (d : ℝ) (w : Word) : ℝ :=
  (1 + d) * (1 - (if w.1 = w.2 then d else -d) / 2) / 4

lemma shape (d : ℝ) (i j : Bool) (w : Word) :
    prob d i j w = if i = w.1 then (if j = w.1 then large d w else 1 / 4)
      else (if j = w.1 then 1 / 4 else small d w) := by
  obtain ⟨x, y⟩ := w
  cases i <;> cases j <;> cases x <;> cases y <;>
    simp [prob, drift, sign, small, large] <;> ring

variable {d : ℝ}

lemma order (hd : 0 ≤ d) (hu : d ≤ 1 / 2) (w : Word) :
    0 ≤ small d w ∧ small d w ≤ 1 / 4 ∧ 1 / 4 ≤ large d w := by
  have H := mul_nonneg hd (show 0 ≤ 1 / 2 - d by linarith)
  have K := sq_nonneg d
  unfold small large
  by_cases e : w.1 = w.2
  · rw [if_pos e]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [if_neg e]
    exact ⟨by linarith, by linarith, by linarith⟩

lemma four (q : Word → ℝ) : mass q =
    q (true,true) + q (true,false) + (q (false,true) + q (false,false)) := by
  simp [mass, Fintype.sum_prod_type, Fintype.sum_bool]

variable (hd : 0 ≤ d) (hu : d ≤ 1 / 2)

def table (hd : 0 ≤ d) (hu : d ≤ 1 / 2) : Table Bool Bool Word := fun i j =>
  ⟨prob d i j, by
    intro w
    obtain ⟨a, _, h⟩ := order hd hu w
    rw [shape]
    split <;> split <;> linarith,
    by rw [four]; simp [prob, sign]; ring⟩

local notation "P₂" => table hd hu

def side (d : ℝ) (i : Bool) (w : Word) : ℝ := if i = w.1 then 1 / 4 else small d w

theorem minima (i j : Bool) (w : Word) :
    u P₂ i w = side d i w ∧ v P₂ j w = side d j w ∧ c P₂ w = small d w := by
  obtain ⟨_, a, b⟩ := order hd hu w
  have row (k : Bool) : u P₂ k w = side d k w := by
    refine low_eq ?_ (!w.1) ?_
    · intro l
      change side d k w ≤ prob d k l w
      rw [shape]
      unfold side
      split <;> split <;> linarith
    · change prob d k (!w.1) w = side d k w
      simp [shape, side]
  refine ⟨row i, ?_, ?_⟩
  · refine low_eq ?_ (!w.1) ?_
    · intro k
      change side d j w ≤ prob d k j w
      rw [shape]
      unfold side
      by_cases e : j = w.1
      · simp only [if_pos e]; split <;> linarith
      · simp only [if_neg e]; split <;> linarith
    · change prob d (!w.1) j w = side d j w
      simp [shape, side]
  · refine low_eq ?_ (!w.1) ?_
    · intro k
      rw [row]
      unfold side
      split <;> linarith
    · simp [row, side]

def spike (d : ℝ) (i : Bool) (w : Word) : ℝ :=
  if i = w.1 ∧ w.1 = w.2 then d ^ 2 / 4 else 0

/-- Exact support and size of the defect on each of the four outputs. -/
theorem gap_value (i j : Bool) (w : Word) :
    gap P₂ i j w = if i = j then spike d i w else 0 := by
  obtain ⟨a, b, e⟩ := minima hd hu i j w
  unfold gap
  rw [a, b, e]
  change max (side d i w + side d j w - small d w - prob d i j w) 0 = _
  rw [shape]
  have H := sq_nonneg d
  by_cases xi : i = w.1 <;> by_cases xj : j = w.1
  · subst i j
    simp only [side, spike, small, large, if_true, true_and]
    by_cases xy : w.1 = w.2
    · simp only [if_pos xy]
      rw [max_eq_left (by linarith)]
      ring
    · simp only [if_neg xy]
      rw [max_eq_right (by linarith)]
  · have ne : i ≠ j := fun e => xj (e ▸ xi)
    simp only [side, if_pos xi, if_neg xj, if_neg ne]
    rw [max_eq_right (by linarith)]
  · have ne : i ≠ j := fun e => xi (e.symm ▸ xj)
    simp only [side, if_neg xi, if_pos xj, if_neg ne]
    rw [max_eq_right (by linarith)]
  · simp [side, xi, xj, spike]

theorem prices (i j : Bool) :
    priceI P₂ j = d / 2 ∧ priceJ P₂ i = d / 2 ∧ priceAny P₂ = d := by
  have side_total (k) : mass (side d k) = 1 - d / 2 := by
    rw [four]
    cases k <;> simp [side, small] <;> ring
  have sm : mass (small d) = 1 - d := by rw [four]; simp [small]; ring
  obtain ⟨a, b, e⟩ : u P₂ i = side d i ∧ v P₂ j = side d j ∧ c P₂ = small d :=
    ⟨funext fun w => (minima hd hu i j w).1, funext fun w => (minima hd hu i j w).2.1,
      funext fun w => (minima hd hu i j w).2.2⟩
  rw [priceI, priceJ, priceAny, a, b, e, side_total, side_total, sm]
  exact ⟨by ring, by ring, by ring⟩

lemma spike_total (d : ℝ) (i : Bool) : mass (spike d i) = d ^ 2 / 4 := by
  rw [four]
  cases i <;> simp [spike]

theorem value (i j : Bool) :
    optimum P₂ i j = d + if i = j then d ^ 2 / 4 else 0 := by
  obtain ⟨a, b, _⟩ := prices hd hu i j
  rw [optimum, a, b]
  by_cases e : i = j
  · have eq : gap P₂ i j = spike d i := funext fun w => by rw [gap_value, if_pos e]
    rw [eq, spike_total, if_pos e]
    ring
  · have eq : gap P₂ i j = fun _ => 0 := funext fun w => by rw [gap_value, if_neg e]
    simp [eq, mass, e]

theorem conflict (hp : 0 < d) : ¬ Joint P₂ := by
  intro h
  have H := (joint_iff P₂).mp h true true (true, true)
  rw [gap_value] at H
  simp [spike] at H
  linarith [sq_pos_of_pos hp]

def half (d : ℝ) (i : Bool) (w : Word) := spike d i w / 2

theorem balanced : Cover P₂ (half d) (half d) := by
  have same (i w) : gap P₂ i i w = spike d i w := by rw [gap_value, if_pos rfl]
  have pos (i w) : 0 ≤ half d i w := by
    unfold half
    rw [← same]
    linarith [(gap_bounds P₂ i i w).1]
  constructor
  · intro i w
    unfold half
    rw [← same]
    obtain ⟨a, b, _⟩ := gap_bounds P₂ i i w
    exact ⟨by linarith, by linarith⟩
  · intro j w
    unfold half
    rw [← same]
    obtain ⟨a, _, b⟩ := gap_bounds P₂ j j w
    exact ⟨by linarith, by linarith⟩
  · intro i j w
    by_cases e : i = j
    · subst j
      rw [same, half]
      exact le_of_eq (by ring)
    · rw [gap_value, if_neg e]
      exact add_nonneg (pos i w) (pos j w)

theorem uniform_tree :
    ∃ T : Tree Bool Bool Word, T.Exact P₂ ∧ ∀ i j,
      T.cut.cost i j = d + d ^ 2 / 4 ∧ T.cut.anyHit = d ∧
      mass (T.cut.f i) = d / 2 - d ^ 2 / 8 ∧
      mass (T.cut.g j) = d / 2 - d ^ 2 / 8 ∧ mass (T.both i j) = d ^ 2 / 4 := by
  obtain ⟨T, ht, eq⟩ := (balanced hd hu).can
  refine ⟨T, ht, fun i j => ?_⟩
  have hm (k) : mass (half d k) = d ^ 2 / 8 := by
    unfold mass half
    rw [← sum_div, show ∑ w, spike d k w = d ^ 2 / 4 from spike_total d k]
    ring
  obtain ⟨hi, hj, ha⟩ := build_prices P₂ (half d) (half d) i j
  obtain ⟨pi, pj, pa⟩ := prices hd hu i j
  rw [← eq, pi, hm] at hi
  rw [← eq, pj, hm] at hj
  rw [← eq, pa] at ha
  obtain ⟨A, B, C, E⟩ := tree_charges ht i j
  exact ⟨by linarith, ha, by linarith, by linarith, by linarith⟩

/-- Upper budgets range over one tree shared by every input. -/
theorem minimax :
    IsLeast {r | ∃ D, Can P₂ D ∧ ∀ i j, D.cost i j ≤ r} (d + d ^ 2 / 4) := by
  constructor
  · obtain ⟨T, ht, h⟩ := uniform_tree hd hu
    exact ⟨T.cut, ⟨T, ht, rfl⟩, fun i j => (h i j).1.le⟩
  · rintro _ ⟨D, h, e⟩
    have H := (h.bounds true true).2.2.2.trans (e true true)
    rwa [value, if_pos rfl] at H

/-- Even the two mixed inputs alone cannot both get their designated price. -/
theorem mixed_tradeoff (hp : 0 < d) {D : Cut Bool Bool Word} (h : Can P₂ D)
    (a : D.cost true false = d) (b : D.cost false true = d) : False := by
  have L := (h.bounds true true).2.2.2
  have R := (h.bounds false false).2.2.2
  rw [value, if_pos rfl] at L R
  unfold Cut.cost at L R a b
  linarith [sq_pos_of_pos hp]

end TwoRows

namespace Trace

/- A deterministic interpreter with random tape in its initial state. The next
action is a function of public state alone. A continuation receives a private
value only when the corresponding query is made. Requeries and retries are
unrestricted. The receipt belongs to the caller and survives a discarded trial. -/

variable {S Ω : Type}

structure Receipt (Y : Type) where
  out : Y
  a : Bool
  b : Bool

inductive Action (S I J Y : Type) where
  | done (y : Y)
  | discard (next : S)
  | askI (k : I → S)
  | askJ (k : J → S)

inductive Ends (step : S → Action S I J Y) (i : I) (j : J) :
    Action S I J Y → Receipt Y → Prop where
  | done (y) : Ends step i j (.done y) ⟨y, false, false⟩
  | discard {s r} : Ends step i j (step s) r → Ends step i j (.discard s) r
  | askI {k : I → S} {r} : Ends step i j (step (k i)) r →
      Ends step i j (.askI k) {r with a := true}
  | askJ {k : J → S} {r} : Ends step i j (step (k j)) r →
      Ends step i j (.askJ k) {r with b := true}

variable {step : S → Action S I J Y} {i i' : I} {j j' : J}
variable {act : Action S I J Y} {r r' : Receipt Y}

lemma Ends.unique (h : Ends step i j act r) (g : Ends step i j act r') : r = r' := by
  induction h generalizing r' with
  | done => cases g; rfl
  | discard _ ih => cases g; exact ih (by assumption)
  | askI _ ih =>
    cases g with
    | askI e => rw [ih e]
  | askJ _ ih =>
    cases g with
    | askJ e => rw [ih e]

theorem Ends.replay (h : Ends step i j act r)
    (a : r.a = true → i = i') (b : r.b = true → j = j') : Ends step i' j' act r := by
  induction h with
  | done => exact .done _
  | discard _ ih => exact .discard (ih a b)
  | askI _ ih =>
    have e := a rfl
    subst i'
    exact .askI (ih (fun _ => rfl) b)
  | askJ _ ih =>
    have e := b rfl
    subst j'
    exact .askJ (ih a (fun _ => rfl))

/-- Finite additivity on tape events suffices. No bound on the number of
states, tapes or steps appears. -/
structure Coins (Ω : Type) where
  pr : (Ω → Prop) → ℝ
  pos : ∀ A, 0 ≤ pr A
  full : pr (fun _ => True) = 1
  split : ∀ (A B : Ω → Prop), pr (fun w => A w ∧ B w) + pr (fun w => A w ∧ ¬ B w) = pr A

structure Machine (Ω S I J Y : Type) where
  coins : Coins Ω
  start : Ω → S
  step : S → Action S I J Y
  run : I → J → Ω → Receipt Y
  terminates : ∀ i j w, Ends step i j (step (start w)) (run i j w)

lemma Coins.compl (μ : Coins Ω) (A : Ω → Prop) :
    μ.pr A + μ.pr (fun w => ¬ A w) = 1 := by
  simpa only [true_and, μ.full] using μ.split (fun _ => True) A

lemma Coins.empty (μ : Coins Ω) : μ.pr (fun _ => False) = 0 := by
  have h := μ.compl (fun _ => True)
  simp only [μ.full, not_true] at h
  linarith

/-- Refining an event by a finite output does not lose tape mass. -/
lemma Coins.fibres [Fintype Y] (μ : Coins Ω) (A : Ω → Prop) (out : Ω → Y) :
    mass (fun y => μ.pr fun w => A w ∧ out w = y) = μ.pr A := by
  classical
  have aux (s : Finset Y) :
      (∑ y ∈ s, μ.pr fun w => A w ∧ out w = y) = μ.pr (fun w => A w ∧ out w ∈ s) := by
    induction s using Finset.induction_on with
    | empty => simp [μ.empty]
    | @insert y s h ih =>
      rw [sum_insert h, ih, ← μ.split (fun w => A w ∧ out w ∈ insert y s) (fun w => out w = y)]
      congr 2
      · funext w
        apply propext
        simp only [mem_insert]
        exact ⟨fun p => ⟨⟨p.1, Or.inl p.2⟩, p.2⟩, fun p => ⟨p.1.1, p.2⟩⟩
      · funext w
        apply propext
        simp only [mem_insert]
        exact ⟨fun p => ⟨⟨p.1, Or.inr p.2⟩, fun e => h (e ▸ p.2)⟩,
          fun p => ⟨p.1.1, p.1.2.resolve_left p.2⟩⟩
  simpa only [mass, mem_univ, and_true] using aux univ

variable (M : Machine Ω S I J Y)

def atom (i : I) (j : J) (a b : Bool) (y : Y) : ℝ :=
  M.coins.pr fun w => M.run i j w = ⟨y, a, b⟩

theorem atom_invariant (a b : Bool) (y : Y) (ha : a = true → i = i')
    (hb : b = true → j = j') : atom M i j a b y = atom M i' j' a b y := by
  unfold atom
  congr 1
  funext w
  apply propext
  constructor
  · intro e
    have run := M.terminates i j w
    rw [e] at run
    exact (M.terminates i' j' w).unique (run.replay ha hb)
  · intro e
    have run := M.terminates i' j' w
    rw [e] at run
    exact (M.terminates i j w).unique (run.replay (fun h => (ha h).symm) (fun h => (hb h).symm))

lemma atom_eq (i : I) (j : J) (a b : Bool) (y : Y) :
    atom M i j a b y = M.coins.pr (fun w =>
      (M.run i j w).out = y ∧ (M.run i j w).a = a ∧ (M.run i j w).b = b) := by
  unfold atom
  congr 1
  funext w
  cases M.run i j w
  simp

lemma atom_partition (i : I) (j : J) (y : Y) :
    atom M i j false false y + atom M i j true false y +
      atom M i j false true y + atom M i j true true y =
      M.coins.pr (fun w => (M.run i j w).out = y) := by
  let X := fun w => (M.run i j w).out = y
  let A := fun w => (M.run i j w).a = false
  let B := fun w => (M.run i j w).b = false
  have eq := M.coins.split X A
  rw [← M.coins.split (fun w => X w ∧ A w) B, ← M.coins.split (fun w => X w ∧ ¬ A w) B] at eq
  simp only [X, A, B, and_assoc, Bool.not_eq_false] at eq
  simp only [atom_eq]
  linarith

lemma atom_total [Fintype Y] (i : I) (j : J) (a b : Bool) :
    mass (atom M i j a b) =
      M.coins.pr (fun w => (M.run i j w).a = a ∧ (M.run i j w).b = b) := by
  rw [← M.coins.fibres _ (fun w => (M.run i j w).out)]
  apply congrArg mass
  funext y
  rw [atom_eq]
  simp only [and_comm]

def paidI (i : I) (j : J) := M.coins.pr (fun w => (M.run i j w).a = true)
def paidJ (i : I) (j : J) := M.coins.pr (fun w => (M.run i j w).b = true)
def paidAny (i : I) (j : J) :=
  M.coins.pr (fun w => ¬ ((M.run i j w).a = false ∧ (M.run i j w).b = false))

variable [Fintype Y]

def Correct (P : Table I J Y) : Prop :=
  ∀ i j y, M.coins.pr (fun w => (M.run i j w).out = y) = (P i j).p y

/-- A possibly retrying sampler admits a two-step tree with exactly the same
visible law and all four terminal branch masses, hence the same charges. -/
theorem compress [Fintype I] [Nonempty I] [Nonempty J] {P : Table I J Y} (h : Correct M P) :
    ∃ T : Tree I J Y, T.Exact P ∧ ∀ i j,
      T.cut.z = atom M i j false false ∧ T.cut.f i = atom M i j true false ∧
      T.cut.g j = atom M i j false true ∧ T.both i j = atom M i j true true ∧
      T.cut.hitI j = paidI M i j ∧ T.cut.hitJ i = paidJ M i j ∧ T.cut.anyHit = paidAny M i j := by
  let m := Classical.arbitrary I
  let n := Classical.arbitrary J
  let D : Cut I J Y := ⟨atom M m n false false, fun i => atom M i n true false,
    fun j => atom M m j false true⟩
  have z (i j) : D.z = atom M i j false false :=
    funext fun y => atom_invariant M _ _ y (by simp) (by simp)
  have f (i j) : D.f i = atom M i j true false :=
    funext fun y => atom_invariant M _ _ y (fun _ => rfl) (by simp)
  have g (i j) : D.g j = atom M i j false true :=
    funext fun y => atom_invariant M _ _ y (by simp) (fun _ => rfl)
  have eq (i j y) : D.z y + D.f i y + D.g j y + atom M i j true true y = (P i j).p y := by
    rw [z i j, f i j, g i j, atom_partition, h]
  have fit : Fits P D := by
    refine ⟨fun _ => M.coins.pos _, fun _ _ => M.coins.pos _, fun _ _ => M.coins.pos _, ?_⟩
    intro i j y
    exact (le_add_of_nonneg_right (M.coins.pos _)).trans_eq (eq i j y)
  obtain ⟨T, ht, e⟩ := fit.can
  refine ⟨T, ht, fun i j => ?_⟩
  have both : T.both i j = atom M i j true true := by
    funext y
    have H := ht i j y
    change T.cut.z y + T.cut.f i y + T.cut.g j y + T.both i j y = _ at H
    rw [e] at H
    linarith [eq i j y]
  rw [e]
  refine ⟨z i j, f i j, g i j, both, ?_, ?_, ?_⟩
  · rw [Cut.hitI, z i j, g i j, atom_total, atom_total, paidI]
    have H := M.coins.compl (fun w => (M.run i j w).a = false)
    rw [← M.coins.split (fun w => (M.run i j w).a = false)
      (fun w => (M.run i j w).b = false)] at H
    simp only [Bool.not_eq_false] at H
    linarith
  · rw [Cut.hitJ, z i j, f i j, atom_total, atom_total, paidJ]
    have H := M.coins.compl (fun w => (M.run i j w).b = false)
    rw [← M.coins.split (fun w => (M.run i j w).b = false)
      (fun w => (M.run i j w).a = false)] at H
    simp only [Bool.not_eq_false, and_comm] at H ⊢
    linarith
  · rw [Cut.anyHit, z i j, atom_total, paidAny]
    linarith [M.coins.compl (fun w => (M.run i j w).a = false ∧ (M.run i j w).b = false)]

theorem full_run_bound [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {P : Table I J Y} (h : Correct M P) (i j) :
    optimum P i j ≤ paidI M i j + paidJ M i j := by
  obtain ⟨T, ht, H⟩ := compress M h
  obtain ⟨_, _, _, _, a, b, _⟩ := H i j
  rw [← a, ← b]
  exact ((show Can P T.cut from ⟨T, ht, rfl⟩).bounds i j).2.2.2

end Trace

namespace Layers
open TwoRows

/- Two equal off-diagonal laws. At one output let a,b be the two diagonal
entries and q the common off-diagonal entry. There is no ordering assumption
on a, b, q. In particular the two endpoints can both lie below q. -/

lemma bool_min (f : Bool → ℝ) (i : Bool) : low f = min (f i) (f (!i)) := by
  refine le_antisymm (le_min (low_le f _) (low_le f _)) (le_low ?_)
  intro k
  cases i <;> cases k <;> first | exact min_le_left _ _ | exact min_le_right _ _

private lemma diagonal_algebra (a b q : ℝ) :
    max (min a q + min a q - min (min a q) (min b q) - a) 0 =
      min (max (a - b) 0) (max (2 * q - a - b) 0) := by
  rcases le_total a q with ha|ha
  · rw [min_eq_left ha]
    rcases le_total a b with hb|hb
    · rw [min_eq_left (le_min hb ha), max_eq_right (by linarith),
        max_eq_right (sub_nonpos.mpr hb), min_eq_left (le_max_right _ _)]
    · rw [min_eq_left (hb.trans ha), min_eq_right hb,
        max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
        min_eq_left (by linarith)]
      ring
  · rw [min_eq_right ha]
    rcases le_total q b with hb|hb
    · rw [min_eq_right hb, min_self, max_eq_right (by linarith),
        max_eq_right (show 2 * q - a - b ≤ 0 by linarith), min_eq_right (le_max_right _ _)]
    · rw [min_eq_left hb, min_eq_right hb, show q + q - b - a = 2*q - a - b by ring]
      exact (min_eq_right (max_le_max (by linarith) le_rfl)).symm

variable [Fintype Y] {P : Table Bool Bool Y}

theorem diagonal_gap (i : Bool) (y : Y) {a b q : ℝ}
    (ha : (P i i).p y = a) (hb : (P (!i) (!i)).p y = b)
    (hq : (P i (!i)).p y = q) (hq' : (P (!i) i).p y = q) :
    gap P i (!i) y = 0 ∧
    gap P i i y = min (max (a - b) 0) (max (2 * q - a - b) 0) := by
  have u1 : u P i y = min a q := by rw [u, bool_min _ i, ha, hq]
  have u2 : u P (!i) y = min b q := by rw [u, bool_min _ (!i), Bool.not_not, hb, hq']
  have v1 : v P i y = min a q := by rw [v, bool_min _ i, ha, hq']
  have v2 : v P (!i) y = min b q := by rw [v, bool_min _ (!i), Bool.not_not, hb, hq]
  have root : c P y = min (min a q) (min b q) := by rw [c, bool_min _ i, u1, u2]
  constructor
  · rw [gap, u1, v2, root, hq]
    apply max_eq_right
    rcases le_total (min a q) (min b q) with h|h
    · rw [min_eq_left h]
      linarith [min_le_right b q]
    · rw [min_eq_right h]
      linarith [min_le_right a q]
  · rw [gap, u1, v1, root, ha, diagonal_algebra]

/-- Multiplication of two affine factors at a leaf. The slope includes its
scale. Both use the mean of the two hidden signs. -/
def ProductAt (P : Table Bool Bool Y) (y : Y) (r a s b : ℝ) : Prop :=
  ∀ i j, (P i j).p y =
    (r + a * ((sign i + sign j) / 2)) * (s + b * ((sign i + sign j) / 2))

theorem product_gap {y : Y} {r a s b : ℝ} (h : ProductAt P y r a s b) (i : Bool) :
    gap P i (!i) y = 0 ∧ gap P i i y =
      min (max (2 * sign i * (r * b + a * s)) 0) (max (-2 * a * b) 0) := by
  have cross : (P (!i) i).p y = (P i (!i)).p y := by rw [h, h, add_comm (sign (!i))]
  obtain ⟨m, n⟩ := diagonal_gap (P := P) i y rfl rfl rfl cross
  refine ⟨m, ?_⟩
  rw [n, h, h, h]
  have diff : (r + a * ((sign i + sign i) / 2)) * (s + b * ((sign i + sign i) / 2)) -
      (r + a * ((sign (!i) + sign (!i)) / 2)) * (s + b * ((sign (!i) + sign (!i)) / 2)) =
      2 * sign i * (r * b + a * s) := by cases i <;> simp [sign] <;> ring
  rw [diff]
  congr 2
  cases i <;> simp [sign] <;> ring

/-- A negative product of slopes causes conflict precisely at leaves with
nonzero first-order term. If that term cancels, both endpoints tie. -/
theorem product_joint_iff (P : Table Bool Bool Y) (r a s b : Y → ℝ)
    (h : ∀ y, ProductAt P y (r y) (a y) (s y) (b y)) :
    Joint P ↔ ∀ y, 0 ≤ a y * b y ∨ r y * b y + a y * s y = 0 := by
  rw [joint_iff]
  constructor
  · intro z y
    by_cases k : 0 ≤ a y * b y
    · exact Or.inl k
    right
    have up := z true true y
    have dn := z false false y
    rw [(product_gap (h y) true).2] at up
    rw [(product_gap (h y) false).2] at dn
    have test (x : ℝ) (e : min (max x 0) (max (-2 * a y * b y) 0) = 0) : x ≤ 0 := by
      rcases le_total (max x 0) (max (-2 * a y * b y) 0) with l|l
      · rw [min_eq_left l] at e
        exact (le_max_left _ _).trans_eq e
      · rw [min_eq_right l] at e
        linarith [le_max_left (-2 * a y * b y) 0]
    have l := test _ up
    have m := test _ dn
    simp only [sign, if_true, Bool.false_eq_true, if_false] at l m
    linarith
  · intro k i j y
    by_cases e : j = i
    · subst j
      rw [(product_gap (h y) i).2]
      rcases k y with q|q
      · rw [max_eq_right (show -2 * a y * b y ≤ 0 by linarith), min_eq_right (le_max_right _ _)]
      · rw [q, mul_zero, max_self, min_eq_left (le_max_right _ _)]
    · have t : j = !i := by cases i <;> cases j <;> first | rfl | exact (e rfl).elim
      rw [t]
      exact (product_gap (h y) i).1

def mixed (P : Table Bool Bool Y) (y : Y) :=
  (P true true).p y + (P false false).p y - (P true false).p y - (P false true).p y

def avgBoth (T : Tree Bool Bool Y) :=
  (mass (T.both true true) + mass (T.both false false) +
   mass (T.both true false) + mass (T.both false true)) / 4

/-- The mixed difference detects compulsory double reads, independently of
whether all separate group prices are simultaneously attainable. -/
theorem double_bound {T : Tree Bool Bool Y} (h : T.Exact P) :
    mass (fun y => |mixed P y|) / 4 ≤ avgBoth T := by
  have pos (i j y) : 0 ≤ T.both i j y :=
    add_nonneg (mul_nonneg (mul_nonneg T.ha ((T.left i).pos _)) ((T.lr i j).pos _))
      (mul_nonneg (mul_nonneg T.hb ((T.right j).pos _)) ((T.rl i j).pos _))
  have bound (y) : |mixed P y| ≤ T.both true true y + T.both false false y +
      T.both true false y + T.both false true y := by
    rw [mixed, ← h, ← h, ← h, ← h]
    apply abs_le.mpr
    constructor
    · linarith [pos true true y, pos false false y]
    · linarith [pos true false y, pos false true y]
  have H := mass_mono bound
  simp only [avgBoth, mass, sum_add_distrib] at H ⊢
  linarith

/-- Same direction on both rows, for contrast with the opposite half slope. -/
def parallelProb (d : ℝ) (i j : Bool) (w : Word) :=
  (1 + drift d i j * sign w.1) * (1 + drift d i j * sign w.2) / 4

variable {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1 / 2)

def parallelTable (hd : 0 ≤ d) (hu : d ≤ 1 / 2) : Table Bool Bool Word := fun i j =>
  ⟨parallelProb d i j, by
    have pos (x) : 0 ≤ 1 + drift d i j * sign x := by
      cases i <;> cases j <;> cases x <;> simp [drift, sign] <;> linarith only [hd, hu]
    exact fun w => div_nonneg (mul_nonneg (pos w.1) (pos w.2)) (by norm_num),
    by rw [four]; simp [parallelProb, sign]; ring⟩

/-- Simultaneous optimality coexists with a strictly positive double-read bound. -/
theorem parallel_example :
    Joint (parallelTable hd hu) ∧
    ∀ T : Tree Bool Bool Word, Tree.Exact T (parallelTable hd hu) → d ^ 2 / 2 ≤ avgBoth T := by
  constructor
  · let r := fun _ : Word => (1 : ℝ) / 2
    let a := fun w : Word => d * sign w.1 / 2
    let b := fun w : Word => d * sign w.2 / 2
    have h (w) : ProductAt (parallelTable hd hu) w (r w) (a w) (r w) (b w) := by
      intro i j
      simp only [parallelTable, parallelProb, drift, r, a, b]
      ring
    apply (product_joint_iff _ r a r b h).mpr
    rintro ⟨x, y⟩
    cases x <;> cases y
    · left; simp [a, b, sign]; linarith [sq_nonneg d]
    · right; simp [r, a, b, sign]; ring
    · right; simp [r, a, b, sign]; ring
    · left; simp [a, b, sign]; linarith [sq_nonneg d]
  · intro T h
    have point (w : Word) : |mixed (parallelTable hd hu) w| = d ^ 2 / 2 := by
      have eq : mixed (parallelTable hd hu) w = d ^ 2 / 2 * sign w.1 * sign w.2 := by
        simp only [mixed, parallelTable, parallelProb, drift,
          show sign true = 1 from rfl, show sign false = -1 from rfl]
        ring
      have unit (x) : |sign x| = 1 := by cases x <;> simp [sign]
      rw [eq, abs_mul, abs_mul, unit, unit, mul_one, mul_one, abs_of_nonneg (by linarith [sq_nonneg d])]
    have H := double_bound h
    rw [four, point, point, point, point] at H
    linarith

/-- The actual table in Section 2. On the aligned leaf the two quantities
in product_gap are d/4 and d²/4. The second one is the binding quantity. -/
theorem opposing_bridge (i : Bool) :
    (∀ w, ProductAt (table hd hu) w (1 / 2) (d * sign w.1 / 2)
      (1 / 2) (-d * sign w.2 / 4)) ∧
    gap (table hd hu) i i (i, i) = min (d / 4) (d ^ 2 / 4) ∧
    min (d / 4) (d ^ 2 / 4) = d ^ 2 / 4 := by
  have h (w : Word) : ProductAt (table hd hu) w (1 / 2) (d * sign w.1 / 2)
      (1 / 2) (-d * sign w.2 / 4) := by
    intro k l
    simp only [table, prob, drift]
    ring
  refine ⟨h, ?_, min_eq_right (by linarith [mul_nonneg hd (sub_nonneg.mpr hu)])⟩
  have lin : 2 * sign i * (1 / 2 * (-d * sign i / 4) + d * sign i / 2 * (1 / 2)) =
      d / 4 := by cases i <;> simp [sign] <;> ring
  have quad : -2 * (d * sign i / 2) * (-d * sign i / 4) = d ^ 2 / 4 := by
    cases i <;> simp [sign] <;> ring
  rw [(product_gap (h (i, i)) i).2, lin, quad, max_eq_left (by linarith),
    max_eq_left (by linarith [sq_nonneg d])]

end Layers

section Links
variable [Fintype Y]

/-- The overlap price for two laws is total variation. -/
theorem two_laws (P : Bool → Law Y) :
    1 - mass (common P) = mass (fun y => |(P true).p y - (P false).p y|) / 2 := by
  have point (y) : |(P true).p y - (P false).p y| =
      (P true).p y + (P false).p y - 2 * common P y := by
    rw [common_finite, Layers.bool_min _ true, Bool.not_true]
    rcases le_total ((P true).p y) ((P false).p y) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have a := (P true).total
  have b := (P false).total
  simp only [mass, point, sum_sub_distrib, sum_add_distrib, ← mul_sum] at a b ⊢
  linarith

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Match all three prices to the single-group model with a free complement. -/
theorem group_links (P : Table I J Y) (i j) :
    priceI P j = 1 - mass (common (fun x => P x j)) ∧
    priceJ P i = 1 - mass (common (P i)) ∧
    priceAny P = 1 - mass (common (fun x : I × J => P x.1 x.2)) := by
  have eq (y : Y) : common (fun x : I × J => P x.1 x.2) y = c P y :=
    le_antisymm (le_low fun k => le_low fun l =>
      common_le (fun x : I × J => P x.1 x.2) (k, l) y)
      (le_common _ y fun x => (c_le_u P x.1 y).trans (u_le P x.1 x.2 y))
  simp only [priceI, priceJ, priceAny, eq, mass, common_finite, u, v, and_self]

end Links

section Weighted
variable [Fintype Y] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- A single replacement works for every input and every nonnegative price vector. -/
theorem weighted_reduction {P : Table I J Y} {D : Cut I J Y} (h : Can P D) :
    ∃ s t, Cover P s t ∧ Can P (build P s t) ∧ ∀ i j (x y z : ℝ),
      0 ≤ x → 0 ≤ y → 0 ≤ z →
      x * (build P s t).hitI j + y * (build P s t).hitJ i + z * (build P s t).anyHit ≤
      x * D.hitI j + y * D.hitJ i + z * D.anyHit := by
  obtain ⟨s, t, hc, a, b, c'⟩ := h.reduce
  refine ⟨s, t, hc, hc.can, fun i j x y z hx hy hz => ?_⟩
  obtain ⟨u, v, w⟩ := build_prices P s t i j
  rw [u, v, w]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (a j) hx)
    (mul_le_mul_of_nonneg_left (b i) hy)) (mul_le_mul_of_nonneg_left c' hz)
end Weighted

namespace TwoRows

/-- Each address has weight 1/2. The reference is uniform on the four words. -/
def scoreMean := mass fun w : Word => |sign w.1 - sign w.2 / 2| / 4

theorem score_prices {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1 / 2) (i j : Bool) :
    scoreMean = 1 ∧ priceI (table hd hu) j = d * (1 / 2) * scoreMean ∧
    priceJ (table hd hu) i = d * (1 / 2) * scoreMean ∧
    priceAny (table hd hu) = d * scoreMean ∧
    optimum (table hd hu) i j - d * scoreMean = if i = j then d ^ 2 / 4 else 0 := by
  have E : scoreMean = 1 := by
    rw [scoreMean, four]
    norm_num [sign, abs_of_nonneg, abs_of_nonpos]
  obtain ⟨a, b, c'⟩ := prices hd hu i j
  rw [E, a, b, c', value]
  exact ⟨rfl, by ring, by ring, by ring, by ring⟩

end TwoRows

/- Kernel dependency audit. -/
#print axioms factor
#print axioms group_price
#print axioms two_laws
#print axioms group_links
#print axioms can_iff
#print axioms tree_charges
#print axioms Can.bounds
#print axioms min_formula
#print axioms Cover.can
#print axioms build_prices
#print axioms Can.reduce
#print axioms budget_iff
#print axioms weighted_reduction
#print axioms row_optimal
#print axioms designated
#print axioms all_optima_force_zero
#print axioms joint_iff
#print axioms all_designated_iff
#print axioms additive_joint
#print axioms TwoRows.minima
#print axioms TwoRows.gap_value
#print axioms TwoRows.prices
#print axioms TwoRows.value
#print axioms TwoRows.conflict
#print axioms TwoRows.balanced
#print axioms TwoRows.uniform_tree
#print axioms TwoRows.minimax
#print axioms TwoRows.mixed_tradeoff
#print axioms TwoRows.score_prices
#print axioms Trace.Ends.replay
#print axioms Trace.atom_invariant
#print axioms Trace.compress
#print axioms Trace.full_run_bound
#print axioms Layers.diagonal_gap
#print axioms Layers.product_gap
#print axioms Layers.product_joint_iff
#print axioms Layers.double_bound
#print axioms Layers.parallel_example
#print axioms Layers.opposing_bridge

end TwoReads
end
