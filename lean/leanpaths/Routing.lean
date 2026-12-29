import Mathlib.Topology.Instances.Real
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open Finset Filter Topology
noncomputable section
namespace Switch

/-!
Chapter 3, Theorem 2. All numerical masses are real. Edge and switch indices
are zero based, vertex depths start at zero. The envelope maximizes the
*negative* first variation, so its sum is the price in (5).
-/

variable {I Y Z A : Type*} [Fintype I] [Nonempty I] [Fintype Y] [Fintype Z]

def peak (f : I → ℝ) : ℝ := univ.sup' univ_nonempty f

lemma below (f : I → ℝ) (i : I) : f i ≤ peak f :=
  le_sup' f (mem_univ i)

lemma atPeak (f : I → ℝ) : ∃ i, peak f = f i := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨i, hi⟩

lemma peak_le {f : I → ℝ} {u : ℝ} (h : ∀ i, f i ≤ u) : peak f ≤ u :=
  sup'_le _ _ fun i _ => h i

lemma peak_affine (f : I → ℝ) (c r : ℝ) (hr : 0 ≤ r) :
    peak (fun i => c + r * f i) = c + r * peak f := by
  apply le_antisymm
  · exact peak_le fun i => add_le_add_left (mul_le_mul_of_nonneg_left (below f i) hr) c
  · obtain ⟨i, hi⟩ := atPeak f
    rw [hi]
    exact below (fun j => c + r * f j) i

def pay (v : Y → Z → I → ℝ) : ℝ := ∑ y, ∑ z, peak (v y z)

/-- One alternative attains at least the envelope of the barycenter. -/
lemma pay_pick (s : Finset A) (w : A → ℝ) (hw : ∀ a ∈ s, 0 < w a)
    (hs : ∑ a ∈ s, w a = 1) (v : Y → Z → I → ℝ) (u : A → Y → Z → I → ℝ)
    (h : ∀ y z i, v y z i = ∑ a ∈ s, w a * u a y z i) :
    ∃ a ∈ s, pay v ≤ pay (u a) := by
  have ne : s.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hs
    exact zero_ne_one hs
  have bound : pay v ≤ ∑ a ∈ s, w a * pay (u a) := by
    unfold pay
    simp only [mul_sum]
    rw [sum_comm (s := s)]
    refine sum_le_sum fun y _ => ?_
    rw [sum_comm (s := s)]
    refine sum_le_sum fun z _ => peak_le fun i => ?_
    rw [h]
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (below (u a y z) i) (hw a ha).le
  by_contra! hn
  have hlt := sum_lt_sum_of_nonempty ne fun a ha =>
    mul_lt_mul_of_pos_left (hn a ha) (hw a ha)
  rw [← sum_mul, hs, one_mul] at hlt
  exact (not_lt_of_ge bound) hlt

/-- Fix one maximizing input per observation at the limit. -/
lemma pay_limit_le {l : Filter A} [l.NeBot] (v : Y → Z → I → ℝ)
    (u : A → Y → Z → I → ℝ) (b : ℝ)
    (h : ∀ y z i, Tendsto (fun t => u t y z i) l (𝓝 (v y z i)))
    (hb : ∀ᶠ t in l, pay (u t) ≤ b) : pay v ≤ b := by
  choose i hi using fun y z => atPeak (v y z)
  have ht := tendsto_finset_sum (univ : Finset Y) fun y _ =>
    tendsto_finset_sum (univ : Finset Z) fun z _ => h y z (i y z)
  unfold pay
  simp only [hi]
  apply le_of_tendsto ht
  exact hb.mono fun t htb => le_trans
    (sum_le_sum fun y _ => sum_le_sum fun z _ => below (u t y z) (i y z)) htb

variable [DecidableEq Y]

/-- There are n y reports and n y + 1 edges. Extend each finished path by
its singleton cell. Repeated cells allow unary vertices. -/
structure Tree (Y : Type*) [Fintype Y] [DecidableEq Y] where
  n : Y → ℕ
  cell : Y → ℕ → Finset Y
  root : ∀ y, cell y 0 = univ
  own : ∀ y j, y ∈ cell y j
  shrink : ∀ y {j k}, j ≤ k → cell y k ⊆ cell y j
  agree : ∀ y j x, x ∈ cell y j → cell x j = cell y j
  leaf : ∀ y, cell y (n y + 1) = {y}

/-- Any normalized record kernels suffice, including (1) with zero entries.
A common record alphabet can encode path-dependent alphabets by padding. -/
structure Laws (T : Tree Y) (Z : Type*) [Fintype Z] where
  L : Y → ℕ → Z → ℝ
  pos : ∀ y k, k ≤ T.n y → ∀ z, 0 ≤ L y k z
  total : ∀ y k, k ≤ T.n y → ∑ z, L y k z = 1

structure Base (Y : Type*) [Fintype Y] where
  p : Y → ℝ
  pos : ∀ y, 0 < p y
  total : ∑ y, p y = 1

variable {T : Tree Y} (W : Laws T Z) (B : Base Y)

def mass (f : Y → ℝ) (C : Finset Y) : ℝ := ∑ x ∈ C, f x

lemma mass_pos {C : Finset Y} (h : C.Nonempty) : 0 < mass B.p C :=
  sum_pos (fun x _ => B.pos x) h

def share (C : Finset Y) (y : Y) : ℝ := B.p y / mass B.p C

/-- The signed first variation (4), with the root score retained. -/
def D (f : Y → ℝ) (y : Y) (z : Z) : ℝ :=
  B.p y * ∑ k ∈ range (T.n y + 1), W.L y k z *
    (mass f (T.cell y (k+1)) / mass B.p (T.cell y (k+1)) -
     mass f (T.cell y k) / mass B.p (T.cell y k))

/-- Negative of (4), also defined for vectors of nonzero total mass. -/
def loss (f : Y → ℝ) (y : Y) (z : Z) : ℝ :=
  ∑ k ∈ range (T.n y + 1), W.L y k z *
    (share B (T.cell y k) y * mass f (T.cell y k) -
     share B (T.cell y (k+1)) y * mass f (T.cell y (k+1)))

theorem loss_eq_neg_D (f : Y → ℝ) (y : Y) (z : Z) :
    loss W B f y z = -D W B f y z := by
  unfold D
  rw [mul_sum, ← sum_neg_distrib]
  unfold loss share
  refine sum_congr rfl fun k _ => ?_
  ring

lemma loss_total (f : Y → ℝ) : ∑ y, ∑ z, loss W B f y z = 0 := by
  have row (y : Y) : ∑ z, loss W B f y z = B.p y * mass f univ - f y := by
    let g := fun k => share B (T.cell y k) y * mass f (T.cell y k)
    unfold loss
    rw [sum_comm]
    calc
      _ = ∑ k ∈ range (T.n y + 1), (g k - g (k+1)) := by
        refine sum_congr rfl fun k hk => ?_
        rw [← sum_mul, W.total y k (Nat.le_of_lt_succ (mem_range.mp hk)), one_mul]
      _ = _ := by
        rw [sum_range_sub' g]
        simp only [g, T.root, T.leaf, share, mass, B.total, div_one, sum_singleton,
          div_self (B.pos y).ne', one_mul]
  simp_rw [row]
  rw [sum_sub_distrib, ← sum_mul, B.total, one_mul]
  exact sub_self _

def common (H : I → Y → ℝ) (y : Y) : ℝ :=
  univ.inf' univ_nonempty (fun i => H i y)

def privateCost (H : I → Y → ℝ) : ℝ := -(∑ y, common H y)

def price (H : I → Y → ℝ) : ℝ := pay (fun y z i => loss W B (H i) y z)

theorem price_eq (H : I → Y → ℝ) :
    price W B H = -(∑ y, ∑ z, univ.inf' univ_nonempty (fun i => D W B (H i) y z)) := by
  have eq (y : Y) (z : Z) :
      peak (fun i => loss W B (H i) y z) =
        -(univ.inf' univ_nonempty (fun i => D W B (H i) y z)) := by
    have neg (i : I) : loss W B (H i) y z = -D W B (H i) y z :=
      loss_eq_neg_D W B _ _ _
    apply le_antisymm
    · refine peak_le fun i => ?_
      rw [neg]
      exact neg_le_neg (inf'_le _ (mem_univ i))
    · obtain ⟨i, _, hi⟩ :=
        exists_mem_eq_inf' univ_nonempty (fun i => D W B (H i) y z)
      rw [hi, ← neg]
      exact below (fun j => loss W B (H j) y z) i
  simp only [price, pay, eq, sum_neg_distrib]

/-- Every zero-sum row family is a genuine tangent at this fixed base.
The neighborhood is common to the finitely many inputs and leaves. -/
theorem local_laws (H : I → Y → ℝ) (h : ∀ i, ∑ y, H i y = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
      (∀ y, 0 < B.p y + t * H i y) ∧ (∑ y, (B.p y + t * H i y)) = 1 := by
  refine eventually_all.mpr fun i => ?_
  have pos : ∀ᶠ t : ℝ in 𝓝 0, ∀ y, 0 < B.p y + t * H i y := by
    refine eventually_all.mpr fun y => ?_
    have ht : Tendsto (fun t : ℝ => B.p y + t * H i y) (𝓝 0) (𝓝 (B.p y)) := by
      simpa only [zero_mul, add_zero] using
        (tendsto_const_nhds (x := B.p y)).add
          ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).mul
            (tendsto_const_nhds (x := H i y)))
    exact ht.eventually (lt_mem_nhds (B.pos y))
  exact pos.mono fun t ht => ⟨ht, by rw [sum_add_distrib, B.total, ← mul_sum, h, mul_zero, add_zero]⟩

lemma common_le (H : I → Y → ℝ) (i : I) (y : Y) : common H y ≤ H i y :=
  inf'_le (fun j => H j y) (mem_univ i)

lemma common_hit (H : I → Y → ℝ) (y : Y) : ∃ i, common H y = H i y := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => H i y)
  exact ⟨i, hi⟩

lemma price_affine (H E : I → Y → ℝ) (c : Y → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i y, H i y = c y + r * E i y) :
    price W B H = r * price W B E := by
  have hm (i : I) (C : Finset Y) : mass (H i) C = mass c C + r * mass (E i) C := by
    simp only [mass, h, sum_add_distrib, mul_sum]
  have hl (i : I) (y : Y) (z : Z) :
      loss W B (H i) y z = loss W B c y z + r * loss W B (E i) y z := by
    unfold loss
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hm, hm]
    ring
  have hp (y : Y) (z : Z) :
      peak (fun i => loss W B (H i) y z) =
      loss W B c y z + r * peak (fun i => loss W B (E i) y z) := by
    simp only [hl]
    exact peak_affine _ _ _ hr
  simp only [price, pay, hp, sum_add_distrib, ← mul_sum, loss_total, zero_add]

/-! ## First discretization: the perturbations -/

def atom (x : Y) : Y → ℝ := fun y => if x = y then 1 else 0

@[simp] lemma mass_atom (x : Y) (C : Finset Y) :
    mass (atom x) C = if x ∈ C then 1 else 0 := by
  simp [mass, atom]

lemma atom_total (x : Y) : ∑ y, atom x y = 1 := by simp [atom]

/-- One probability row, allowing zeros and disjoint supports. -/
structure Row (S : Type*) [Fintype S] where
  p : S → ℝ
  nonneg : ∀ s, 0 ≤ p s
  total : ∑ s, p s = 1

/-- Encode every record at the maximum number of reports. Beyond the
last genuine report put a fixed symbol with probability one. -/
abbrev Slot (T : Tree Y) := Fin (univ.sup T.n)

variable {S : Type*} [Fintype S] [DecidableEq S]

def reportRow (T : Tree Y) (α β : Y → Slot T → Row S) (pad : S) (y : Y)
    (k : ℕ) (j : Slot T) : Row S :=
  if j.val < T.n y then
    if j.val < k then α y j else β y j
  else
    ⟨atom pad, fun s => by unfold atom; split <;> simp, atom_total pad⟩

/-- The product experiment (1), with switch k and report j both zero based.
Taking the same rows on paths sharing a vertex gives the chapter's channel. -/
def productLaws (T : Tree Y) (α β : Y → Slot T → Row S) (pad : S) :
    Laws T (Slot T → S) where
  L := fun y k z => ∏ j, (reportRow T α β pad y k j).p (z j)
  pos := fun y k _ z => prod_nonneg fun j _ => (reportRow T α β pad y k j).nonneg (z j)
  total := by
    intro y k _
    rw [← Fintype.prod_sum (κ := fun _ : Slot T => S)
      (fun j => (reportRow T α β pad y k j).p)]
    simp only [Row.total, prod_const_one]

def Spread (m : I → Y) : Prop := ∀ y, ∃ i, m i ≠ y

lemma loss_mix (s : Finset A) (w : A → ℝ) (f : Y → ℝ) (F : A → Y → ℝ)
    (h : ∀ y, f y = ∑ x ∈ s, w x * F x y) (y : Y) (z : Z) :
    loss W B f y z = ∑ x ∈ s, w x * loss W B (F x) y z := by
  have hm (C : Finset Y) : mass f C = ∑ x ∈ s, w x * mass (F x) C := by
    simp only [mass, h, mul_sum]
    rw [sum_comm]
  unfold loss
  simp only [mul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun k _ => ?_
  simp only [hm, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  ring

/-- Resolve one input at a time, never leaving its positive support. -/
theorem round_rows (E : I → Y → ℝ) (hn : ∀ i y, 0 ≤ E i y)
    (ht : ∀ i, ∑ y, E i y = 1) :
    ∃ m : I → Y, (∀ i, 0 < E i (m i)) ∧ price W B E ≤ price W B (atom ∘ m) := by
  classical
  suffices step : ∀ s : Finset I, (∀ i ∉ s, ∃ x, E i = atom x) →
      ∃ m : I → Y, (∀ i, 0 < E i (m i)) ∧ price W B E ≤ price W B (atom ∘ m) by
    exact step univ (by simp)
  intro s
  induction s using Finset.strongInductionOn generalizing E with
  | _ s ih =>
    intro resolved
    rcases s.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · subst s
      choose m hm using fun i => resolved i (by simp)
      refine ⟨m, fun i => ?_, ?_⟩
      · simp [hm, atom]
      · exact le_of_eq (congrArg (price W B) (funext hm))
    let D := univ.filter (fun x => 0 < E j x)
    have hd (x : Y) (hx : x ∈ D) := (mem_filter.mp hx).2
    have outside (x : Y) (hx : x ∉ D) : E j x = 0 := by
      exact (hn j x).eq_or_lt.resolve_right (fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)) |>.symm
    have total : ∑ x ∈ D, E j x = 1 :=
      (sum_subset (subset_univ D) (fun x _ => outside x)).trans (ht j)
    let F := fun (x : Y) (i : I) => if i = j then atom x else E i
    have mix (i : I) (y : Y) : E i y = ∑ x ∈ D, E j x * F x i y := by
      by_cases e : i = j
      · subst i
        simp only [F, if_true, atom, mul_ite, mul_one, mul_zero, sum_ite_eq']
        split
        · rfl
        · exact outside y (by assumption)
      · simp only [F, if_neg e, ← sum_mul, total, one_mul]
    obtain ⟨x, hx, better⟩ := pay_pick D (E j) hd total
      (fun y z i => loss W B (E i) y z) (fun x y z i => loss W B (F x i) y z)
      (fun y z i => loss_mix W B D (E j) (E i) (fun x => F x i) (mix i) y z)
    have hn' (i : I) (y : Y) : 0 ≤ F x i y := by
      by_cases e : i = j
      · simp only [F, if_pos e, atom]
        split <;> simp
      · simpa only [F, if_neg e] using hn i y
    have ht' (i : I) : ∑ y, F x i y = 1 := by
      by_cases e : i = j
      · simpa only [F, if_pos e] using atom_total x
      · simpa only [F, if_neg e] using ht i
    have res (i : I) (hi : i ∉ s.erase j) : ∃ a, F x i = atom a := by
      by_cases e : i = j
      · exact ⟨x, if_pos e⟩
      · simpa only [F, if_neg e] using resolved i (fun h => hi (mem_erase.mpr ⟨e, h⟩))
    obtain ⟨m, hm, hp⟩ := ih _ (erase_ssubset hj) (F x) hn' ht' res
    refine ⟨m, fun i => ?_, le_trans better hp⟩
    by_cases e : i = j
    · subst i
      have hpos := hm j
      have he : x = m j := by
        by_contra he
        simp [F, atom, he] at hpos
      exact he ▸ hd x hx
    · simpa only [F, if_neg e] using hm i

theorem first_reduction (H : I → Y → ℝ) (ht : ∀ i, ∑ y, H i y = 0)
    (hr : 0 < privateCost H) :
    ∃ m : I → Y, Spread m ∧ price W B H / privateCost H ≤ price W B (atom ∘ m) := by
  let E := fun i y => (H i y - common H y) / privateCost H
  have hn (i : I) (y : Y) : 0 ≤ E i y :=
    div_nonneg (sub_nonneg.mpr (common_le H i y)) hr.le
  have hs (i : I) : ∑ y, E i y = 1 := by
    simp only [E, ← sum_div, sum_sub_distrib, ht, zero_sub]
    exact div_self hr.ne'
  obtain ⟨m, hm, bound⟩ := round_rows W B E hn hs
  refine ⟨m, fun y => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := common_hit H y
    refine ⟨i, fun he => ?_⟩
    have hp := hm i
    simp [E, he, hi] at hp
  · have dec (i : I) (y : Y) : H i y = common H y + privateCost H * E i y := by
      dsimp [E]
      rw [mul_div_cancel₀ _ hr.ne']
      ring
    rw [price_affine W B H E _ _ hr.le dec, mul_div_cancel_left₀ _ hr.ne']
    exact bound

def direction (m : I → Y) : I → Y → ℝ := fun i y => atom (m i) y - B.p y

theorem realize_marks (m : I → Y) (hm : Spread m) :
    (∀ i, ∑ y, direction B m i y = 0) ∧ privateCost (direction B m) = 1 ∧
    price W B (direction B m) = price W B (atom ∘ m) := by
  have hc (y : Y) : common (direction B m) y = -B.p y := by
    obtain ⟨i, hi⟩ := hm y
    apply le_antisymm
    · simpa [direction, atom, hi] using common_le (direction B m) i y
    · obtain ⟨j, hj⟩ := common_hit (direction B m) y
      rw [hj]
      have hh : 0 ≤ atom (m j) y := by unfold atom; split <;> simp
      simpa only [zero_sub] using sub_le_sub_right hh (B.p y)
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp only [direction, sum_sub_distrib, atom_total, B.total, sub_self]
  · simp only [privateCost, hc, sum_neg_distrib, B.total, neg_neg]
  · have h (i : I) (y : Y) :
        direction B m i y = -B.p y + 1 * (atom ∘ m) i y := by
      simp only [direction, Function.comp_apply]
      ring
    simpa only [one_mul] using
      price_affine W B _ _ (fun y => -B.p y) 1 zero_le_one h

/-- The reverse construction in the first reduction gives actual laws
on the full open segment. Their private price is exactly t. -/
theorem marked_segment {m : I → Y} (hm : Spread m) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    let P := fun i y => B.p y + t * direction B m i y
    (∀ i y, 0 < P i y) ∧ (∀ i, ∑ y, P i y = 1) ∧ 1 - ∑ y, common P y = t := by
  intro P
  have line (i : I) (y : Y) : P i y = (1-t) * B.p y + t * atom (m i) y := by
    dsimp [P, direction]
    ring
  have lower (i : I) (y : Y) : (1-t) * B.p y ≤ P i y := by
    rw [line]
    have h : 0 ≤ atom (m i) y := by unfold atom; split <;> simp
    exact le_add_of_nonneg_right (mul_nonneg ht.le h)
  refine ⟨fun i y => lt_of_lt_of_le (mul_pos (sub_pos.mpr hu) (B.pos y)) (lower i y),
    fun i => ?_, ?_⟩
  · simp only [line, sum_add_distrib, ← mul_sum, B.total, atom_total, mul_one, sub_add_cancel]
  · have hc (y : Y) : common P y = (1-t) * B.p y := by
      apply le_antisymm
      · obtain ⟨i, hi⟩ := hm y
        simpa only [line, atom, if_neg hi, mul_zero, add_zero] using common_le P i y
      · obtain ⟨i, hi⟩ := common_hit P y
        rw [hi]
        exact lower i y
    simp only [hc, ← mul_sum, B.total, mul_one]
    ring

/-- The excluded constant marking really produces a zero denominator. -/
theorem constant_zero (x : Y) :
    privateCost (direction B (fun _ : I => x)) = 0 := by
  have hc (y : Y) :
      common (direction B (fun _ : I => x)) y = atom x y - B.p y := by
    obtain ⟨_, hi⟩ := common_hit (direction B (fun _ : I => x)) y
    exact hi
  simp only [privateCost, hc, sum_sub_distrib, atom_total, B.total, sub_self, neg_zero]

/-! ## Remove the root before optimizing the base

The remaining expression is (9) in difference form. Keeping the endpoint
in the sum handles a one-edge path without a separate empty-sum convention.
-/

abbrev Table (Y : Type*) := Finset Y → Y → ℝ

def flux (y : Y) (z : Z) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (T.n y + 1), W.L y k z * (g k - g (k+1))

def trace (T : Tree Y) (q : Table Y) (x y : Y) : ℕ → ℝ
  | 0 => 0
  | j+1 => q (T.cell y (j+1)) y * mass (atom x) (T.cell y (j+1))

def tail (m : I → Y) (q : Table Y) (y : Y) (z : Z) (i : I) : ℝ :=
  flux W y z (trace T q (m i) y)

lemma remove_root (x y : Y) (z : Z) :
    loss W B (atom x) y z =
      W.L y 0 z * B.p y + flux W y z (trace T (share B) x y) := by
  have hr : share B (T.cell y 0) y * mass (atom x) (T.cell y 0) = B.p y := by
    simp [share, T.root, mass, B.total, atom_total]
  have single : W.L y 0 z * B.p y =
      ∑ k ∈ range (T.n y + 1), if k = 0 then W.L y 0 z * B.p y else 0 := by
    simp
  unfold loss flux
  rw [single, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  cases k with
  | zero =>
    rw [hr, trace, trace, if_pos rfl]
    ring
  | succ j => simp only [trace, Nat.succ_ne_zero, if_false, zero_add]

theorem split_price (m : I → Y) :
    price W B (atom ∘ m) = 1 + pay (tail W m (share B)) := by
  have hp (y : Y) (z : Z) :
      peak (fun i => loss W B (atom (m i)) y z) =
      W.L y 0 z * B.p y + peak (tail W m (share B) y z) := by
    simp only [remove_root]
    simpa only [one_mul, tail] using
      peak_affine (tail W m (share B) y z) (W.L y 0 z * B.p y) 1 zero_le_one
  have h (y : Y) : ∑ z, W.L y 0 z * B.p y = B.p y := by
    rw [← sum_mul, W.total y 0 (Nat.zero_le _), one_mul]
  simp only [price, Function.comp_apply, pay, hp, sum_add_distrib, h, B.total]

lemma tail_mix (m : I → Y) (q : Table Y) (s : Finset A) (w : A → ℝ) (Q : A → Table Y)
    (h : ∀ C y, y ∈ C → q C y = ∑ x ∈ s, w x * Q x C y) (y : Y) (z : Z) (i : I) :
    tail W m q y z i = ∑ x ∈ s, w x * tail W m (Q x) y z i := by
  have hm (k : ℕ) : trace T q (m i) y k =
      ∑ x ∈ s, w x * trace T (Q x) (m i) y k := by
    cases k with
    | zero => simp [trace]
    | succ j =>
      simp only [trace, h _ _ (T.own y (j+1)), sum_mul, mul_assoc]
  unfold tail flux
  simp only [mul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun k _ => ?_
  simp only [hm, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

/-! ## Second discretization: priority sampling without replacement

Outside s the order has already been chosen. Every set meeting that order
inherits its first member. All still undecided sets retain their original
conditional probabilities. The argument works for arbitrary finite sets,
even if they do not form a tree.
-/

abbrev Choice (Y : Type*) := Finset Y → Y

def Consistent (s : Finset Y) (d : Choice Y) : Prop :=
  ∀ C : Finset Y, ¬ C ⊆ s →
    d C ∈ C ∧ d C ∉ s ∧ ∀ D ⊆ C, d C ∈ D → d D = d C

def promote (s : Finset Y) (d : Choice Y) (x : Y) : Choice Y :=
  fun C => if C ⊆ s then x else d C

lemma promote_ok {s : Finset Y} {d : Choice Y} (hd : Consistent s d) (x : Y) :
    Consistent (s.erase x) (promote s d x) := by
  intro C h
  by_cases hc : C ⊆ s
  · have hx : x ∈ C := by
      by_contra hn
      exact h fun y hy => mem_erase.mpr ⟨fun he => hn (he ▸ hy), hc hy⟩
    simp only [promote, if_pos hc]
    exact ⟨hx, not_mem_erase _ _, fun D hD _ => if_pos (hD.trans hc)⟩
  · obtain ⟨hmem, hout, hsub⟩ := hd C hc
    simp only [promote, if_neg hc]
    refine ⟨hmem, fun hm => hout (mem_of_mem_erase hm), fun D hD hm => ?_⟩
    rw [if_neg (show ¬ D ⊆ s from fun hs => hout (hs hm))]
    exact hsub D hD hm

def partialShare (s : Finset Y) (d : Choice Y) : Table Y :=
  fun C y => if C ⊆ s then share B C y else atom (d C) y

lemma draw_total {s : Finset Y} (hs : s.Nonempty) : ∑ x ∈ s, share B s x = 1 := by
  unfold share
  rw [← sum_div]
  exact div_self (mass_pos B hs).ne'

lemma promote_mix {s : Finset Y} (hs : s.Nonempty) (d : Choice Y)
    (C : Finset Y) (y : Y) (hy : y ∈ C) :
    partialShare B s d C y =
    ∑ x ∈ s, share B s x * partialShare B (s.erase x) (promote s d x) C y := by
  by_cases hc : C ⊆ s
  · let g := fun x => B.p x *
      (partialShare B (s.erase x) (promote s d x) C y - share B C y)
    have zero : ∑ x ∈ s, g x = 0 := by
      have hout (x : Y) (_ : x ∈ s) (hx : x ∉ C) : g x = 0 := by
        have he : C ⊆ s.erase x :=
          fun a ha => mem_erase.mpr ⟨fun e => hx (e ▸ ha), hc ha⟩
        simp [g, partialShare, he]
      rw [← sum_subset hc hout]
      calc
        _ = ∑ x ∈ C, ((if x = y then B.p x else 0) - B.p x * share B C y) := by
          refine sum_congr rfl fun x hx => ?_
          have he : ¬ C ⊆ s.erase x := fun h => not_mem_erase _ _ (h hx)
          simp only [g, partialShare, if_neg he, promote, if_pos hc, atom, mul_sub, mul_ite,
            mul_one, mul_zero]
        _ = 0 := by
          rw [sum_sub_distrib, sum_ite_eq', if_pos hy, ← sum_mul]
          change B.p y - mass B.p C * (B.p y / mass B.p C) = 0
          rw [mul_div_cancel₀ _ (mass_pos B ⟨y, hy⟩).ne', sub_self]
    have hz : ∑ x ∈ s, g x / mass B.p s = 0 := by rw [← sum_div, zero, zero_div]
    simp only [g, ← div_mul_eq_mul_div] at hz
    simp only [mul_sub, sum_sub_distrib] at hz
    change (∑ x ∈ s, share B s x * partialShare B (s.erase x) (promote s d x) C y) -
      (∑ x ∈ s, share B s x * share B C y) = 0 at hz
    rw [← sum_mul, draw_total B hs, one_mul] at hz
    rw [partialShare, if_pos hc]
    exact (sub_eq_zero.mp hz).symm
  · have he (x : Y) : ¬ C ⊆ s.erase x := fun h => hc (h.trans (erase_subset _ _))
    simp only [partialShare, if_neg hc, if_neg (he _), promote, ← sum_mul,
      draw_total B hs, one_mul]

theorem round_base [Nonempty Y] (m : I → Y) :
    ∃ d : Choice Y, Consistent ∅ d ∧
      pay (tail W m (share B)) ≤ pay (tail W m (fun C => atom (d C))) := by
  suffices aux : ∀ s : Finset Y, ∀ d : Choice Y, Consistent s d →
      ∃ e : Choice Y, Consistent ∅ e ∧
        pay (tail W m (partialShare B s d)) ≤ pay (tail W m (fun C => atom (e C))) by
    let d : Choice Y := fun _ => Classical.arbitrary Y
    have hu : partialShare B univ d = share B := by
      funext C y
      exact if_pos (subset_univ C)
    rw [← hu]
    exact aux univ d (fun C h => False.elim (h (subset_univ C)))
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro d hd
    rcases s.eq_empty_or_nonempty with h | hs
    · subst s
      refine ⟨d, hd, le_of_eq ?_⟩
      have ht (y : Y) (z : Z) (i : I) :
          tail W m (partialShare B ∅ d) y z i = tail W m (fun C => atom (d C)) y z i := by
        have he (k : ℕ) : ¬ T.cell y k ⊆ ∅ := fun hp => by
          have := hp (T.own y k)
          simp at this
        have hg : trace T (partialShare B ∅ d) (m i) y =
            trace T (fun C => atom (d C)) (m i) y := by
          funext k
          cases k <;> simp only [trace, partialShare, if_neg (he _)]
        unfold tail
        rw [hg]
      exact congrArg pay (funext fun y => funext fun z => funext (ht y z))
    · let Q := fun x => partialShare B (s.erase x) (promote s d x)
      have hw (x : Y) (_ : x ∈ s) : 0 < share B s x :=
        div_pos (B.pos x) (mass_pos B hs)
      obtain ⟨x, hx, bound⟩ := pay_pick s (share B s) hw (draw_total B hs)
        (tail W m (partialShare B s d)) (fun x => tail W m (Q x))
        (tail_mix W m _ _ _ Q (promote_mix B hs d))
      obtain ⟨e, he, best⟩ := ih _ (erase_ssubset hx) _ (promote_ok hd x)
      exact ⟨e, he, le_trans bound best⟩

/-! ## Preferred suffixes and the switch experiment

a y counts reports before the first vertex of the preferred suffix, so
the book's a(y) is a y + 1. At every nonroot vertex exactly one descendant
can be reached by following preferred children all the way.
-/

def Valid (T : Tree Y) (a : Y → ℕ) : Prop :=
  (∀ y, a y ≤ T.n y) ∧
  ∀ y k, ∃! x, x ∈ T.cell y (k+1) ∧ a x ≤ k

lemma choice_start {d : Choice Y} (hd : Consistent ∅ d) (T : Tree Y) :
    ∃ a : Y → ℕ, Valid T a ∧ ∀ y k, a y ≤ k ↔ d (T.cell y (k+1)) = y := by
  have dc (y : Y) (k : ℕ) := hd (T.cell y (k+1))
    (fun h => by have := h (T.own y (k+1)); simp at this)
  have ex (y : Y) : ∃ k, d (T.cell y (k+1)) = y := by
    refine ⟨T.n y, ?_⟩
    have hp := (dc y (T.n y)).1
    rw [T.leaf, mem_singleton] at hp
    rw [T.leaf]
    exact hp
  let a := fun y => Nat.find (ex y)
  have hit (y : Y) (k : ℕ) : a y ≤ k ↔ d (T.cell y (k+1)) = y := by
    refine ⟨fun h => ?_, Nat.find_min' (ex y)⟩
    have ha : d (T.cell y (a y+1)) = y := Nat.find_spec (ex y)
    exact ((dc y (a y)).2.2 _ (T.shrink y (Nat.succ_le_succ h))
      (by rw [ha]; exact T.own y _)).trans ha
  refine ⟨a, ⟨fun y => ?_, fun y k => ?_⟩, hit⟩
  · apply (hit _ _).mpr
    have hp := (dc y (T.n y)).1
    rw [T.leaf, mem_singleton] at hp
    rw [T.leaf]
    exact hp
  · have hm := (dc y k).1
    refine ⟨_, ⟨hm, (hit _ _).mpr ?_⟩, fun x hx => ?_⟩
    · rw [T.agree y _ _ hm]
    · have hx' := (hit x k).mp hx.2
      rw [T.agree y _ _ hx.1] at hx'
      exact hx'.symm

def idealStep (T : Tree Y) (a : Y → ℕ) (x y : Y) : ℕ → ℝ
  | 0 => 0
  | j+1 => (if a y ≤ j then 1 else 0) * mass (atom x) (T.cell y (j+1))

def ideal (m : I → Y) (a : Y → ℕ) (y : Y) (z : Z) (i : I) : ℝ :=
  flux W y z (idealStep T a (m i) y)

theorem second_reduction [Nonempty Y] (m : I → Y) :
    ∃ a, Valid T a ∧ price W B (atom ∘ m) ≤ 1 + pay (ideal W m a) := by
  obtain ⟨d, hd, h⟩ := round_base W B m
  obtain ⟨a, ha, hit⟩ := choice_start hd T
  have eq : tail W m (fun C => atom (d C)) = ideal W m a := by
    funext y z i
    unfold tail ideal
    congr 1
    funext j
    cases j <;> simp only [trace, idealStep, atom, hit]
  rw [eq] at h
  rw [split_price]
  exact ⟨a, ha, add_le_add_left h 1⟩

lemma separate (T : Tree Y) (x y : Y) (h : x ≠ y) :
    x ∉ T.cell y (T.n y + 1) := by simp [T.leaf, h]

/-- For different leaves this is the common prefix length, also the
zero-based index of the first edge at which the two paths disagree. -/
def splitAt (T : Tree Y) (x y : Y) : ℕ :=
  if h : x ≠ y then Nat.find (show ∃ j, x ∉ T.cell y (j+1) from
    ⟨T.n y, separate T x y h⟩) else 0

lemma split_spec (T : Tree Y) {x y : Y} (h : x ≠ y) :
    splitAt T x y ≤ T.n y ∧ ∀ j, x ∈ T.cell y (j+1) ↔ j < splitAt T x y := by
  have e : ∃ j, x ∉ T.cell y (j+1) := ⟨T.n y, separate T x y h⟩
  rw [splitAt, dif_pos h]
  refine ⟨Nat.find_min' e (separate T x y h), fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · exact lt_of_not_ge fun hg =>
      Nat.find_spec e (T.shrink y (Nat.succ_le_succ hg) hj)
  · exact by_contra fun hn => (not_lt_of_ge (Nat.find_min' e hn)) hj

def switchTime (T : Tree Y) (a : Y → ℕ) (x y : Y) : ℕ :=
  max (a y) (splitAt T x y)

def candidates (T : Tree Y) (m : I → Y) (a : Y → ℕ) (y : Y) : Finset ℕ :=
  (univ.filter fun i => m i ≠ y).image (fun i => switchTime T a (m i) y)

lemma mem_times {m : I → Y} {a : Y → ℕ} {y : Y} {k : ℕ} :
    k ∈ candidates T m a y ↔ ∃ i, m i ≠ y ∧ switchTime T a (m i) y = k := by
  simp [candidates]

lemma times_ne {m : I → Y} (hm : Spread m) (T : Tree Y) (a : Y → ℕ) (y : Y) :
    (candidates T m a y).Nonempty := by
  obtain ⟨i, hi⟩ := hm y
  exact ⟨_, mem_times.mpr ⟨i, hi, rfl⟩⟩

lemma times_le {m : I → Y} {a : Y → ℕ} (ha : Valid T a) {y : Y} {k : ℕ}
    (hk : k ∈ candidates T m a y) : k ≤ T.n y := by
  obtain ⟨i, hi, rfl⟩ := mem_times.mp hk
  exact max_le (ha.1 y) (split_spec T hi).1

def cut (b j : ℕ) : ℝ := if b < j then 1 else 0

lemma flux_cut (y : Y) (z : Z) {b : ℕ} (hb : b ≤ T.n y) :
    flux W y z (cut b) = -W.L y b z := by
  have step (k : ℕ) :
      W.L y k z * (cut b k - cut b (k+1)) = if k = b then -W.L y k z else 0 := by
    rcases lt_trichotomy k b with h | h | h
    · simp [cut, h.ne, Nat.lt_succ_iff, not_le.mpr h, not_lt.mpr h.le]
    · subst k
      simp [cut]
    · simp [cut, h, h.ne', Nat.lt_succ_of_lt h]
  simp only [flux, step, sum_ite_eq', if_pos (mem_range.mpr (Nat.lt_succ_of_le hb))]

lemma flux_sub (y : Y) (z : Z) (f g : ℕ → ℝ) :
    flux W y z (fun k => f k - g k) = flux W y z f - flux W y z g := by
  unfold flux
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- A matching mark supplies no positive likelihood. A different one
supplies exactly the likelihood at the later of the two cut points. -/
theorem switch_identity (m : I → Y) {a : Y → ℕ} (ha : Valid T a)
    (y : Y) (z : Z) (i : I) :
    ideal W m a y z i =
      (if m i = y then 0 else W.L y (switchTime T a (m i) y) z) - W.L y (a y) z := by
  unfold ideal
  by_cases e : m i = y
  · have eq : idealStep T a (m i) y = cut (a y) := by
      funext j
      cases j <;> simp [idealStep, e, T.own, cut, Nat.lt_succ_iff]
    rw [eq, flux_cut W _ _ (ha.1 y), if_pos e, zero_sub]
  · have eq : idealStep T a (m i) y =
        fun k => cut (a y) k - cut (switchTime T a (m i) y) k := by
      funext k
      cases k with
      | zero => simp [idealStep, cut]
      | succ j =>
        simp only [idealStep, mass_atom, (split_spec T e).2 j, cut, switchTime,
          Nat.lt_succ_iff, max_le_iff]
        by_cases hj : a y ≤ j
        · rcases lt_or_ge j (splitAt T (m i) y) with h | h
          · simp [hj, h, not_le.mpr h]
          · simp [hj, h, h.not_lt]
        · simp [hj]
    have hb : switchTime T a (m i) y ≤ T.n y :=
      max_le (ha.1 y) (split_spec T e).1
    rw [eq, flux_sub, flux_cut W _ _ (ha.1 y), flux_cut W _ _ hb, if_neg e]
    ring

def excess {m : I → Y} (hm : Spread m) (a : Y → ℕ) (y : Y) : ℝ :=
  (∑ z, (candidates T m a y).sup' (times_ne hm T a y) (fun k => W.L y k z)) - 1

theorem shtarkov {m : I → Y} (hm : Spread m) {a : Y → ℕ} (ha : Valid T a) :
    pay (ideal W m a) = ∑ y, excess W hm a y := by
  refine sum_congr rfl fun y _ => ?_
  unfold excess
  rw [← W.total y (a y) (ha.1 y), ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  let f := fun k => W.L y k z
  apply le_antisymm
  · apply peak_le
    intro i
    rw [switch_identity W m ha]
    apply sub_le_sub_right
    by_cases h : m i = y
    · obtain ⟨k, hk⟩ := times_ne hm T a y
      rw [if_pos h]
      exact le_trans (W.pos y k (times_le ha hk) z) (le_sup' f hk)
    · rw [if_neg h]
      exact le_sup' f (mem_times.mpr ⟨i, h, rfl⟩)
  · obtain ⟨k, hk, he⟩ := exists_mem_eq_sup' (times_ne hm T a y) f
    obtain ⟨i, hi, rfl⟩ := mem_times.mp hk
    have hl := below (ideal W m a y z) i
    rw [switch_identity W m ha, if_neg hi] at hl
    rw [he]
    exact hl

/-- Guessing a uniformly chosen candidate using a deterministic decoder.
The inner sum is correct-decoding probability conditional on the true k. -/
def guessRates (K : Finset ℕ) (L : ℕ → Z → ℝ) : Set ℝ :=
  {p | ∃ g : Z → ℕ, (∀ z, g z ∈ K) ∧
    p = (∑ k ∈ K, ∑ z, if g z = k then L k z else 0) / (K.card : ℝ)}

theorem uniform_guess {m : I → Y} (hm : Spread m) (a : Y → ℕ) (y : Y) :
    IsGreatest (guessRates (candidates T m a y) (W.L y))
      ((1 + excess W hm a y) / ((candidates T m a y).card : ℝ)) := by
  let K := candidates T m a y
  have ne : K.Nonempty := times_ne hm T a y
  let best := fun z => K.sup' ne (fun k => W.L y k z)
  have top : 1 + excess W hm a y = ∑ z, best z := by
    change 1 + ((∑ z, best z) - 1) = _
    ring
  have score (g : Z → ℕ) (hg : ∀ z, g z ∈ K) :
      (∑ k ∈ K, ∑ z, if g z = k then W.L y k z else 0) = ∑ z, W.L y (g z) z := by
    rw [sum_comm]
    exact sum_congr rfl fun z _ => (sum_ite_eq K (g z) (fun k => W.L y k z)).trans
      (if_pos (hg z))
  rw [top]
  constructor
  · choose g hg hit using fun z => exists_mem_eq_sup' ne (fun k => W.L y k z)
    refine ⟨g, hg, ?_⟩
    rw [score g hg]
    exact congrArg (fun s : ℝ => s / (K.card : ℝ)) (sum_congr rfl fun z _ => hit z)
  · rintro p ⟨g, hg, rfl⟩
    rw [score g hg]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun z _ => le_sup' (fun k => W.L y k z) (hg z)) (Nat.cast_nonneg _)

/-! ## Realizing every preferred suffix by strictly positive bases

Give leaf x weight t^(a x). Within each prefix, cancel the power of
the unique winning leaf *before* taking t down to zero.
-/

def powerTable (a : Y → ℕ) (t : ℝ) : Table Y :=
  fun C y => t ^ a y / ∑ x ∈ C, t ^ a x

lemma power_total [Nonempty Y] (a : Y → ℕ) {t : ℝ} (ht : 0 < t) :
    0 < ∑ x, t ^ a x :=
  sum_pos (fun x _ => pow_pos ht (a x)) univ_nonempty

def tilt [Nonempty Y] (a : Y → ℕ) {t : ℝ} (ht : 0 < t) : Base Y where
  p := fun y => t ^ a y / ∑ x, t ^ a x
  pos := fun y => div_pos (pow_pos ht _) (power_total a ht)
  total := by rw [← sum_div, div_self (power_total a ht).ne']

lemma share_tilt [Nonempty Y] (a : Y → ℕ) {t : ℝ} (ht : 0 < t) :
    share (tilt a ht) = powerTable a t := by
  funext C y
  simp only [share, tilt, mass, powerTable, ← sum_div]
  exact div_div_div_cancel_right _ (power_total a ht).ne'

theorem conditional_limit {a : Y → ℕ} (ha : Valid T a) (y : Y) (k : ℕ) :
    Tendsto (fun t => powerTable a t (T.cell y (k+1)) y) (𝓝[>] (0 : ℝ))
      (𝓝 (if a y ≤ k then 1 else 0)) := by
  let C := T.cell y (k+1)
  have hy : y ∈ C := T.own _ _
  obtain ⟨w, ⟨hw, hle⟩, hu⟩ := ha.2 y k
  have strict (x : Y) (hx : x ∈ C) (hne : w ≠ x) : a w < a x :=
    lt_of_le_of_lt hle (lt_of_not_ge fun h => hne (hu x ⟨hx, h⟩).symm)
  have least (x : Y) (hx : x ∈ C) : a w ≤ a x := by
    by_cases he : w = x
    · rw [he]
    · exact (strict x hx he).le
  have limit (x : Y) (hx : x ∈ C) :
      Tendsto (fun t : ℝ => t ^ (a x - a w)) (𝓝[>] 0) (𝓝 (atom w x)) := by
    by_cases he : w = x
    · simp [atom, he]
    · have hn := (Nat.sub_pos_of_lt (strict x hx he)).ne'
      have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [atom, if_neg he, zero_pow hn] using h0.pow (a x - a w)
  have den := tendsto_finset_sum C limit
  have one : ∑ x ∈ C, atom w x = 1 := (mass_atom w C).trans (if_pos hw)
  rw [one] at den
  have ratio := (limit y hy).div den one_ne_zero
  have tie : w = y ↔ a y ≤ k := ⟨fun e => e ▸ hle, fun h => (hu y ⟨hy, h⟩).symm⟩
  rw [div_one, atom, if_congr tie rfl rfl] at ratio
  apply ratio.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 < t := ht
  have scale (x : Y) (hx : x ∈ C) :
      t ^ (a x - a w) = t ^ a x / t ^ a w := by
    rw [pow_sub₀ _ hpos.ne' (least x hx), div_eq_mul_inv]
  change t ^ (a y - a w) / (∑ x ∈ C, t ^ (a x - a w)) = _
  rw [scale _ hy, sum_congr rfl scale, ← sum_div]
  exact div_div_div_cancel_right _ (pow_pos hpos (a w)).ne'

lemma ideal_limit (m : I → Y) {a : Y → ℕ} (ha : Valid T a) (y : Y) (z : Z) (i : I) :
    Tendsto (fun t => tail W m (powerTable a t) y z i) (𝓝[>] (0 : ℝ))
      (𝓝 (ideal W m a y z i)) := by
  have h (k : ℕ) :
      Tendsto (fun t => trace T (powerTable a t) (m i) y k) (𝓝[>] (0 : ℝ))
        (𝓝 (idealStep T a (m i) y k)) := by
    cases k with
    | zero => exact tendsto_const_nhds
    | succ j => exact (conditional_limit ha y j).mul tendsto_const_nhds
  unfold tail ideal flux
  apply tendsto_finset_sum
  intro k _
  exact tendsto_const_nhds.mul ((h k).sub (h (k+1)))

/-- The set on the left of (8), with the coefficient defined by (4)-(5). -/
def ratios (I : Type*) [Fintype I] [Nonempty I] (W : Laws T Z) : Set ℝ :=
  {r | ∃ (B : Base Y) (H : I → Y → ℝ), (∀ i, ∑ y, H i y = 0) ∧
    0 < privateCost H ∧ r = price W B H / privateCost H}

/-- Any upper bound on the continuous optimization bounds each discrete value. -/
theorem sharp_lower [Nonempty Y] {m : I → Y} (hm : Spread m) {a : Y → ℕ}
    (ha : Valid T a) {b : ℝ} (hb : b ∈ upperBounds (ratios I W)) :
    1 + ∑ y, excess W hm a y ≤ b := by
  rw [← shtarkov W hm ha, add_comm, ← le_sub_iff_add_le]
  refine pay_limit_le (ideal W m a) (fun t => tail W m (powerTable a t)) _
    (ideal_limit W m ha) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 < t := ht
  let P := tilt a hpos
  obtain ⟨hs, hc, hp⟩ := realize_marks W P m hm
  have h : price W P (direction P m) / privateCost (direction P m) ≤ b :=
    hb ⟨P, direction P m, hs, hc.symm ▸ zero_lt_one, rfl⟩
  rw [hc, div_one, hp, split_price, show share P = powerTable a t from share_tilt a hpos,
    add_comm] at h
  exact le_sub_iff_add_le.mpr h

theorem sharp_upper [Nonempty Y] {r : ℝ} (hr : r ∈ ratios I W) :
    ∃ (m : I → Y) (hm : Spread m) (a : Y → ℕ),
      Valid T a ∧ r ≤ 1 + ∑ y, excess W hm a y := by
  obtain ⟨B, H, hH, hp, rfl⟩ := hr
  obtain ⟨m, hm, h⟩ := first_reduction W B H hH hp
  obtain ⟨a, ha, he⟩ := second_reduction W B m
  rw [shtarkov W hm ha] at he
  exact ⟨m, hm, a, ha, h.trans he⟩

/-! ## Equivalence with explicit child choices

Index k denotes the vertex of depth k+1. Its preferred child is represented
by its descendant set at the next depth. At and below a leaf there is only
one possible choice. Root preferences are irrelevant to every suffix.
-/

structure Routing (T : Tree Y) where
  next : Y → ℕ → Finset Y
  child : ∀ y k, ∃ x ∈ T.cell y (k+1), next y k = T.cell x (k+2)
  shared : ∀ y k x, x ∈ T.cell y (k+1) → next x k = next y k

def Follows (R : Routing T) (y : Y) (k : ℕ) : Prop :=
  ∀ j, k ≤ j → y ∈ R.next y j

lemma past_leaf (y : Y) {k : ℕ} (h : T.n y ≤ k) :
    T.cell y (k+1) = {y} := by
  apply Subset.antisymm
  · exact (T.leaf y) ▸ T.shrink y (Nat.succ_le_succ h)
  · exact singleton_subset_iff.mpr (T.own y _)

lemma follows_end (R : Routing T) (y : Y) : Follows R y (T.n y) := by
  intro j hj
  obtain ⟨x, hx, he⟩ := R.child y j
  rw [past_leaf y hj, mem_singleton] at hx
  rw [he, hx]
  exact T.own _ _

/-- The unique descendant obtained by following the preferred edges. -/
lemma unique_follower (R : Routing T) (y : Y) (k : ℕ) :
    ∃! x, x ∈ T.cell y (k+1) ∧ Follows R x k := by
  suffices aux : ∀ h j : ℕ, (∀ x, T.n x ≤ j+h) → ∀ v,
      ∃! x, x ∈ T.cell v (j+1) ∧ Follows R x j by
    exact aux (univ.sup T.n) k
      (fun x => (le_sup (f := T.n) (mem_univ x)).trans (Nat.le_add_left _ _)) y
  intro h
  induction h with
  | zero =>
    intro j bound v
    have hv : T.n v ≤ j := bound v
    rw [past_leaf v hv]
    refine ⟨v, ⟨mem_singleton_self _, fun l hl => follows_end R v l (hv.trans hl)⟩, ?_⟩
    exact fun x hx => mem_singleton.mp hx.1
  | succ h ih =>
    intro j bound v
    obtain ⟨u, hu, he⟩ := R.child v j
    have bound' (x : Y) : T.n x ≤ j+1+h := by
      have := bound x
      omega
    obtain ⟨w, ⟨hw, hf⟩, only⟩ := ih (j+1) bound' u
    have hwv : w ∈ T.cell v (j+1) := by
      rw [← T.agree v _ u hu]
      exact T.shrink u (Nat.le_succ _) hw
    refine ⟨w, ⟨hwv, ?_⟩, ?_⟩
    · intro l hl
      rcases hl.eq_or_lt with rfl | hlt
      · rw [R.shared v _ w hwv, he]
        exact hw
      · exact hf l hlt
    · intro x hx
      have hx' := hx.2 j le_rfl
      rw [R.shared v _ x hx.1, he] at hx'
      exact only x ⟨hx', fun l hl => hx.2 l ((Nat.le_succ _).trans hl)⟩

theorem routing_start (R : Routing T) :
    ∃ a, Valid T a ∧ ∀ y k, a y ≤ k ↔ Follows R y k := by
  classical
  have ex (y : Y) : ∃ k, Follows R y k := ⟨_, follows_end R y⟩
  let a := fun y => Nat.find (ex y)
  have hit (y : Y) (k : ℕ) : a y ≤ k ↔ Follows R y k :=
    ⟨fun hk j hj => Nat.find_spec (ex y) j (hk.trans hj), Nat.find_min' (ex y)⟩
  refine ⟨a, ⟨fun y => (hit _ _).mpr (follows_end R y), fun y k => ?_⟩, hit⟩
  simp only [hit]
  exact unique_follower R y k

theorem start_routing {a : Y → ℕ} (ha : Valid T a) :
    ∃ R : Routing T, ∀ y k, a y ≤ k ↔ Follows R y k := by
  choose w hw using fun y k => (ha.2 y k).exists
  have same (y : Y) (k : ℕ) (x : Y) (hx : x ∈ T.cell y (k+1)) : w x k = w y k := by
    have hx' := hw x k
    rw [T.agree y _ _ hx] at hx'
    exact (ha.2 y k).unique hx' (hw y k)
  let R : Routing T := {
    next := fun y k => T.cell (w y k) (k+2)
    child := fun y k => ⟨_, (hw y k).1, rfl⟩
    shared := fun y k x hx => congrArg (fun u => T.cell u (k+2)) (same y k x hx) }
  have hit (y : Y) (k : ℕ) (h : a y ≤ k) : Follows R y k := by
    intro j hj
    have eq : w y j = y :=
      (ha.2 y j).unique (hw y j) ⟨T.own _ _, h.trans hj⟩
    change y ∈ T.cell (w y j) (j+2)
    rw [eq]
    exact T.own _ _
  refine ⟨R, fun y k => ⟨hit y k, fun hf => ?_⟩⟩
  have h := hw y k
  have e : y = w y k := (unique_follower R y k).unique ⟨T.own _ _, hf⟩
    ⟨h.1, hit _ _ h.2⟩
  exact e.symm ▸ h.2

/-- Exact characterization of the depth vectors used in the finite maximum. -/
theorem valid_iff_routing (T : Tree Y) (a : Y → ℕ) :
    Valid T a ↔ ∃ R : Routing T, ∀ y k, a y ≤ k ↔ Follows R y k := by
  refine ⟨start_routing, ?_⟩
  rintro ⟨R, hit⟩
  obtain ⟨b, hb, hit'⟩ := routing_start R
  have he : a = b := by
    funext y
    exact le_antisymm ((hit _ _).mpr ((hit' _ _).mp le_rfl))
      ((hit' _ _).mpr ((hit _ _).mp le_rfl))
  exact he.symm ▸ hb

/-! ## The finite maximum and the real supremum -/

def discrete (I : Type*) [Fintype I] (W : Laws T Z) : Set ℝ :=
  {v | ∃ (m : I → Y) (hm : Spread m) (a : Y → ℕ),
    Valid T a ∧ v = ∑ y, excess W hm a y}

lemma discrete_finite : (discrete I W).Finite := by
  classical
  let Plans := {p : (I → Y) × ((y : Y) → Fin (T.n y + 1)) //
    Spread p.1 ∧ Valid T (fun y => (p.2 y).val)}
  let score := fun p : Plans => ∑ y, excess W p.property.1 (fun x => (p.val.2 x).val) y
  have hf : (Set.range score).Finite := Set.finite_range score
  apply hf.subset
  rintro v ⟨m, hm, a, ha, rfl⟩
  exact ⟨⟨(m, fun y => ⟨a y, Nat.lt_succ_of_le (ha.1 y)⟩), hm, ha⟩, rfl⟩

lemma spread_exists [Nontrivial I] [Nontrivial Y] : ∃ m : I → Y, Spread m := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
  refine ⟨fun k => if k = i then x else y, fun z => ?_⟩
  by_cases e : x = z
  · exact ⟨j, by simpa only [if_neg hij.symm, ← e] using hxy.symm⟩
  · exact ⟨i, by simpa only [if_pos rfl] using e⟩

lemma ratios_ne [Nontrivial I] [Nontrivial Y] : (ratios I W).Nonempty := by
  obtain ⟨m, hm⟩ := spread_exists (I := I) (Y := Y)
  let U : Base Y := tilt (fun _ => 0) zero_lt_one
  obtain ⟨hs, hc, _⟩ := realize_marks W U m hm
  exact ⟨_, U, direction U m, hs, hc.symm ▸ zero_lt_one, rfl⟩

/-- Equation (8). The finite side has a maximizer. The positive-base
side has the stated least upper bound, with no attainment claim. -/
theorem theorem2_depths [Nontrivial I] [Nontrivial Y] :
    ∃ v, IsGreatest (discrete I W) v ∧ IsLUB (ratios I W) (1 + v) ∧
      sSup (ratios I W) = 1 + v := by
  obtain ⟨r, hr⟩ := ratios_ne (I := I) W
  obtain ⟨m, hm, a, ha, _⟩ := sharp_upper W hr
  have nd : (discrete I W).Nonempty := ⟨_, m, hm, a, ha, rfl⟩
  let f := discrete_finite (I := I) W
  have hn : f.toFinset.Nonempty := by
    obtain ⟨v, hv⟩ := nd
    exact ⟨v, f.mem_toFinset.mpr hv⟩
  let v := f.toFinset.max' hn
  have hv : IsGreatest (discrete I W) v :=
    ⟨f.mem_toFinset.mp (max'_mem _ hn), fun t ht => le_max' _ t (f.mem_toFinset.mpr ht)⟩
  have lub : IsLUB (ratios I W) (1 + v) := by
    constructor
    · intro t ht
      obtain ⟨p, hp, b, hb, bound⟩ := sharp_upper W ht
      exact bound.trans (add_le_add_left (hv.2 ⟨p, hp, b, hb, rfl⟩) 1)
    · intro u hu
      obtain ⟨p, hp, b, hb, he⟩ := hv.1
      rw [he]
      exact sharp_lower W hp hb hu
  exact ⟨v, hv, lub, lub.csSup_eq (ratios_ne W)⟩

/-- The right-hand optimization over actual choices of preferred children. -/
def routed (I : Type*) [Fintype I] (W : Laws T Z) : Set ℝ :=
  {v | ∃ (m : I → Y) (hm : Spread m) (R : Routing T) (a : Y → ℕ),
    (∀ y k, a y ≤ k ↔ Follows R y k) ∧ v = ∑ y, excess W hm a y}

lemma routed_eq_discrete : routed I W = discrete I W := by
  ext v
  constructor
  · rintro ⟨m, hm, R, a, hit, hv⟩
    exact ⟨m, hm, a, (valid_iff_routing T a).mpr ⟨R, hit⟩, hv⟩
  · rintro ⟨m, hm, a, ha, hv⟩
    obtain ⟨R, hit⟩ := start_routing ha
    exact ⟨m, hm, R, a, hit, hv⟩

/-- Theorem 2 in terms of preferred children. The second supremum is a maximum. -/
theorem theorem2 [Nontrivial I] [Nontrivial Y] :
    (routed I W).Finite ∧ IsGreatest (routed I W) (sSup (routed I W)) ∧
    IsLUB (ratios I W) (1 + sSup (routed I W)) ∧
    sSup (ratios I W) = 1 + sSup (routed I W) := by
  obtain ⟨v, hv, lub, eq⟩ := theorem2_depths (I := I) W
  rw [routed_eq_discrete, hv.isLUB.csSup_eq ⟨v, hv.1⟩]
  exact ⟨discrete_finite W, hv, lub, eq⟩

#print axioms productLaws
#print axioms price_eq
#print axioms local_laws
#print axioms marked_segment
#print axioms constant_zero
#print axioms first_reduction
#print axioms second_reduction
#print axioms switch_identity
#print axioms shtarkov
#print axioms uniform_guess
#print axioms conditional_limit
#print axioms sharp_lower
#print axioms valid_iff_routing
#print axioms theorem2

end Switch
