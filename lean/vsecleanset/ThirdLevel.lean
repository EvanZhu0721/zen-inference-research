import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Equal capacities and the third comparison

A cube point is a function on an arbitrary finite type of bits. The centre
is arbitrary. All packing variables are real. The objective at index zero
is the bad set. At index k+1 it is the first strict drop at index k.
-/

noncomputable section
open Finset
open scoped Classical

namespace ThirdLevel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Cube (ι : Type) := ι → Bool
abbrev Weights (ι : Type) := Cube ι → ℝ
abbrev Table (ι : Type) := Cube ι → ℕ → ℝ

def flip (x : Cube ι) (i : ι) : Cube ι := Function.update x i (!x i)

@[simp] theorem flip_self (x : Cube ι) (i : ι) : flip x i i ≠ x i := by
  simp [flip]

theorem flip_other {i j : ι} (h : j ≠ i) (x : Cube ι) : flip x i j = x j :=
  by simp [flip, h]

theorem flip_ne (x : Cube ι) (i : ι) : flip x i ≠ x :=
  fun h => flip_self x i (congrFun h i)

theorem bool_changed {s t : Bool} (h : s ≠ t) : s = !t := by
  cases s <;> cases t <;> simp_all

def cuts (x : Cube ι) (i : ι) : Set (Cube ι) := {z | z i ≠ x i}

def part (T : Set (Cube ι)) (p : Weights ι) (z : Cube ι) : ℝ :=
  if z ∈ T then p z else 0

def mass (T : Set (Cube ι)) (p : Weights ι) : ℝ := ∑ z, part T p z

def unitAt (z : Cube ι) : Weights ι := fun w => if w = z then 1 else 0

structure Packing (x : Cube ι) (p : Weights ι) : Prop where
  nonneg : ∀ z, 0 ≤ p z
  center : p x = 0
  cap : ∀ i, mass (cuts x i) p ≤ 1

def target (B : Set (Cube ι)) (c : Table ι) (x : Cube ι) : ℕ → Set (Cube ι)
  | 0 => B
  | k + 1 => {z | z ∉ B ∧ (∀ j, j < k → c z j = c x j) ∧ c z k < c x k}

structure Face (B : Set (Cube ι)) (c : Table ι) (x : Cube ι)
    (k : ℕ) (p : Weights ι) extends Packing x p : Prop where
  tight : ∀ j, j < k → mass (target B c x j) p = c x j

/-- Attainment of the joint face and an upper bound on each preceding face
are the two directions of the successive maximum definition. -/
structure Prices (B : Set (Cube ι)) (c : Table ι) (d : ℕ) : Prop where
  attain : ∀ x, x ∉ B → ∃ p, Face B c x d p
  bound : ∀ x, x ∉ B → ∀ j, j < d → ∀ p, Face B c x j p →
    mass (target B c x j) p ≤ c x j

variable {B T : Set (Cube ι)} {c : Table ι} {x y z : Cube ι} {p q : Weights ι}
    {d : ℕ} {a b u i : ι}

theorem mass_add (T : Set (Cube ι)) (p q : Weights ι) :
    mass T (p + q) = mass T p + mass T q := by
  simp only [mass, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by by_cases h : z ∈ T <;> simp [part, h]

theorem mass_smul (T : Set (Cube ι)) (t : ℝ) (p : Weights ι) :
    mass T (t • p) = t * mass T p := by
  simp only [mass, mul_sum]
  exact sum_congr rfl fun z _ => by by_cases h : z ∈ T <;> simp [part, h]

theorem mass_unit (T : Set (Cube ι)) (z : Cube ι) :
    mass T (unitAt z) = if z ∈ T then 1 else 0 := by
  unfold mass
  rw [sum_eq_single z]
  · simp [part, unitAt]
  · intro w _ hw
    simp [part, unitAt, hw]
  · simp

theorem part_nonneg (hp : ∀ z, 0 ≤ p z) (T : Set (Cube ι)) (z : Cube ι) :
    0 ≤ part T p z := by
  unfold part
  split <;> simp [hp]

theorem mass_nonneg (hp : ∀ z, 0 ≤ p z) (T : Set (Cube ι)) :
    0 ≤ mass T p := sum_nonneg fun z _ => part_nonneg hp T z

theorem le_mass (hp : ∀ z, 0 ≤ p z) (hz : z ∈ T) : p z ≤ mass T p := by
  have h := single_le_sum (f := part T p) (fun w _ => part_nonneg hp T w) (mem_univ z)
  simpa [part, hz, mass] using h

theorem two_le_mass (hp : ∀ z, 0 ≤ p z) (hy : y ∈ T) (hz : z ∈ T) (hne : y ≠ z) :
    p y + p z ≤ mass T p := by
  have h := sum_le_sum_of_subset_of_nonneg (f := part T p)
    (subset_univ ({y, z} : Finset (Cube ι))) (fun w _ _ => part_nonneg hp T w)
  simpa [mass, sum_pair hne, part, hy, hz, hne] using h

theorem unit_nonneg (z w : Cube ι) : 0 ≤ unitAt z w := by
  unfold unitAt
  split <;> simp

theorem Packing.single (hx : z ≠ x) : Packing x (unitAt z) := by
  refine ⟨unit_nonneg _, by simp [unitAt, Ne.symm hx], fun i => ?_⟩
  rw [mass_unit]
  split <;> simp

theorem Packing.insert (hp : Packing x p) (hne : z ≠ x)
    (hfree : ∀ i, z i ≠ x i → mass (cuts x i) p = 0) :
    Packing x (p + unitAt z) := by
  refine ⟨fun w => add_nonneg (hp.nonneg w) (unit_nonneg _ _),
    by simp [hp.center, unitAt, Ne.symm hne], fun i => ?_⟩
  rw [mass_add, mass_unit]
  by_cases h : z i = x i
  · simpa [cuts, h] using hp.cap i
  · simp [cuts, h, show mass {w | w i ≠ x i} p = 0 from hfree i h]

theorem Prices.primary (P : Prices B c d) (hd : 0 < d) (hx : x ∉ B) (hp : Packing x p) :
    mass B p ≤ c x 0 := P.bound x hx 0 hd p ⟨hp, fun j hj => by omega⟩

theorem Prices.secondary (P : Prices B c d) (hd : 1 < d) (hx : x ∉ B)
    (hp : Packing x p) (h : mass B p = c x 0) :
    mass (target B c x 1) p ≤ c x 1 := by
  apply P.bound x hx 1 hd p
  refine ⟨hp, fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  exact h

/-! ## The two restrictions on bad points -/

def Apart (x y z : Cube ι) : Prop := ∀ i, z i ≠ x i → y i = x i

theorem Packing.pair (hy : y ≠ x) (hz : z ≠ x) (h : Apart x y z) :
    Packing x (unitAt y + unitAt z) := by
  apply (Packing.single hy).insert hz
  intro i hi
  simp [mass_unit, cuts, h i hi]

theorem two_units (P : Prices B c d) (hd : 0 < d) (hx : x ∉ B)
    (hy : y ∈ B) (hz : z ∈ B) (h : Apart x y z) : 2 ≤ c x 0 := by
  have ny : y ≠ x := fun e => hx (e ▸ hy)
  have nz : z ≠ x := fun e => hx (e ▸ hz)
  have H := P.primary hd hx (Packing.pair ny nz h)
  rw [mass_add, mass_unit, mass_unit, if_pos hy, if_pos hz] at H
  linarith

theorem apart_flips (x : Cube ι) (hab : a ≠ b) : Apart x (flip x a) (flip x b) := by
  intro i hi
  have h : i = b := by
    by_contra hn
    exact hi (flip_other hn x)
  subst i
  exact flip_other hab.symm x

theorem Packing.triple (hab : a ≠ b) (nz : z ≠ x) (za : z a = x a) (zb : z b = x b) :
    Packing x (unitAt (flip x a) + unitAt (flip x b) + unitAt z) := by
  have pair := Packing.pair (flip_ne x a) (flip_ne x b) (apart_flips x hab)
  apply pair.insert nz
  intro i hi
  have ia : i ≠ a := fun e => hi (e ▸ za)
  have ib : i ≠ b := fun e => hi (e ▸ zb)
  simp [mass_add, mass_unit, cuts, flip_other ia x, flip_other ib x]

/-- A third disjoint bad block would cost three units at the centre. -/
theorem bad_hits (P : Prices B c d) (hd : 0 < d) (hx : x ∉ B)
    (h0 : c x 0 = 2) (hab : a ≠ b) (ha : flip x a ∈ B) (hb : flip x b ∈ B)
    (hz : z ∈ B) : z a ≠ x a ∨ z b ≠ x b := by
  by_contra! h
  have nz : z ≠ x := fun e => hx (e ▸ hz)
  have H := P.primary hd hx (Packing.triple hab nz h.1 h.2)
  simp only [mass_add, mass_unit, if_pos ha, if_pos hb, if_pos hz] at H
  linarith

/-- Apply this once to each bad singleton. Booleanity is used to identify
the changed value of bit u with the value at the cheaper neighbour. -/
theorem bad_forced (P : Prices B c d) (hd : 0 < d) (ha : flip x a ∈ B)
    (hu : flip x u ∉ B) (hcheap : c (flip x u) 0 < 2)
    (hz : z ∈ B) (hzu : z u ≠ x u) : z a ≠ x a := by
  intro e
  have h : Apart (flip x u) (flip x a) z := by
    intro i hi
    have iu : i ≠ u := by
      rintro rfl
      apply hi
      simp only [flip, Function.update_same]
      exact bool_changed hzu
    have ia : i ≠ a := by
      intro h
      apply hi
      rw [flip_other iu x, h, e]
    rw [flip_other ia x, flip_other iu x]
  exact (not_lt_of_ge (two_units P hd hu ha hz h)) hcheap

/-- Local combinatorial information forced by the two primary singletons
and the cheaper singleton. No constraints on the remaining coordinates. -/
structure Pattern (B : Set (Cube ι)) (x : Cube ι) (a b u : ι) : Prop where
  au : a ≠ u
  bu : b ≠ u
  hits : ∀ z ∈ B, z a ≠ x a ∨ z b ≠ x b
  both : ∀ z ∈ B, z u ≠ x u → z a ≠ x a ∧ z b ≠ x b

theorem forced_pattern (P : Prices B c d) (hd : 0 < d) (hx : x ∉ B)
    (h0 : c x 0 = 2) (hab : a ≠ b) (ha : flip x a ∈ B) (hb : flip x b ∈ B)
    (hu : flip x u ∉ B) (hcheap : c (flip x u) 0 < 2) : Pattern B x a b u :=
  ⟨fun e => hu (e ▸ ha), fun e => hu (e ▸ hb),
   fun _ hz => bad_hits P hd hx h0 hab ha hb hz,
   fun _ hz h => ⟨bad_forced P hd ha hu hcheap hz h, bad_forced P hd hb hu hcheap hz h⟩⟩

theorem Pattern.good (H : Pattern B x a b u) (ya : y a = x a) (yb : y b = x b) :
    y ∉ B := fun h => (H.hits y h).elim (· ya) (· yb)

theorem Pattern.neighbour (H : Pattern B x a b u) (ya : y a = x a) (yb : y b = x b) :
    flip y u ∉ B := H.good ((flip_other H.au y).trans ya) ((flip_other H.bu y).trans yb)

/-! ## Two fractional covers and the separation -/

/-- The three half-weights at the flipped point, in doubled units. -/
theorem Pattern.half_cover (H : Pattern B x a b u) (ya : y a = x a) (yb : y b = x b)
    (yu : y u = x u) (hp : Packing (flip y u) p) : mass B p ≤ 3 / 2 := by
  let w := flip y u
  have wa : w a = x a := (flip_other H.au y).trans ya
  have wb : w b = x b := (flip_other H.bu y).trans yb
  have wu : w u ≠ x u := yu ▸ flip_self y u
  have h : 2 * mass B p ≤ mass (cuts w a) p + mass (cuts w b) p + mass (cuts w u) p := by
    simp only [mass, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have na := part_nonneg hp.nonneg (cuts w a) z
    have nb := part_nonneg hp.nonneg (cuts w b) z
    have nu := part_nonneg hp.nonneg (cuts w u) z
    by_cases hz : z ∈ B
    · rw [show part B p z = p z by simp [part, hz]]
      by_cases zu : z u = x u
      · have du : z ∈ cuts w u := fun e => wu (e.symm.trans zu)
        rw [show part (cuts w u) p z = p z by simp [part, du]]
        rcases H.hits z hz with ha | hb
        · have da : z ∈ cuts w a := fun e => ha (e.trans wa)
          rw [show part (cuts w a) p z = p z by simp [part, da]]
          linarith
        · have db : z ∈ cuts w b := fun e => hb (e.trans wb)
          rw [show part (cuts w b) p z = p z by simp [part, db]]
          linarith
      · obtain ⟨ha, hb⟩ := H.both z hz zu
        have da : z ∈ cuts w a := fun e => ha (e.trans wa)
        have db : z ∈ cuts w b := fun e => hb (e.trans wb)
        simp only [part, if_pos da, if_pos db] at *
        linarith
    · rw [show part B p z = 0 by simp [part, hz]]
      linarith
  have ha : mass (cuts w a) p ≤ 1 := hp.cap a
  have hb : mass (cuts w b) p ≤ 1 := hp.cap b
  have hu : mass (cuts w u) p ≤ 1 := hp.cap u
  linarith

theorem Packing.trim (hp : Packing x p) (B : Set (Cube ι)) : Packing x (part B p) := by
  refine ⟨part_nonneg hp.nonneg B, by simp [part, hp.center], fun i => ?_⟩
  apply le_trans _ (hp.cap i)
  apply sum_le_sum
  intro z _
  by_cases h : z ∈ B
  · simp [part, h]
  · simpa [part, h] using part_nonneg hp.nonneg (cuts x i) z

theorem mass_trim (B : Set (Cube ι)) (p : Weights ι) : mass B (part B p) = mass B p := by
  apply sum_congr rfl
  intro z _
  by_cases h : z ∈ B <;> simp [part, h]

/-- Each bad column pays for itself on a,b. Those using u pay twice.
The extra load counts only bad columns, even if other weights are present. -/
theorem Pattern.charge (H : Pattern B x a b u) (ya : y a = x a) (yb : y b = x b)
    (yu : y u = x u) (hp : Packing y p) :
    mass B p + mass (cuts y u) (part B p) ≤ 2 := by
  have h : mass B p + mass (cuts y u) (part B p) ≤ mass (cuts y a) p + mass (cuts y b) p := by
    simp only [mass, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have nz := hp.nonneg z
    by_cases hz : z ∈ B
    · by_cases zu : z u = x u
      · rcases H.hits z hz with ha | hb
        · simp [part, cuts, hz, ya, yb, yu, zu, ha]
          split <;> simp [nz]
        · simp [part, cuts, hz, ya, yb, yu, zu, hb]
          split <;> simp [nz]
      · obtain ⟨ha, hb⟩ := H.both z hz zu
        simp [part, cuts, hz, ya, yb, yu, zu, ha, hb]
    · have hn := add_nonneg (part_nonneg hp.nonneg (cuts y a) z)
        (part_nonneg hp.nonneg (cuts y b) z)
      simpa [part, hz] using hn
  linarith [hp.cap a, hp.cap b]

theorem Pattern.free (H : Pattern B x a b u) (ya : y a = x a) (yb : y b = x b)
    (yu : y u = x u) (hp : Packing y p) (h : mass B p = 2) :
    mass (cuts y u) (part B p) = 0 := by
  have hn := mass_nonneg (hp.trim B).nonneg (cuts y u)
  linarith [H.charge ya yb yu hp]

/-- Every tied point in the slice can add the cheaper singleton while
retaining the full primary optimum. -/
theorem separation (P : Prices B c d) (hd : 2 ≤ d) (H : Pattern B x a b u)
    (ya : y a = x a) (yb : y b = x b) (yu : y u = x u) (h0 : c y 0 = 2) :
    1 ≤ c y 1 := by
  have gy := H.good ya yb
  have gw := H.neighbour ya yb
  obtain ⟨q, hq⟩ := P.attain _ gw
  have hw : mass B q = c (flip y u) 0 := hq.tight 0 (by omega)
  have cheap : c (flip y u) 0 < c y 0 := by
    linarith [H.half_cover ya yb yu hq.toPacking]
  obtain ⟨p, hp⟩ := P.attain _ gy
  have h : mass B p = c y 0 := hp.tight 0 (by omega)
  have free := H.free ya yb yu hp.toPacking (h.trans h0)
  have pk : Packing y (part B p + unitAt (flip y u)) := by
    apply (hp.toPacking.trim B).insert (flip_ne y u)
    intro i hi
    have e : i = u := by
      by_contra ne
      exact hi (flip_other ne y)
    exact e ▸ free
  have hm : mass B (part B p + unitAt (flip y u)) = c y 0 := by
    rw [mass_add, mass_trim, mass_unit, if_neg gw, add_zero, h]
  have hit : flip y u ∈ target B c y 1 :=
    ⟨gw, fun j hj => (Nat.not_lt_zero j hj).elim, cheap⟩
  have bound := P.secondary hd gy pk hm
  rw [mass_add, mass_unit, if_pos hit] at bound
  exact le_trans (le_add_of_nonneg_left (mass_nonneg (hp.toPacking.trim B).nonneg _)) bound

theorem no_third_target (P : Prices B c d) (hd : 2 ≤ d) (hx : x ∉ B)
    (h0 : c x 0 = 2) (h1 : c x 1 = 1) (hab : a ≠ b)
    (ha : flip x a ∈ B) (hb : flip x b ∈ B) (hu : flip x u ∈ target B c x 1)
    (ya : y a = x a) (yb : y b = x b) (yu : y u = x u) :
    y ∉ target B c x 2 := by
  rintro ⟨_, tie, drop⟩
  have H := forced_pattern P (by omega) hx h0 hab ha hb hu.1 (hu.2.2.trans_eq h0)
  have lower := separation P hd H ya yb yu ((tie 0 Nat.zero_lt_one).trans h0)
  exact (not_lt_of_ge lower) (drop.trans_eq h1)

/-! ## From positive third mass to an actual witness -/

def supp (p : Weights ι) : Finset (Cube ι) := univ.filter (fun z => p z ≠ 0)

@[simp] theorem mem_supp : z ∈ supp p ↔ p z ≠ 0 := by simp [supp]

theorem mass_pos_witness (h : 0 < mass T p) : ∃ z ∈ supp p, z ∈ T := by
  by_contra no
  have e : mass T p = 0 := by
    apply sum_eq_zero
    intro z _
    by_cases hz : z ∈ T
    · have he : p z = 0 := by
        by_contra hn
        exact no ⟨z, mem_supp.mpr hn, hz⟩
      simp [part, he]
    · simp [part, hz]
  exact (ne_of_gt h) e

theorem Packing.atMost (hp : Packing x p) (z : Cube ι) : p z ≤ 1 := by
  by_cases h : z = x
  · simp [h, hp.center]
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ x i := by
    by_contra! all
    exact h (funext all)
  exact (le_mass hp.nonneg (show z ∈ cuts x i from hi)).trans (hp.cap i)

theorem Packing.avoid (hp : Packing x p) (hy : y ∈ supp p) (hne : y ≠ z)
    (full : p z = 1) (hi : z i ≠ x i) : y i = x i := by
  by_contra ne
  have h := two_le_mass hp.nonneg (show y ∈ cuts x i from ne) hi hne
  have hpos := lt_of_le_of_ne (hp.nonneg y) (mem_supp.mp hy).symm
  linarith [hp.cap i]

theorem target_unique {j k : ℕ} (hj : z ∈ target B c x j) (hk : z ∈ target B c x k) :
    j = k := by
  cases j with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact (hk.1 hj).elim
  | succ j =>
    cases k with
    | zero => exact (hj.1 hk).elim
    | succ k =>
      rcases lt_trichotomy j k with h | h | h
      · exact (ne_of_lt hj.2.2 (hk.2.1 j h)).elim
      · rw [h]
      · exact (ne_of_lt hk.2.2 (hj.2.1 k h)).elim

theorem different {j k : ℕ} (hy : y ∈ target B c x j) (hz : z ∈ target B c x k)
    (hne : j ≠ k) : y ≠ z := by
  rintro rfl
  exact hne (target_unique hy hz)

/-- Impossibility on the *same* packing. A different primary or secondary
optimizer may have different saturated coordinates. -/
theorem third_obstruction (P : Prices B c d) (hd : 3 ≤ d) (hx : x ∉ B)
    (hp : Face B c x d p) (h0 : c x 0 = 2) (h1 : c x 1 = 1)
    (hab : a ≠ b) (ha : flip x a ∈ B) (hb : flip x b ∈ B)
    (hu : flip x u ∈ target B c x 1)
    (pa : p (flip x a) = 1) (pb : p (flip x b) = 1) (pu : p (flip x u) = 1) :
    c x 2 ≤ 0 := by
  rw [← hp.tight 2 (by omega)]
  by_contra! pos
  obtain ⟨w, hw, hit⟩ := mass_pos_witness pos
  have wa := hp.toPacking.avoid hw (different hit (show flip x a ∈ target B c x 0 from ha) (by decide))
    pa (flip_self x a)
  have wb := hp.toPacking.avoid hw (different hit (show flip x b ∈ target B c x 0 from hb) (by decide))
    pb (flip_self x b)
  have wu := hp.toPacking.avoid hw (different hit hu (by decide)) pu (flip_self x u)
  exact no_third_target P (by omega) hx h0 h1 hab ha hb hu wa wb wu hit

/-! ## Sparsity of a joint optimizer

Instead of invoking a polytope vertex theorem, minimize the cardinality of
the support. A dependence of the positive columns gives two perturbations,
one of which removes a point. Both must stay on all earlier faces.
-/

def extend (s : Finset (Cube ι)) (v : s → ℝ) : Weights ι :=
  fun z => if h : z ∈ s then v ⟨z, h⟩ else 0

def incidence (x : Cube ι) (s : Finset (Cube ι)) : (s → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := mass (cuts x i) (extend s v)
  map_add' v w := by
    have e : extend s (v + w) = extend s v + extend s w := by
      funext z
      by_cases h : z ∈ s <;> simp [extend, h]
    funext i
    exact (congrArg (mass (cuts x i)) e).trans (mass_add _ _ _)
  map_smul' t v := by
    have e : extend s (t • v) = t • extend s v := by
      funext z
      by_cases h : z ∈ s <;> simp [extend, h]
    funext i
    exact (congrArg (mass (cuts x i)) e).trans (mass_smul _ _ _)

/-- Endpoints of a feasible segment whose midpoint is jointly optimal. -/
theorem Prices.endpoints {r : Weights ι} (P : Prices B c d) (hx : x ∉ B)
    (hp : Face B c x d p) (hq : Packing x q) (hr : Packing x r) (mid : q + r = p + p) :
    Face B c x d q ∧ Face B c x d r := by
  suffices H : ∀ k, k ≤ d → Face B c x k q ∧ Face B c x k r from H d le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨⟨hq, fun j hj => by omega⟩, ⟨hr, fun j hj => by omega⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨fq, fr⟩ := ih (by omega)
    have a := P.bound x hx k hk q fq
    have b := P.bound x hx k hk r fr
    have eq := congrArg (mass (target B c x k)) mid
    rw [mass_add, mass_add, hp.tight k hk] at eq
    constructor
    · refine ⟨hq, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact fq.tight _ lt
      · linarith
    · refine ⟨hr, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact fr.tight _ lt
      · linarith

/-- The first boundary encountered in either direction along a signed
vector supported on positive weights. -/
theorem boundary (hp : ∀ z, 0 ≤ p z) (sub : supp q ⊆ supp p) (ne : (supp q).Nonempty) :
    ∃ t : ℝ, (∀ z, |t * q z| ≤ p z) ∧ ∃ y ∈ supp p, |t * q y| = p y := by
  obtain ⟨y, hy, min⟩ := exists_min_image (supp q) (fun z => p z / |q z|) ne
  let t := p y / |q y|
  have tn : 0 ≤ t := div_nonneg (hp y) (abs_nonneg _)
  refine ⟨t, fun z => ?_, y, sub hy, ?_⟩
  · rw [abs_mul, abs_of_nonneg tn]
    by_cases h : q z = 0
    · simpa [h] using hp z
    exact (le_div_iff (abs_pos.mpr h)).mp (min z (mem_supp.mpr h))
  · rw [abs_mul, abs_of_nonneg tn]
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr (mem_supp.mp hy))

theorem smaller_support {r : Weights ι} (sub : supp q ⊆ supp p) (t : ℝ)
    (eq : r = p + t • q) (hy : y ∈ supp p) (zero : r y = 0) :
    (supp r).card < (supp p).card := by
  have incl : supp r ⊆ supp p := by
    intro z hz
    by_contra hn
    have hq : z ∉ supp q := fun h => hn (sub h)
    simp only [mem_supp, not_not] at hn hq
    exact (mem_supp.mp hz) (by simp [eq, hn, hq])
  exact card_lt_card ((ssubset_iff_of_subset incl).mpr ⟨y, hy, by simp [zero]⟩)

theorem perturb (hp : Packing x p) (sub : supp q ⊆ supp p)
    (kernel : ∀ i, mass (cuts x i) q = 0) {t : ℝ} (small : ∀ z, |t * q z| ≤ p z) :
    Packing x (p + t • q) := by
  have hqx : q x = 0 := by
    by_contra h
    exact mem_supp.mp (sub (mem_supp.mpr h)) hp.center
  refine ⟨fun z => ?_, by simp [hp.center, hqx], fun i => ?_⟩
  · change 0 ≤ p z + t * q z
    linarith [(abs_le.mp (small z)).1]
  · simpa [mass_add, mass_smul, kernel] using hp.cap i

theorem independent_of_minimal (P : Prices B c d) (hx : x ∉ B) (hp : Face B c x d p)
    (minimal : ∀ r, Face B c x d r → (supp p).card ≤ (supp r).card) :
    Function.Injective (incidence x (supp p)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hne
  let w := extend (supp p) v
  have sub : supp w ⊆ supp p := by
    intro z hz
    by_contra h
    exact mem_supp.mp hz (by simp [w, extend, h])
  have ne : (supp w).Nonempty := by
    by_contra h
    apply hne
    funext z
    have eq : w z = 0 := by
      by_contra e
      exact h ⟨z, mem_supp.mpr e⟩
    simpa [w, extend, z.property] using eq
  have kernel : ∀ i, mass (cuts x i) w = 0 := fun i => congrFun hv i
  obtain ⟨t, small, y, hy, eq⟩ := boundary hp.nonneg sub ne
  have plus := perturb hp.toPacking sub kernel small
  have minus := perturb hp.toPacking sub kernel (t := -t) (by simpa using small)
  have mid : (p + t • w) + (p + (-t) • w) = p + p := by
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
    linarith
  obtain ⟨fp, fm⟩ := P.endpoints hx hp plus minus mid
  rcases le_total 0 (t * w y) with ht | ht
  · rw [abs_of_nonneg ht] at eq
    have zero : (p + (-t) • w) y = 0 := by simp [neg_mul, eq]
    exact (Nat.not_lt_of_ge (minimal _ fm)) (smaller_support sub (-t) rfl hy zero)
  · rw [abs_of_nonpos ht] at eq
    have zero : (p + t • w) y = 0 := by
      change p y + t * w y = 0
      linarith
    exact (Nat.not_lt_of_ge (minimal _ fp)) (smaller_support sub t rfl hy zero)

theorem sparse_optimizer (P : Prices B c d) (hx : x ∉ B) :
    ∃ p, Face B c x d p ∧ Function.Injective (incidence x (supp p)) ∧
      (supp p).card ≤ Fintype.card ι := by
  have ex : ∃ n : ℕ, ∃ p, Face B c x d p ∧ (supp p).card = n := by
    obtain ⟨p, hp⟩ := P.attain x hx
    exact ⟨_, p, hp, rfl⟩
  obtain ⟨p, hp, size⟩ := Nat.find_spec ex
  have inj := independent_of_minimal P hx hp (fun r hr => by
    rw [size]
    exact Nat.find_min' ex ⟨r, hr, rfl⟩)
  refine ⟨p, hp, inj, ?_⟩
  simpa only [FiniteDimensional.finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

/-! ## Counting the occupied columns -/

theorem price_gt_one (P : Prices B c d) (hd : 2 ≤ d)
    (hp : Face B c x d p) (h0 : 0 < c x 0) (h1 : 0 < c x 1) :
    1 < c x 0 := by
  rw [← hp.tight 0 (by omega)] at h0
  rw [← hp.tight 1 (by omega)] at h1
  obtain ⟨z, _, hz⟩ := mass_pos_witness h0
  obtain ⟨y, _, hy⟩ := mass_pos_witness h1
  have bad : z ∈ B := hz
  have good : y ∉ B := hy.1
  have ne : z ≠ y := fun e => good (e ▸ bad)
  have h := P.primary (by omega) good (Packing.single ne)
  rw [mass_unit, if_pos bad] at h
  exact lt_of_le_of_lt h hy.2.2

theorem mass_eq_one_entry (hy : y ∈ T) (only : ∀ z ∈ supp p, z ∈ T → z = y) :
    mass T p = p y := by
  unfold mass
  rw [sum_eq_single y]
  · simp [part, hy]
  · intro z _ ne
    by_cases hz : z ∈ T
    · have zero : p z = 0 := by
        by_contra hn
        exact ne (only z (mem_supp.mpr hn) hz)
      simp [part, zero]
    · simp [part, hz]
  · simp

theorem mass_eq_two_entries (hy : y ∈ T) (hz : z ∈ T) (hne : y ≠ z)
    (only : ∀ w ∈ supp p, w ∈ T → w = y ∨ w = z) : mass T p = p y + p z := by
  have eq : ∑ w ∈ ({y, z} : Finset (Cube ι)), part T p w = mass T p := by
    apply sum_subset (subset_univ _)
    intro w _ outside
    by_cases hit : w ∈ T
    · have zero : p w = 0 := by
        by_contra hn
        exact outside (by simpa using only w (mem_supp.mpr hn) hit)
      simp [part, zero]
    · simp [part, hit]
  rw [← eq, sum_pair hne]
  simp [part, hy, hz]

/-- Pick one point per positive objective and one extra primary point.
The option type indexes precisely those d+1 distinct points. -/
theorem index_columns (hd : 2 ≤ d) (hp : Face B c x d p)
    (pos : ∀ j, j < d → 0 < c x j) (h0 : 1 < c x 0) :
    ∃ f : Option (Fin d) → supp p, Function.Injective f ∧ (f none).val ∈ B ∧
      ∀ j : Fin d, (f (some j)).val ∈ target B c x j.val := by
  have hits : ∀ j : Fin d, ∃ w : supp p, w.val ∈ target B c x j.val := by
    intro j
    obtain ⟨w, hw, hit⟩ := mass_pos_witness
      (show 0 < mass (target B c x j.val) p by rw [hp.tight _ j.isLt]; exact pos _ j.isLt)
    exact ⟨⟨w, hw⟩, hit⟩
  choose t ht using hits
  let j0 : Fin d := ⟨0, by omega⟩
  have first : (t j0).val ∈ B := ht j0
  have extra : ∃ w : supp p, w.val ∈ B ∧ w.val ≠ (t j0).val := by
    by_contra! same
    have eq : mass B p = p (t j0).val :=
      mass_eq_one_entry first (fun z hz hit => same ⟨z, hz⟩ hit)
    have main : mass B p = c x 0 := hp.tight 0 (by omega)
    linarith [hp.toPacking.atMost (t j0).val]
  obtain ⟨w, bad, ne⟩ := extra
  have nw : ∀ j, w ≠ t j := by
    intro j eq
    have hit : (t j).val ∈ target B c x 0 := by rw [← eq]; exact bad
    have jz : j = j0 := Fin.ext (target_unique (ht j) hit)
    exact ne (congrArg Subtype.val (eq.trans (congrArg t jz)))
  let f : Option (Fin d) → supp p := fun k => k.elim w t
  refine ⟨f, ?_, bad, ht⟩
  intro i j eq
  cases i <;> cases j
  · rfl
  · exact ((nw _) eq).elim
  · exact ((nw _) eq.symm).elim
  · rename_i i j
    change t i = t j at eq
    have hit := ht i
    rw [eq] at hit
    exact congrArg some (Fin.ext (target_unique hit (ht j)))

theorem column_count (hd : 2 ≤ d) (hp : Face B c x d p)
    (pos : ∀ j, j < d → 0 < c x j) (h0 : 1 < c x 0) :
    d + 1 ≤ (supp p).card := by
  obtain ⟨_, inj, _⟩ := index_columns hd hp pos h0
  simpa only [Fintype.card_coe, Fintype.card_option, Fintype.card_fin] using
    Fintype.card_le_of_injective _ inj

/-- At equality, no other primary or secondary weights are available. -/
theorem rigid_count (hd : 2 ≤ d) (hp : Face B c x d p)
    (pos : ∀ j, j < d → 0 < c x j) (h0 : 1 < c x 0) (size : (supp p).card = d + 1) :
    ∃ y z w, y ∈ B ∧ z ∈ B ∧ y ≠ z ∧ w ∈ target B c x 1 ∧
      p y + p z = c x 0 ∧ p w = c x 1 := by
  obtain ⟨f, inj, bad, hit⟩ := index_columns hd hp pos h0
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by rw [Fintype.card_coe, Fintype.card_option, Fintype.card_fin, size]⟩).2
  let j0 : Fin d := ⟨0, by omega⟩
  let j1 : Fin d := ⟨1, by omega⟩
  have first : (f (some j0)).val ∈ B := hit j0
  have ne : (f none).val ≠ (f (some j0)).val := by
    intro e
    have := inj (Subtype.ext e)
    contradiction
  refine ⟨_, _, _, bad, first, ne, hit j1, ?_, ?_⟩
  · have eq : mass B p = c x 0 := hp.tight 0 (by omega)
    rw [← eq]
    symm
    apply mass_eq_two_entries bad first ne
    intro z hz bz
    obtain ⟨k, e⟩ := onto ⟨z, hz⟩
    cases k with
    | none => exact Or.inl (congrArg Subtype.val e.symm)
    | some j =>
      have h := hit j
      rw [e] at h
      have jz : j = j0 := Fin.ext (target_unique h (show z ∈ target B c x 0 from bz))
      rw [jz] at e
      exact Or.inr (congrArg Subtype.val e.symm)
  · rw [← hp.tight 1 (by omega)]
    symm
    apply mass_eq_one_entry (hit j1)
    intro z hz bz
    obtain ⟨k, e⟩ := onto ⟨z, hz⟩
    cases k with
    | none =>
      rw [e] at bad
      exact (bz.1 bad).elim
    | some j =>
      have h := hit j
      rw [e] at h
      have jo : j = j1 := Fin.ext (target_unique h bz)
      rw [jo] at e
      exact congrArg Subtype.val e.symm

/-! ## Rigidity when the incidence map is square -/

/-- A unit column owns every coordinate it changes. Two such coordinates
would give identical rows of the incidence map on this support. -/
theorem full_singleton (hp : Packing x p) (onto : Function.Surjective (incidence x (supp p)))
    (hy : p y = 1) : ∃ i, y = flip x i := by
  have unshared : ∀ i, y i ≠ x i → ∀ v : (supp p) → ℝ,
      incidence x (supp p) v i = extend (supp p) v y := by
    intro i hi v
    apply mass_eq_one_entry (show y ∈ cuts x i from hi)
    intro z hz cut
    have mem : z ∈ supp p := by
      by_contra h
      exact mem_supp.mp hz (by simp [extend, h])
    by_contra ne
    exact cut (hp.avoid mem ne hy hi)
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
    by_contra! eq
    have e := funext eq
    rw [e, hp.center] at hy
    exact zero_ne_one hy
  refine ⟨i, ?_⟩
  funext j
  by_cases same : j = i
  · subst j
    simp only [flip, Function.update_same]
    exact bool_changed hi
  rw [flip_other same x]
  by_contra hj
  obtain ⟨v, hv⟩ := onto (fun k => if k = i then 1 else 0)
  have eq := (unshared i hi v).trans (unshared j hj v).symm
  rw [hv] at eq
  simp [same] at eq

theorem primary_full (P : Prices B c d) (hd : 0 < d) (hx : x ∉ B)
    (hp : Packing x p) (high : 1 < c x 0)
    (hy : y ∈ B) (hz : z ∈ B) (ne : y ≠ z) (eq : p y + p z = c x 0) :
    c x 0 = 2 ∧ p y = 1 ∧ p z = 1 := by
  have apart : Apart x y z := by
    intro i hi
    by_contra h
    have bound := two_le_mass hp.nonneg (show y ∈ cuts x i from h) hi ne
    linarith [hp.cap i]
  have h := two_units P hd hx hy hz apart
  have ly := hp.atMost y
  have lz := hp.atMost z
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Discard later objectives and refill the unique secondary column. -/
theorem secondary_full {w : Cube ι} (P : Prices B c d) (hd : 2 ≤ d) (hx : x ∉ B)
    (hp : Packing x p) (h0 : c x 0 = 2) (hab : a ≠ b)
    (ha : flip x a ∈ B) (hb : flip x b ∈ B) (hw : w ∈ target B c x 1)
    (pa : p (flip x a) = 1) (pb : p (flip x b) = 1) (pos : 0 < c x 1)
    (eq : p w = c x 1) : c x 1 = 1 ∧ p w = 1 := by
  have mem : w ∈ supp p := mem_supp.mpr (ne_of_gt (pos.trans_eq eq.symm))
  have wa := hp.avoid mem (show w ≠ flip x a from fun e => hw.1 (e ▸ ha)) pa (flip_self x a)
  have wb := hp.avoid mem (show w ≠ flip x b from fun e => hw.1 (e ▸ hb)) pb (flip_self x b)
  have ne : w ≠ x := by
    intro e
    rw [e, hp.center] at eq
    exact (ne_of_lt pos) eq
  let q := unitAt (flip x a) + unitAt (flip x b)
  have pair : Packing x q := Packing.pair (flip_ne x a) (flip_ne x b) (apart_flips x hab)
  have pk : Packing x (q + unitAt w) := Packing.triple hab ne wa wb
  have primary : mass B (q + unitAt w) = c x 0 := by
    simp only [q, mass_add, mass_unit, if_pos ha, if_pos hb, if_neg hw.1, h0]
    norm_num
  have bound := P.secondary hd hx pk primary
  rw [mass_add, mass_unit, if_pos hw] at bound
  have nonneg := mass_nonneg pair.nonneg (target B c x 1)
  have upper := hp.atMost w
  exact ⟨by linarith, by linarith⟩

/-- For two positive terms there must already be three coordinates. -/
theorem two_term_bound (P : Prices B c d) (hd : 2 ≤ d) (hx : x ∉ B)
    (pos : ∀ j, j < d → 0 < c x j) : d + 1 ≤ Fintype.card ι := by
  obtain ⟨p, hp, _, le⟩ := sparse_optimizer P hx
  have high := price_gt_one P hd hp (pos 0 (by omega)) (pos 1 (by omega))
  exact (column_count hd hp pos high).trans le

/-- Equal-capacity dimension bound for arbitrary real fractional packings. -/
theorem dimension_bound (P : Prices B c d) (hd : 3 ≤ d) (hx : x ∉ B)
    (pos : ∀ j, j < d → 0 < c x j) : d + 2 ≤ Fintype.card ι := by
  by_contra! small
  obtain ⟨p, hp, inj, le⟩ := sparse_optimizer P hx
  have high := price_gt_one P (by omega) hp (pos 0 (by omega)) (pos 1 (by omega))
  have count := column_count (by omega) hp pos high
  have size : (supp p).card = d + 1 := by omega
  have rank : FiniteDimensional.finrank ℝ ((supp p) → ℝ) =
      FiniteDimensional.finrank ℝ (ι → ℝ) := by
    rw [FiniteDimensional.finrank_pi, FiniteDimensional.finrank_pi, Fintype.card_coe]
    omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj
  obtain ⟨y, z, w, hy, hz, ne, hw, eq, ew⟩ := rigid_count (by omega) hp pos high size
  obtain ⟨h0, py, pz⟩ := primary_full P (by omega) hx hp.toPacking high hy hz ne eq
  obtain ⟨a, rfl⟩ := full_singleton hp.toPacking onto py
  obtain ⟨b, rfl⟩ := full_singleton hp.toPacking onto pz
  have hab : a ≠ b := fun e => ne (congrArg (flip x) e)
  obtain ⟨h1, pw⟩ := secondary_full P (by omega) hx hp.toPacking h0 hab hy hz hw py pz
    (pos 1 (by omega)) ew
  obtain ⟨u, rfl⟩ := full_singleton hp.toPacking onto pw
  have zero := third_obstruction P hd hx hp h0 h1 hab hy hz hw py pz pw
  exact (not_lt_of_ge zero) (pos 2 (by omega))

/-! ## Existence and consistency of the successive maxima -/

theorem continuous_mass (T : Set (Cube ι)) : Continuous (mass T) := by
  unfold mass
  apply continuous_finset_sum
  intro z _
  by_cases hit : z ∈ T
  · simpa [part, hit] using (continuous_apply z : Continuous (fun p : Weights ι => p z))
  · simpa [part, hit] using (continuous_const : Continuous (fun _ : Weights ι => (0 : ℝ)))

theorem face_compact (B : Set (Cube ι)) (c : Table ι) (x : Cube ι) (d : ℕ) :
    IsCompact {p | Face B c x d p} := by
  apply (isCompact_Icc (a := (0 : Weights ι)) (b := (1 : Weights ι))).of_isClosed_subset
  · have eq : {p | Face B c x d p} =
        (⋂ z, {p : Weights ι | 0 ≤ p z}) ∩ {p | p x = 0} ∩
        (⋂ i, {p | mass (cuts x i) p ≤ 1}) ∩
        (⋂ j, ⋂ (_ : j < d), {p | mass (target B c x j) p = c x j}) := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨⟨h.nonneg, h.center⟩, h.cap⟩, h.tight⟩,
        fun h => ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩⟩
    rw [eq]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
    · exact isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)
    · exact isClosed_eq (continuous_apply _) continuous_const
    · exact isClosed_iInter fun i => isClosed_le (continuous_mass _) continuous_const
    · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_mass _) continuous_const
  · intro p hp
    exact ⟨hp.nonneg, hp.toPacking.atMost⟩

theorem target_congr {c' : Table ι} {k : ℕ} (hx : x ∉ B)
    (eq : ∀ z, z ∉ B → ∀ j, j < k → c z j = c' z j) :
    target B c x k = target B c' x k := by
  cases k with
  | zero => rfl
  | succ k =>
    ext z
    by_cases hz : z ∈ B
    · simp [target, hz]
    · simp only [target, Set.mem_setOf_eq]
      have equal : (∀ j, j < k → c z j = c x j) ↔ (∀ j, j < k → c' z j = c' x j) := by
        constructor
        · intro h j hj
          rw [← eq z hz j (by omega), ← eq x hx j (by omega), h j hj]
        · intro h j hj
          rw [eq z hz j (by omega), eq x hx j (by omega), h j hj]
      rw [equal, eq z hz k (by omega), eq x hx k (by omega)]

theorem Face.transport {c' : Table ι} {k : ℕ} (hp : Face B c x d p) (hx : x ∉ B)
    (hk : k ≤ d) (eq : ∀ z, z ∉ B → ∀ j, j < k → c z j = c' z j) :
    Face B c' x k p := by
  refine ⟨hp.toPacking, fun j hj => ?_⟩
  have same : target B c x j = target B c' x j :=
    target_congr hx (fun z hz i hi => eq z hz i (hi.trans hj))
  rw [← same, hp.tight j (hj.trans_le hk), eq x hx j hj]

theorem Prices.maximum (P : Prices B c d) (hx : x ∉ B) :
    ∃ p, Face B c x d p ∧ ∀ q, Face B c x d q →
      mass (target B c x d) q ≤ mass (target B c x d) p := by
  obtain ⟨p, hp, max⟩ := (face_compact B c x d).exists_isMaxOn
    (P.attain x hx) (continuous_mass (target B c x d)).continuousOn
  exact ⟨p, hp, fun _ h => max h⟩

/-- Transfer an upper bound using only agreement strictly before j. -/
theorem Prices.transfer_bound {c' : Table ι} {j : ℕ} (P : Prices B c d)
    (hx : x ∉ B) (hj : j < d) (eq : ∀ z, z ∉ B → ∀ i, i < j → c' z i = c z i)
    (hp : Face B c' x j p) : mass (target B c' x j) p ≤ c x j := by
  rw [target_congr hx eq]
  exact P.bound x hx j hj p (hp.transport hx le_rfl eq)

theorem exists_prices (B : Set (Cube ι)) (d : ℕ) : ∃ c, Prices B c d := by
  induction d with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · intro x _
      refine ⟨0, ⟨fun _ => le_rfl, rfl, fun i => ?_⟩, fun _ hj => by omega⟩
      simp [mass, part]
    · intro x _ j hj
      omega
  | succ d ih =>
    obtain ⟨c, P⟩ := ih
    choose f face best using (fun x (hx : x ∉ B) => P.maximum hx)
    let c' : Table ι := fun x j =>
      if j = d then (if h : x ∉ B then mass (target B c x d) (f x h) else 0) else c x j
    have prev : ∀ z, z ∉ B → ∀ j, j < d → c' z j = c z j :=
      fun _ _ _ hj => if_neg (ne_of_lt hj)
    have last : ∀ x, ∀ hx : x ∉ B, c' x d = mass (target B c x d) (f x hx) := by
      intro x hx
      simp [c', hx]
    refine ⟨c', ?_, ?_⟩
    · intro x hx
      refine ⟨f x hx, (face x hx).toPacking, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · rw [target_congr hx (fun z hz i hi => prev z hz i (hi.trans lt)), prev x hx j lt]
        exact (face x hx).tight j lt
      · rw [target_congr hx prev, last x hx]
    · intro x hx j hj p hp
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · rw [prev x hx j lt]
        exact P.transfer_bound hx lt (fun z hz i hi => prev z hz i (hi.trans lt)) hp
      · rw [last x hx, target_congr hx prev]
        exact best x hx p (hp.transport hx le_rfl prev)

theorem Prices.agree {c' : Table ι} {e j : ℕ} (P : Prices B c d) (Q : Prices B c' e)
    (hj : j < d) (hk : j < e) (hx : x ∉ B) : c x j = c' x j := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    have prev : ∀ z, z ∉ B → ∀ i, i < j → c z i = c' z i :=
      fun z hz i hi => ih i hi (hi.trans hj) (hi.trans hk) hz
    obtain ⟨p, hp⟩ := P.attain x hx
    obtain ⟨q, hq⟩ := Q.attain x hx
    apply le_antisymm
    · rw [← hp.tight j hj]
      exact Q.transfer_bound hx hk prev
        (hp.transport hx hj.le (fun _ _ _ _ => rfl))
    · rw [← hq.tight j hk]
      exact P.transfer_bound hx hj (fun z hz i hi => (prev z hz i hi).symm)
        (hq.transport hx hk.le (fun _ _ _ _ => rfl))

/-- Canonical values on good points. Values on bad points are irrelevant. -/
def coefficients (B : Set (Cube ι)) : Table ι :=
  fun x j => (exists_prices B (j + 1)).choose x j

theorem coefficients_spec (B : Set (Cube ι)) (d : ℕ) : Prices B (coefficients B) d := by
  obtain ⟨c, P⟩ := exists_prices B d
  have eq : ∀ z, z ∉ B → ∀ j, j < d → coefficients B z j = c z j := by
    intro z hz j hj
    exact (exists_prices B (j + 1)).choose_spec.agree P (Nat.lt_succ_self j) hj hz
  constructor
  · intro x hx
    obtain ⟨p, hp⟩ := P.attain x hx
    exact ⟨p, hp.transport hx le_rfl (fun z hz j hj => (eq z hz j hj).symm)⟩
  · intro x hx j hj p hp
    rw [eq x hx j hj]
    exact P.transfer_bound hx hj (fun z hz i hi => eq z hz i (hi.trans hj)) hp

/-! ## Consequences for a single coefficient and a weighted average -/

theorem coefficient_nonneg (hx : x ∉ B) (j : ℕ) : 0 ≤ coefficients B x j := by
  obtain ⟨p, hp⟩ := (coefficients_spec B (j + 1)).attain x hx
  rw [← hp.tight j (Nat.lt_succ_self _)]
  exact mass_nonneg hp.nonneg _

theorem positive_prefix {k : ℕ} (hx : x ∉ B) (pos : 0 < coefficients B x k) :
    ∀ j, j ≤ k → 0 < coefficients B x j := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact pos
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with lt | rfl
    · obtain ⟨p, hp⟩ := (coefficients_spec B (k + 2)).attain x hx
      rw [← hp.tight (k + 1) (by omega)] at pos
      obtain ⟨z, _, hit⟩ := mass_pos_witness pos
      have prev := lt_of_le_of_lt (coefficient_nonneg hit.1 k) hit.2.2
      exact ih prev j (Nat.le_of_lt_succ lt)
    · exact pos

/-- The d-th term is indexed by d-1. No optimizer or price table is an input. -/
theorem dimension_of_positive (hd : 3 ≤ d) (hx : x ∉ B)
    (pos : 0 < coefficients B x (d - 1)) : d + 2 ≤ Fintype.card ι :=
  dimension_bound (coefficients_spec B d) hd hx (fun j hj =>
    positive_prefix hx pos j (by omega))

def average (B : Set (Cube ι)) (π : Weights ι) (j : ℕ) : ℝ :=
  mass Bᶜ (fun x => π x * coefficients B x j)

/-- Only strict positivity on the good set matters for this equivalence. -/
theorem average_positive_iff {π : Weights ι} (hπ : ∀ x, x ∉ B → 0 < π x) (j : ℕ) :
    0 < average B π j ↔ ∃ x, x ∉ B ∧ 0 < coefficients B x j := by
  constructor
  · intro h
    obtain ⟨x, mem, good⟩ := mass_pos_witness h
    have ne : π x * coefficients B x j ≠ 0 := mem_supp.mp mem
    refine ⟨x, good, lt_of_le_of_ne (coefficient_nonneg good j) ?_⟩
    intro e
    exact ne (by rw [← e, mul_zero])
  · rintro ⟨x, hx, pos⟩
    apply sum_pos'
    · intro z _
      by_cases hz : z ∈ B
      · simp [part, hz]
      · simpa [part, hz] using mul_nonneg (hπ z hz).le (coefficient_nonneg hz j)
    · exact ⟨x, mem_univ x, by simpa [part, hx] using mul_pos (hπ x hx) pos⟩

theorem averaged_dimension_bound {π : Weights ι} (hd : 3 ≤ d) (hπ : ∀ x, x ∉ B → 0 < π x)
    (pos : 0 < average B π (d - 1)) : d + 2 ≤ Fintype.card ι := by
  obtain ⟨_, hx, hp⟩ := (average_positive_iff hπ _).mp pos
  exact dimension_of_positive hd hx hp

/-! ## Boundary check

On three bits the two bad singletons give two positive coefficients.
A primary maximizer can already fill the third bit with good mass.
-/

theorem two_singletons (x : Cube ι) (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (hB : B = {flip x a, flip x b}) :
    x ∉ B ∧ coefficients B x 0 = 2 ∧ 1 ≤ coefficients B x 1 ∧
    ∃ p, Face B (coefficients B) x 1 p ∧ mass (cuts x u) p = 1 ∧
      mass (cuts x u) (part B p) = 0 := by
  have ha : flip x a ∈ B := by simp [hB]
  have hb : flip x b ∈ B := by simp [hB]
  have ne : flip x a ≠ flip x b := by
    intro e
    exact flip_self x a ((congrFun e a).trans (flip_other hab x))
  have pat : Pattern B x a b u := by
    refine ⟨hau, hbu, ?_, ?_⟩
    · intro z hz
      rw [hB] at hz
      rcases hz with rfl | (h : z ∈ ({flip x b} : Set (Cube ι)))
      · exact Or.inl (flip_self x a)
      · obtain rfl : z = flip x b := h
        exact Or.inr (flip_self x b)
    · intro z hz diff
      have e : z = flip x a ∨ z = flip x b := by simpa [hB] using hz
      rcases e with rfl | rfl
      · exact (diff (flip_other hau.symm x)).elim
      · exact (diff (flip_other hbu.symm x)).elim
  have hx := pat.good (y := x) rfl rfl
  have good : flip x u ∉ B := pat.neighbour (y := x) rfl rfl
  have P := coefficients_spec B 2
  have price : coefficients B x 0 = 2 := by
    obtain ⟨p, hp⟩ := P.attain x hx
    have primary : mass B p = coefficients B x 0 := hp.tight 0 (by decide)
    have eq := mass_eq_two_entries (p := p) ha hb ne
      (fun w _ hit => by simpa [hB] using hit)
    have low := two_units P (by decide) hx ha hb (apart_flips x hab)
    linarith [hp.toPacking.atMost (flip x a), hp.toPacking.atMost (flip x b)]
  have pk := Packing.triple hab (flip_ne x u) (flip_other hau x) (flip_other hbu x)
  have fill : mass B (unitAt (flip x a) + unitAt (flip x b) + unitAt (flip x u)) = 2 := by
    simp only [mass_add, mass_unit, if_pos ha, if_pos hb, if_neg good]
    norm_num
  refine ⟨hx, price, separation P le_rfl pat rfl rfl rfl price, _, ⟨pk, ?_⟩, ?_,
    pat.free rfl rfl rfl pk fill⟩
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact fill.trans price.symm
  · simp [mass_add, mass_unit, cuts, flip_other hau.symm x, flip_other hbu.symm x]

theorem two_term_counterexample :
    ∃ (B : Set (Cube (Fin 3))) (x : Cube (Fin 3)), x ∉ B ∧
      0 < coefficients B x (2 - 1) ∧ ¬ (2 + 2 ≤ Fintype.card (Fin 3)) := by
  let x : Cube (Fin 3) := fun _ => false
  obtain ⟨hx, _, h, _⟩ := two_singletons (a := 0) (b := 1) (u := 2) x
    (by decide) (by decide) (by decide) rfl
  exact ⟨_, x, hx, lt_of_lt_of_le zero_lt_one h, by simp⟩

#print axioms forced_pattern
#print axioms Pattern.half_cover
#print axioms Pattern.free
#print axioms separation
#print axioms no_third_target
#print axioms third_obstruction
#print axioms sparse_optimizer
#print axioms two_term_bound
#print axioms dimension_bound
#print axioms coefficients_spec
#print axioms dimension_of_positive
#print axioms averaged_dimension_bound
#print axioms two_singletons
#print axioms two_term_counterexample

end ThirdLevel
