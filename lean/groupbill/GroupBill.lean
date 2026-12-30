import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The two-group bill on a single path

A path is a chronological list of questions. The input supplies the answers.
The only correctness property used in the accounting is constancy of the AND
on the cylinder of observed coordinates at the actual label. We derive this
property by replay for finite decision trees.

The two events in the path bounds differ by a test of whether activation
is still possible. Both refer to actual reads. Only the primary stopping count
and the order of digits at the selected address use continuations.
-/

namespace GroupBill

open Finset
open scoped Classical
noncomputable section

/-- Parameters needed for the discrete argument. The threshold depends on
the actual label and the guess, in that order. -/
structure Game where
  n : ℕ
  M : ℕ
  t : ℕ
  H : ℕ
  q : ℕ
  r : ℕ
  d : ℕ
  s : ℕ
  j : Bool → Bool → ℕ
  addresses : 0 < M
  spacing : 2 ≤ t
  depth : 1 ≤ d
  threshold : ∀ x a, 0 < j x a
  reserve : r ≤ n
  unseen : q < H
  residues : M * t ≤ r + 1
  cover : n - r ≤ M * (H - q)
  room : n + d * (H - q) ≤ 2 * (n - r)

/-- The parameter constraints allow arbitrarily large families. For any
admissible spacing and threshold table with more addresses than prefix
digits, take r = Mt, h = 2r and n = dh + 2r. -/
theorem games_exist (M t d s q : ℕ) (j : Bool → Bool → ℕ)
    (ht : 2 ≤ t) (hd : 1 ≤ d) (hm : d < M) (hj : ∀ x a, 0 < j x a) :
    ∃ g : Game, g.M = M ∧ g.t = t ∧ g.d = d ∧ g.s = s ∧ g.q = q ∧ g.j = j := by
  let r := M * t
  have pos : 0 < r := Nat.mul_pos (by omega) (by omega)
  have cap := Nat.mul_le_mul_right (2 * r) (show d + 1 ≤ M from hm)
  rw [Nat.add_mul, one_mul] at cap
  refine ⟨⟨d * (2 * r) + 2 * r, M, t, 2 * r + q, q, r, d, s, j,
    by omega, ht, hd, hj, ?_, by omega, Nat.le_succ _, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact le_trans (by omega : r ≤ 2 * r) (Nat.le_add_left _ _)
  · rw [Nat.add_sub_cancel]
    exact (Nat.sub_le _ _).trans cap
  · rw [Nat.add_sub_cancel]
    generalize d * (2 * r) = k
    omega

def Game.cut (g : Game) := g.n - g.r
def Game.h (g : Game) := g.H - g.q
def Game.w (g : Game) := 2 * g.cut - (g.n + g.d * g.h)

abbrev Address (g : Game) := Fin g.M
abbrev Digit (g : Game) := Fin (g.d + g.s)

section Completions

variable {N : ℕ}

def Agrees (S : Finset (Fin N)) (v y : Fin N → Bool) : Prop :=
  ∀ i ∈ S, y i = v i

def ones (S : Finset (Fin N)) (v : Fin N → Bool) : ℕ :=
  (S.filter (fun i => v i = true)).card

/-- Choose exactly k ones among the unread coordinates. -/
theorem complete_sum (S : Finset (Fin N)) (v : Fin N → Bool)
    (k : ℕ) (hk : k ≤ N - S.card) :
    ∃ y, Agrees S v y ∧ ones univ y = ones S v + k := by
  have hk' : k ≤ (univ \ S).card := by
    rwa [card_sdiff (subset_univ S), card_univ, Fintype.card_fin]
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hk'
  let y := fun i => if i ∈ S then v i else decide (i ∈ T)
  refine ⟨y, fun i hi => if_pos hi, ?_⟩
  have dis : Disjoint (S.filter (fun i => v i = true)) T := by
    exact disjoint_left.mpr fun _ hi ht =>
      (mem_sdiff.mp (hT ht)).2 (mem_filter.mp hi).1
  have eq : univ.filter (fun i => y i = true) =
      S.filter (fun i => v i = true) ∪ T := by
    ext i
    by_cases hi : i ∈ S
    · have ht : i ∉ T := fun h => (mem_sdiff.mp (hT h)).2 hi
      simp [y, hi, ht]
    · simp [y, hi]
  unfold ones
  rw [eq, card_union_of_disjoint dis, hcard]

theorem complete_nonmultiple (S : Finset (Fin N)) (v : Fin N → Bool)
    {m : ℕ} (hm : 2 ≤ m) (free : S.card < N) :
    ∃ y, Agrees S v y ∧ ¬ m ∣ ones univ y := by
  by_cases hd : m ∣ ones S v
  · obtain ⟨y, hy, he⟩ := complete_sum S v 1 (by omega)
    refine ⟨y, hy, ?_⟩
    rw [he, ← Nat.dvd_add_iff_right hd]
    exact fun h => (by have := Nat.le_of_dvd (by decide : 0 < 1) h; omega)
  · obtain ⟨y, hy, he⟩ := complete_sum S v 0 (by omega)
    exact ⟨y, hy, by simpa [he] using hd⟩

def parity (v : Fin N → Bool) := ones univ v % 2

/-- Any parity with an unread coordinate can still be zero. -/
theorem complete_zero (S : Finset (Fin N)) (v : Fin N → Bool)
    (noOne : ¬ (S.card = N ∧ parity v = 1)) :
    ∃ y, Agrees S v y ∧ parity y = 0 := by
  by_cases full : S.card = N
  · refine ⟨v, fun _ _ => rfl, ?_⟩
    have h : parity v ≠ 1 := fun h => noOne ⟨full, h⟩
    unfold parity at *
    omega
  have hS : S.card ≤ N := by simpa using card_le_univ S
  obtain ⟨y, hy, he⟩ := complete_sum S v (ones S v % 2) (by omega)
  refine ⟨y, hy, ?_⟩
  unfold parity
  rw [he]
  omega

/-- A full period of consecutive integers covers every residue. -/
theorem shift_mod (z m b : ℕ) (hb : b < m) :
    ∃ k, k < m ∧ (z + k) % m = b := by
  have hz := Nat.mod_lt z (by omega : 0 < m)
  by_cases h : z % m ≤ b
  · refine ⟨b - z % m, by omega, ?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le h, Nat.mod_eq_of_lt hb]
  · refine ⟨m + b - z % m, by omega, ?_⟩
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (by omega), Nat.add_mod_left,
      Nat.mod_eq_of_lt hb]

end Completions

variable {g : Game}

def Selects (v : Fin g.n → Bool) (u : Address g) : Prop :=
  ones univ v % (g.M * g.t) = u.val * g.t

theorem selects_iff (v : Fin g.n → Bool) (u : Address g) :
    Selects v u ↔ g.t ∣ ones univ v ∧ ones univ v / g.t % g.M = u.val := by
  have ht : 0 < g.t := by have := g.spacing; omega
  unfold Selects
  rw [← Nat.mod_mul_right_div_self, Nat.mul_comm g.t g.M]
  have hmod := Nat.mod_mod_of_dvd (ones univ v) (dvd_mul_left g.t g.M)
  constructor
  · intro he
    rw [he, Nat.mul_div_cancel _ ht]
    rw [he, Nat.mul_mod_left] at hmod
    exact ⟨Nat.dvd_of_mod_eq_zero hmod.symm, rfl⟩
  · rintro ⟨hd, he⟩
    rw [Nat.mod_eq_zero_of_dvd hd] at hmod
    have h := Nat.mod_add_div (ones univ v % (g.M * g.t)) g.t
    rw [hmod, zero_add, he, Nat.mul_comm] at h
    exact h.symm

theorem selects_unique {v : Fin g.n → Bool} {u u' : Address g}
    (hu : Selects v u) (hu' : Selects v u') : u = u' :=
  Fin.ext (((selects_iff v u).mp hu).2.symm.trans ((selects_iff v u').mp hu').2)

structure Group (g : Game) where
  prim : Fin g.n → Bool
  bits : Address g → Digit g → Fin g.H → Bool

def Active (V : Group g) : Prop := ∃ u, Selects V.prim u

theorem active_iff (V : Group g) : Active V ↔ g.t ∣ ones univ V.prim := by
  constructor
  · rintro ⟨u, hu⟩
    exact ((selects_iff V.prim u).mp hu).1
  · intro hd
    let u : Address g := ⟨_, Nat.mod_lt (ones univ V.prim / g.t) g.addresses⟩
    exact ⟨u, (selects_iff V.prim u).mpr ⟨hd, rfl⟩⟩

/-- The suffix is read most significant bit first. -/
def suffix (V : Group g) (u : Address g) : ℕ :=
  ∑ i : Digit g, if g.d ≤ i.val then
    parity (V.bits u i) * 2 ^ (g.d + g.s - 1 - i.val) else 0

def Pass (x a : Bool) (V : Group g) : Prop :=
  ∃ u, Selects V.prim u ∧
    (∀ i : Digit g, i.val < g.d → parity (V.bits u i) = 0) ∧
    suffix V u < g.j x a

theorem pass_active {x a : Bool} {V : Group g} (h : Pass x a V) : Active V := by
  obtain ⟨u, hu, _⟩ := h
  exact ⟨u, hu⟩


/-! ## Partial assignments and bills -/

inductive Query (g : Game) where
  | label
  | primary (a : Bool) (i : Fin g.n)
  | digit (a : Bool) (u : Address g) (i : Digit g) (b : Fin g.H)
  deriving DecidableEq

abbrev Path (g : Game) := List (Query g)

def primary (p : Path g) (a : Bool) : Finset (Fin g.n) :=
  univ.filter fun i => Query.primary a i ∈ p

def observed (p : Path g) (a : Bool) (u : Address g) (i : Digit g) :
    Finset (Fin g.H) :=
  univ.filter fun b => Query.digit a u i b ∈ p

def remaining (p : Path g) (a : Bool) := g.n - (primary p a).card

def Reached (p : Path g) (a : Bool) (u : Address g) (i : Digit g) : Prop :=
  g.h ≤ (observed p a u i).card

def arrayCost (p : Path g) (a : Bool) (u : Address g) :=
  ∑ i, (observed p a u i).card

def arrays (p : Path g) (a : Bool) := ∑ u, arrayCost p a u

def cost (p : Path g) (a : Bool) := (primary p a).card + arrays p a

/-- Total number of distinct auxiliary coordinates read from the root. -/
def bill (p : Path g) := cost p false + cost p true

theorem bill_split (p : Path g) (a : Bool) : bill p = cost p a + cost p (!a) := by
  cases a <;> simp [bill, Nat.add_comm]

theorem primary_mono {p p' : Path g} (hp : p ⊆ p') (a : Bool) :
    primary p a ⊆ primary p' a := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, hp (mem_filter.mp hi).2⟩

theorem observed_mono {p p' : Path g} (hp : p ⊆ p') (a : Bool)
    (u : Address g) (i : Digit g) : observed p a u i ⊆ observed p' a u i := by
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _, hp (mem_filter.mp hb).2⟩

theorem reach_mono {p p' : Path g} {a : Bool} {u : Address g} {i : Digit g}
    (hp : p ⊆ p') (hr : Reached p a u i) : Reached p' a u i :=
  le_trans hr (card_le_card (observed_mono hp a u i))

theorem array_le (p : Path g) (a : Bool) (u : Address g) :
    arrayCost p a u ≤ arrays p a :=
  single_le_sum (f := arrayCost p a) (fun _ _ => Nat.zero_le _) (mem_univ u)

theorem reach_cost {p : Path g} {a : Bool} {u : Address g} {i : Digit g}
    (h : Reached p a u i) : g.h ≤ arrayCost p a u :=
  le_trans h (single_le_sum (f := fun j => (observed p a u j).card)
    (fun _ _ => Nat.zero_le _) (mem_univ i))

/-- A completion agrees with every distinct observed bit in this group. -/
def Matches (p : Path g) (a : Bool) (V Y : Group g) : Prop :=
  Agrees (primary p a) V.prim Y.prim ∧
  ∀ u i, Agrees (observed p a u i) (V.bits u i) (Y.bits u i)

def Possible (p : Path g) (a : Bool) (V : Group g) (u : Address g) : Prop :=
  ∃ v, Agrees (primary p a) V.prim v ∧ Selects v u

def Live (p : Path g) (a : Bool) (V : Group g) : Prop :=
  ∃ u, Possible p a V u

/-- The set of achievable test results at a specified, fixed label. -/
def values (p : Path g) (x a : Bool) (V : Group g) : Set Bool :=
  {b | ∃ Y, Matches p a V Y ∧ (Pass x a Y ↔ b = true)}

def OpenBoth (p : Path g) (x a : Bool) (V : Group g) : Prop :=
  true ∈ values p x a V ∧ false ∈ values p x a V

theorem live_mono {p p' : Path g} {a : Bool} {V : Group g}
    (hp : p ⊆ p') (h : Live p' a V) : Live p a V := by
  obtain ⟨u, v, hv, hu⟩ := h
  exact ⟨u, v, fun i hi => hv i (primary_mono hp a hi), hu⟩

theorem all_addresses {p : Path g} {a : Bool} (V : Group g)
    (few : (primary p a).card < g.cut) (u : Address g) : Possible p a V u := by
  have ht : 0 < g.t := by have := g.spacing; omega
  obtain ⟨k, hk, he⟩ := shift_mod (ones (primary p a) V.prim) (g.M * g.t)
    (u.val * g.t) (Nat.mul_lt_mul_of_pos_right u.isLt ht)
  have hfree : k ≤ remaining p a := by
    have := g.residues
    unfold remaining
    unfold Game.cut at few
    omega
  obtain ⟨v, hv, hc⟩ := complete_sum (primary p a) V.prim k hfree
  exact ⟨v, hv, by unfold Selects; rw [hc, he]⟩

theorem can_fail {p : Path g} {a : Bool} (x : Bool) (V : Group g)
    (few : (primary p a).card < g.cut) : false ∈ values p x a V := by
  obtain ⟨v, hv, hd⟩ := complete_nonmultiple (primary p a) V.prim g.spacing
    (by unfold Game.cut at few; omega)
  refine ⟨⟨v, V.bits⟩, ⟨hv, fun _ _ _ _ => rfl⟩, ?_⟩
  constructor
  · rintro ⟨u, hu, _⟩
    exact (hd ((selects_iff v u).mp hu).1).elim
  · intro h
    cases h


/-- A fully observed odd digit is necessary at *each* compatible address
to rule out passage. The digit may be in the suffix. -/
theorem blocked_address {p : Path g} {x a : Bool} {V : Group g} {u : Address g}
    (blocked : true ∉ values p x a V) (live : Possible p a V u) :
    ∃ i, (observed p a u i).card = g.H ∧ parity (V.bits u i) = 1 := by
  by_contra hn
  have h : ∀ i, ∃ y, Agrees (observed p a u i) (V.bits u i) y ∧ parity y = 0 :=
    fun i => complete_zero _ _ (fun hi => hn ⟨i, hi⟩)
  choose bits agree hz using h
  obtain ⟨v, hv, hu⟩ := live
  let Y : Group g := ⟨v, fun w => if w = u then bits else V.bits w⟩
  have hm : Matches p a V Y := by
    refine ⟨hv, ?_⟩
    intro w i
    by_cases hw : w = u
    · subst w
      simpa [Y] using agree i
    · intro b _
      simp [Y, hw]
  have hzero (i : Digit g) : parity (Y.bits u i) = 0 := by
    simpa [Y] using hz i
  have hs : suffix Y u = 0 := by simp [suffix, Y, hz]
  apply blocked
  refine ⟨Y, hm, ⟨fun _ => rfl, fun _ => ?_⟩⟩
  exact ⟨u, hu, fun i _ => hzero i, by rw [hs]; exact g.threshold x a⟩

theorem full_reached {p : Path g} {a : Bool} {u : Address g} {i : Digit g}
    (h : (observed p a u i).card = g.H) : Reached p a u i := by
  unfold Reached Game.h
  omega

theorem cover_cost {p : Path g} {x a : Bool} {V : Group g}
    (few : (primary p a).card < g.cut) (blocked : true ∉ values p x a V) :
    g.M * g.h ≤ arrays p a := by
  calc
    g.M * g.h = ∑ _ : Address g, g.h := by simp [Address]
    _ ≤ arrays p a := by
      apply sum_le_sum
      intro u _
      obtain ⟨i, hi, _⟩ := blocked_address blocked (all_addresses V few u)
      exact reach_cost (full_reached hi)

theorem cheap_open {p : Path g} {a : Bool} (x : Bool) (V : Group g)
    (cheap : cost p a < g.cut) : OpenBoth p x a V := by
  unfold cost at cheap
  have few : (primary p a).card < g.cut := by omega
  refine ⟨?_, can_fail x V few⟩
  by_contra hn
  have h := cover_cost few hn
  have hc : g.cut ≤ g.M * g.h := g.cover
  omega

/-! ## Legal leaves and the AND short circuit -/

/-- Constancy on the product of the two local cylinders. Fixing the label
only weakens the requirement when the path has never asked for it. -/
def Certificate (p : Path g) (x a : Bool) (V W : Group g) : Prop :=
  ∀ Y T, Matches p a V Y → Matches p (!a) W T →
    ((Pass x a Y ∧ Pass x (!a) T) ↔ (Pass x a V ∧ Pass x (!a) W))

theorem actual_matches (p : Path g) (a : Bool) (V : Group g) :
    Matches p a V V :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem actual_pass {p : Path g} {x a : Bool} {V : Group g}
    (h : Pass x a V) : true ∈ values p x a V :=
  ⟨V, actual_matches _ _ _, ⟨fun _ => rfl, fun _ => h⟩⟩

/-- A constant AND on the product cylinder has exactly three possible
explanations, which need not be mutually exclusive. -/
theorem certificate_iff (p : Path g) (x a : Bool) (V W : Group g) :
    Certificate p x a V W ↔
      true ∉ values p x a V ∨ true ∉ values p x (!a) W ∨
      (false ∉ values p x a V ∧ false ∉ values p x (!a) W) := by
  constructor
  · intro cert
    by_cases hv : true ∈ values p x a V
    · by_cases hw : true ∈ values p x (!a) W
      · right
        right
        obtain ⟨Y, hY, hy⟩ := hv
        obtain ⟨R, hR, hr⟩ := hw
        have yes := (cert Y R hY hR).mp ⟨hy.mpr rfl, hr.mpr rfl⟩
        constructor
        · rintro ⟨Z, hZ, hz⟩
          cases hz.mp ((cert Z R hZ hR).mpr yes).1
        · rintro ⟨T, hT, ht⟩
          cases ht.mp ((cert Y T hY hT).mpr yes).2
      · exact Or.inr (Or.inl hw)
    · exact Or.inl hv
  · intro h Y R hY hR
    rcases h with hv | hw | ⟨hv, hw⟩
    · exact ⟨fun yes => (hv ⟨Y, hY, by simp [yes.1]⟩).elim,
        fun yes => (hv (actual_pass yes.1)).elim⟩
    · exact ⟨fun yes => (hw ⟨R, hR, by simp [yes.2]⟩).elim,
        fun yes => (hw (actual_pass yes.2)).elim⟩
    · have force {b : Bool} {A B : Group g} (hf : false ∉ values p x b A)
          (hm : Matches p b A B) : Pass x b B := by
        by_contra hn
        exact hf ⟨B, hm, by simp [hn]⟩
      exact ⟨fun _ => ⟨force hv (actual_matches p a V),
          force hw (actual_matches p (!a) W)⟩,
        fun _ => ⟨force hv hY, force hw hR⟩⟩

theorem short_circuit {p : Path g} {x a : Bool} {V W : Group g}
    (cert : Certificate p x a V W) (other : OpenBoth p x (!a) W) :
    true ∉ values p x a V := by
  rintro ⟨Y, hY, hpass⟩
  obtain ⟨⟨T, hT, ht⟩, ⟨R, hR, hr⟩⟩ := other
  have yes := (cert Y T hY hT).mp ⟨hpass.mpr rfl, ht.mpr rfl⟩
  have no := hr.mp ((cert Y R hY hR).mpr yes).2
  cases no

theorem no_crossing {p : Path g} {x a : Bool} {V W : Group g}
    (cert : Certificate p x a V W) (left : (primary p a).card < g.cut)
    (right : (primary p (!a)).card < g.cut) : g.M * g.h ≤ bill p := by
  rw [bill_split p a]
  unfold cost
  by_cases h : true ∈ values p x (!a) W
  · have hb := short_circuit cert ⟨h, can_fail x W right⟩
    have := cover_cost left hb
    omega
  · have := cover_cost right h
    omega

theorem crossing_with_reach {p : Path g} {a b : Bool} {u : Address g} {i : Digit g}
    (cross : g.cut ≤ (primary p a).card) (hr : Reached p b u i) :
    g.cut + g.h ≤ bill p := by
  rw [bill_split p a]
  unfold cost
  have ha := le_trans (reach_cost hr) (array_le p b u)
  by_cases h : b = a
  · subst b
    omega
  · have he : b = !a := by cases a <;> cases b <;> simp_all
    rw [he] at ha
    omega


/-! ## The primary stopping count -/

/-- Appending every index has the same effect as appending only unused
indices. Repeats do not change any mask or distinct count. -/
def extendPrimary (p : Path g) (a : Bool) : Path g :=
  p ++ (List.finRange g.n).map (Query.primary a)

def StopCount (p : Path g) (a : Bool) (V : Group g) (k : ℕ) : Prop :=
  k = g.n ∨ ∃ j : ℕ, let q := (extendPrimary p a).take j
                     (primary q a).card = k ∧ ¬ Live q a V

theorem stop_exists (p : Path g) (a : Bool) (V : Group g) :
    ∃ k, StopCount p a V k := ⟨g.n, Or.inl rfl⟩

/-- Earliest primary count excluding every active address, capped at n. -/
def σ (p : Path g) (a : Bool) (V : Group g) : ℕ :=
  Nat.find (stop_exists p a V)

theorem sigma_le (p : Path g) (a : Bool) (V : Group g) : σ p a V ≤ g.n :=
  Nat.find_min' (stop_exists p a V) (Or.inl rfl)

theorem short_live {p : Path g} {a : Bool} {V : Group g}
    (short : (primary p a).card < σ p a V) : Live p a V := by
  by_contra hn
  apply (Nat.not_le_of_gt short)
  apply Nat.find_min' (stop_exists p a V)
  right
  refine ⟨p.length, ?_⟩
  simp [extendPrimary, List.take_append_of_le_length (Nat.le_refl _), hn]


theorem primary_extended (p : Path g) (a : Bool) :
    primary (extendPrimary p a) a = univ := by
  ext i
  simp [primary, extendPrimary, List.mem_finRange]

theorem sigma_spec (p : Path g) (a : Bool) (V : Group g) :
    StopCount p a V (σ p a V) ∧ ∀ k < σ p a V, ¬ StopCount p a V k :=
  ⟨Nat.find_spec (stop_exists p a V), fun _ h => Nat.find_min (stop_exists p a V) h⟩

/-- A live terminal prefix with at least one unread primary stops strictly
before the continued primary test. -/
theorem short_of_live {p : Path g} {a : Bool} {V : Group g}
    (live : Live p a V) (free : 0 < remaining p a) :
    (primary p a).card < σ p a V := by
  by_contra! h
  rcases (sigma_spec p a V).1 with he | ⟨j, hj, hn⟩
  · unfold remaining at free
    omega
  let q := (extendPrimary p a).take j
  have sub : primary q a ⊆ primary p a := by
    by_cases hk : j ≤ p.length
    · simp only [q, extendPrimary]
      rw [List.take_append_of_le_length hk]
      exact primary_mono (List.take_subset _ _) a
    · have he : q.take p.length = p := by
        simp only [q, extendPrimary]
        rw [List.take_take, min_eq_left (by omega), List.take_append_of_le_length le_rfl,
          List.take_length]
      have hp : p ⊆ q := he ▸ List.take_subset p.length q
      have hq : (primary q a).card ≤ (primary p a).card := hj.trans_le h
      rw [eq_of_subset_of_card_le (primary_mono hp a) hq]
  obtain ⟨u, v, hv, hu⟩ := live
  exact hn ⟨u, v, fun i hi => hv i (sub hi), hu⟩

/-! ## First reaches in chronological order -/

/-- Unreached digits follow the actual path in increasing index order.
Only the relative order of these artificial times matters. -/
def TimeCandidate (p : Path g) (a : Bool) (u : Address g) (i : Digit g)
    (k : ℕ) : Prop :=
  (k ≤ p.length ∧ Reached (p.take k) a u i) ∨ k = p.length + 1 + i.val

theorem time_exists (p : Path g) (a : Bool) (u : Address g) (i : Digit g) :
    ∃ k, TimeCandidate p a u i k :=
  ⟨_, Or.inr rfl⟩

def time (p : Path g) (a : Bool) (u : Address g) (i : Digit g) : ℕ :=
  Nat.find (time_exists p a u i)

theorem time_spec (p : Path g) (a : Bool) (u : Address g) (i : Digit g) :
    TimeCandidate p a u i (time p a u i) :=
  Nat.find_spec (time_exists p a u i)

theorem time_actual {p : Path g} {a : Bool} {u : Address g} {i : Digit g}
    (h : time p a u i ≤ p.length) : Reached (p.take (time p a u i)) a u i := by
  rcases time_spec p a u i with ⟨_, hr⟩ | h'
  · exact hr
  · omega

theorem time_iff {p : Path g} {a : Bool} {u : Address g} {i : Digit g} :
    time p a u i ≤ p.length ↔ Reached p a u i := by
  constructor
  · intro h
    exact reach_mono (List.take_subset _ _) (time_actual h)
  · intro h
    exact Nat.find_min' (time_exists p a u i)
      (Or.inl ⟨le_rfl, by simpa using h⟩)

theorem before_time {p : Path g} {a : Bool} {u : Address g} {i : Digit g}
    {k : ℕ} (hk : k < time p a u i) (h : k ≤ p.length) :
    ¬ Reached (p.take k) a u i :=
  fun hr => Nat.find_min (time_exists p a u i) hk (Or.inl ⟨h, hr⟩)

/-- An actual first reach uses a question about this very digit. -/
theorem time_query {p : Path g} {a : Bool} {u : Address g} {i : Digit g}
    (h : time p a u i ≤ p.length) :
    ∃ b, p[time p a u i - 1]? = some (.digit a u i b) := by
  have hr := time_actual h
  generalize ht : time p a u i = k at hr h ⊢
  cases k with
  | zero =>
    have hh : 0 < g.h := Nat.sub_pos_of_lt g.unseen
    simp [Reached, observed] at hr
    omega
  | succ k =>
    have prev := before_time (show k < time p a u i by omega) (by omega)
    rw [List.take_succ] at hr
    by_contra hn
    apply prev
    apply le_trans hr
    apply card_le_card
    intro b hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases List.mem_append.mp (mem_filter.mp hb).2 with had | hnew
    · exact had
    · apply False.elim
      apply hn
      refine ⟨b, ?_⟩
      cases e : p[k]? <;> simp [e] at hnew ⊢
      exact hnew.symm

theorem time_exact {p : Path g} {a : Bool} {u : Address g} {i : Digit g}
    (h : time p a u i ≤ p.length) :
    (observed (p.take (time p a u i)) a u i).card = g.h := by
  have hr := time_actual h
  obtain ⟨b, hb⟩ := time_query h
  unfold Reached at hr
  generalize ht : time p a u i = k at h hr hb ⊢
  cases k with
  | zero =>
    have hh : 0 < g.h := Nat.sub_pos_of_lt g.unseen
    simp [observed] at hr
    omega
  | succ k =>
    have prev := before_time (show k < time p a u i by omega) (by omega)
    unfold Reached at prev
    have sub : observed (p.take (k + 1)) a u i ⊆ insert b (observed (p.take k) a u i) := by
      intro c hc
      rw [Nat.add_sub_cancel] at hb
      rw [List.take_succ, hb] at hc
      simpa [observed, or_comm] using hc
    have le := (card_le_card sub).trans (card_insert_le _ _)
    omega

theorem time_injective (p : Path g) (a : Bool) (u : Address g) :
    Function.Injective (time p a u) := by
  intro i j hij
  by_cases h : time p a u i ≤ p.length
  · obtain ⟨b, hb⟩ := time_query h
    obtain ⟨c, hc⟩ := time_query (show time p a u j ≤ p.length by omega)
    rw [hij, hc] at hb
    cases hb
    rfl
  · have h1 := time_spec p a u i
    have h2 := time_spec p a u j
    unfold TimeCandidate at h1 h2
    apply Fin.ext
    omega


/-- Include a digit precisely when no odd parity precedes it. In particular
the first odd digit itself is included. With no odd digit the set is full. -/
def counted (p : Path g) (a : Bool) (V : Group g) (u : Address g) :
    Finset (Digit g) :=
  univ.filter fun i => ∀ j, parity (V.bits u j) = 1 → time p a u i ≤ time p a u j

def Z (p : Path g) (a : Bool) (V : Group g) : ℕ :=
  if h : Active V then min g.d (counted p a V h.choose).card else 0

theorem Z_le (p : Path g) (a : Bool) (V : Group g) : Z p a V ≤ g.d := by
  unfold Z
  split
  · exact min_le_left _ _
  · exact Nat.zero_le _

theorem Z_inactive {V : Group g} (h : ¬ Active V) (p : Path g) (a : Bool) :
    Z p a V = 0 := by simp [Z, h]

theorem Z_selected {V : Group g} {u : Address g} (hu : Selects V.prim u)
    (p : Path g) (a : Bool) :
    Z p a V = min g.d (counted p a V u).card := by
  have h : Active V := ⟨u, hu⟩
  rw [Z, dif_pos h, selects_unique h.choose_spec hu]

/-- A completed odd digit need not be the first to finish or the first
to reach the threshold. Every counted digit nevertheless reached it. -/
theorem counted_reached {p : Path g} {a : Bool} {V : Group g} {u : Address g}
    {j : Digit g} (seen : Reached p a u j) (odd : parity (V.bits u j) = 1)
    {i : Digit g} (hi : i ∈ counted p a V u) : Reached p a u i :=
  time_iff.mp (le_trans ((mem_filter.mp hi).2 j odd) (time_iff.mpr seen))

theorem charge_active {p : Path g} {x a : Bool} {V : Group g}
    (blocked : true ∉ values p x a V) (h : Active V) :
    g.h * Z p a V ≤ arrays p a := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨j, hj, odd⟩ := blocked_address blocked
    (show Possible p a V u from ⟨V.prim, fun _ _ => rfl, hu⟩)
  rw [Z_selected hu]
  calc
    _ ≤ g.h * (counted p a V u).card := Nat.mul_le_mul_left _ (min_le_right _ _)
    _ = ∑ _i ∈ counted p a V u, g.h := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ counted p a V u, (observed p a u i).card :=
      sum_le_sum fun _ hi => counted_reached (full_reached hj) odd hi
    _ ≤ arrayCost p a u :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ arrays p a := array_le p a u

/-! ## Early expenditure -/

/-- With the flag set, require a live primary prefix at the reach as in (7).
With the flag clear, test only for an unread primary as in (I). In both
cases any address qualifies and no fictional reach can be used. -/
def Early (requireLive : Bool) (p : Path g) (a : Bool) (V : Group g) : Prop :=
  ∃ u i, let k := time p a u i
         k ≤ p.length ∧ 0 < remaining (p.take k) a ∧
           (requireLive = true → Live (p.take k) a V)

theorem early_cost {requireLive : Bool} {p : Path g} {a : Bool} {V : Group g}
    (he : Early requireLive p a V) : g.h ≤ arrays p a := by
  obtain ⟨u, i, hi, _⟩ := he
  exact le_trans (reach_cost (time_iff.mp hi)) (array_le p a u)

/-- A primary shortfall at a rejecting leaf forces an actual early reach,
even if some other address would be selected by the full input. -/
theorem early_of_short {p : Path g} {x a : Bool} {V : Group g}
    (blocked : true ∉ values p x a V) (short : (primary p a).card < σ p a V)
    (requireLive : Bool) : Early requireLive p a V := by
  have live := short_live short
  obtain ⟨u, hu⟩ := live
  obtain ⟨i, hi, _⟩ := blocked_address blocked hu
  have sub := List.take_subset (time p a u i) p
  refine ⟨u, i, time_iff.mpr (full_reached hi), ?_, fun _ => live_mono sub ⟨u, hu⟩⟩
  have hle := card_le_card (primary_mono sub a)
  have hs := sigma_le p a V
  unfold remaining
  omega


/-! ## Why the short-circuit hypothesis matters -/

/-- Read every primary but one in the first group, then every primary in the
other group. Both groups actually fail. The first group still admits passage,
the primary test has not stopped, and no digit has been touched. The second
group alone certifies rejection. This construction works for every game. -/
theorem short_circuit_example (g : Game) (x a : Bool) :
    ∃ (p : Path g) (V W : Group g), Certificate p x a V W ∧
      g.cut ≤ (primary p a).card ∧ g.cut ≤ cost p (!a) ∧
      ¬ Pass x a V ∧ OpenBoth p x a V ∧
      (primary p a).card < σ p a V ∧ ¬ Early false p a V := by
  have hr : 0 < g.r := by
    have hm : 2 ≤ g.M * g.t := g.spacing.trans
      (Nat.le_mul_of_pos_left g.t g.addresses)
    have := g.residues
    omega
  have hn : 0 < g.n := hr.trans_le g.reserve
  let j : Fin g.n := ⟨0, hn⟩
  let p : Path g := ((univ.erase j).toList.map (Query.primary a)) ++
    (List.finRange g.n).map (Query.primary (!a))
  let V : Group g := ⟨fun i => decide (i = j), fun _ _ _ => false⟩
  let Y : Group g := ⟨fun _ => false, V.bits⟩
  have hleft : primary p a = univ.erase j := by
    ext i
    simp [primary, p]
  have hright : primary p (!a) = univ := by
    ext i
    simp [primary, p, List.mem_finRange]
  have hc : (primary p a).card = g.n - 1 := by
    rw [hleft, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  have hsum : ones univ V.prim = 1 := by
    have he : univ.filter (fun i => i = j) = {j} := by ext; simp
    simp [ones, V, he]
  have hfail (b : Bool) (T : Group g) (ht : T.prim = V.prim) : ¬ Pass x b T := by
    rintro ⟨u, hu, _⟩
    have hd := ((selects_iff T.prim u).mp hu).1
    rw [ht, hsum] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    have := g.spacing
    omega
  have hm : Matches p a V Y := by
    refine ⟨?_, fun _ _ _ _ => rfl⟩
    intro i hi
    rw [hleft] at hi
    simp [Y, V, (mem_erase.mp hi).1]
  let u : Address g := ⟨0, g.addresses⟩
  have hu : Selects Y.prim u := by simp [Selects, ones, Y, u]
  have hz (i : Digit g) : parity (Y.bits u i) = 0 := by simp [parity, ones, Y, V]
  have hy : Pass x a Y := by
    refine ⟨u, hu, fun i _ => hz i, ?_⟩
    simpa [suffix, Y, V, parity, ones] using g.threshold x a
  refine ⟨p, V, V, ?_, ?_, ?_, hfail a V rfl, ?_, ?_, ?_⟩
  · apply (certificate_iff p x a V V).mpr
    right
    left
    rintro ⟨T, ht, hy'⟩
    apply hfail (!a) T _ (hy'.mpr rfl)
    funext i
    exact ht.1 i (by rw [hright]; exact mem_univ _)
  · unfold Game.cut
    omega
  · unfold cost Game.cut
    rw [hright, card_univ, Fintype.card_fin]
    omega
  · exact ⟨⟨Y, hm, by simp [hy]⟩,
      ⟨V, actual_matches p a V, by simp [hfail a V rfl]⟩⟩
  · exact short_of_live ⟨u, Y.prim, hm.1, hu⟩ (by unfold remaining; omega)
  · rintro ⟨v, i, hi, _⟩
    have hit := time_iff.mp hi
    have hh : 0 < g.h := Nat.sub_pos_of_lt g.unseen
    simp [Reached, observed, p] at hit
    omega

/-! ## Pointwise accounting -/

def charge (P : Prop) (k : ℕ) : ℕ := if P then k else 0

theorem charge_le (P : Prop) (k : ℕ) : charge P k ≤ k := by
  unfold charge
  split <;> omega

theorem space (g : Game) : g.n + g.d * g.h + g.w = 2 * g.cut :=
  Nat.add_sub_of_le g.room

theorem primary_charge {p : Path g} {x a : Bool} {V : Group g}
    (cross : g.cut ≤ (primary p a).card) (blocked : true ∉ values p x a V)
    (flag : Bool) :
    σ p a V ≤ (primary p a).card + charge (Early flag p a V) g.r := by
  by_cases h : (primary p a).card < σ p a V
  · rw [charge, if_pos (early_of_short blocked h flag)]
    have := sigma_le p a V
    unfold Game.cut at cross
    omega
  · omega

/-- The active and inactive charges never compete for the same reads. -/
theorem digit_charge {p : Path g} {x a : Bool} {V : Group g}
    (blocked : true ∉ values p x a V) (flag : Bool) :
    g.h * Z p a V + charge (¬ Active V ∧ Early flag p a V) g.h ≤ arrays p a := by
  by_cases h : Active V
  · simpa [charge, h] using charge_active blocked h
  · rw [Z_inactive h, mul_zero, zero_add]
    by_cases he : Early flag p a V
    · simpa [charge, h, he] using early_cost he
    · simp [charge, he]

/-- The strengthened bound (I), with the possible negative term moved
to the right. The designated group need only have crossed by the leaf.
Nothing here constrains the order of queries or the other group's outcome. -/
theorem path_bound {p : Path g} {x a : Bool} {V W : Group g}
    (cert : Certificate p x a V W) (cross : g.cut ≤ (primary p a).card)
    (flag : Bool) :
    σ p a V + g.h * Z p a V + charge (Pass x a V) g.w +
      charge (¬ Active V ∧ Early flag p a V) g.h ≤
      bill p + charge (Early flag p a V) g.r := by
  rw [bill_split p a]
  by_cases cheap : cost p (!a) < g.cut
  · have blocked := short_circuit cert (cheap_open x W cheap)
    have hn : ¬ Pass x a V := fun hp => blocked (actual_pass hp)
    rw [charge, if_neg hn]
    have hp := primary_charge cross blocked flag
    have hd := digit_charge blocked flag
    unfold cost
    omega
  · have hc : g.cut ≤ cost p a := by unfold cost; omega
    have hs := sigma_le p a V
    have hw := space g
    by_cases h : Active V
    · have hz : g.h * Z p a V ≤ g.d * g.h := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (Z_le p a V)
      have hp := charge_le (Pass x a V) g.w
      rw [show charge (¬ Active V ∧ Early flag p a V) g.h = 0 by simp [charge, h]]
      omega
    · have hn : ¬ Pass x a V := fun hp => h (pass_active hp)
      have hd : g.h ≤ g.d * g.h := Nat.le_mul_of_pos_left _ g.depth
      have he := charge_le (¬ Active V ∧ Early flag p a V) g.h
      rw [Z_inactive h, mul_zero, charge, if_neg hn]
      omega

def ind (P : Prop) : ℝ := if P then 1 else 0

theorem charge_real (P : Prop) (k : ℕ) : (charge P k : ℝ) = (k : ℝ) * ind P := by
  by_cases h : P <;> simp [charge, ind, h]

theorem inactive_charge (A E : Prop) (k : ℕ) :
    (charge (¬ A ∧ E) k : ℝ) = (k : ℝ) * ind (¬ A) * ind E := by
  by_cases ha : A <;> by_cases he : E <;> simp [charge, ind, ha, he]

/-- The finite comparison in real units, for either observable event. -/
theorem comparison {p : Path g} {x a : Bool} {V W : Group g}
    (cert : Certificate p x a V W) (cross : g.cut ≤ (primary p a).card)
    (flag : Bool) :
    (bill p : ℝ) ≥ (σ p a V : ℝ) + (g.h : ℝ) * (Z p a V : ℝ) +
      (g.w : ℝ) * ind (Pass x a V) +
      ((g.h : ℝ) * ind (¬ Active V) - (g.r : ℝ)) * ind (Early flag p a V) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (path_bound cert cross flag)
  push_cast at h
  rw [inactive_charge, charge_real, charge_real] at h
  linarith


/-- Replacing d h by d H loses exactly d q units on passing paths. -/
theorem pass_coefficient (g : Game) :
    (g.w : ℝ) = (g.cut : ℝ) - ((g.r : ℝ) + (g.d : ℝ) * (g.H : ℝ)) +
      (g.d : ℝ) * (g.q : ℝ) := by
  have hs := congrArg (Nat.cast : ℕ → ℝ) (space g)
  have hl := congrArg (Nat.cast : ℕ → ℝ)
    (show g.cut + g.r = g.n from Nat.sub_add_cancel g.reserve)
  have hh := congrArg (Nat.cast : ℕ → ℝ)
    (show g.h + g.q = g.H from Nat.sub_add_cancel g.unseen.le)
  push_cast at hs hl hh
  rw [← hh]
  linarith

/-- Equation (7). The event here requires a still possible active residue.
The coefficient H - q is taken in the reals, so all losses are signed. -/
theorem equation_seven {p : Path g} {x a : Bool} {V W : Group g}
    (cert : Certificate p x a V W) (cross : g.cut ≤ (primary p a).card) :
    (bill p : ℝ) ≥ (σ p a V : ℝ) +
      ind (Active V) * ((g.H : ℝ) - (g.q : ℝ)) * (Z p a V : ℝ) +
      (g.cut : ℝ) * ind (Pass x a V) -
      (g.r : ℝ) * ind (Early true p a V) +
      ((g.H : ℝ) - (g.q : ℝ)) * ind (¬ Active V ∧ Early true p a V) -
      ((g.r : ℝ) + (g.d : ℝ) * (g.H : ℝ)) * ind (Pass x a V) := by
  have h := comparison cert cross true
  have hh : (g.h : ℝ) = (g.H : ℝ) - (g.q : ℝ) := Nat.cast_sub g.unseen.le
  have hz : ind (Active V) * (g.h : ℝ) * (Z p a V : ℝ) =
      (g.h : ℝ) * (Z p a V : ℝ) := by
    by_cases ha : Active V
    · simp [ind, ha]
    · simp [Z_inactive ha]
  have he : ind (¬ Active V ∧ Early true p a V) =
      ind (¬ Active V) * ind (Early true p a V) := by
    by_cases ha : Active V <;> simp [ind, ha]
  have hp : 0 ≤ ind (Pass x a V) := by
    unfold ind
    split <;> simp
  have loss := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) g.d)
    (Nat.cast_nonneg (α := ℝ) g.q)) hp
  rw [← hh, hz, he]
  rw [pass_coefficient] at h
  linarith


/-! ## From adaptive Boolean trees to certificates -/

structure Input (g : Game) where
  label : Bool
  side : Bool → Group g

def Input.answer (I : Input g) : Query g → Bool
  | .label => I.label
  | .primary a i => (I.side a).prim i
  | .digit a u i b => (I.side a).bits u i b

def Target (I : Input g) : Prop :=
  Pass I.label false (I.side false) ∧ Pass I.label true (I.side true)

theorem target_split (I : Input g) (a : Bool) :
    Target I ↔ Pass I.label a (I.side a) ∧ Pass I.label (!a) (I.side (!a)) := by
  cases a
  · rfl
  · exact and_comm

inductive Tree (g : Game) where
  | leaf (result : Bool)
  | ask (query : Query g) (next : Bool → Tree g)

def trace (I : Input g) : Tree g → Path g
  | .leaf _ => []
  | .ask q next => q :: trace I (next (I.answer q))

def run (I : Input g) : Tree g → Bool
  | .leaf y => y
  | .ask q next => run I (next (I.answer q))

def Correct (T : Tree g) : Prop := ∀ I, run I T = true ↔ Target I

/-- Any input agreeing on the actual questions follows the same branches,
even when the order depends on all previous answers. -/
theorem replay {I J : Input g} (T : Tree g)
    (same : ∀ q ∈ trace I T, J.answer q = I.answer q) :
    trace J T = trace I T ∧ run J T = run I T := by
  induction T with
  | leaf y => exact ⟨rfl, rfl⟩
  | ask q next ih =>
    simp only [trace, List.forall_mem_cons] at same
    obtain ⟨ht, hr⟩ := ih (I.answer q) same.2
    simp only [trace, run, same.1, ht, hr, and_self]

theorem tree_certificate {T : Tree g} (correct : Correct T) (I : Input g)
    (a : Bool) : Certificate (trace I T) I.label a (I.side a) (I.side (!a)) := by
  intro Y R hY hR
  let J : Input g := ⟨I.label, fun b => if b = a then Y else R⟩
  have left : J.side a = Y := if_pos rfl
  have right : J.side (!a) = R := if_neg (by cases a <;> decide)
  have localMatch (b : Bool) : Matches (trace I T) b (I.side b) (J.side b) := by
    by_cases h : b = a
    · rw [h, left]
      exact hY
    · have hb : b = !a := by cases a <;> cases b <;> simp_all
      rw [hb, right]
      exact hR
  have same : ∀ q ∈ trace I T, J.answer q = I.answer q := by
    intro q hq
    cases q with
    | label => rfl
    | primary b i => exact (localMatch b).1 i (mem_filter.mpr ⟨mem_univ _, hq⟩)
    | digit b u i c => exact (localMatch b).2 u i c (mem_filter.mpr ⟨mem_univ _, hq⟩)
  have ht : Target J ↔ Target I := by
    rw [← correct J, ← correct I, (replay T same).2]
  rw [target_split J a, target_split I a, left, right] at ht
  exact ht


/-! ## Units of cost -/

/-- A direct label query contributes nothing to the auxiliary bill. -/
def price : Query g → ℕ
  | .label => 0
  | .primary _ _ => 1
  | .digit _ _ _ _ => 1

def reads (p : Path g) := (p.map price).sum

/-- Sum one function over the disjoint auxiliary coordinates. -/
def total (f : Query g → ℕ) : ℕ :=
  ∑ a : Bool, ((∑ i, f (.primary a i)) +
    ∑ u, ∑ i, ∑ b, f (.digit a u i b))

theorem total_add (f k : Query g → ℕ) :
    total (fun q => f q + k q) = total f + total k := by
  simp only [total, sum_add_distrib]
  omega

theorem total_single (q : Query g) :
    total (fun r => if r = q then 1 else 0) = price q := by
  cases q <;> simp [price, total, ite_and]

theorem bill_total (p : Path g) :
    bill p = total (fun r => if r ∈ p then 1 else 0) := by
  simp [total, bill, cost, arrays, arrayCost, primary, observed,
    ← sum_filter, Fintype.sum_bool, Nat.add_comm]


theorem bill_cons (q : Query g) (p : Path g) :
    bill (q :: p) = bill p + if q ∈ p then 0 else price q := by
  rw [bill_total, bill_total]
  by_cases h : q ∈ p
  · rw [if_pos h, add_zero]
    congr 1
    funext r
    have hm : r ∈ q :: p ↔ r ∈ p := by
      simp only [List.mem_cons]
      exact or_iff_right_of_imp (fun he => he.symm ▸ h)
    simp [hm]
  · rw [if_neg h, ← total_single, ← total_add]
    congr 1
    funext r
    by_cases he : r = q
    · simp [he, h]
    · simp [he]

theorem bill_le_reads (p : Path g) : bill p ≤ reads p := by
  induction p with
  | nil => simp [bill_total, total, reads]
  | cons q p ih =>
    rw [bill_cons, show reads (q :: p) = price q + reads p by simp [reads]]
    split <;> omega

theorem bill_eq_reads {p : Path g} (hn : p.Nodup) : bill p = reads p := by
  induction p with
  | nil => simp [bill_total, total, reads]
  | cons q p ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hn
    rw [bill_cons, if_neg fresh, ih tail]
    simp [reads, Nat.add_comm]

/-- Equation (7) for a pointwise correct finite deterministic tree.
The full auxiliary read count may include repeats. -/
theorem tree_seven {T : Tree g} (correct : Correct T) (I : Input g) (a : Bool)
    (cross : g.cut ≤ (primary (trace I T) a).card) :
    let p := trace I T
    let V := I.side a
    (reads p : ℝ) ≥ (σ p a V : ℝ) +
      ind (Active V) * ((g.H : ℝ) - (g.q : ℝ)) * (Z p a V : ℝ) +
      (g.cut : ℝ) * ind (Pass I.label a V) -
      (g.r : ℝ) * ind (Early true p a V) +
      ((g.H : ℝ) - (g.q : ℝ)) * ind (¬ Active V ∧ Early true p a V) -
      ((g.r : ℝ) + (g.d : ℝ) * (g.H : ℝ)) * ind (Pass I.label a V) :=
  le_trans (equation_seven (tree_certificate correct I a) cross)
    (Nat.cast_le.mpr (bill_le_reads _))

#print axioms games_exist
#print axioms blocked_address
#print axioms time_exact
#print axioms time_injective
#print axioms certificate_iff
#print axioms short_circuit
#print axioms short_circuit_example
#print axioms no_crossing
#print axioms crossing_with_reach
#print axioms path_bound
#print axioms comparison
#print axioms equation_seven
#print axioms tree_certificate
#print axioms bill_eq_reads
#print axioms tree_seven

end
end GroupBill
