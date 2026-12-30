import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
# Counting addresses and charging prefetched rows

A word is the set of its one positions. A mask is the set of positions read,
including positions with a zero answer. A mask and a fixed input together
specify a partial assignment. All certificates quantify over the entire
resulting subcube. Costs count distinct positions, with one unit per bit.
-/

namespace GroupRows

open Finset

abbrev Word (n : ℕ) := Finset (Fin n)
abbrev Address (n : ℕ) := Fin (n + 1)

variable {n : ℕ}

def Matches (mask x y : Word n) : Prop :=
  ∀ i ∈ mask, i ∈ y ↔ i ∈ x

theorem matches_self (mask x : Word n) : Matches mask x x :=
  fun _ _ => Iff.rfl

def unread (mask : Word n) := n - mask.card

theorem read_add_unread (mask : Word n) : mask.card + unread mask = n := by
  have h := card_le_univ mask
  rw [Fintype.card_fin] at h
  exact Nat.add_sub_of_le h

/-- Fill every unread position with a one. -/
def high (mask x : Word n) := (x ∩ mask) ∪ (univ \ mask)

theorem matches_iff (mask x y : Word n) :
    Matches mask x y ↔ x ∩ mask ⊆ y ∧ y ⊆ high mask x := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨hx, hm⟩ := mem_inter.mp hi
      exact (h i hm).mpr hx
    · intro i hi
      by_cases hm : i ∈ mask
      · exact mem_union_left _ (mem_inter.mpr ⟨(h i hm).mp hi, hm⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hm⟩)
  · rintro ⟨lo, hi⟩ i hm
    constructor
    · intro hy
      rcases mem_union.mp (hi hy) with h | h
      · exact (mem_inter.mp h).1
      · exact ((mem_sdiff.mp h).2 hm).elim
    · exact fun hx => lo (mem_inter.mpr ⟨hx, hm⟩)

theorem matches_low (mask x : Word n) : Matches mask x (x ∩ mask) :=
  (matches_iff ..).mpr ⟨Subset.rfl, subset_union_left⟩

theorem matches_high (mask x : Word n) : Matches mask x (high mask x) :=
  (matches_iff ..).mpr ⟨subset_union_left, Subset.rfl⟩

theorem high_card (mask x : Word n) :
    (high mask x).card = (x ∩ mask).card + unread mask := by
  have hd : Disjoint (x ∩ mask) (univ \ mask) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2
  rw [high, card_union_of_disjoint hd, card_sdiff (subset_univ _), card_univ,
    Fintype.card_fin, unread]

/-- The ordinary Hamming weight, including both endpoints 0 and n. -/
def weight (x : Word n) : Address n :=
  ⟨x.card, Nat.lt_succ_of_le (by simpa using card_le_univ x)⟩

/-- Defined by realizability, before identifying the interval. -/
noncomputable def candidates (mask x : Word n) : Finset (Address n) := by
  classical
  exact univ.filter fun i => ∃ y, Matches mask x y ∧ weight y = i

theorem mem_candidates (mask x : Word n) (i : Address n) :
    i ∈ candidates mask x ↔ ∃ y, Matches mask x y ∧ weight y = i := by
  classical
  simp only [candidates, mem_filter, mem_univ, true_and]

theorem weight_mem (mask x : Word n) : weight x ∈ candidates mask x :=
  (mem_candidates ..).mpr ⟨x, matches_self mask x, rfl⟩

theorem candidate_interval (mask x : Word n) (i : Address n) :
    i ∈ candidates mask x ↔
      (x ∩ mask).card ≤ i.val ∧ i.val ≤ (x ∩ mask).card + unread mask := by
  rw [mem_candidates, ← high_card]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨lo, hi⟩ := (matches_iff ..).mp hy
    exact ⟨card_le_card lo, card_le_card hi⟩
  · rintro ⟨lo, hi⟩
    obtain ⟨y, hy, hy', hc⟩ := exists_subsuperset_card_eq
      (show x ∩ mask ⊆ high mask x from subset_union_left) lo hi
    exact ⟨y, (matches_iff ..).mpr ⟨hy, hy'⟩, Fin.ext hc⟩

/-- Subtract the known weight to biject the possible addresses with 0,...,s. -/
theorem card_candidates (mask x : Word n) :
    (candidates mask x).card = unread mask + 1 := by
  rw [← card_range (unread mask + 1)]
  apply card_bij (fun i _ => i.val - (x ∩ mask).card)
  · intro i hi
    rw [candidate_interval] at hi
    rw [mem_range]
    omega
  · intro i hi j hj heq
    rw [candidate_interval] at hi hj
    apply Fin.ext
    omega
  · intro k hk
    rw [mem_range] at hk
    have cap := card_le_univ (high mask x)
    rw [high_card, Fintype.card_fin] at cap
    refine ⟨⟨(x ∩ mask).card + k, by omega⟩, ?_, ?_⟩
    · rw [candidate_interval]
      exact ⟨Nat.le_add_right .., Nat.add_le_add_left (by omega) _⟩
    · exact Nat.add_sub_cancel_left ..

/-- The label and guess are fixed. The suffix predicate may be any cut. -/
structure Row where
  d : ℕ
  m : ℕ
  hd : 3 ≤ d
  cut : Word m → Prop

namespace Row

def short : Row := ⟨3, 0, by decide, fun _ => False⟩

structure Bits (q : Row) where
  front : Word q.d
  back : Word q.m

namespace Bits

variable {q : Row}

def count (u : Bits q) := u.front.card + u.back.card

def Pass (u : Bits q) : Prop :=
  u.count ≤ 1 ∨ (u.front.card ≤ 1 ∧ q.cut u.back)

theorem short_pass (u : Bits short) : u.Pass ↔ u.count ≤ 1 := by
  simp only [Pass, short, and_false, or_false]

def Agrees (mask x y : Bits q) : Prop :=
  Matches mask.front x.front y.front ∧ Matches mask.back x.back y.back

theorem agrees_self (mask x : Bits q) : mask.Agrees x x :=
  ⟨matches_self _ _, matches_self _ _⟩

def Cert (mask x : Bits q) (v : Prop) : Prop :=
  ∀ y, mask.Agrees x y → (y.Pass ↔ v)

def ones (mask x : Bits q) :=
  (x.front ∩ mask.front).card + (x.back ∩ mask.back).card

theorem ones_le_count (mask x : Bits q) : mask.ones x ≤ mask.count :=
  Nat.add_le_add (card_le_card inter_subset_right) (card_le_card inter_subset_right)

/-- A zero fill preserves exactly the observed ones and can pass by clause one. -/
theorem failure_ones {mask x : Bits q} (hc : mask.Cert x False) :
    2 ≤ mask.ones x := by
  let y : Bits q := ⟨x.front ∩ mask.front, x.back ∩ mask.back⟩
  have ha : mask.Agrees x y := ⟨matches_low _ _, matches_low _ _⟩
  have hn : ¬ mask.ones x ≤ 1 := fun h => (hc y ha).mp (Or.inl h)
  omega

/-- Unlike two arbitrary ones, two prefix ones suffice for failure. -/
theorem two_prefix_fail {mask x : Bits q} (h : 2 ≤ (x.front ∩ mask.front).card) :
    mask.Cert x False := by
  intro y hy
  have ht := h.trans (card_le_card ((matches_iff ..).mp hy.1).1)
  apply iff_false_intro
  rintro (hp | ⟨hp, _⟩)
  · unfold count at hp
    omega
  · omega

/-- Both clauses reject two prefix ones. Fill all unseen prefix bits with ones. -/
theorem success_unseen {mask x : Bits q} (hc : mask.Cert x True) :
    (x.front ∩ mask.front).card + unread mask.front ≤ 1 := by
  let y : Bits q := ⟨high mask.front x.front, x.back⟩
  have ha : mask.Agrees x y := ⟨matches_high _ _, matches_self _ _⟩
  rw [← high_card]
  change y.front.card ≤ 1
  rcases (hc y ha).mpr trivial with h | h
  · exact (Nat.le_add_right _ _).trans h
  · exact h.1

theorem success_prefix {mask x : Bits q} (hc : mask.Cert x True) :
    q.d - 1 ≤ mask.front.card := by
  have hunseen := success_unseen hc
  have htotal := read_add_unread mask.front
  omega

theorem two_reads {mask x : Bits q} {v : Prop} (hc : mask.Cert x v) :
    2 ≤ mask.count := by
  by_cases h : v
  · have hs : mask.Cert x True := fun y hy => iff_true_intro ((hc y hy).mpr h)
    have hreads := success_prefix hs
    have hlength := q.hd
    unfold count
    omega
  · have hf : mask.Cert x False := fun y hy => iff_false_intro (fun hp => h ((hc y hy).mp hp))
    exact (failure_ones hf).trans (ones_le_count ..)

end Bits
end Row

/-- Distinct addresses have distinct coordinates, even for identical row types. -/
abbrev Layout (n : ℕ) := Address n → Row

structure Input (g : Layout n) where
  main : Word n
  rows : (i : Address n) → (g i).Bits

namespace Input

variable {g : Layout n}

def selected (x : Input g) := weight x.main

def Pass (x : Input g) : Prop := (x.rows x.selected).Pass

def Agrees (mask x y : Input g) : Prop :=
  Matches mask.main x.main y.main ∧ ∀ i, (mask.rows i).Agrees (x.rows i) (y.rows i)

theorem agrees_self (mask x : Input g) : mask.Agrees x x :=
  ⟨matches_self _ _, fun _ => Row.Bits.agrees_self _ _⟩

/-- The verdict must hold on every input compatible with the observed bits.
In particular, this does not reveal the full primary word to the algorithm. -/
def Cert (mask x : Input g) (v : Prop) : Prop :=
  ∀ y, mask.Agrees x y → (y.Pass ↔ v)

/-- Event R, the existence of a passing completion at the fixed label. -/
def CanPass (mask x : Input g) : Prop :=
  ∃ y, mask.Agrees x y ∧ y.Pass

theorem no_pass_iff (mask x : Input g) :
    ¬ mask.CanPass x ↔ mask.Cert x False := by
  constructor
  · intro h y hy
    exact iff_false_intro fun hp => h ⟨y, hy, hp⟩
  · rintro hc ⟨y, hy, hp⟩
    exact (hc y hy).mp hp

theorem pass_implies_canPass (mask x : Input g) (h : x.Pass) : mask.CanPass x :=
  ⟨x, agrees_self _ _, h⟩

/-- A group verdict is equivalent to that same verdict on every possible row.
To vary just one row, splice a realizing primary word and that row completion
into the fixed input. All other rows retain their actual values. -/
theorem cert_iff_rows (mask x : Input g) (v : Prop) :
    mask.Cert x v ↔ ∀ i ∈ candidates mask.main x.main,
      (mask.rows i).Cert (x.rows i) v := by
  constructor
  · intro hc i hi z hz
    obtain ⟨p, hp, hw⟩ := (mem_candidates ..).mp hi
    let y : Input g := ⟨p, Function.update x.rows i z⟩
    have ha : mask.Agrees x y := by
      refine ⟨hp, ?_⟩
      intro k
      change (mask.rows k).Agrees (x.rows k) (Function.update x.rows i z k)
      by_cases hk : k = i
      · subst k
        rw [Function.update_same]
        exact hz
      · rw [Function.update_noteq hk]
        exact Row.Bits.agrees_self _ _
    have sy : y.selected = i := hw
    have h := hc y ha
    rw [Pass, sy] at h
    simpa only [y, Function.update_same] using h
  · intro hc y hy
    have hi : y.selected ∈ candidates mask.main x.main :=
      (mem_candidates ..).mpr ⟨y.main, hy.1, rfl⟩
    exact hc y.selected hi _ (hy.2 _)

variable {mask x early : Input g} {v : Prop}

theorem candidate_two_reads (hc : mask.Cert x v) {i : Address n}
    (hi : i ∈ candidates mask.main x.main) : 2 ≤ (mask.rows i).count :=
  Row.Bits.two_reads ((cert_iff_rows ..).mp hc i hi)

/-- In particular, a selected row with fewer than two observed ones rules
out a failure certificate even when other rows have already been read. -/
theorem few_ones_canPass (h : (mask.rows x.selected).ones (x.rows x.selected) < 2) :
    mask.CanPass x := by
  by_contra hn
  have hc := (no_pass_iff ..).mp hn
  have hr := (cert_iff_rows ..).mp hc x.selected (weight_mem ..)
  exact (Nat.not_le_of_lt h) (Row.Bits.failure_ones hr)

/-- Two masks on the same actual input. No restriction on the order or
distribution of the earlier reads. -/
def Extends (leaf pre : Input g) : Prop :=
  pre.main ⊆ leaf.main ∧ ∀ i,
    (pre.rows i).front ⊆ (leaf.rows i).front ∧ (pre.rows i).back ⊆ (leaf.rows i).back

def rowCost (mask : Input g) : ℕ := ∑ i, (mask.rows i).count

def apart (mask : Input g) (i : Address n) : ℕ :=
  ∑ k ∈ univ.erase i, (mask.rows k).count

def cost (mask : Input g) : ℕ := mask.main.card + mask.rowCost

def touched (mask : Input g) : Finset (Address n) :=
  univ.filter fun i => 0 < (mask.rows i).count

theorem card_touched_le (mask : Input g) : mask.touched.card ≤ mask.rowCost := by
  calc
    _ = ∑ _i ∈ mask.touched, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ mask.touched, (mask.rows i).count := by
      exact sum_le_sum (fun _ hi => (mem_filter.mp hi).2)
    _ ≤ mask.rowCost := sum_le_sum_of_subset (subset_univ _)

theorem apart_add (mask : Input g) (i : Address n) :
    mask.apart i + (mask.rows i).count = mask.rowCost :=
  sum_erase_add univ (fun k => (mask.rows k).count) (mem_univ i)

theorem Extends.count_le (he : mask.Extends early) (i : Address n) :
    (early.rows i).count ≤ (mask.rows i).count :=
  Nat.add_le_add (card_le_card (he.2 i).1) (card_le_card (he.2 i).2)

theorem Extends.rowCost_le (he : mask.Extends early) : early.rowCost ≤ mask.rowCost :=
  sum_le_sum fun i _ => he.count_le i

theorem Extends.apart_le (he : mask.Extends early) (i : Address n) :
    early.apart i ≤ mask.apart i :=
  sum_le_sum fun k _ => he.count_le k

/-- One counting lemma handles both the full bill and the bill with the
actual address removed. Reads on impossible rows still count. -/
theorem rows_lower_bound (hc : mask.Cert x v) {s : Finset (Address n)} :
    2 * (candidates mask.main x.main ∩ s).card ≤ ∑ i ∈ s, (mask.rows i).count := by
  let t := candidates mask.main x.main ∩ s
  calc
    _ = ∑ _i ∈ t, (2 : ℕ) := by simp [t, Nat.mul_comm]
    _ ≤ ∑ i ∈ t, (mask.rows i).count :=
      sum_le_sum fun _ hi => candidate_two_reads hc (mem_inter.mp hi).1
    _ ≤ _ := sum_le_sum_of_subset inter_subset_right

theorem rowCost_bound (hc : mask.Cert x v) :
    2 * (unread mask.main + 1) ≤ mask.rowCost := by
  simpa only [inter_univ, card_candidates, rowCost] using
    (rows_lower_bound (s := univ) hc)

theorem apart_bound (hc : mask.Cert x v) :
    2 * unread mask.main ≤ mask.apart x.selected := by
  have hi : x.selected ∈ candidates mask.main x.main := weight_mem ..
  have heq : candidates mask.main x.main ∩ univ.erase x.selected =
      (candidates mask.main x.main).erase x.selected := by
    ext i
    simp only [mem_inter, mem_erase, mem_univ, and_true, true_and, and_comm]
  have h := rows_lower_bound (s := univ.erase x.selected) hc
  rw [heq, card_erase_of_mem hi, card_candidates, Nat.add_sub_cancel] at h
  exact h

theorem resolved_cost (hc : mask.Cert x v) :
    n + unread mask.main + 2 ≤ mask.cost := by
  have hr := rowCost_bound hc
  have hm := read_add_unread mask.main
  unfold cost
  omega

end Input

variable {g h : Layout n} {a x early : Input g} {b y : Input h} {r : ℕ}

/-- The two tests use disjoint variables. A correct fixed-label leaf must
give the actual AND on every pair of compatible completions. -/
def AndCert (a : Input g) (b : Input h) (x : Input g) (y : Input h) : Prop :=
  ∀ u v, a.Agrees x u → b.Agrees y v → ((u.Pass ∧ v.Pass) ↔ (x.Pass ∧ y.Pass))

/-- Entire auxiliary bill at the leaf, excluding any purchase of the label. -/
def bill (a : Input g) (b : Input h) := a.cost + b.cost

theorem AndCert.other_cert (hc : AndCert a b x y) (hp : a.CanPass x) :
    b.Cert y y.Pass := by
  obtain ⟨u, hu, hu'⟩ := hp
  intro v hv
  have he := (hc u v hu hv).trans (hc u y hu (b.agrees_self y)).symm
  exact ⟨fun hv' => (he.mp ⟨hu', hv'⟩).2, fun hy => (he.mpr ⟨hu', hy⟩).2⟩

theorem AndCert.resolved (hc : AndCert a b x y) :
    a.Cert x False ∨ b.Cert y y.Pass := by
  by_cases hp : a.CanPass x
  · exact Or.inr (hc.other_cert hp)
  · exact Or.inl ((Input.no_pass_iff ..).mp hp)

theorem no_crossing (hc : AndCert a b x y)
    (ha : a.main.card < n - r) (hb : b.main.card < n - r) :
    n + r + 3 ≤ bill a b := by
  unfold bill
  rcases hc.resolved with h₁ | h₂
  · have hcost := Input.resolved_cost h₁
    have htotal := read_add_unread a.main
    omega
  · have hcost := Input.resolved_cost h₂
    have htotal := read_add_unread b.main
    omega

/-- Prepayment K can be spread over arbitrary rows. If A fails, use both
lower bounds on its final row bill. Otherwise B is resolved independently.
The doubled inequality retains one spare unit in the undoubled bill. -/
theorem direct_bill_twice (hc : AndCert a b x y) (he : a.Extends early) :
    n * 2 + early.rowCost + 2 ≤ bill a b * 2 := by
  have hk := he.rowCost_le
  unfold bill
  rcases hc.resolved with h₁ | h₂
  · have hrows := Input.rowCost_bound h₁
    have htotal := read_add_unread a.main
    unfold Input.cost
    omega
  · have hcost := Input.resolved_cost h₂
    unfold Input.cost at *
    omega

open scoped Classical in
/-- Count j once. Even when the selected row was touched early, the
prepayment on *all other rows* still earns its half credit. -/
theorem selected_bill_twice (hc : AndCert a b x y) (he : a.Extends early)
    (hcross : n - r ≤ early.main.card) :
    (n + (a.rows x.selected).count + (if a.CanPass x then n - r else 0)) * 2 +
      early.apart x.selected ≤ bill a b * 2 := by
  have hk := he.apart_le x.selected
  have hs := a.apart_add x.selected
  unfold bill
  by_cases hp : a.CanPass x
  · rw [if_pos hp]
    have hcost := Input.resolved_cost (hc.other_cert hp)
    have hmain := card_le_card he.1
    unfold Input.cost at *
    omega
  · rw [if_neg hp]
    have hrows := Input.apart_bound ((Input.no_pass_iff ..).mp hp)
    have htotal := read_add_unread a.main
    unfold Input.cost
    omega

/-- Keep the factor 1/2 exact, including for odd prepayment. -/
private theorem half_charge {base k j w u : ℕ} (hle : (base + j + w) * 2 + k ≤ u * 2) :
    (base : ℝ) + k / 2 + j + w ≤ (u : ℝ) := by
  have h' : ((base : ℝ) + j + w) * 2 + k ≤ (u : ℝ) * 2 := by exact_mod_cast hle
  apply le_of_mul_le_mul_right _ (two_pos (α := ℝ))
  simpa only [add_mul, div_mul_cancel₀ _ (two_ne_zero (α := ℝ)), add_comm,
    add_left_comm, add_assoc] using h'

theorem direct_bill (hc : AndCert a b x y) (he : a.Extends early) :
    (n : ℝ) + early.rowCost / 2 ≤ (bill a b : ℝ) := by
  have h₁ := direct_bill_twice hc he
  have h₂ : (n + 0 + 0) * 2 + early.rowCost ≤ bill a b * 2 := by omega
  simpa using half_charge h₂

open scoped Classical in
theorem selected_bill_apart (hc : AndCert a b x y) (he : a.Extends early)
    (hcross : n - r ≤ early.main.card) :
    (n : ℝ) + early.apart x.selected / 2 + (a.rows x.selected).count +
      (if a.CanPass x then (↑(n - r) : ℝ) else 0) ≤ (bill a b : ℝ) := by
  simpa only [apply_ite Nat.cast, Nat.cast_zero] using
    half_charge (selected_bill_twice hc he hcross)

open scoped Classical in
theorem selected_bill (hc : AndCert a b x y) (he : a.Extends early)
    (hcross : n - r ≤ early.main.card) (fresh : (early.rows x.selected).count = 0) :
    (n : ℝ) + early.rowCost / 2 + (a.rows x.selected).count +
      (if a.CanPass x then (↑(n - r) : ℝ) else 0) ≤ (bill a b : ℝ) := by
  have hk := early.apart_add x.selected
  rw [fresh, Nat.add_zero] at hk
  rw [← hk]
  exact selected_bill_apart hc he hcross

/-- Sharpness for any layouts and primary word. Prefetch two ones in the
eventually selected prefix, finish reading only A's primary string, and
reject. This attains the direct bound with its spare unit. Crediting all
of K again alongside j would overcharge even before the R term. -/
theorem overlap_counterexample (g h : Layout n) (w : Word n) (r : ℕ) :
    ∃ (a early x : Input g) (b : Input h),
      x.main = w ∧ AndCert a b x b ∧ a.Extends early ∧ early.main.card = n - r ∧
      early.rowCost = 2 ∧ (early.rows x.selected).count = 2 ∧
      (a.rows x.selected).count = 2 ∧ ¬ a.CanPass x ∧ bill a b = n + 2 ∧
      (bill a b : ℝ) < (n : ℝ) + early.rowCost / 2 + (a.rows x.selected).count := by
  let i := weight w
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (show 2 ≤ (univ : Word (g i).d).card by
      rw [card_univ, Fintype.card_fin]
      exact le_trans (by decide : 2 ≤ 3) (g i).hd)
  obtain ⟨p, _, hp⟩ := exists_subset_card_eq
    (show n - r ≤ (univ : Word n).card by simp)
  let blank : (k : Address n) → (g k).Bits := fun _ => ⟨∅, ∅⟩
  let rows := Function.update blank i (⟨s, ∅⟩ : (g i).Bits)
  let x : Input g := ⟨w, rows⟩
  let a : Input g := ⟨univ, rows⟩
  let early : Input g := ⟨p, rows⟩
  let b : Input h := ⟨∅, fun _ => ⟨∅, ∅⟩⟩
  have hi : (rows i).count = 2 := by
    simp [rows, Row.Bits.count, hs]
  have hk : early.rowCost = 2 := by
    change (∑ k, (rows k).count) = 2
    rw [sum_eq_single_of_mem i (mem_univ _), hi]
    intro k _ hki
    simp [rows, Function.update_noteq hki, blank, Row.Bits.count]
  have hf : a.Cert x False := by
    have hr : (rows i).Cert (rows i) False := by
      apply Row.Bits.two_prefix_fail
      simp [rows, hs]
    intro z hz
    have hm : z.main = w := by
      ext k
      exact hz.1 k (mem_univ _)
    have hw : z.selected = i := congrArg weight hm
    rw [Input.Pass, hw]
    exact hr _ (hz.2 i)
  have hc : AndCert a b x b := by
    intro u v hu _
    exact ⟨fun ht => ((hf u hu).mp ht.1).elim,
      fun ht => ((hf x (a.agrees_self x)).mp ht.1).elim⟩
  have he : a.Extends early := ⟨subset_univ _, fun _ => ⟨Subset.rfl, Subset.rfl⟩⟩
  have hu : bill a b = n + 2 := by
    have ha : a.rowCost = 2 := hk
    have hb : b.cost = 0 := by simp [b, Input.cost, Input.rowCost, Row.Bits.count]
    rw [bill, hb, Nat.add_zero, Input.cost, ha]
    simp [a]
  refine ⟨a, early, x, b, rfl, hc, he, hp, hk, hi, hi,
    (Input.no_pass_iff ..).mpr hf, hu, ?_⟩
  have hj : (a.rows x.selected).count = 2 := hi
  rw [hu, hk, hj, Nat.cast_add, Nat.cast_ofNat, div_self (two_ne_zero (α := ℝ))]
  exact add_lt_add_right (lt_add_one (n : ℝ)) 2

-- Audit the intermediate semantics as well as the two real-valued bounds.
#print axioms candidate_interval
#print axioms card_candidates
#print axioms Row.Bits.short_pass
#print axioms Row.Bits.failure_ones
#print axioms Row.Bits.success_prefix
#print axioms Row.Bits.two_reads
#print axioms Input.no_pass_iff
#print axioms Input.pass_implies_canPass
#print axioms Input.cert_iff_rows
#print axioms Input.candidate_two_reads
#print axioms Input.few_ones_canPass
#print axioms Input.card_touched_le
#print axioms Input.apart_add
#print axioms Input.rowCost_bound
#print axioms Input.apart_bound
#print axioms Input.resolved_cost
#print axioms AndCert.other_cert
#print axioms AndCert.resolved
#print axioms no_crossing
#print axioms direct_bill_twice
#print axioms direct_bill
#print axioms selected_bill_twice
#print axioms selected_bill_apart
#print axioms selected_bill
#print axioms overlap_counterexample

end GroupRows
