import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# Ordered extensions without replacement

The weights are products from independent draws. We discard collisions and
never divide by the mass still available. Lists record the order of the draws.
-/

noncomputable section

open Finset

namespace OrderedExtension

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All ordered length-`n` continuations after excluding the set `s`. -/
def tuples (s : Finset ι) : ℕ → Finset (List ι)
  | 0 => {[]}
  | n + 1 => (univ \ s).biUnion fun i =>
      (tuples (insert i s) n).image (List.cons i)

theorem mem_tuples {s : Finset ι} {n : ℕ} {l : List ι} :
    l ∈ tuples s n ↔ l.length = n ∧ l.Nodup ∧ ∀ i ∈ l, i ∉ s := by
  induction n generalizing s l with
  | zero =>
    cases l <;> simp [tuples]
  | succ n ih =>
    cases l with
    | nil => simp [tuples]
    | cons i l =>
      simp only [tuples, mem_biUnion, mem_sdiff, mem_univ, true_and,
        mem_image, List.cons.injEq, List.length_cons, Nat.succ.injEq, List.nodup_cons]
      constructor
      · rintro ⟨j, hj, t, ht, rfl, rfl⟩
        obtain ⟨hlen, hd, hav⟩ := ih.mp ht
        refine ⟨hlen, ⟨fun h => hav j h (mem_insert_self _ _), hd⟩, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hj
        · exact fun h => hav a ha (mem_insert_of_mem h)
      · rintro ⟨hlen, ⟨hi, hd⟩, hav⟩
        refine ⟨i, hav i (by simp), l, ih.mpr ⟨hlen, hd, ?_⟩, rfl, rfl⟩
        intro a ha h
        rcases mem_insert.mp h with rfl | h
        · exact hi ha
        · exact hav a (List.mem_cons_of_mem _ ha) h

/-- Partition by the first index. Different heads yield disjoint images,
and prefixing a fixed head is injective. -/
theorem sum_tuples_succ (s : Finset ι) (n : ℕ) (f : List ι → ℝ) :
    ∑ l ∈ tuples s (n + 1), f l =
      ∑ i ∈ univ \ s, ∑ t ∈ tuples (insert i s) n, f (i :: t) := by
  rw [tuples, sum_biUnion]
  · refine sum_congr rfl fun i _ => sum_image ?_
    intro a _ b _ h
    exact (List.cons.inj h).2
  · intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro l hi hj
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    obtain ⟨b, _, he⟩ := mem_image.mp hj
    exact hij (List.cons.inj he.symm).1

/-- Ordinary product, also defined on lists containing repetitions. -/
def weight (y : ι → ℝ) (l : List ι) : ℝ := (l.map y).prod

@[simp] theorem weight_nil (y : ι → ℝ) : weight y [] = 1 := rfl

@[simp] theorem weight_cons (y : ι → ℝ) (i : ι) (l : List ι) :
    weight y (i :: l) = y i * weight y l := by
  simp [weight]

/-- The first draw has its own weights. Only nonempty lists are used. -/
def firstWeight (x y : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: t => x i * weight y t

/-- Total product weight of all legal continuations. -/
def mass (y : ι → ℝ) (s : Finset ι) (n : ℕ) : ℝ :=
  ∑ l ∈ tuples s n, weight y l

@[simp] theorem mass_zero (y : ι → ℝ) (s : Finset ι) : mass y s 0 = 1 := by
  simp [mass, tuples]

theorem mass_succ (y : ι → ℝ) (s : Finset ι) (n : ℕ) :
    mass y s (n + 1) = ∑ i ∈ univ \ s, y i * mass y (insert i s) n := by
  simp only [mass, sum_tuples_succ, weight_cons, mul_sum]

theorem sum_firstWeight (x y : ι → ℝ) (k : ℕ) :
    ∑ l ∈ tuples ∅ (k + 1), firstWeight x y l =
      ∑ i, x i * mass y {i} k := by
  simp [sum_tuples_succ, firstWeight, mass, mul_sum]

/-- At the final choice at most `k` indices have been excluded. -/
theorem mass_lower {y : ι → ℝ} {H : ℝ} {k : ℕ}
    (hy : ∀ i, 0 ≤ y i) (hH : 0 ≤ H)
    (remain : ∀ s : Finset ι, s.card ≤ k → H ≤ ∑ i ∈ univ \ s, y i)
    (s : Finset ι) (n : ℕ) (budget : s.card + n ≤ k + 1) :
    H ^ n ≤ mass y s n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [mass_succ, pow_succ']
    calc
      H * H ^ n ≤ (∑ i ∈ univ \ s, y i) * H ^ n :=
        mul_le_mul_of_nonneg_right (remain s (by omega)) (pow_nonneg hH _)
      _ = ∑ i ∈ univ \ s, y i * H ^ n := sum_mul _ _ _
      _ ≤ _ := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ ?_) (hy i)
        have := card_insert_le i s
        omega

/-- The ordered, distinct `(i, j₁, …, jₖ)` sum in the proof after (4). -/
theorem ordered_extension {x y : ι → ℝ} {H : ℝ} {k : ℕ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hH : 0 ≤ H)
    (remain : ∀ s : Finset ι, s.card ≤ k → H ≤ ∑ i ∈ univ \ s, y i) :
    (∑ i, x i) * H ^ k ≤ ∑ l ∈ tuples ∅ (k + 1), firstWeight x y l := by
  rw [sum_firstWeight, sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hx i)
  exact mass_lower hy hH remain {i} k (by simp [Nat.add_comm])

theorem weight_nonneg {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (l : List ι) :
    0 ≤ weight y l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [weight_cons]
    exact mul_nonneg (hy i) ih

theorem mass_nonneg {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (s : Finset ι) (n : ℕ) :
    0 ≤ mass y s n := sum_nonneg fun l _ => weight_nonneg hy l

/-- Dropping the distinctness and exclusion restrictions gives an upper bound. -/
theorem mass_upper {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) (s : Finset ι) (n : ℕ) :
    mass y s n ≤ (∑ i, y i) ^ n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [mass_succ, pow_succ']
    calc
      _ ≤ ∑ i ∈ univ \ s, y i * (∑ j, y j) ^ n :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (hy i)
      _ = (∑ i ∈ univ \ s, y i) * (∑ j, y j) ^ n := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_le_univ_sum_of_nonneg hy)
        (pow_nonneg (sum_nonneg fun i _ => hy i) n)

/-- This holds for any number of independent draws, including more than
the number of indices. The missing mass is available for collision fill. -/
theorem probability_mass {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (n : ℕ) : 0 ≤ mass p ∅ n ∧ mass p ∅ n ≤ 1 := by
  exact ⟨mass_nonneg hp _ _, by simpa [hp1] using mass_upper hp ∅ n⟩

/-- Keep the original probabilities of distinct draws and give every
collision the same fallback law. -/
def filled (p : ι → ℝ) (n : ℕ) (event : List ι → ℝ) (fallback : ℝ) : ℝ :=
  (∑ l ∈ tuples ∅ n, weight p l * event l) + (1 - mass p ∅ n) * fallback

theorem filled_nonneg {p : ι → ℝ} {n : ℕ} {event : List ι → ℝ} {fallback : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (he : ∀ l ∈ tuples ∅ n, 0 ≤ event l) (hf : 0 ≤ fallback) :
    0 ≤ filled p n event fallback :=
  add_nonneg (sum_nonneg fun l hl => mul_nonneg (weight_nonneg hp l) (he l hl))
    (mul_nonneg (sub_nonneg.mpr (probability_mass hp hp1 n).2) hf)

/-- A probability law for every retained tuple and one for collisions
give a probability law on the same finite outcome space. -/
theorem filled_probability {β : Type*} [Fintype β] {p : ι → ℝ} {n : ℕ}
    {law : List ι → β → ℝ} {fallback : β → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (he : ∀ l ∈ tuples ∅ n, (∀ t, 0 ≤ law l t) ∧ ∑ t, law l t = 1)
    (hf : (∀ t, 0 ≤ fallback t) ∧ ∑ t, fallback t = 1) :
    (∀ t, 0 ≤ filled p n (fun l => law l t) (fallback t)) ∧
      ∑ t, filled p n (fun l => law l t) (fallback t) = 1 := by
  refine ⟨fun t => filled_nonneg hp hp1 (fun l hl => (he l hl).1 t) (hf.1 t), ?_⟩
  simp only [filled, sum_add_distrib]
  rw [sum_comm, ← mul_sum, hf.2, mul_one]
  have keep : ∑ l ∈ tuples ∅ n, ∑ t, weight p l * law l t = mass p ∅ n := by
    refine sum_congr rfl fun l hl => ?_
    rw [← mul_sum, (he l hl).2, mul_one]
  rw [keep, add_sub_cancel]

/-- Total mass before any deletion does not suffice. Two strictly positive
weights and two draws already lose half the mass to collisions. -/
theorem total_only_counterexample :
    let p : Bool → ℝ := fun _ => 1 / 2
    (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      (∑ l ∈ tuples ∅ (1 + 1), firstWeight p p l) = 1 / 2 := by
  dsimp only
  refine ⟨fun _ => by norm_num, by norm_num [Fintype.sum_bool], ?_⟩
  rw [sum_firstWeight]
  simp only [Fintype.sum_bool, mass_succ, mass_zero, mul_one, sum_sdiff_eq_sub (subset_univ _)]
  norm_num [Fintype.sum_bool]

/-- Even powers make a signed lower bound insufficient. One index and two
extensions suffice, even when the first draw has unit mass. -/
theorem negative_floor_counterexample :
    (∀ s : Finset Unit, s.card ≤ 2 → (-1 : ℝ) ≤ ∑ _i ∈ univ \ s, (0 : ℝ)) ∧
    (∑ l ∈ tuples (∅ : Finset Unit) 3, firstWeight (fun _ => 1) (fun _ => 0) l) <
      (∑ _i : Unit, (1 : ℝ)) * (-1 : ℝ) ^ 2 := by
  constructor
  · intros
    simp
  · rw [show 3 = 2 + 1 by rfl, sum_firstWeight]
    norm_num [mass_succ]

/-! ## The deletion estimate for the cheap positions after (4) -/

/-- Any set of at most `k` positions carries weight at most `k τ`. -/
theorem removed_le {p : ι → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (cap : ∀ i, p i ≤ τ)
    {s : Finset ι} {k : ℕ} (hs : s.card ≤ k) : ∑ i ∈ s, p i ≤ k * τ := by
  calc
    _ ≤ s.card • τ := sum_le_card_nsmul _ _ _ fun i _ => cap i
    _ = (s.card : ℝ) * τ := nsmul_eq_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hτ

/-- The positive part of the scalar lower bound in the manuscript. -/
def floorMass (k : ℕ) (τ r b z : ℝ) : ℝ :=
  max 0 ((1 - ((k : ℝ) + 1) * τ - r * z) / b)

theorem cheap_remaining {p y z : ι → ℝ} {cheap : Finset ι} {τ r b : ℝ}
    (hτ : 0 ≤ τ) (hr : 0 ≤ r) (hb : 0 < b)
    (cap : ∀ i, p i ≤ τ) (hp1 : ∑ i, p i = 1)
    (bad : ∑ i ∈ univ \ cheap, p i ≤ τ)
    (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (localBound : ∀ i ∈ cheap, p i ≤ r * z i + b * y i)
    {k : ℕ} (s : Finset ι) (hs : s.card ≤ k) :
    floorMass k τ r b (∑ i, z i) ≤ ∑ i ∈ univ \ s, y i := by
  have split := sum_sdiff (f := p) (subset_univ cheap)
  have part := sum_sdiff (f := p) (inter_subset_left (s₁ := cheap) (s₂ := s))
  rw [sdiff_inter_self_left] at part
  have lost := removed_le hτ cap ((card_le_card (inter_subset_right
    (s₁ := cheap) (s₂ := s))).trans hs)
  have cheapLeft : 1 - ((k : ℝ) + 1) * τ ≤ ∑ i ∈ cheap \ s, p i := by
    linarith only [split, hp1, bad, part, lost]
  have bound : ∑ i ∈ cheap \ s, p i ≤ r * (∑ i, z i) + b * ∑ i ∈ univ \ s, y i := by
    calc
      _ ≤ ∑ i ∈ cheap \ s, (r * z i + b * y i) :=
        sum_le_sum fun i h => localBound i (mem_sdiff.mp h).1
      _ = r * (∑ i ∈ cheap \ s, z i) + b * ∑ i ∈ cheap \ s, y i := by
        rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by
        refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg hz) hr)
          (mul_le_mul_of_nonneg_left ?_ hb.le)
        apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hy i)
        exact fun i hi => mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩
  refine max_le (sum_nonneg fun i _ => hy i) ((div_le_iff hb).mpr ?_)
  linarith only [cheapLeft, bound]

/-! ## Event masses for one C replacement and k E replacements -/

/-- Local replacement ratio including the probability of drawing this index. -/
def ratio (p a d : ι → ℝ) (i : ι) : ℝ := p i * d i / a i

/-- The selected positions use C, then E. The complement keeps A.
The final summand assigns all collision mass to a fixed law, whose mass
on the event of interest is `fill`. -/
def replaced (p a d e : ι → ℝ) (k : ℕ) (fill : ℝ) : ℝ :=
  filled p (k + 1) (fun l => firstWeight d e l * ∏ i ∈ univ \ l.toFinset, a i) fill

theorem ratio_nonneg {p a d : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 < a i)
    (hd : ∀ i, 0 ≤ d i) (i : ι) : 0 ≤ ratio p a d i :=
  div_nonneg (mul_nonneg (hp i) (hd i)) (ha i).le

theorem weight_ratio (p a e : ι → ℝ) (l : List ι) :
    weight (ratio p a e) l = weight p l * weight e l / weight a l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [weight_cons, ih, ratio, div_mul_div_comm]
    ring

theorem distinct_term (p a d e : ι → ℝ) (ha : ∀ i, 0 < a i)
    (l : List ι) (hl : l.Nodup) :
    firstWeight (ratio p a d) (ratio p a e) l * (∏ i, a i) =
      weight p l * firstWeight d e l * ∏ i ∈ univ \ l.toFinset, a i := by
  have hpos : 0 < weight a l := by
    rw [weight, ← List.prod_toFinset a hl]
    exact prod_pos fun i _ => ha i
  have split : (∏ i, a i) = weight a l * ∏ i ∈ univ \ l.toFinset, a i := by
    rw [weight, ← List.prod_toFinset a hl, mul_comm, prod_sdiff (subset_univ _)]
  rw [split, ← mul_assoc]
  congr 1
  cases l with
  | nil => simp [firstWeight]
  | cons i t =>
    simp only [firstWeight, weight_ratio, ratio, div_mul_div_comm]
    rw [← weight_cons a i t, div_mul_cancel₀ _ hpos.ne', weight_cons]
    ring

/-- The manuscript's normalized V bound including the collision fill.
No assumption about the mass of the event under the filling law beyond
nonnegativity is needed for this direction. -/
theorem replaced_lower {p a d e : ι → ℝ} {H fill : ℝ} {k : ℕ}
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hf : 0 ≤ fill) (hH : 0 ≤ H)
    (remain : ∀ s : Finset ι, s.card ≤ k → H ≤ ∑ i ∈ univ \ s, ratio p a e i) :
    (∑ i, ratio p a d i) * H ^ k ≤ replaced p a d e k fill / (∏ i, a i) := by
  have hP : 0 < ∏ i, a i := prod_pos fun i _ => ha i
  have htail := ordered_extension (ratio_nonneg hp ha hd) (ratio_nonneg hp ha he) hH remain
  refine (le_div_iff hP).mpr ((mul_le_mul_of_nonneg_right htail hP.le).trans ?_)
  rw [sum_mul, replaced, filled]
  apply le_add_of_le_of_nonneg
  · refine le_of_eq (sum_congr rfl fun l hl => ?_)
    rw [distinct_term p a d e ha l (mem_tuples.mp hl).2.1, mul_assoc]
  · exact mul_nonneg (sub_nonneg.mpr (probability_mass hp hp1 _).2) hf

/-- The truncation is applied to x, and only at cheap indices. -/
def clipped (cheap : Finset ι) (p x : ι → ℝ) (r : ℝ) (i : ι) : ℝ :=
  if i ∈ cheap then min (x i) (p i / r) else 0

/-- Full specialization after (4), starting from unnormalized event masses
and the ordinary cheap-position comparisons. -/
theorem shallow_extension {p a d e : ι → ℝ} {cheap : Finset ι} {τ r b fill : ℝ}
    (k : ℕ) (hτ : 0 ≤ τ) (hr : 0 < r) (hb : 0 < b)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (cap : ∀ i, p i ≤ τ) (bad : ∑ i ∈ univ \ cheap, p i ≤ τ)
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hf : 0 ≤ fill) (cheapBound : ∀ i ∈ cheap, a i ≤ r * d i + b * e i) :
    (∑ i, ratio p a d i) *
        floorMass k τ r b (∑ i, clipped cheap p (ratio p a d) r i) ^ k ≤
      replaced p a d e k fill / (∏ i, a i) := by
  have hx := ratio_nonneg hp ha hd
  have hy := ratio_nonneg hp ha he
  refine replaced_lower hp hp1 ha hd he hf (le_max_left _ _) ?_
  apply cheap_remaining hτ hr.le hb cap hp1 bad hy
  · intro i
    unfold clipped
    split
    · exact le_min (hx i) (div_nonneg (hp i) hr.le)
    · exact le_rfl
  · intro i hi
    rw [clipped, if_pos hi]
    rcases le_total (ratio p a d i) (p i / r) with h | h
    · rw [min_eq_left h, ratio, ratio, ← mul_div_assoc, ← mul_div_assoc,
        ← add_div, le_div_iff (ha i)]
      linarith only [mul_le_mul_of_nonneg_left (cheapBound i hi) (hp i)]
    · rw [min_eq_right h, mul_div_cancel₀ _ hr.ne']
      exact le_add_of_nonneg_right (mul_nonneg hb.le (hy i))

/-! ## Block prices, Section 6, Lemma 5

We work on a finite Boolean cube. The proof uses a capped transcript
for each fixing of all coins. The expectation is over *full*, independent
costs, with no conditioning on this transcript.
-/

namespace Trial

open scoped Classical

/-- The numerator of Q reaches its denominator on a failure leaf.
The empty prefix must also be included in this application. -/
theorem failure_mass {x : ι → ℝ} {r : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i, 0 ≤ x i) (cap : ∀ i, x i ≤ b)
    (spent : 3 * (r * b) ≤ ∑ i, x i) :
    (2 * (r * b)) ^ r ≤ mass x ∅ r := by
  have hn : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  refine mass_lower (k := r) hx (mul_nonneg (by norm_num) (mul_nonneg hn hb))
    ?_ ∅ r (by simp)
  intro s hs
  rw [sum_sdiff_eq_sub (subset_univ s)]
  linarith only [spent, removed_le hb cap hs]

/-- A product over a distinct tuple is monotone in its coordinates. -/
theorem weight_mono {x y : ι → ℝ} {l : List ι} (hl : l.Nodup)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    weight x l ≤ weight y l := by
  rw [weight, weight, ← List.prod_toFinset x hl, ← List.prod_toFinset y hl]
  exact prod_le_prod (fun i _ => hx i) (fun i _ => hxy i)

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Input (α : Type*) := α → Bool

def Agree (s : Finset α) (u v : Input α) : Prop := ∀ i ∈ s, u i = v i

/-- Finite sums of nonnegative multiples of partial assignment indicators.
The assignment has exactly one Boolean value for each bit in `s`. -/
inductive Cone (w : ℕ) : (Input α → ℝ) → Prop
  | atom (s : Finset α) (hw : s.card ≤ w) (a : ↥s → Bool) (c : ℝ) (hc : 0 ≤ c) :
      Cone w (fun u => if (fun i : ↥s => u i.val) = a then c else 0)
  | add {f g : Input α → ℝ} : Cone w f → Cone w g → Cone w (fun u => f u + g u)

namespace Cone

variable {w : ℕ} {f : Input α → ℝ}

theorem nonneg (h : Cone w f) (u : Input α) : 0 ≤ f u := by
  induction h with
  | atom _ _ _ _ hc => exact ite_nonneg hc le_rfl
  | add _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂

theorem scale (h : Cone w f) {c : ℝ} (hc : 0 ≤ c) :
    Cone w (fun u => c * f u) := by
  induction h with
  | atom s hw a d hd =>
    simpa only [mul_ite, mul_zero] using atom s hw a (c * d) (mul_nonneg hc hd)
  | add _ _ ih₁ ih₂ => simpa only [mul_add] using ih₁.add ih₂

theorem sum {β : Type*} (t : Finset β) {g : β → Input α → ℝ}
    (hg : ∀ j ∈ t, Cone w (g j)) : Cone w (fun u => ∑ j ∈ t, g j u) := by
  induction t using Finset.induction_on with
  | empty =>
    have h := atom (∅ : Finset α) (show (∅ : Finset α).card ≤ w by simp)
      (fun _ => false) 0 le_rfl
    simpa using h
  | @insert j t hj ih =>
    have rest := ih fun i hi => hg i (mem_insert_of_mem hi)
    simpa only [sum_insert hj] using (hg j (mem_insert_self _ _)).add rest

/-- Expand a nonnegative local function using its actual truth table. -/
theorem of_local (s : Finset α) (hw : s.card ≤ w) (hf : ∀ u, 0 ≤ f u)
    (loc : ∀ u v, Agree s u v → f u = f v) : Cone w f := by
  let ext : (↥s → Bool) → Input α := fun a i => if h : i ∈ s then a ⟨i, h⟩ else false
  have eq : f = fun u => ∑ a : ↥s → Bool,
      if (fun i : ↥s => u i.val) = a then f (ext a) else 0 := by
    funext u
    rw [sum_ite_eq, if_pos (mem_univ _)]
    exact loc _ _ fun i hi => by simp [ext, hi]
  rw [eq]
  exact sum univ fun a _ => atom s hw a _ (hf _)

theorem constant {c : ℝ} (hc : 0 ≤ c) : Cone w (fun _ : Input α => c) :=
  of_local ∅ (by simp) (fun _ => hc) (fun _ _ _ => rfl)

end Cone

/-- Information recorded by a fixed-coin capped evaluation. -/
structure Leaf (α ι : Type*) where
  read : Finset α
  used : ι → ℝ
  failed : Bool

def flag (t : Leaf α ι) : ℝ := if t.failed then 1 else 0

/-- Intersect each stopping leaf with the truth table on a fixed set
of extra bits. Only transcripts attained on the cube are enumerated. -/
theorem Cone.by_leaf {w : ℕ} {f : Input α → ℝ}
    (trace : Input α → Leaf α ι)
    (stable : ∀ u v, Agree (trace u).read u v → trace u = trace v)
    (extra : Finset α) (width : ∀ u, (trace u).read.card + extra.card ≤ w)
    (hf : ∀ u, 0 ≤ f u)
    (loc : ∀ u v, trace u = trace v → Agree extra u v → f u = f v) :
    Cone w f := by
  let cells := univ.image trace
  have eq : f = fun u => ∑ t ∈ cells, if trace u = t then f u else 0 := by
    funext u
    have hmem : trace u ∈ cells := mem_image_of_mem trace (mem_univ u)
    rw [sum_ite_eq, if_pos hmem]
  rw [eq]
  refine Cone.sum cells ?_
  intro t ht
  obtain ⟨z, _, rfl⟩ := mem_image.mp ht
  refine Cone.of_local ((trace z).read ∪ extra)
    ((card_union_le _ _).trans (width z)) (fun u => ite_nonneg (hf u) le_rfl) ?_
  intro u v h
  have hu : trace u = trace z ↔ trace v = trace z := by
    constructor
    · intro e
      refine (stable u v ?_).symm.trans e
      rw [e]
      exact fun i hi => h i (mem_union_left _ hi)
    · intro e
      refine (stable v u ?_).symm.trans e
      rw [e]
      exact fun i hi => (h i (mem_union_left _ hi)).symm
  by_cases e : trace u = trace z
  · rw [if_pos e, if_pos (hu.mp e)]
    exact loc u v (e.trans (hu.mp e).symm) fun i hi => h i (mem_union_right _ hi)
  · rw [if_neg e, if_neg (mt hu.mpr e)]

/-- The selected groups together fix at most r b bit coordinates. -/
theorem selected_card {G : ι → Finset α} {l : List ι} {r b : ℕ}
    (size : ∀ i, (G i).card ≤ b) (hl : l ∈ tuples ∅ r) :
    (l.toFinset.biUnion G).card ≤ r * b := by
  obtain ⟨hlen, hd, _⟩ := mem_tuples.mp hl
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ l.toFinset, b := sum_le_sum fun i _ => size i
    _ = r * b := by simp [List.toFinset_card_of_nodup hd, hlen]

theorem weight_local {G : ι → Finset α} {X : Input α → ι → ℝ}
    (loc : ∀ i u v, Agree (G i) u v → X u i = X v i)
    {l : List ι} (hd : l.Nodup) {u v : Input α}
    (h : Agree (l.toFinset.biUnion G) u v) :
    weight (X u) l = weight (X v) l := by
  rw [weight, weight, ← List.prod_toFinset _ hd, ← List.prod_toFinset _ hd]
  refine prod_congr rfl fun i hi => loc i u v ?_
  exact fun j hj => h j (mem_biUnion.mpr ⟨i, hi, hj⟩)

/-- Observational assumptions on a single capped computation with the
coins fixed. A failed execution has spent the full budget, including any
partially evaluated group. -/
structure Capped (r b : ℕ) (X : Input α → ι → ℝ) (trace : Input α → Leaf α ι) : Prop where
  stable : ∀ u v, Agree (trace u).read u v → trace u = trace v
  width : ∀ u, (trace u).read.card ≤ 3 * (r * b)
  nonneg : ∀ u i, 0 ≤ (trace u).used i
  partialCost : ∀ u i, (trace u).used i ≤ X u i
  exhausted : ∀ u, (trace u).failed = true → 3 * ((r : ℝ) * b) ≤ ∑ i, (trace u).used i

/-- Denominator of the manuscript's Q, kept outside the sums until the end. -/
def denom (r b : ℕ) : ℝ := (2 * ((r : ℝ) * b)) ^ r

/-- Fixed-coin part of Lemma 5, before division by the denominator of Q. -/
theorem fixed_slack {r b : ℕ} {G : ι → Finset α} {X : Input α → ι → ℝ}
    (size : ∀ i, (G i).card ≤ b) (cap : ∀ u i, X u i ≤ b)
    (loc : ∀ i u v, Agree (G i) u v → X u i = X v i)
    {trace : Input α → Leaf α ι} (run : Capped r b X trace) :
    Cone (4 * (r * b)) (fun u => mass (X u) ∅ r - denom r b * flag (trace u)) := by
  have base : Cone (4 * (r * b))
      (fun u => mass (trace u).used ∅ r - denom r b * flag (trace u)) := by
    refine Cone.by_leaf trace run.stable ∅ ?_ ?_ ?_
    · intro u
      have := run.width u
      rw [card_empty]
      omega
    · intro u
      apply sub_nonneg.mpr
      unfold flag
      split
      · rename_i hf
        rw [mul_one]
        exact failure_mass (Nat.cast_nonneg _) (run.nonneg u)
          (fun i => (run.partialCost u i).trans (cap u i)) (run.exhausted u hf)
      · rw [mul_zero]
        exact mass_nonneg (run.nonneg u) _ _
    · intro u v h _
      rw [h]
  have rest : Cone (4 * (r * b)) (fun u => ∑ l ∈ tuples ∅ r,
      (weight (X u) l - weight (trace u).used l)) := by
    refine Cone.sum _ ?_
    intro l hl
    have hd := (mem_tuples.mp hl).2.1
    refine Cone.by_leaf trace run.stable (l.toFinset.biUnion G) ?_ ?_ ?_
    · intro u
      have hread := run.width u
      have hextra := selected_card size hl
      omega
    · exact fun u => sub_nonneg.mpr (weight_mono hd (run.nonneg u) (run.partialCost u))
    · intro u v h huv
      rw [h, weight_local loc hd huv]
  convert base.add rest using 1
  funext u
  rw [sum_sub_distrib]
  unfold mass
  ring

/-- Bounds on the independent means can be nonuniform. Their total
budget replaces the estimate counting at most n^r ordered tuples. -/
theorem mean_slack {r b w : ℕ} {G : ι → Finset α} {M : Input α → ι → ℝ}
    {budget : ι → ℝ} (width : r * b ≤ w)
    (size : ∀ i, (G i).card ≤ b)
    (loc : ∀ i u v, Agree (G i) u v → M u i = M v i)
    (hn : ∀ u i, 0 ≤ M u i) (hm : ∀ u i, M u i ≤ budget i)
    (total : ∑ i, budget i ≤ (r : ℝ) * b) :
    Cone w (fun u => ((r : ℝ) * b) ^ r - mass (M u) ∅ r) := by
  have hb : ∀ i, 0 ≤ budget i := fun i =>
    (hn (fun _ => false) i).trans (hm _ i)
  have top := (mass_upper hb ∅ r).trans
    (pow_le_pow_left (sum_nonneg fun i _ => hb i) total r)
  have rest : Cone w (fun u => ∑ l ∈ tuples ∅ r,
      (weight budget l - weight (M u) l)) := by
    refine Cone.sum _ ?_
    intro l hl
    have hd := (mem_tuples.mp hl).2.1
    refine Cone.of_local (l.toFinset.biUnion G) ((selected_card size hl).trans width) ?_ ?_
    · exact fun u => sub_nonneg.mpr (weight_mono hd (hn u) (hm u))
    · intro u v huv
      rw [weight_local loc hd huv]
  convert (Cone.constant (sub_nonneg.mpr top)).add rest using 1
  funext u
  rw [sum_sub_distrib]
  unfold mass
  ring

variable {Ω : Type*} [Fintype Ω]

/-- Joint probability of all group coins, fixed before stopping. -/
def joint (p : ι → Ω → ℝ) (ω : ι → Ω) : ℝ := ∏ i, p i (ω i)

theorem joint_one {p : ι → Ω → ℝ} (hp1 : ∀ i, ∑ o, p i o = 1) :
    ∑ ω, joint p ω = 1 := by
  rw [show (∑ ω, joint p ω) = ∏ i, ∑ o, p i o from (Fintype.prod_sum p).symm]
  simp [hp1]

/-- Factor the expectation of each *distinct* product directly under
the finite product law. No independence is claimed after stopping. -/
theorem expected_weight {p : ι → Ω → ℝ} (hp1 : ∀ i, ∑ o, p i o = 1)
    (X : ι → Ω → ℝ) {l : List ι} (hd : l.Nodup) :
    ∑ ω, joint p ω * weight (fun i => X i (ω i)) l =
      weight (fun i => ∑ o, p i o * X i o) l := by
  let g : ι → Ω → ℝ := fun i o =>
    p i o * (if i ∈ l.toFinset then X i o else 1)
  calc
    _ = ∑ ω : ι → Ω, ∏ i, g i (ω i) := by
      refine sum_congr rfl fun ω _ => ?_
      simp only [g, joint, weight]
      rw [prod_mul_distrib, prod_ite_mem, univ_inter, List.prod_toFinset _ hd]
    _ = ∏ i, ∑ o, g i o := (Fintype.prod_sum g).symm
    _ = ∏ i, if i ∈ l.toFinset then ∑ o, p i o * X i o else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ l.toFinset
      · simp only [g, if_pos h]
      · simp only [g, if_neg h, mul_one, hp1]
    _ = _ := by rw [prod_ite_mem, univ_inter, List.prod_toFinset _ hd, weight]

theorem expected_mass {p : ι → Ω → ℝ} (hp1 : ∀ i, ∑ o, p i o = 1)
    (X : ι → Ω → ℝ) (r : ℕ) :
    ∑ ω, joint p ω * mass (fun i => X i (ω i)) ∅ r =
      mass (fun i => ∑ o, p i o * X i o) ∅ r := by
  simp only [mass, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l hl => expected_weight hp1 X (mem_tuples.mp hl).2.1

/-- Failure probability as a function of the input. -/
def failure (p : ι → Ω → ℝ) (trace : (ι → Ω) → Input α → Leaf α ι)
    (u : Input α) : ℝ := ∑ ω, joint p ω * flag (trace ω u)

/-- Equation (16) for finite group coins and capped transcripts.
A uniform per-group budget η b is a special case. -/
theorem trial_slack {r b : ℕ} (hr : 0 < r) (hb : 0 < b)
    {G : ι → Finset α} (size : ∀ i, (G i).card ≤ b)
    {p : ι → Ω → ℝ} (hp : ∀ i o, 0 ≤ p i o) (hp1 : ∀ i, ∑ o, p i o = 1)
    {X : Input α → ι → Ω → ℝ} (cap : ∀ u i o, X u i o ≤ b)
    (loc : ∀ i o u v, Agree (G i) u v → X u i o = X v i o)
    {budget : ι → ℝ} (hm : ∀ u i, ∑ o, p i o * X u i o ≤ budget i)
    (total : ∑ i, budget i ≤ (r : ℝ) * b)
    {trace : (ι → Ω) → Input α → Leaf α ι}
    (run : ∀ ω, Capped r b (fun u i => X u i (ω i)) (trace ω)) :
    Cone (4 * (r * b)) (fun u => (1 / 2 : ℝ) ^ r - failure p trace u) := by
  let M : Input α → ι → ℝ := fun u i => ∑ o, p i o * X u i o
  have hM : ∀ u i, 0 ≤ M u i := by
    intro u i
    refine sum_nonneg fun o _ => mul_nonneg (hp i o) ?_
    have h := run (fun _ => o)
    exact (h.nonneg u i).trans (h.partialCost u i)
  have high : Cone (4 * (r * b)) (fun u => ((r : ℝ) * b) ^ r - mass (M u) ∅ r) := by
    refine mean_slack (Nat.le_mul_of_pos_left _ (by decide)) size ?_ hM hm total
    intro i u v h
    exact sum_congr rfl fun o _ => congrArg (p i o * ·) (loc i o u v h)
  have avg : Cone (4 * (r * b)) (fun u => ∑ ω, joint p ω *
      (mass (fun i => X u i (ω i)) ∅ r - denom r b * flag (trace ω u))) := by
    refine Cone.sum _ fun ω _ => Cone.scale ?_ (prod_nonneg fun i _ => hp i (ω i))
    exact fixed_slack size (fun u i => cap u i (ω i))
      (fun i => loc i (ω i)) (run ω)
  have low : Cone (4 * (r * b))
      (fun u => mass (M u) ∅ r - denom r b * failure p trace u) := by
    convert avg using 1
    funext u
    simp only [mul_sub, sum_sub_distrib, expected_mass hp1 (X u) r]
    rw [failure, mul_sum]
    exact congrArg (mass (M u) ∅ r - ·) (sum_congr rfl fun ω _ => mul_left_comm _ _ _)
  have hD : 0 < denom r b :=
    pow_pos (mul_pos (by norm_num) (mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hb))) r
  have id : ((r : ℝ) * b) ^ r = (1 / 2 : ℝ) ^ r * denom r b := by
    rw [denom, ← mul_pow]
    ring_nf
  convert (high.add low).scale (inv_nonneg.mpr hD.le) using 1
  funext u
  rw [id, sub_add_sub_cancel, mul_comm ((1 / 2 : ℝ) ^ r), ← mul_sub,
    inv_mul_cancel_left₀ hD.ne']

/-- Uniform specialization of the group budget used in Section 6.
Here k counts labels, r is the integral moment order, and b is the
number of labels in one group. -/
theorem uniform_budget {r b k : ℕ} {η : ℝ} (hb : 0 < b)
    (blocks : Fintype.card ι * b = k) (order : (r : ℝ) = η * k / b) :
    ∑ _i : ι, η * b ≤ (r : ℝ) * b := by
  rw [sum_const, card_univ, nsmul_eq_mul, order,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr hb).ne', ← blocks, Nat.cast_mul]
  exact le_of_eq (by ring)

/-- Equation (16) with the per-group mean η b and r = η k / b. -/
theorem uniform_trial_slack {r b k : ℕ} {η : ℝ} (hr : 0 < r) (hb : 0 < b)
    (blocks : Fintype.card ι * b = k) (order : (r : ℝ) = η * k / b)
    {G : ι → Finset α} (size : ∀ i, (G i).card ≤ b)
    {p : ι → Ω → ℝ} (hp : ∀ i o, 0 ≤ p i o) (hp1 : ∀ i, ∑ o, p i o = 1)
    {X : Input α → ι → Ω → ℝ} (cap : ∀ u i o, X u i o ≤ b)
    (loc : ∀ i o u v, Agree (G i) u v → X u i o = X v i o)
    (hm : ∀ u i, ∑ o, p i o * X u i o ≤ η * b)
    {trace : (ι → Ω) → Input α → Leaf α ι}
    (run : ∀ ω, Capped r b (fun u i => X u i (ω i)) (trace ω)) :
    Cone (4 * (r * b)) (fun u => (1 / 2 : ℝ) ^ r - failure p trace u) :=
  trial_slack hr hb size hp hp1 cap loc hm (uniform_budget hb blocks order) run

end Trial

#print axioms mem_tuples
#print axioms sum_tuples_succ
#print axioms mass_lower
#print axioms ordered_extension
#print axioms mass_upper
#print axioms probability_mass
#print axioms filled_probability
#print axioms total_only_counterexample
#print axioms negative_floor_counterexample
#print axioms cheap_remaining
#print axioms distinct_term
#print axioms replaced_lower
#print axioms shallow_extension
#print axioms Trial.failure_mass
#print axioms Trial.Cone.nonneg
#print axioms Trial.fixed_slack
#print axioms Trial.mean_slack
#print axioms Trial.joint_one
#print axioms Trial.expected_mass
#print axioms Trial.trial_slack
#print axioms Trial.uniform_trial_slack

end OrderedExtension
