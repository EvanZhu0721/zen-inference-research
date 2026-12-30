import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite conditional bills in "How many extra bits expose the value of a probe?"

The atoms of a conditional law are explicit. All support obligations are local.
Probabilities at an observation leaf and at a primary string play different roles.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace GroupAbandon

def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem flag_yes {p : Prop} (h : p) : flag p = 1 := if_pos h
@[simp] theorem flag_no {p : Prop} (h : ¬p) : flag p = 0 := if_neg h

theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by
  unfold flag
  split <;> simp

theorem flag_le_one (p : Prop) : flag p ≤ 1 := by
  unfold flag
  split <;> simp

structure Law (Ω : Type) where
  atoms : Finset Ω
  weight : Ω → ℝ
  nonneg : ∀ w ∈ atoms, 0 ≤ weight w
  total : ∑ w ∈ atoms, weight w = 1

namespace Law
variable {Ω : Type} (μ : Law Ω)

def avg (f : Ω → ℝ) : ℝ := ∑ w ∈ μ.atoms, μ.weight w * f w

def pr (E : Ω → Prop) : ℝ := μ.avg fun w => flag (E w)

theorem mono {f g : Ω → ℝ} (h : ∀ w ∈ μ.atoms, f w ≤ g w) :
    μ.avg f ≤ μ.avg g :=
  sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h w hw) (μ.nonneg w hw)

theorem congr {f g : Ω → ℝ} (h : ∀ w ∈ μ.atoms, f w = g w) :
    μ.avg f = μ.avg g :=
  sum_congr rfl fun w hw => congrArg (μ.weight w * ·) (h w hw)

@[simp] theorem const (a : ℝ) : (μ.avg fun _ => a) = a := by
  unfold avg
  rw [← sum_mul, μ.total, one_mul]

theorem lower {f : Ω → ℝ} {a : ℝ} (h : ∀ w ∈ μ.atoms, a ≤ f w) : a ≤ μ.avg f :=
  (μ.const a).symm.le.trans (μ.mono h)

theorem upper {f : Ω → ℝ} {a : ℝ} (h : ∀ w ∈ μ.atoms, f w ≤ a) : μ.avg f ≤ a :=
  (μ.mono h).trans (μ.const a).le

theorem add (f g : Ω → ℝ) :
    (μ.avg fun w => f w + g w) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : Ω → ℝ) :
    (μ.avg fun w => f w - g w) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem scale (a : ℝ) (f : Ω → ℝ) :
    (μ.avg fun w => a * f w) = a * μ.avg f := by
  simp only [avg, mul_sum, mul_left_comm]

theorem pr_nonneg (E : Ω → Prop) : 0 ≤ μ.pr E :=
  μ.lower fun _ _ => flag_nonneg _

theorem pr_le_one (E : Ω → Prop) : μ.pr E ≤ 1 :=
  μ.upper fun _ _ => flag_le_one _

theorem disjoint {E F : Ω → Prop} (h : ∀ w ∈ μ.atoms, E w → ¬ F w) :
    μ.pr E + μ.pr F ≤ 1 := by
  unfold pr
  rw [← μ.add]
  apply μ.upper
  intro w hw
  by_cases e : E w
  · rw [flag_yes e, flag_no (h w hw e), add_zero]
  · rw [flag_no e, zero_add]
    exact flag_le_one _

end Law

/-! A row is represented by its set of one positions. The short test uses
a three-element domain, the whole domain as prefix, and an empty segment. -/

variable {I A : Type} [DecidableEq I] [DecidableEq A] [Fintype A]

structure Row (I : Type) where
  domain : Finset I
  front : Finset I
  inside : front ⊆ domain
  wide : 3 ≤ front.card
  segment : Finset I → Prop

def Row.pass (t : Row I) (y : Finset I) : Prop :=
  y.card ≤ 1 ∨ ((y ∩ t.front).card ≤ 1 ∧ t.segment (y \ t.front))

structure Obs (I : Type) where
  seen : Finset I
  ones : Finset I
  sub : ones ⊆ seen

def Obs.fits (o : Obs I) (t : Row I) (y : Finset I) : Prop :=
  y ⊆ t.domain ∧ y ∩ o.seen = o.ones

theorem two_hidden {o : Obs I} {t : Row I} (h : o.seen.card < t.front.card - 1) :
    ∃ i ∈ t.front \ o.seen, ∃ k ∈ t.front \ o.seen, i ≠ k := by
  apply one_lt_card.mp
  have := le_card_sdiff o.seen t.front
  omega

theorem pair_fails {t : Row I} {y : Finset I} {i k : I}
    (hi : i ∈ t.front) (hk : k ∈ t.front) (hne : i ≠ k) (yi : i ∈ y) (yk : k ∈ y) :
    ¬ t.pass y := by
  have h : ({i, k} : Finset I) ⊆ y ∩ t.front := by
    simpa only [insert_subset_iff, singleton_subset_iff, mem_inter] using
      And.intro (And.intro yi hi) (And.intro yk hk)
  have h₂ := card_le_card h
  rw [card_pair hne] at h₂
  have h₁ : (y ∩ t.front).card ≤ y.card := card_le_card inter_subset_left
  rintro (hy | ⟨hy, _⟩) <;> omega

theorem ambiguous {t : Row I} {o : Obs I} (ok : o.seen ⊆ t.domain)
    (few : o.seen.card < 2) :
    (∃ y, o.fits t y ∧ t.pass y) ∧ (∃ y, o.fits t y ∧ ¬ t.pass y) := by
  have good : o.fits t o.ones := ⟨o.sub.trans ok, inter_eq_left.mpr o.sub⟩
  refine ⟨⟨o.ones, good, Or.inl (by have := card_le_card o.sub; omega)⟩, ?_⟩
  have hw := t.wide
  obtain ⟨i, hi, k, hk, hne⟩ := two_hidden (t := t) (o := o) (by omega)
  obtain ⟨ip, iu⟩ := mem_sdiff.mp hi
  obtain ⟨kp, ku⟩ := mem_sdiff.mp hk
  refine ⟨insert i (insert k o.ones), ⟨?_, ?_⟩, pair_fails ip kp hne (by simp) (by simp)⟩
  · exact insert_subset (t.inside ip) (insert_subset (t.inside kp) good.1)
  · ext z
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | rfl | hz, h⟩
      · exact (iu h).elim
      · exact (ku h).elim
      · exact hz
    · exact fun hz => ⟨Or.inr (Or.inr hz), o.sub hz⟩

/-- The possible addresses at this leaf include every ordinary sum still
consistent with the primary reads. Each compatible row can be completed
independently. The counters charge even addresses outside this set. -/
structure Group (A I : Type) where
  unread : ℕ
  possible : Finset A
  size : possible.card = unread + 1
  test : A → Row I
  obs : A → Obs I
  valid : ∀ a, (obs a).seen ⊆ (test a).domain

namespace Group
variable (g : Group A I)

def may (v : Prop) : Prop :=
  ∃ a ∈ g.possible, ∃ y, (g.obs a).fits (g.test a) y ∧ ((g.test a).pass y ↔ v)

def resolved : Prop := ¬ g.may True ∨ ¬ g.may False

def reads (a : A) : ℝ := (g.obs a).seen.card

def rows : ℝ := ∑ a, g.reads a

def cost (n : ℝ) : ℝ := n - g.unread + g.rows

theorem reads_nonneg (a : A) : 0 ≤ g.reads a := Nat.cast_nonneg _

theorem two_reads (h : g.resolved) {a : A} (ha : a ∈ g.possible) : 2 ≤ g.reads a := by
  have h₂ : 2 ≤ (g.obs a).seen.card := by
    by_contra! hf
    obtain ⟨⟨y, fy, py⟩, ⟨z, fz, pz⟩⟩ := ambiguous (g.valid a) hf
    rcases h with h | h
    · exact h ⟨a, ha, y, fy, iff_true_intro py⟩
    · exact h ⟨a, ha, z, fz, iff_false_intro pz⟩
  unfold reads
  exact_mod_cast h₂

theorem subset_bill (h : g.resolved) {s u : Finset A}
    (hs : s ⊆ g.possible) (hu : s ⊆ u) :
    (s.card : ℝ) * 2 ≤ ∑ a ∈ u, g.reads a := by
  calc
    _ = ∑ _a ∈ s, (2 : ℝ) := by simp
    _ ≤ ∑ a ∈ s, g.reads a := sum_le_sum fun _ ha => g.two_reads h (hs ha)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hu fun a _ _ => g.reads_nonneg a

theorem full_bill (h : g.resolved) : (g.unread + 1 : ℝ) * 2 ≤ g.rows := by
  have hh := g.subset_bill h (Subset.refl g.possible) (subset_univ g.possible)
  rw [g.size, Nat.cast_add, Nat.cast_one] at hh
  exact hh

theorem other_bill (h : g.resolved) {a : A} (ha : a ∈ g.possible) :
    (g.unread : ℝ) * 2 ≤ ∑ i ∈ univ.erase a, g.reads i := by
  have hh := g.subset_bill h (erase_subset a g.possible)
    (erase_subset_erase a (subset_univ g.possible))
  rw [card_erase_of_mem ha, g.size, Nat.add_sub_cancel] at hh
  exact hh

theorem lower (n : ℝ) (h : g.resolved) : n + g.unread + 2 ≤ g.cost n := by
  unfold cost
  linarith only [g.full_bill h]

end Group

/-- A terminal record at a fixed label. Exactness means the AND is constant
on the product of the two sets of possible verdicts. -/
structure Record (A I : Type) [DecidableEq I] where
  first : Group A I
  second : Group A I
  paid : Prop
  verdict : Prop
  exactAnd : ∀ v w : Prop, first.may v → second.may w → (v ∧ w ↔ verdict)

namespace Record
variable (l : Record A I)

theorem second_resolved (h : l.first.may True) : l.second.resolved := by
  by_cases ht : l.second.may True
  · exact Or.inr fun hf => (l.exactAnd True False h hf |>.mpr
      ((l.exactAnd True True h ht).mp ⟨trivial, trivial⟩)).2
  · exact Or.inl ht

theorem either_resolved : l.first.resolved ∨ l.second.resolved := by
  by_cases ht : l.first.may True
  · exact Or.inr (l.second_resolved ht)
  · exact Or.inl (Or.inl ht)

def U (n : ℝ) : ℝ := l.first.cost n + l.second.cost n

def legal (n : ℝ) : Prop :=
  (l.first.unread : ℝ) ≤ n ∧ (l.second.unread : ℝ) ≤ n

end Record

/-- Counts, by row, before the first crossing. -/
abbrev Prefetch (A : Type) := A → ℕ

def K (p : Prefetch A) : ℝ := ∑ i, (p i : ℝ)

def touched (p : Prefetch A) : Finset A := univ.filter (fun a => 0 < p a)

theorem touched_le (p : Prefetch A) : ((touched p).card : ℝ) ≤ K p := by
  calc
    _ = ∑ _a ∈ touched p, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ touched p, (p a : ℝ) := by
      apply sum_le_sum
      intro a ha
      have h : 1 ≤ p a := Nat.succ_le_of_lt (mem_filter.mp ha).2
      exact_mod_cast h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _

namespace Record
variable {n r : ℝ} {p : Prefetch A} (l : Record A I)

def crossed (n r : ℝ) (p : Prefetch A) : Prop :=
  l.legal n ∧ (l.first.unread : ℝ) ≤ r ∧ ∀ a, (p a : ℝ) ≤ l.first.reads a

theorem no_cross (ok : l.legal n)
    (ha : r ≤ (l.first.unread : ℝ)) (hb : r ≤ (l.second.unread : ℝ)) :
    n + r ≤ l.U n := by
  have hn (g : Group A I) (h : (g.unread : ℝ) ≤ n) : 0 ≤ g.cost n :=
    add_nonneg (sub_nonneg.mpr h) (sum_nonneg fun a _ => g.reads_nonneg a)
  unfold U
  rcases l.either_resolved with h | h
  · linarith only [l.first.lower n h, ha, hn l.second ok.2]
  · linarith only [l.second.lower n h, hb, hn l.first ok.1]

theorem base (h : l.crossed n r p) : n + K p / 2 ≤ l.U n := by
  have hK : K p ≤ l.first.rows := sum_le_sum fun i _ => h.2.2 i
  have pos : 0 ≤ K p := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have nonneg : 0 ≤ l.second.cost n :=
    add_nonneg (sub_nonneg.mpr h.1.2) (sum_nonneg fun a _ => l.second.reads_nonneg a)
  unfold U
  rcases l.either_resolved with hr | hr
  · unfold Group.cost at *
    linarith only [nonneg, hK, l.first.full_bill hr]
  · unfold Group.cost
    have hs := l.second.lower n hr
    unfold Group.cost at hs
    linarith only [hK, pos, h.1.1, hs, Nat.cast_nonneg (α := ℝ) l.second.unread]

/-- Split off all the selected reads. The other rows still pay either the
prefetch bill or the two-read certificates at the other possible addresses. -/
theorem path (h : l.crossed n r p) {a : A} (ha : a ∈ l.first.possible)
    (fresh : p a = 0) :
    n + K p / 2 + l.first.reads a + (n - r) * flag (l.first.may True) ≤ l.U n := by
  have hk : K p ≤ ∑ i ∈ univ.erase a, l.first.reads i := by
    unfold K
    rw [← add_sum_erase _ _ (mem_univ a), fresh, Nat.cast_zero, zero_add]
    exact sum_le_sum fun i _ => h.2.2 i
  have hK : 0 ≤ K p := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have he : l.first.rows = l.first.reads a + ∑ i ∈ univ.erase a, l.first.reads i :=
    (add_sum_erase _ _ (mem_univ a)).symm
  unfold U
  by_cases hr : l.first.may True
  · rw [flag_yes hr, mul_one]
    have hs := l.second.lower n (l.second_resolved hr)
    unfold Group.cost at hs ⊢
    linarith only [hs, h.2.1, hk, hK, he, Nat.cast_nonneg (α := ℝ) l.second.unread]
  · rw [flag_no hr, mul_zero]
    have hn : 0 ≤ l.second.cost n :=
      add_nonneg (sub_nonneg.mpr h.1.2) (sum_nonneg fun i _ => l.second.reads_nonneg i)
    unfold Group.cost at hn ⊢
    linarith only [hn, hk, he, l.first.other_bill (Or.inl hr) ha]

end Record

/-- A complete row and the increasing sets of positions in the extended
query order. The extension after termination can depend on the leaf. -/
structure Draw (I : Type) where
  ones : Finset I
  scan : ℕ → Finset I
  inc : Monotone scan
  start : scan 0 = ∅

namespace Draw
variable (w : Draw I)

def agrees (t : Row I) (o : Obs I) : Prop :=
  o.fits t w.ones ∧ w.scan o.seen.card = o.seen ∧
  ∀ k ≤ t.front.card - 1, (w.scan k).card = k ∧ w.scan k ⊆ t.domain

def hits (k : ℕ) : ℕ := (w.ones ∩ w.scan k).card

theorem hits_mono : Monotone w.hits := fun _ _ h =>
  card_le_card (inter_subset_inter (Subset.refl _) (w.inc h))

theorem stop_exists (cap : ℕ) : ∃ k, cap ≤ k ∨ 2 ≤ w.hits k :=
  ⟨cap, Or.inl le_rfl⟩

def Z (cap : ℕ) : ℕ := Nat.find (w.stop_exists cap)

theorem capped (cap : ℕ) : w.Z cap ≤ cap := Nat.find_min' _ (Or.inl le_rfl)

theorem before {k cap : ℕ} :
    k < w.Z cap ↔ k < cap ∧ w.hits k < 2 := by
  constructor
  · intro h
    have hn := Nat.find_min (w.stop_exists cap) h
    exact ⟨lt_of_not_ge fun e => hn (Or.inl e), lt_of_not_ge fun e => hn (Or.inr e)⟩
  · rintro ⟨hc, ht⟩
    by_contra! he
    have hs : cap ≤ w.Z cap ∨ 2 ≤ w.hits (w.Z cap) := Nat.find_spec (w.stop_exists cap)
    exact hs.elim (fun h => (not_le.mpr hc (h.trans he)))
      (fun h => not_le.mpr ht (h.trans (w.hits_mono he)))

/-- The leaf criterion is observable, even though the continuation is hidden. -/
theorem early {t : Row I} {o : Obs I} (h : w.agrees t o) :
    o.seen.card < w.Z (t.front.card - 1) ↔
      o.seen.card < t.front.card - 1 ∧ o.ones.card < 2 := by
  rw [w.before, hits, h.2.1, h.1.2]

end Draw

/-- A reusable one-leaf inequality. Only the wasted second-group charge
(on R but outside F) is available to pay for unmade reads. -/
theorem compensate {Ω : Type} (μ : Law Ω) (R : Prop) (F : Ω → Prop)
    (z : Ω → ℝ) (j H b d : ℝ) (hj : 0 ≤ j) (hH : 0 ≤ H)
    (cap : ∀ w ∈ μ.atoms, z w ≤ d) (budget : d ≤ H * b ^ 2)
    (passes : ∀ w ∈ μ.atoms, F w → R)
    (risk : ∀ w ∈ μ.atoms, j < z w → R ∧ μ.pr F + b ^ 2 ≤ 1) :
    μ.avg z + H * μ.pr F ≤ j + H * flag R := by
  by_cases h : ∃ w ∈ μ.atoms, j < z w
  · obtain ⟨w, hw, hz⟩ := h
    obtain ⟨hr, hf⟩ := risk w hw hz
    rw [flag_yes hr, mul_one]
    linarith only [μ.upper cap, hj, budget, mul_le_mul_of_nonneg_left hf hH]
  · have hz : μ.avg z ≤ j := μ.upper fun w hw => le_of_not_gt fun e => h ⟨w, hw, e⟩
    have hf : μ.pr F ≤ flag R := by
      apply μ.upper
      intro w hw
      by_cases p : F w
      · rw [flag_yes p, flag_yes (passes w hw p)]
      · rw [flag_no p]
        exact flag_nonneg _
    exact add_le_add hz (mul_le_mul_of_nonneg_left hf hH)

/-- A fixed terminal record and its finite distribution of hidden completions. -/
structure Leaf (A I : Type) [DecidableEq I] where
  recd : Record A I
  hidden : Law (Draw I)

namespace Leaf
variable (l : Leaf A I)

/-- Deferred decisions on the unobserved positions. The lower bound is
required only for distinct hidden prefix positions on the same leaf. -/
def localLaw (t : Row I) (o : Obs I) (b : ℝ) : Prop :=
  (∀ w ∈ l.hidden.atoms, w.agrees t o) ∧
  ∀ i ∈ t.front \ o.seen, ∀ k ∈ t.front \ o.seen, i ≠ k →
    b ^ 2 ≤ l.hidden.pr (fun w => i ∈ w.ones ∧ k ∈ w.ones)

def valid (a : A) (t : Row I) (b : ℝ) : Prop :=
  a ∈ l.recd.first.possible ∧ l.recd.first.test a = t ∧
  l.localLaw t (l.recd.first.obs a) b

variable {a : A} {t : Row I} {b n r : ℝ} {p : Prefetch A}

/-- A sufficient input for the two-bit condition. Conditional probabilities
are written without division, including on events of mass zero. -/
theorem localLaw_of_splits {o : Obs I}
    (agree : ∀ w ∈ l.hidden.atoms, w.agrees t o)
    (one : ∀ i ∈ t.front \ o.seen, l.hidden.pr (fun w => i ∈ w.ones) = b)
    (next : ∀ i ∈ t.front \ o.seen, ∀ k ∈ t.front \ o.seen, i ≠ k →
      l.hidden.pr (fun w => i ∈ w.ones ∧ k ∈ w.ones) =
        b * l.hidden.pr (fun w => i ∈ w.ones)) :
    l.localLaw t o b := by
  refine ⟨agree, ?_⟩
  intro i hi k hk hne
  rw [next i hi k hk hne, one i hi, pow_two]

theorem pass_implies_R (h : l.valid a t b) {w : Draw I}
    (hw : w ∈ l.hidden.atoms) (hf : t.pass w.ones) : l.recd.first.may True := by
  refine ⟨a, h.1, w.ones, ?_⟩
  rw [h.2.1]
  exact ⟨(h.2.2.1 w hw).1, iff_true_intro hf⟩

/-- The all-zero extension witnesses R. A different extension, setting
two hidden prefix bits, refutes F with conditional probability at least b². -/
theorem abandon (h : l.valid a t b) {w : Draw I} (hw : w ∈ l.hidden.atoms)
    (he : (l.recd.first.obs a).seen.card < w.Z (t.front.card - 1)) :
    l.recd.first.may True ∧ l.hidden.pr (fun u => t.pass u.ones) + b ^ 2 ≤ 1 := by
  obtain ⟨hc, ho⟩ := (w.early (h.2.2.1 w hw)).mp he
  constructor
  · let o := l.recd.first.obs a
    have sub : o.ones ⊆ (l.recd.first.test a).domain := o.sub.trans (l.recd.first.valid a)
    exact ⟨a, h.1, o.ones, ⟨sub, inter_eq_left.mpr o.sub⟩,
      iff_true_intro (Or.inl (Nat.le_of_lt_succ ho))⟩
  · obtain ⟨i, hi, k, hk, hne⟩ := two_hidden (o := l.recd.first.obs a) (t := t) hc
    refine (add_le_add le_rfl (h.2.2.2 i hi k hk hne)).trans ?_
    apply l.hidden.disjoint
    exact fun _ _ hf hh =>
      pair_fails (mem_sdiff.mp hi).1 (mem_sdiff.mp hk).1 hne hh.1 hh.2 hf

theorem bill (h : l.valid a t b) (hc : l.recd.crossed n r p) (fresh : p a = 0)
    (hr : r ≤ n) (budget : (t.front.card : ℝ) ≤ (n - r) * b ^ 2) :
    n + K p / 2 + l.hidden.avg (fun w => (w.Z (t.front.card - 1) : ℝ)) +
      (n - r) * l.hidden.pr (fun w => t.pass w.ones) ≤ l.recd.U n := by
  have c := compensate l.hidden (l.recd.first.may True) (fun w => t.pass w.ones)
    (fun w => (w.Z (t.front.card - 1) : ℝ)) (l.recd.first.reads a)
    (n - r) b t.front.card (l.recd.first.reads_nonneg a) (sub_nonneg.mpr hr)
    (fun w _ => Nat.cast_le.mpr ((w.capped _).trans (Nat.sub_le _ _))) budget
    (fun _ hw => l.pass_implies_R h hw)
    (fun _ hw hz => l.abandon h hw (Nat.cast_lt.mp hz))
  linarith only [c, l.recd.path hc h.1 fresh]

end Leaf

/-- The first primary string has been fixed. The outer law is over
terminal records. Average over hidden bits *inside* each record. -/
abbrev Fiber (A I : Type) [DecidableEq I] := Law (Leaf A I)

namespace Fiber
variable (μ : Fiber A I)

def E (f : Draw I → ℝ) : ℝ := μ.avg fun l => l.hidden.avg f

def P (f : Draw I → Prop) : ℝ := μ.E fun w => flag (f w)

def bill (n : ℝ) : ℝ := μ.avg fun l => l.recd.U n

theorem E_mono {f g : Draw I → ℝ} (h : ∀ w, f w ≤ g w) :
    μ.E f ≤ μ.E g :=
  Law.mono μ fun l _ => l.hidden.mono fun w _ => h w

theorem E_const (a : ℝ) : (μ.E fun _ => a) = a := by simp [E]

theorem E_add (f g : Draw I → ℝ) :
    (μ.E fun w => f w + g w) = μ.E f + μ.E g := by
  simp only [E, Law.add]

theorem E_sub (f g : Draw I → ℝ) :
    (μ.E fun w => f w - g w) = μ.E f - μ.E g := by
  simp only [E, Law.sub]

theorem E_scale (a : ℝ) (f : Draw I → ℝ) :
    (μ.E fun w => a * f w) = a * μ.E f := by
  simp only [E, Law.scale]

/-- Equation (2), conditional on the crossing, label and primary string. -/
theorem eq2 {n r b : ℝ} {a : A} {t : Row I} {p : Prefetch A}
    (hr : r ≤ n) (budget : (t.front.card : ℝ) ≤ (n - r) * b ^ 2)
    (fresh : p a = 0) (cross : ∀ l ∈ μ.atoms, l.recd.crossed n r p)
    (valid : ∀ l ∈ μ.atoms, l.valid a t b) :
    n + K p / 2 + μ.E (fun w => (w.Z (t.front.card - 1) : ℝ)) +
      (n - r) * μ.P (fun w => t.pass w.ones) ≤ μ.bill n := by
  have h := Law.mono μ (f := fun l => n + K p / 2 +
    l.hidden.avg (fun w => (w.Z (t.front.card - 1) : ℝ)) +
    (n - r) * l.hidden.pr (fun w => t.pass w.ones))
    (g := fun l => l.recd.U n)
    (fun l hl => l.bill (valid l hl) (cross l hl) fresh hr budget)
  rw [Law.add, Law.add, Law.const, Law.scale] at h
  exact h

end Fiber

/-! Truncation. The conditional expectation of a fresh read is required
before reading it, within a primary fiber. Conditioning on a terminal
record at this step would be invalid. -/

namespace Draw
variable (w : Draw I)

def elapsed (cap k : ℕ) : ℝ := (min k (w.Z cap) : ℕ)
def successes (cap k : ℕ) : ℝ := w.hits (min k (w.Z cap))
def increment (k : ℕ) : ℝ := (w.hits (k + 1) : ℝ) - w.hits k

theorem elapsed_step (cap k : ℕ) :
    w.elapsed cap (k + 1) - w.elapsed cap k = flag (k < w.Z cap) := by
  unfold elapsed
  by_cases h : k < w.Z cap
  · rw [min_eq_left (Nat.succ_le_of_lt h), min_eq_left h.le, flag_yes h,
      Nat.cast_succ, add_sub_cancel_left]
  · rw [min_eq_right (le_trans (le_of_not_gt h) (Nat.le_succ k)),
      min_eq_right (le_of_not_gt h), flag_no h, sub_self]

theorem success_step (cap k : ℕ) :
    w.successes cap (k + 1) - w.successes cap k =
      flag (k < w.Z cap) * w.increment k := by
  unfold successes
  by_cases h : k < w.Z cap
  · rw [min_eq_left (Nat.succ_le_of_lt h), min_eq_left h.le, flag_yes h, one_mul]
    rfl
  · rw [min_eq_right (le_trans (le_of_not_gt h) (Nat.le_succ k)),
      min_eq_right (le_of_not_gt h), flag_no h, zero_mul, sub_self]

theorem terminal (cap : ℕ) :
    2 * (1 - flag (w.hits cap ≤ 1)) ≤ w.successes cap cap := by
  unfold successes
  rw [min_eq_right (w.capped cap)]
  by_cases h : w.hits cap ≤ 1
  · rw [flag_yes h, sub_self, mul_zero]
    exact Nat.cast_nonneg _
  · rw [flag_no h, sub_zero, mul_one]
    have hs : cap ≤ w.Z cap ∨ 2 ≤ w.hits (w.Z cap) := Nat.find_spec (w.stop_exists cap)
    have hh : 2 ≤ w.hits (w.Z cap) := by
      rcases hs with hc | ht
      · rw [le_antisymm (w.capped cap) hc]
        omega
      · exact ht
    exact_mod_cast hh

end Draw

namespace Fiber
variable (μ : Fiber A I)

/-- Moment form of the fresh-bit condition on the event of taking step k+1. -/
def freshSteps (cap : ℕ) (b : ℝ) : Prop :=
  ∀ k < cap, μ.E (fun w => flag (k < w.Z cap) * w.increment k) =
    b * μ.P (fun w => k < w.Z cap)

theorem stopped_mean {cap : ℕ} {b : ℝ} (fresh : μ.freshSteps cap b) (k : ℕ) (hk : k ≤ cap) :
    μ.E (fun w => w.successes cap k) = b * μ.E (fun w => w.elapsed cap k) := by
  induction k with
  | zero =>
    simp [Draw.successes, Draw.hits, Draw.start, Draw.elapsed, E_const]
  | succ k ih =>
    have hi := ih (Nat.le_of_succ_le hk)
    have hs := μ.E_sub (fun w => w.successes cap (k + 1)) (fun w => w.successes cap k)
    have he := μ.E_sub (fun w => w.elapsed cap (k + 1)) (fun w => w.elapsed cap k)
    simp only [Draw.success_step] at hs
    simp only [Draw.elapsed_step] at he
    rw [fresh k hk] at hs
    unfold P at hs
    rw [he, hi] at hs
    linarith only [hs]

theorem waiting {cap : ℕ} {b π : ℝ} (hb : 0 < b) (fresh : μ.freshSteps cap b)
    (tail : μ.P (fun w => w.hits cap ≤ 1) ≤ π) :
    2 / b - 2 / b * π ≤ μ.E (fun w => (w.Z cap : ℝ)) := by
  have hs := μ.E_mono (fun w => w.terminal cap)
  rw [μ.E_scale, μ.E_sub, μ.E_const, μ.stopped_mean fresh cap le_rfl] at hs
  simp only [Draw.elapsed, min_eq_right (Draw.capped _ _)] at hs
  unfold P at tail
  apply le_of_mul_le_mul_left _ hb
  have id : b * (2 / b) = 2 := mul_div_cancel₀ _ hb.ne'
  rw [mul_sub, ← mul_assoc, id]
  linarith only [hs, tail]

/-- The suffix segment is full or the next single atom would overshoot.
All probabilities here are conditional on the full primary string. -/
def segmentLaw (t : Row I) (n π u : ℝ) : Prop :=
  let frontOK := fun w : Draw I => (w.ones ∩ t.front).card ≤ 1
  let inside := fun w : Draw I => t.segment (w.ones \ t.front)
  μ.P frontOK = π ∧
  μ.P (fun w => frontOK w ∧ inside w) = μ.P frontOK * μ.P inside ∧
  (μ.P inside = 1 ∨ ∃ z : ℝ, z ≤ 1 / n ∧ u / (n * π) < μ.P inside + z)

theorem pass_lower {t : Row I} {n π u : ℝ}
    (hn : 0 < n) (hπ : 0 < π) (hu : u ≤ n * π) (h : μ.segmentLaw t n π u) :
    u - π ≤ n * μ.P (fun w => t.pass w.ones) := by
  let A₁ := fun w : Draw I => (w.ones ∩ t.front).card ≤ 1
  let A₂ := fun w : Draw I => t.segment (w.ones \ t.front)
  have sub : μ.P (fun w => A₁ w ∧ A₂ w) ≤ μ.P (fun w => t.pass w.ones) := by
    apply μ.E_mono
    intro w
    by_cases e : A₁ w ∧ A₂ w
    · rw [flag_yes e, flag_yes (show t.pass w.ones from Or.inr e)]
    · rw [flag_no e]
      exact flag_nonneg _
  obtain ⟨hp, hi, hl⟩ := h
  rw [hi, hp] at sub
  apply le_trans _ (mul_le_mul_of_nonneg_left sub hn.le)
  change u - π ≤ n * (π * μ.P A₂)
  rcases hl with hfull | ⟨z, hz, hmiss⟩
  · change μ.P A₂ = 1 at hfull
    rw [hfull, mul_one]
    exact (sub_le_self _ hπ.le).trans hu
  · have hg : u < (μ.P A₂ + z) * (n * π) := (div_lt_iff (mul_pos hn hπ)).mp hmiss
    have hz' : z * n ≤ 1 := (le_div_iff hn).mp hz
    linarith only [hg, mul_le_mul_of_nonneg_right hz' hπ.le]

end Fiber

/-! The two states with zero or at most one hit suffice. This section
derives the truncated tail and the moment condition from conditional
next-bit probabilities. No independent continuation is needed *at* a
terminal record in this argument. -/

/-- Probability of at most one success after k Bernoulli reads, by
conditioning on the last bit. -/
def low (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - b) * low b k + b * (1 - b) ^ k

namespace Draw
variable (w : Draw I)

def grows (k : ℕ) : Prop := w.hits k < w.hits (k + 1)

theorem one_step {o : Obs I} {t : Row I} (h : w.agrees t o)
    {k : ℕ} (hk : k < t.front.card - 1) : w.hits (k + 1) ≤ w.hits k + 1 := by
  have sub : w.ones ∩ w.scan (k + 1) ⊆
      (w.ones ∩ w.scan k) ∪ (w.scan (k + 1) \ w.scan k) := by
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_inter.mp hi
    by_cases hi' : i ∈ w.scan k
    · exact mem_union_left _ (mem_inter.mpr ⟨hi₁, hi'⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi₂, hi'⟩)
  have hu := (card_le_card sub).trans (card_union_le _ _)
  rw [card_sdiff (w.inc (Nat.le_succ k)), (h.2.2 _ hk).1, (h.2.2 _ hk.le).1,
      show k.succ - k = 1 by omega] at hu
  exact hu

theorem zero_step (k : ℕ) :
    flag (w.hits (k + 1) ≤ 0) =
      flag (w.hits k ≤ 0) - flag (w.hits k ≤ 0 ∧ w.grows k) := by
  have hm : w.hits k ≤ w.hits (k + 1) := w.hits_mono (Nat.le_succ k)
  unfold grows flag
  split_ifs <;> first | omega | norm_num

theorem low_step {k : ℕ} (h : w.hits (k + 1) ≤ w.hits k + 1) :
    flag (w.hits (k + 1) ≤ 1) =
      flag (w.hits k ≤ 1) - flag (w.hits k ≤ 1 ∧ w.grows k) +
        flag (w.hits k ≤ 0 ∧ w.grows k) := by
  have hm : w.hits k ≤ w.hits (k + 1) := w.hits_mono (Nat.le_succ k)
  unfold grows flag
  split_ifs <;> first | omega | norm_num

theorem read_step {k cap : ℕ} (hk : k < cap) (h : w.hits (k + 1) ≤ w.hits k + 1) :
    flag (k < w.Z cap) * w.increment k = flag (w.hits k ≤ 1 ∧ w.grows k) := by
  have h' : k < w.Z cap ↔ w.hits k ≤ 1 := w.before.trans (by omega)
  rw [h']
  have hm : w.hits k ≤ w.hits (k + 1) := w.hits_mono (Nat.le_succ k)
  by_cases he : w.grows k
  · have h₁ : w.hits (k + 1) = w.hits k + 1 := by unfold grows at he; omega
    simp [Draw.increment, he, h₁]
  · have h₀ : w.hits (k + 1) = w.hits k := by unfold grows at he; omega
    simp [Draw.increment, he, h₀, flag]

end Draw

namespace Fiber
variable (μ : Fiber A I)

theorem E_congr {f g : Draw I → ℝ}
    (h : ∀ l ∈ μ.atoms, ∀ w ∈ l.hidden.atoms, f w = g w) : μ.E f = μ.E g :=
  Law.congr μ fun l hl => l.hidden.congr (h l hl)

/-- Probabilities of a new one on the zero-hit and at-most-one-hit events.
These events depend only on reads strictly before the new bit. -/
def nextBit (cap : ℕ) (b : ℝ) : Prop :=
  ∀ k < cap, ∀ m ≤ 1, μ.P (fun w => w.hits k ≤ m ∧ w.grows k) =
    b * μ.P (fun w => w.hits k ≤ m)

theorem deferred {t : Row I} {i : A} {cap : ℕ} {b : ℝ}
    (hc : t.front.card - 1 = cap) (valid : ∀ l ∈ μ.atoms, l.valid i t b)
    (fresh : μ.nextBit cap b) :
    μ.freshSteps cap b ∧ μ.P (fun w => w.hits cap ≤ 1) = low b cap := by
  have hu (k : ℕ) (hk : k < cap) (l) (hl : l ∈ μ.atoms) (w) (hw : w ∈ l.hidden.atoms) :
      w.hits (k + 1) ≤ w.hits k + 1 :=
    w.one_step ((valid l hl).2.2.1 w hw) (hc.symm ▸ hk)
  constructor
  · intro k hk
    calc
      _ = μ.P (fun w => w.hits k ≤ 1 ∧ w.grows k) :=
        μ.E_congr fun l hl w hw => w.read_step hk (hu k hk l hl w hw)
      _ = b * μ.P (fun w => w.hits k ≤ 1) := fresh k hk 1 le_rfl
      _ = _ := by
        have he (w : Draw I) : k < w.Z cap ↔ w.hits k ≤ 1 := w.before.trans (by omega)
        simp only [he]
  · suffices h : ∀ k ≤ cap, μ.P (fun w => w.hits k ≤ 0) = (1 - b) ^ k ∧
        μ.P (fun w => w.hits k ≤ 1) = low b k from (h cap le_rfl).2
    intro k hk
    induction k with
    | zero => simp [P, Draw.hits, Draw.start, low, E_const, flag]
    | succ k ih =>
      obtain ⟨h₀, h₁⟩ := ih (Nat.le_of_succ_le hk)
      have f₀ := fresh k hk 0 (by decide)
      have f₁ := fresh k hk 1 le_rfl
      unfold P at *
      constructor
      · simp only [Draw.zero_step, E_sub, f₀, h₀, pow_succ]
        ring
      · have eq := μ.E_congr
          (f := fun w => flag (w.hits (k + 1) ≤ 1))
          (g := fun w => flag (w.hits k ≤ 1) - flag (w.hits k ≤ 1 ∧ w.grows k) +
            flag (w.hits k ≤ 0 ∧ w.grows k))
          (fun l hl w hw => w.low_step (hu k hk l hl w hw))
        rw [eq, μ.E_add, μ.E_sub, f₀, f₁, h₀, h₁, low]
        ring

end Fiber

/-! Crossing parameters and the credit for a regular untouched row. -/

structure Rates where
  n : ℝ
  r : ℝ
  d : ℕ
  b : ℝ
  c : ℝ
  M : ℝ
  α : ℝ
  π : ℝ
  prev : ℝ
  δ : ℝ
  prior : Law Bool
  hn : 0 < n
  hr : 0 ≤ r
  room : r ≤ n
  hb : 0 < b
  hc : 0 ≤ c
  hM : 0 ≤ M
  hα : 0 ≤ α
  hπ : 0 < π
  hprev : 0 ≤ prev
  cover : 2 / b + c ≤ r
  budget : (d : ℝ) ≤ (n - r) * b ^ 2
  target : M ≤ n * π
  spread : α * (2 / b + M) ≤ 1 / 2
  support : ∀ a, 0 < prior.pr (fun x => x ≠ a)
  bound : ∀ a, c / prior.pr (fun x => x ≠ a) ≤ M

namespace Rates
variable (s : Rates)

def C : ℝ := 2 / s.b
def B : ℝ := s.C + s.M
def error : ℝ := s.C * s.prev + s.r * s.M / s.n + s.π

/-- For a binary label the event of a wrong guess is a singleton. -/
def penalty (a x : Bool) : ℝ :=
  (s.c / s.prior.pr (fun y => y ≠ a)) * flag (x ≠ a)

theorem mean_penalty (a : Bool) : s.prior.avg (s.penalty a) = s.c := by
  unfold penalty
  rw [Law.scale]
  exact div_mul_cancel₀ _ (s.support a).ne'

theorem penalty_nonneg (a x : Bool) : 0 ≤ s.penalty a x :=
  mul_nonneg (div_nonneg s.hc (s.support a).le) (flag_nonneg _)

theorem penalty_le (a x : Bool) : s.penalty a x ≤ s.M := by
  have h := mul_le_mul_of_nonneg_left (flag_le_one (x ≠ a))
    (div_nonneg s.hc (s.support a).le)
  rw [mul_one] at h
  exact h.trans (s.bound a)

theorem C_nonneg : 0 ≤ s.C := div_nonneg (by norm_num) s.hb.le
theorem B_nonneg : 0 ≤ s.B := add_nonneg s.C_nonneg s.hM

theorem error_nonneg : 0 ≤ s.error :=
  add_nonneg (add_nonneg (mul_nonneg s.C_nonneg s.hprev)
    (div_nonneg (mul_nonneg s.hr s.hM) s.hn.le)) s.hπ.le

theorem transfer {u f : ℝ} (hu : u ≤ s.M) (hf : u - s.π ≤ s.n * f) :
    u - s.r * s.M / s.n - s.π ≤ (s.n - s.r) * f := by
  have h₁ := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr s.room)
  have h₂ := mul_le_mul_of_nonneg_left ((sub_le_self u s.hπ.le).trans hu) s.hr
  apply le_of_mul_le_mul_left _ s.hn
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ s.hn.ne']
  linarith only [h₁, h₂]

end Rates

namespace Fiber
variable (μ : Fiber A I)

/-- Facts about the bit law on the primary fiber. No cost or stopping-time
bound is part of these obligations. -/
def regular (s : Rates) (i : A) (u : ℝ) : Prop :=
  ∃ t : Row I, t.front.card = s.d ∧ (∀ l ∈ μ.atoms, l.valid i t s.b) ∧
    μ.nextBit (s.d - 1) s.b ∧ low s.b (s.d - 1) ≤ s.prev ∧
    μ.segmentLaw t s.n s.π u

theorem credit {s : Rates} {i : A} {p : Prefetch A} {u : ℝ}
    (cross : ∀ l ∈ μ.atoms, l.recd.crossed s.n s.r p)
    (hu : u ≤ s.M) (fresh : p i = 0) (reg : μ.regular s i u) :
    s.n + K p / 2 + (s.C + u - s.error) ≤ μ.bill s.n := by
  obtain ⟨t, hd, valid, step, tail, seg⟩ := reg
  obtain ⟨steps, ht₀⟩ := μ.deferred (congrArg (fun n => n - 1) hd) valid step
  have hw := μ.waiting s.hb steps (ht₀.le.trans tail)
  have ht := s.transfer hu (μ.pass_lower s.hn s.hπ (hu.trans s.target) seg)
  have hb : (t.front.card : ℝ) ≤ (s.n - s.r) * s.b ^ 2 := by rw [hd]; exact s.budget
  have h := μ.eq2 s.room hb fresh cross valid
  rw [hd] at h
  unfold Rates.error Rates.C
  linarith only [hw, ht, h]

end Fiber

namespace Law
variable {Ω : Type} (μ : Law Ω)

/-- The membership bound counts touched addresses, not bit reads. -/
theorem hit_bound (idx : Ω → A) (p : Prefetch A) {α : ℝ}
    (hα : 0 ≤ α) (mass : ∀ a, μ.pr (fun w => idx w = a) ≤ α) :
    μ.pr (fun w => idx w ∈ touched p) ≤ K p * α := by
  have split (w : Ω) :
      flag (idx w ∈ touched p) = ∑ a ∈ touched p, flag (idx w = a) := by
    by_cases hw : idx w ∈ touched p
    · rw [sum_eq_single_of_mem (idx w) hw, flag_yes hw, flag_yes rfl]
      exact fun _ _ ha => flag_no (Ne.symm ha)
    · rw [flag_no hw]
      symm
      exact sum_eq_zero fun a ha => flag_no fun h => hw (h.symm ▸ ha)
  calc
    _ = μ.avg (fun w => ∑ a ∈ touched p, flag (idx w = a)) :=
      μ.congr fun w _ => split w
    _ = ∑ a ∈ touched p, μ.pr (fun w => idx w = a) := by
      simp only [avg, pr, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _a ∈ touched p, α := sum_le_sum fun a _ => mass a
    _ = ((touched p).card : ℝ) * α := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (touched_le p) hα

/-- A baseline on every branch and a credit on the complement of two
exceptions. The credit may be negative and the exceptions may overlap. -/
theorem exceptions (cost : Ω → ℝ) (D S : Ω → Prop) {base gain B : ℝ}
    (hB : 0 ≤ B) (hg : gain ≤ B)
    (always : ∀ w ∈ μ.atoms, base ≤ cost w)
    (good : ∀ w ∈ μ.atoms, ¬ D w → ¬ S w → base + gain ≤ cost w) :
    base + gain - (μ.pr D + μ.pr S) * B ≤ μ.avg cost := by
  have point (w) (hw : w ∈ μ.atoms) :
      base + gain - B * (flag (D w) + flag (S w)) ≤ cost w := by
    by_cases hd : D w
    · rw [flag_yes hd]
      linarith only [always w hw, hg, mul_nonneg hB (flag_nonneg (S w))]
    by_cases hs : S w
    · rw [flag_yes hs, flag_no hd]
      linarith only [always w hw, hg]
    rw [flag_no hd, flag_no hs, add_zero, mul_zero, sub_zero]
    exact good w hw hd hs
  have h := μ.mono (f := fun w => base + gain - B * (flag (D w) + flag (S w))) point
  rw [μ.sub, μ.const, μ.scale, μ.add, mul_comm B] at h
  exact h

end Law

/-! From one primary string to the unconditional direct bill.
Each branch describes one full primary string of the first group.
Its other-address marginal is used only to compute unconditional tails.
It is never conditioned upon in the waiting or abandonment arguments. -/

structure Primary (A I : Type) [DecidableEq I] where
  idx : A
  other : Law A
  leaves : Fiber A I

namespace Primary
variable (v : Primary A I)

def shortAt (S : A → Prop) (guess group : Bool) : ℝ :=
  if guess = group then flag (S v.idx) else v.other.pr S

theorem selected_le (S : A → Prop) (a : Bool) :
    flag (S v.idx) ≤ v.shortAt S a false + v.shortAt S a true := by
  cases a <;> simp [shortAt, v.other.pr_nonneg S]

def total (s : Rates) : ℝ :=
  v.leaves.avg fun l => l.recd.U s.n + s.c * flag l.recd.paid

theorem includes_price {s : Rates} {bought : Prop}
    (paid : ∀ l ∈ v.leaves.atoms, bought → l.recd.paid) :
    v.leaves.bill s.n + s.c * flag bought ≤ v.total s := by
  unfold total Fiber.bill
  rw [Law.add]
  apply add_le_add le_rfl
  apply Law.lower
  intro l hl
  apply mul_le_mul_of_nonneg_left _ s.hc
  by_cases hb : bought
  · rw [flag_yes hb, flag_yes (paid l hl hb)]
  rw [flag_no hb]
  exact flag_nonneg _

end Primary

/-- If no group crosses, the guess serves only to order the two groups. -/
structure History (A I : Type) [DecidableEq I] where
  crosses : Prop
  guess : Bool
  bought : Prop
  pre : Prefetch A
  label : Law Bool
  primary : Bool → Law (Primary A I)

namespace History
variable (h : History A I)

def aux (s : Rates) (x : Bool) : ℝ :=
  (h.primary x).avg fun v => v.leaves.bill s.n

def direct (s : Rates) : ℝ :=
  h.label.avg fun x => (h.primary x).avg fun v => v.total s

def q (S : A → Prop) (x : Bool) : ℝ :=
  (h.primary x).pr fun v => S v.idx

def shortAt (S : A → Prop) (a : Bool) : ℝ :=
  h.label.avg fun x => (h.primary x).avg fun v => v.shortAt S h.guess a

/-- The selected address has a bounded conditional atom. No conditional
tail bound is assumed. A regular-row law is needed only if it is fresh. -/
def atCrossing (s : Rates) (S : A → Prop) (x : Bool) : Prop :=
  (∀ i, (h.primary x).pr (fun v => v.idx = i) ≤ s.α) ∧
  ∀ v ∈ (h.primary x).atoms,
    (∀ l ∈ v.leaves.atoms, l.recd.crossed s.n s.r h.pre) ∧
    (h.pre v.idx = 0 → ¬ S v.idx → v.leaves.regular s v.idx (s.penalty h.guess x))

def valid (s : Rates) (S : A → Prop) : Prop :=
  (h.crosses → ¬ h.bought → h.label = s.prior) ∧
  ∀ x ∈ h.label.atoms,
    (∀ v ∈ (h.primary x).atoms, ∀ l ∈ v.leaves.atoms, h.bought → l.recd.paid) ∧
    (h.crosses → h.atCrossing s S x) ∧
    (¬ h.crosses → ∀ v ∈ (h.primary x).atoms, ∀ l ∈ v.leaves.atoms,
      l.recd.legal s.n ∧ s.r ≤ (l.recd.first.unread : ℝ) ∧
        s.r ≤ (l.recd.second.unread : ℝ))

variable {s : Rates} {S : A → Prop} {x : Bool}

/-- Crossing conditional on x, before absorbing the cost of early reads. -/
theorem conditional (hc : h.atCrossing s S x) :
    s.n + K h.pre / 2 + (s.C + s.penalty h.guess x - s.error) -
      (K h.pre * s.α + h.q S x) * s.B ≤ h.aux s x := by
  let D := fun v : Primary A I => v.idx ∈ touched h.pre
  let T := fun v : Primary A I => S v.idx
  have hg : s.C + s.penalty h.guess x - s.error ≤ s.B :=
    (sub_le_self _ s.error_nonneg).trans (add_le_add le_rfl (s.penalty_le _ _))
  have he := (h.primary x).exceptions (fun v => v.leaves.bill s.n) D T
    (base := s.n + K h.pre / 2) s.B_nonneg hg
    (fun v hv => Law.lower _ fun l hl => l.recd.base ((hc.2 v hv).1 l hl))
    (by
      intro v hv hd ht
      have hz : h.pre v.idx = 0 := Nat.eq_zero_of_not_pos fun hp =>
        hd (mem_filter.mpr ⟨mem_univ _, hp⟩)
      exact v.leaves.credit (hc.2 v hv).1 (s.penalty_le _ _) hz ((hc.2 v hv).2 hz ht))
  have hd : (h.primary x).pr D ≤ K h.pre * s.α :=
    (h.primary x).hit_bound Primary.idx h.pre s.hα hc.1
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
    (add_le_add hd (le_refl (h.q S x))) s.B_nonneg) _) he

/-- K/2 absorbs the largest possible loss due to any adaptive prefetch. -/
theorem amortized (hc : h.atCrossing s S x) :
    s.n + s.C + s.penalty h.guess x - s.error - h.q S x * s.B ≤ h.aux s x := by
  have hk : 0 ≤ K h.pre := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hf : s.α * s.B ≤ 1 / 2 := s.spread
  linarith only [h.conditional hc, mul_le_mul_of_nonneg_left hf hk]

theorem prior_or_paid (hv : h.valid s S) (hc : h.crosses) :
    s.c ≤ h.label.avg (s.penalty h.guess) + s.c * flag h.bought := by
  by_cases hb : h.bought
  · have hn : 0 ≤ h.label.avg (s.penalty h.guess) :=
      h.label.lower fun _ _ => s.penalty_nonneg _ _
    rw [flag_yes hb, mul_one]
    exact le_add_of_nonneg_left hn
  rw [flag_no hb, mul_zero, add_zero, hv.1 hc hb, s.mean_penalty]

/-- Charge the short-row probability only on histories with a crossing. -/
def loss (S : A → Prop) : ℝ := if h.crosses then h.label.avg (h.q S) else 0

theorem loss_le (S : A → Prop) :
    h.loss S ≤ h.shortAt S false + h.shortAt S true := by
  have hs : h.label.avg (h.q S) ≤ h.shortAt S false + h.shortAt S true := by
    unfold shortAt
    rw [← h.label.add]
    apply h.label.mono
    intro x _
    rw [← Law.add]
    exact (h.primary x).mono fun v _ => v.selected_le S h.guess
  apply le_trans _ hs
  unfold loss
  split
  · exact le_rfl
  · exact h.label.lower fun x _ => (h.primary x).pr_nonneg _

theorem history_bill (hv : h.valid s S) :
    s.n + s.C + s.c - s.error - h.loss S * s.B ≤ h.direct s := by
  have hp : h.label.avg (h.aux s) + s.c * flag h.bought ≤ h.direct s := by
    rw [← h.label.const (s.c * flag h.bought), ← h.label.add]
    apply h.label.mono
    intro x hx
    unfold aux
    rw [← (h.primary x).const (s.c * flag h.bought), ← Law.add]
    exact (h.primary x).mono fun v hv' => v.includes_price ((hv.2 x hx).1 v hv')
  by_cases hc : h.crosses
  · rw [loss, if_pos hc]
    have ha := h.label.mono
      (f := fun x => s.n + s.C + s.penalty h.guess x - s.error - h.q S x * s.B)
      (g := h.aux s)
      (fun x hx => h.amortized ((hv.2 x hx).2.1 hc))
    simp only [Law.sub, Law.add, Law.const] at ha
    have eq : h.label.avg (fun x => h.q S x * s.B) = s.B * h.label.avg (h.q S) := by
      simp_rw [mul_comm _ s.B]
      exact h.label.scale _ _
    rw [eq] at ha
    linarith only [hp, ha, h.prior_or_paid hv hc]
  · rw [loss, if_neg hc, zero_mul, sub_zero]
    have ha : s.n + s.r ≤ h.label.avg (h.aux s) := by
      apply h.label.lower
      intro x hx
      apply Law.lower
      intro v hv'
      apply Law.lower
      intro l hl
      obtain ⟨ok, h₁, h₂⟩ := (hv.2 x hx).2.2 hc v hv' l hl
      exact l.recd.no_cross ok h₁ h₂
    have hcover : s.C + s.c ≤ s.r := s.cover
    linarith only [hp, ha, hcover, s.error_nonneg, mul_nonneg s.hc (flag_nonneg h.bought)]

end History

/-- Equation (3) for every represented direct tree. Both tails are
unconditional, including histories where neither group crosses. -/
theorem eq3 (μ : Law (History A I)) (s : Rates) (S : A → Prop)
    (valid : ∀ h ∈ μ.atoms, h.valid s S)
    (tail : ∀ a, μ.avg (fun h => h.shortAt S a) ≤ s.δ) :
    s.n + s.C + s.c - s.error - 2 * s.δ * (s.C + s.M) ≤
      μ.avg (fun h => h.direct s) := by
  have hq : μ.avg (fun h => h.loss S) ≤ 2 * s.δ := by
    have h := μ.mono (f := fun v => v.loss S)
      (g := fun v => v.shortAt S false + v.shortAt S true) (fun v _ => v.loss_le S)
    rw [μ.add] at h
    linarith only [h, tail false, tail true]
  have h := μ.mono (f := fun v => s.n + s.C + s.c - s.error - v.loss S * s.B)
    (g := fun v => v.direct s) (fun v hv => v.history_bill (valid v hv))
  have eq : μ.avg (fun v => v.loss S * s.B) = s.B * μ.avg (fun v => v.loss S) := by
    simp_rw [mul_comm _ s.B]
    exact μ.scale _ _
  rw [μ.sub, μ.const, eq] at h
  change s.n + s.C + s.c - s.error - 2 * s.δ * s.B ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left hq s.B_nonneg]

/-- To apply (3) to an infimum L, it suffices that every candidate bill
admits a represented tree of no greater cost, for instance after caching. -/
theorem direct_infimum (A I : Type) [Fintype A] [DecidableEq A] [DecidableEq I]
    (s : Rates) (S : A → Prop) (bills : Set ℝ) (existsBill : bills.Nonempty)
    (represent : ∀ t ∈ bills, ∃ μ : Law (History A I),
      (∀ h ∈ μ.atoms, h.valid s S) ∧
      (∀ a, μ.avg (fun h => h.shortAt S a) ≤ s.δ) ∧ μ.avg (fun h => h.direct s) ≤ t) :
    s.n + s.C + s.c - s.error - 2 * s.δ * (s.C + s.M) ≤ sInf bills := by
  apply le_csInf existsBill
  intro t ht
  obtain ⟨μ, hv, htail, hle⟩ := represent t ht
  exact (eq3 μ s S hv htail).trans hle

/-! A stress test for the key premise. Two hidden fair bits are perfectly
anticorrelated. Even with the numerical budget, the local payment fails.
This is a counterexample to weakening the premise, not to the iid result. -/
namespace Marginals

def coin : Law Bool where
  atoms := {false, true}
  weight := fun _ => 1 / 2
  nonneg := by intros; norm_num
  total := by norm_num

def row : Row ℕ where
  domain := range 3
  front := range 3
  inside := Subset.refl _
  wide := by simp
  segment := fun _ => False

def obs : Obs ℕ where
  seen := range 1
  ones := ∅
  sub := empty_subset _

def draw (x : Bool) : Draw ℕ where
  ones := {if x then 1 else 2}
  scan := fun k => range (min k 3)
  inc := fun _ _ h => range_mono (min_le_min_right _ h)
  start := by simp

def g : Group Unit ℕ where
  unread := 0
  possible := {()}
  size := by simp
  test := fun _ => row
  obs := fun _ => obs
  valid := fun _ => range_mono (by decide : 1 ≤ 3)

theorem fits (x : Bool) : (draw x).agrees row obs := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Obs.fits
    cases x <;> decide
  · rfl
  · intro k hk
    have hk' : k ≤ 3 := hk.trans (by decide)
    simp only [draw, row, min_eq_left hk', card_range]
    exact ⟨trivial, range_mono hk'⟩

theorem marginal_only :
    (∀ x ∈ coin.atoms, (draw x).agrees row obs) ∧
    coin.pr (fun x => 1 ∈ (draw x).ones) = 1 / 2 ∧
    coin.pr (fun x => 2 ∈ (draw x).ones) = 1 / 2 ∧
    coin.pr (fun x => 1 ∈ (draw x).ones ∧ 2 ∈ (draw x).ones) = 0 ∧
    (row.front.card : ℝ) ≤ 12 * (1 / 2 : ℝ) ^ 2 ∧
    (obs.seen.card : ℝ) + 12 * flag (g.may True) <
      coin.avg (fun x => ((draw x).Z (row.front.card - 1) : ℝ)) +
        12 * coin.pr (fun x => row.pass (draw x).ones) := by
  have hZ (x : Bool) : (draw x).Z (row.front.card - 1) = 2 := by
    have hl := ((draw x).early (fits x)).mpr (by decide)
    have hu := (draw x).capped (row.front.card - 1)
    change 1 < (draw x).Z (row.front.card - 1) at hl
    exact Nat.le_antisymm hu hl
  have hp (x : Bool) : row.pass (draw x).ones := Or.inl (by simp [draw])
  have hr : g.may True := ⟨(), by simp [g], (draw true).ones, (fits true).1,
    iff_true_intro (hp true)⟩
  refine ⟨fun x _ => fits x, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Law.pr, Law.avg, coin, draw, flag]
  · norm_num [Law.pr, Law.avg, coin, draw, flag]
  · norm_num [Law.pr, Law.avg, coin, draw, flag]
  · norm_num [row]
  · simp only [hZ, Law.pr, flag_yes hr, flag_yes (hp _), Law.const]
    norm_num [obs]

end Marginals

end GroupAbandon


#print axioms GroupAbandon.Record.path
#print axioms GroupAbandon.Draw.early
#print axioms GroupAbandon.Leaf.abandon
#print axioms GroupAbandon.compensate
#print axioms GroupAbandon.Fiber.eq2
#print axioms GroupAbandon.Fiber.deferred
#print axioms GroupAbandon.Fiber.waiting
#print axioms GroupAbandon.Fiber.pass_lower
#print axioms GroupAbandon.Fiber.credit
#print axioms GroupAbandon.History.conditional
#print axioms GroupAbandon.History.amortized
#print axioms GroupAbandon.History.history_bill
#print axioms GroupAbandon.eq3
#print axioms GroupAbandon.Leaf.localLaw_of_splits
#print axioms GroupAbandon.direct_infimum
#print axioms GroupAbandon.Marginals.marginal_only
