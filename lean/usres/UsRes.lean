import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite indexed tables for the ordinary branch of score-profile (8).
All averaging and all mark laws are explicit finite sums. The two
analytic bounds for the input statistics are separated from the recursion.
-/

open Finset
noncomputable section
namespace UsRes
set_option autoImplicit false
variable {ι : Type*} [DecidableEq ι]

/-! ### Uniform subsets -/

def avg {α : Type*} (u : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ u, f x) / u.card

section Average
variable {α β : Type*} {u : Finset α} {f g : α → ℝ}

theorem avg_const (hu : u.Nonempty) (c : ℝ) : avg u (fun _ => c) = c := by
  have hp : (u.card : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast card_pos.mpr hu)
  simp [avg, mul_div_cancel_left₀, hp]

theorem avg_mono (h : ∀ x ∈ u, f x ≤ g x) : avg u f ≤ avg u g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avg_congr (h : ∀ x ∈ u, f x = g x) : avg u f = avg u g := by
  unfold avg
  rw [sum_congr rfl h]

theorem avg_add (u : Finset α) (f g : α → ℝ) :
    avg u (fun x => f x + g x) = avg u f + avg u g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_sub (u : Finset α) (f g : α → ℝ) :
    avg u (fun x => f x - g x) = avg u f - avg u g := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_mul (u : Finset α) (c : ℝ) (f : α → ℝ) :
    avg u (fun x => c * f x) = c * avg u f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_sum (u : Finset α) (v : Finset β) (f : α → β → ℝ) :
    avg u (fun x => ∑ y ∈ v, f x y) = ∑ y ∈ v, avg u (fun x => f x y) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem abs_avg_le (h : ∀ x ∈ u, |f x| ≤ g x) : |avg u f| ≤ avg u g := by
  unfold avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ u.card)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs f u).trans (sum_le_sum h)) (by positivity)

end Average

variable {s t d : Finset ι} {m k : ℕ}

theorem halves_nonempty (hs : s.card = 2*m) : (powersetCard m s).Nonempty :=
  powersetCard_nonempty.mpr (by omega)

theorem half_compl_mem (hs : s.card = 2*m) (ht : t ∈ powersetCard m s) :
    s \ t ∈ powersetCard m s := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
  exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff hsub]; omega⟩

/-- Complementing a uniformly selected half preserves its law. -/
theorem avg_compl (hs : s.card = 2*m) (f : Finset ι → ℝ) :
    avg (powersetCard m s) (fun t => f (s \ t)) = avg (powersetCard m s) f := by
  unfold avg
  congr 1
  apply sum_bij' (fun t _ => s \ t) (fun t _ => s \ t)
  · exact fun _ h => half_compl_mem hs h
  · exact fun _ h => half_compl_mem hs h
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun _ _ => rfl

/-- A fixed set survives exactly when its complement contains the discarded sample. -/
theorem survival (hm : m ≤ s.card) (hd : d ⊆ s) :
    avg (powersetCard m s) (fun t => if d ⊆ t then 1 else 0) =
    ((s.card - d.card).choose (s.card - m) : ℝ) / s.card.choose m := by
  rw [avg, sum_boole, card_powersetCard]
  have hc : ((powersetCard m s).filter (fun t => d ⊆ t)).card =
      (powersetCard (s.card - m) (s \ d)).card := by
    apply card_bij' (fun t _ => s \ t) (fun t _ => s \ t)
    · intro t ht
      obtain ⟨hu, hv⟩ := mem_filter.mp ht
      obtain ⟨ha, hb⟩ := mem_powersetCard.mp hu
      refine mem_powersetCard.mpr ⟨?_, by rw [card_sdiff ha, hb]⟩
      exact fun i hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, fun h => (mem_sdiff.mp hi).2 (hv h)⟩
    · intro t ht
      obtain ⟨hu, hv⟩ := mem_powersetCard.mp ht
      have hts : t ⊆ s := Subset.trans hu sdiff_subset
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff hts]; omega⟩, ?_⟩
      exact fun i hi => mem_sdiff.mpr ⟨hd hi, fun h => (mem_sdiff.mp (hu h)).2 hi⟩
    · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_filter.mp h).1).1
    · exact fun _ h => Finset.sdiff_sdiff_eq_self (Subset.trans (mem_powersetCard.mp h).1 sdiff_subset)
  rw [hc, card_powersetCard, card_sdiff hd]

theorem survival_ratio (hm : m ≤ s.card) (hd : d ⊆ s) (hk : d.card ≤ m) :
    avg (powersetCard m s) (fun t => if d ⊆ t then 1 else 0) =
    (m.choose d.card : ℝ) / s.card.choose d.card := by
  rw [survival hm hd, show s.card - m = s.card - d.card - (m - d.card) by omega,
    Nat.choose_symm (by omega : m - d.card ≤ s.card - d.card)]
  have hn : 0 < (s.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hp : 0 < (s.card.choose d.card : ℝ) := by exact_mod_cast Nat.choose_pos (hk.trans hm)
  apply (div_eq_div_iff hn.ne' hp.ne').mpr
  rw [mul_comm, mul_comm (↑(m.choose d.card) : ℝ)]
  exact_mod_cast (Nat.choose_mul hm hk).symm

/-- Any real kernel on indexed subsets, averaged separately at each degree. -/
def stat (w : Finset ι → ℝ) (h : ℕ) (s : Finset ι) : ℝ :=
  ∑ k ∈ range (h+1), avg (powersetCard k s) w

theorem avg_degree (hm : m ≤ s.card) (hk : k ≤ m) (w : Finset ι → ℝ) :
    avg (powersetCard m s) (fun t => avg (powersetCard k t) w) =
    avg (powersetCard k s) w := by
  have hp : 0 < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have aux (t : Finset ι) (ht : t ∈ powersetCard m s) :
      avg (powersetCard k t) w =
        ∑ d ∈ powersetCard k s, (w d / m.choose k) * (if d ⊆ t then 1 else 0) := by
    obtain ⟨ha, hb⟩ := mem_powersetCard.mp ht
    have heq : powersetCard k t = (powersetCard k s).filter (fun d => d ⊆ t) := by
      ext d
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun h => ⟨⟨Subset.trans h.1 ha, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    rw [avg, card_powersetCard, hb, heq, sum_div, sum_filter]
    simp only [mul_ite, mul_one, mul_zero]
  rw [avg_congr aux, avg_sum, avg, card_powersetCard, sum_div]
  apply sum_congr rfl
  intro d hd
  obtain ⟨ha, hb⟩ := mem_powersetCard.mp hd
  rw [avg_mul, survival_ratio hm ha (by omega), hb, ← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

theorem stat_project (hm : m ≤ s.card) {h : ℕ} (hh : h ≤ m) (w : Finset ι → ℝ) :
    avg (powersetCard m s) (stat w h) = stat w h s := by
  unfold stat
  rw [avg_sum]
  exact sum_congr rfl fun k hk => avg_degree hm (by have := mem_range.mp hk; omega) w

/-! ### Energy of a uniform half -/

def energy (x : ι → ℝ) (s : Finset ι) : ℝ := ∑ i ∈ s, x i

def entry (x : ι → ℝ) (i : ι) (t : Finset ι) : ℝ := if i ∈ t then x i else 0

theorem energy_expand (x : ι → ℝ) (ht : t ⊆ s) :
    energy x t = ∑ i ∈ s, entry x i t := by
  simp only [entry, sum_ite_mem, inter_eq_right.mpr ht, energy]

theorem energy_mono {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (ht : t ⊆ s) :
    energy x t ≤ energy x s :=
  sum_le_sum_of_subset_of_nonneg ht fun i _ _ => hx i

theorem half_energy (hs : s.card = 2*m) (x : ι → ℝ) :
    avg (powersetCard m s) (energy x) = energy x s / 2 := by
  have he : avg (powersetCard m s) (fun t => energy x (s \ t) + energy x t) =
      avg (powersetCard m s) (fun _ => energy x s) :=
    avg_congr fun _ h => sum_sdiff (mem_powersetCard.mp h).1
  rw [avg_add, avg_compl hs, avg_const (halves_nonempty hs)] at he
  linarith

theorem pair_survival (hs : s.card = 2*m) (hd : d ⊆ s) (hk : d.card = 2) :
    avg (powersetCard m s) (fun t => if d ⊆ t then 1 else 0) ≤ 1/4 := by
  by_cases h : 2 ≤ m
  · rw [survival_ratio (by omega : m ≤ s.card) hd (by omega), hk, hs]
    have hp : 0 < ((2*m).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 2*m)
    have ha := Nat.choose_succ_right_eq m 1
    have hb := Nat.choose_succ_right_eq (2*m) 1
    rw [Nat.choose_one_right] at ha hb
    have hc : 4 * m.choose 2 ≤ (2*m).choose 2 := by
      cases m with
      | zero => omega
      | succ n =>
        rw [show 2*(n+1)-1 = 2*n+1 by omega] at hb
        simp only [Nat.add_sub_cancel] at ha
        nlinarith
    rw [div_le_iff hp]
    have : (4:ℝ) * m.choose 2 ≤ (2*m).choose 2 := by exact_mod_cast hc
    linarith
  · have he : avg (powersetCard m s) (fun t => if d ⊆ t then 1 else 0) =
        avg (powersetCard m s) (fun _ => 0) := by
      apply avg_congr
      intro t ht
      exact if_neg fun hdt => h (hk ▸ (mem_powersetCard.mp ht).2 ▸ card_le_card hdt)
    rw [he, avg_const (halves_nonempty hs)]
    norm_num

theorem entry_pair {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : s.card = 2*m) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    avg (powersetCard m s) (fun t => entry x i t * entry x j t) ≤
      (1/4) * (x i * x j) + (if i = j then (1/4) * x i else 0) := by
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    have h1 : avg (powersetCard m s) (fun t => entry x i t * entry x i t) =
        avg (powersetCard m s) (fun t => x i * x i * (if {i} ⊆ t then 1 else 0)) := by
      apply avg_congr
      intro t _
      by_cases ht : i ∈ t <;> simp [entry, ht]
    have hm := card_le_card (singleton_subset_iff.mpr hi)
    rw [card_singleton, hs] at hm
    rw [h1, avg_mul, survival_ratio (by omega : m ≤ s.card) (singleton_subset_iff.mpr hi)
      (by rw [card_singleton]; omega), card_singleton, hs, Nat.choose_one_right, Nat.choose_one_right]
    have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    push_cast
    rw [show (m:ℝ) / (2 * m) = 1/2 by apply (div_eq_iff (by positivity)).mpr; ring]
    nlinarith [(hx i).1, (hx i).2]
  · have hd : ({i, j} : Finset ι) ⊆ s := by simp [Finset.insert_subset_iff, hi, hj]
    have h1 : avg (powersetCard m s) (fun t => entry x i t * entry x j t) =
        avg (powersetCard m s) (fun t => x i * x j * (if {i, j} ⊆ t then 1 else 0)) := by
      apply avg_congr
      intro t _
      by_cases ht : i ∈ t <;> by_cases hu : j ∈ t <;> simp [entry, Finset.insert_subset_iff, ht, hu]
    rw [h1, avg_mul, if_neg he, add_zero, mul_comm (1/4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (pair_survival hs hd (by simp [he]))
      (mul_nonneg (hx i).1 (hx j).1)

theorem half_second {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : s.card = 2*m) :
    avg (powersetCard m s) (fun t => energy x t ^ 2) ≤
      (1/4) * (energy x s * energy x s) + (1/4) * energy x s := by
  have he (t : Finset ι) (ht : t ∈ powersetCard m s) :
      energy x t ^ 2 = ∑ i ∈ s, ∑ j ∈ s, entry x i t * entry x j t := by
    rw [sq, energy_expand x (mem_powersetCard.mp ht).1, sum_mul]
    simp only [mul_sum]
  rw [avg_congr he, avg_sum]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((1/4) * (x i * x j) +
          (if i = j then (1/4) * x i else 0)) := by
      apply sum_le_sum
      intro i hi
      rw [avg_sum]
      exact sum_le_sum fun j hj => entry_pair hx hs hi hj
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_ite_eq]
      rw [sum_ite_mem, inter_self, ← mul_sum, ← sum_mul]
      rfl

theorem half_variance {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : s.card = 2*m) :
    avg (powersetCard m s) (fun t => (energy x t - energy x s / 2)^2) ≤ energy x s / 4 := by
  have he (t : Finset ι) :
      (energy x t - energy x s / 2)^2 =
        energy x t ^ 2 - energy x s * energy x t + (energy x s / 2)^2 := by ring
  simp_rw [he]
  rw [avg_add, avg_sub, avg_mul, half_energy hs, avg_const (halves_nonempty hs)]
  linarith [half_second hx hs]

/-! ### Independent marks -/

def mass (p : ι → ℝ) (s d : Finset ι) : ℝ :=
  ∏ i ∈ s, if i ∈ d then p i else 1 - p i

def toss (p : ι → ℝ) (s : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  ∑ d ∈ s.powerset, mass p s d * f d

def cut (k : ℕ) (d : Finset ι) : ℝ := if k ≤ d.card then 1 else 0

def tail (p : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ := toss p s (cut k)

variable {p : ι → ℝ} {f g : Finset ι → ℝ}

theorem toss_congr (h : ∀ d ⊆ s, f d = g d) : toss p s f = toss p s g := by
  exact sum_congr rfl fun d hd => congrArg (mass p s d * ·) (h d (mem_powerset.mp hd))

theorem toss_mono (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (h : ∀ d ⊆ s, f d ≤ g d) :
    toss p s f ≤ toss p s g := by
  apply sum_le_sum
  intro d hd
  refine mul_le_mul_of_nonneg_left (h d (mem_powerset.mp hd)) (prod_nonneg fun i _ => ?_)
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

theorem toss_insert (p : ι → ℝ) (f : Finset ι → ℝ) {i : ι} (hi : i ∉ s) :
    toss p (insert i s) f =
      (1 - p i) * toss p s f + p i * toss p s (fun d => f (insert i d)) := by
  have ha (d : Finset ι) (hd : d ∈ s.powerset) : i ∉ d := fun h => hi (mem_powerset.mp hd h)
  have hb : Disjoint s.powerset (s.powerset.image (insert i)) := by
    apply disjoint_left.mpr
    intro d hd h
    obtain ⟨e, _, rfl⟩ := mem_image.mp h
    exact ha _ hd (mem_insert_self _ _)
  have hc : ∀ d ∈ s.powerset, ∀ e ∈ s.powerset, insert i d = insert i e → d = e := by
    intro d hd e he h
    simpa [ha d hd, ha e he] using congrArg (fun z : Finset ι => z.erase i) h
  unfold toss
  rw [powerset_insert, sum_union hb, sum_image hc, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro d hd
    simp only [mass, prod_insert hi, if_neg (ha d hd), mul_assoc]
  · apply sum_congr rfl
    intro d _
    have he : mass p s (insert i d) = mass p s d := by
      apply prod_congr rfl
      intro j hj
      simp [show j ≠ i by rintro rfl; exact hi hj]
    rw [show mass p (insert i s) (insert i d) = p i * mass p s (insert i d) by
          simp [mass, prod_insert hi], he, mul_assoc]

theorem toss_const (p : ι → ℝ) (s : Finset ι) (a : ℝ) :
    toss p s (fun _ => a) = a := by
  induction s using Finset.induction_on with
  | empty => simp [toss, mass]
  | @insert i s hi ih =>
    rw [toss_insert p _ hi, ih]
    ring

theorem toss_sum {β : Type*} (p : ι → ℝ) (s : Finset ι) (u : Finset β)
    (f : Finset ι → β → ℝ) :
    toss p s (fun d => ∑ i ∈ u, f d i) = ∑ i ∈ u, toss p s (fun d => f d i) := by
  unfold toss
  simp_rw [mul_sum]
  rw [sum_comm]

/-- Marginalizing unobserved marks leaves exactly the smaller product law. -/
theorem toss_restrict (p : ι → ℝ) (f : Finset ι → ℝ) (ht : t ⊆ s) :
    toss p s (fun d => f (d ∩ t)) = toss p t f := by
  induction s using Finset.induction_on generalizing t f with
  | empty =>
    have := Finset.subset_empty.mp ht
    subst t
    simp [toss]
  | @insert i s hi ih =>
    by_cases hit : i ∈ t
    · have hsub : t.erase i ⊆ s := by
        intro j hj
        exact (mem_insert.mp (ht (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
      have h1 : toss p s (fun d => f (d ∩ t)) = toss p (t.erase i) f := by
        rw [← ih f hsub]
        apply toss_congr
        intro d hd
        congr 1
        ext j
        simp only [mem_inter, mem_erase]
        exact ⟨fun h => ⟨h.1, fun e => hi (e ▸ hd h.1), h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
      have h2 : toss p s (fun d => f (insert i d ∩ t)) =
          toss p (t.erase i) (fun d => f (insert i d)) := by
        rw [← ih (fun d => f (insert i d)) hsub]
        apply toss_congr
        intro d _
        congr 1
        ext j
        by_cases h : j = i
        · subst j; simp [hit]
        · simp [h]
      have h3 := toss_insert p f (not_mem_erase i t)
      rw [insert_erase hit] at h3
      rw [toss_insert p _ hi, h1, h2, h3]
    · have hsub : t ⊆ s := fun j hj => (mem_insert.mp (ht hj)).resolve_left
        (fun e => hit (e ▸ hj))
      have he (d : Finset ι) : insert i d ∩ t = d ∩ t := by
        ext j
        by_cases h : j = i
        · subst j; simp [hit]
        · simp [h]
      rw [toss_insert p _ hi]
      simp_rw [he, ih f hsub]
      ring

theorem tail_range (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset ι) (k : ℕ) :
    0 ≤ tail p s k ∧ tail p s k ≤ 1 := by
  constructor
  · calc
      0 = toss p s (fun _ => 0) := (toss_const _ _ _).symm
      _ ≤ _ := toss_mono hp fun d _ => by unfold cut; split <;> norm_num
  · calc
      _ ≤ toss p s (fun _ => 1) := toss_mono hp fun d _ => by unfold cut; split <;> norm_num
      _ = 1 := toss_const _ _ _

theorem tail_anti (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset ι) {l : ℕ} (h : k ≤ l) :
    tail p s l ≤ tail p s k := by
  apply toss_mono hp
  intro d _
  unfold cut
  split_ifs <;> norm_num
  all_goals omega

theorem tail_subset (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ht : t ⊆ s) (k : ℕ) :
    tail p t k ≤ tail p s k := by
  unfold tail
  rw [← toss_restrict p (cut k) ht]
  apply toss_mono hp
  intro d _
  have : (d ∩ t).card ≤ d.card := card_le_card inter_subset_left
  unfold cut
  split_ifs <;> norm_num
  all_goals omega

theorem leave_one_out (p : ι → ℝ) (k : ℕ) {i : ι} (hi : i ∈ s) :
    toss p s (fun d => if i ∈ d then cut (k+1) d else 0) =
      p i * tail p (s.erase i) k := by
  have h1 : toss p (s.erase i) (fun d => if i ∈ d then cut (k+1) d else 0) =
      toss p (s.erase i) (fun _ => 0) :=
    toss_congr fun _ h => if_neg fun e => not_mem_erase i s (h e)
  have h2 : toss p (s.erase i) (fun d => if i ∈ insert i d then cut (k+1) (insert i d) else 0) =
      tail p (s.erase i) k := by
    apply toss_congr
    intro d hd
    have hn : i ∉ d := fun e => not_mem_erase i s (hd e)
    simp [cut, card_insert_of_not_mem hn]
  have he := toss_insert p (fun d => if i ∈ d then cut (k+1) d else 0) (not_mem_erase i s)
  rw [insert_erase hi, h1, h2, toss_const, mul_zero, zero_add] at he
  exact he

/-- Counting the marked indices on a tail event gives an exact first moment. -/
theorem truncated_count (p : ι → ℝ) (s : Finset ι) (k : ℕ) :
    toss p s (fun d => d.card * cut (k+1) d) = ∑ i ∈ s, p i * tail p (s.erase i) k := by
  have he (d : Finset ι) (hd : d ⊆ s) :
      (d.card : ℝ) * cut (k+1) d = ∑ i ∈ s, if i ∈ d then cut (k+1) d else 0 := by
    rw [sum_ite_mem, inter_eq_right.mpr hd, sum_const, nsmul_eq_mul]
  rw [toss_congr he, toss_sum]
  exact sum_congr rfl fun _ hi => leave_one_out p k hi

theorem tail_step (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset ι) (k : ℕ) :
    (k+1:ℝ) * tail p s (k+1) ≤ energy p s * tail p s k := by
  calc
    _ = toss p s (fun d => (k+1:ℝ) * cut (k+1) d) := by
      simp only [tail, toss, mul_sum, mul_left_comm]
    _ ≤ toss p s (fun d => d.card * cut (k+1) d) := by
      apply toss_mono hp
      intro d _
      unfold cut
      split
      · rename_i h
        simp only [mul_one]
        exact_mod_cast h
      · simp
    _ = _ := truncated_count p s k
    _ ≤ _ := by
      rw [energy, sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (tail_subset hp (erase_subset i s) k) (hp i).1

theorem tail_markov (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset ι) (k : ℕ) :
    (k:ℝ) * tail p s k ≤ energy p s := by
  have h0 : 0 ≤ energy p s := sum_nonneg fun i _ => (hp i).1
  cases k with
  | zero => simpa
  | succ l =>
    rw [Nat.cast_succ]
    exact (tail_step hp s l).trans (mul_le_of_le_one_right h0 (tail_range hp s l).2)

theorem tail_eighth (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hμ : 8 * energy p s ≤ k) :
    8 * tail p s (k+1) ≤ tail p s k := by
  have h0 := (tail_range hp s k).1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
  linarith only [tail_step hp s k, mul_le_mul_of_nonneg_right hμ h0, h0]

/-- At least one of two complementary halves contains k marks if there are 2k. -/
theorem half_cut (hs : s.card = 2*m) (hd : d ⊆ s) (k : ℕ) :
    cut (2*k) d ≤ 2 * avg (powersetCard m s) (fun t => cut k (d ∩ t)) := by
  let f := fun t => cut k (d ∩ t)
  have he : avg (powersetCard m s) (fun _ => cut (2*k) d) ≤
      avg (powersetCard m s) (fun t => f (s \ t) + f t) := by
    apply avg_mono
    intro t _
    have hid : d ∩ (s \ t) = d \ t := by
      ext i
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1,hd h.1,h.2⟩⟩
    have hc := card_sdiff_add_card_inter d t
    dsimp only [f, cut]
    rw [hid]
    split_ifs <;> norm_num
    all_goals omega
  rw [avg_const (halves_nonempty hs), avg_add, avg_compl hs] at he
  rw [two_mul (avg _ _)]
  exact he

theorem half_tail (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hs : s.card = 2*m) (k : ℕ) :
    tail p s (2*k) ≤ 2 * avg (powersetCard m s) (fun t => tail p t k) := by
  have he (t : Finset ι) (ht : t ∈ powersetCard m s) :
      tail p t k = ∑ d ∈ s.powerset, mass p s d * cut k (d ∩ t) :=
    (toss_restrict p (cut k) (mem_powersetCard.mp ht).1).symm
  rw [avg_congr he, avg_sum]
  calc
    _ ≤ toss p s (fun d => 2 * avg (powersetCard m s) (fun t => cut k (d ∩ t))) :=
      toss_mono hp fun _ hd => half_cut hs hd k
    _ = _ := by
      rw [toss, mul_sum]
      apply sum_congr rfl
      intro d _
      rw [avg_mul, mul_left_comm]

/-- The factor 31/64 loses too much for just one eighth-step at the midpoint.
Two steps are available even at the smallest positive multiple of four. -/
theorem reserve_comparison (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hs : s.card = 2*m) (hk : 0 < k) (hμ : 8 * energy p s ≤ ↑(2*k : ℕ))
    (r : Finset ι → ℝ)
    (hr : ∀ t ∈ powersetCard m s, (31/32) * tail p t k ≤ r t) :
    (31/64) * tail p s (2*k) ≤ avg (powersetCard m s) r ∧
    4 * tail p s (4*k) ≤ avg (powersetCard m s) r := by
  have ha := avg_mono hr
  rw [avg_mul] at ha
  have hb : (31/64) * tail p s (2*k) ≤ avg (powersetCard m s) r := by
    linarith only [ha, half_tail hp hs k]
  refine ⟨hb, le_trans ?_ hb⟩
  have hc := tail_eighth hp hμ
  have hd := tail_eighth (k := 2*k+1) hp (s := s) (by rw [Nat.cast_succ]; linarith)
  have he := tail_anti hp s (show 2*k+1+1 ≤ 4*k by omega)
  linarith only [hc, hd, he, (tail_range hp s (2*k)).1]

/-! ### Feasibility and projection of conditional masses -/

structure State where
  c : ℝ
  r : ℝ

def State.Valid (u : State) : Prop := 0 ≤ u.r ∧ |u.c| ≤ 1 - u.r

/-- Equation (8). The left argument is the projected state. -/
def Step (u v : State) : Prop :=
  0 ≤ v.r ∧ v.r ≤ u.r ∧ |v.c - u.c| ≤ u.r - v.r

variable {u v : State}

theorem State.Valid.r_le (hu : u.Valid) : u.r ≤ 1 := by
  linarith [hu.2, abs_nonneg u.c]

theorem Step.valid (hu : u.Valid) (h : Step u v) : v.Valid := by
  refine ⟨h.1, ?_⟩
  have he := abs_add (v.c - u.c) u.c
  rw [sub_add_cancel] at he
  linarith [hu.2, h.2.2]

/-- Unconditional masses assigned to +1 and -1 at this decision.
If the available mass is zero, feasibility forces both assignments to vanish. -/
theorem step_iff_spend :
    Step u v ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ v.r ∧
      a + b + v.r = u.r ∧ u.c + a - b = v.c := by
  constructor
  · rintro ⟨h, _, hd⟩
    obtain ⟨hl, hr⟩ := abs_le.mp hd
    refine ⟨(u.r - v.r + (v.c - u.c))/2, (u.r - v.r - (v.c - u.c))/2, ?_, ?_, h, ?_, ?_⟩
    all_goals linarith
  · rintro ⟨a, b, ha, hb, h, he, hc⟩
    exact ⟨h, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

def project (m : ℕ) (s : Finset ι) (F : Finset ι → State) : State :=
  ⟨avg (powersetCard m s) (fun t => (F t).c), avg (powersetCard m s) (fun t => (F t).r)⟩

variable {F : Finset ι → State}

theorem project_valid (hs : s.card = 2*m)
    (hv : ∀ t ∈ powersetCard m s, (F t).Valid) : (project m s F).Valid := by
  have h0 := avg_mono (fun t ht => (hv t ht).1)
  have h1 := abs_avg_le (fun t ht => (hv t ht).2)
  rw [avg_const (halves_nonempty hs)] at h0
  rw [avg_sub, avg_const (halves_nonempty hs)] at h1
  exact ⟨h0,h1⟩

theorem project_gap {A : Finset ι → ℝ}
    (hid : avg (powersetCard m s) A = A s)
    (hg : ∀ t ∈ powersetCard m s, |A t - (F t).c| ≤ (1/4) * (F t).r) :
    |A s - (project m s F).c| ≤ (1/4) * (project m s F).r := by
  have h := abs_avg_le hg
  rw [avg_sub, avg_mul, hid] at h
  exact h

/-! ### A single-step second-moment proof for high energy

Write D for the probability already spent. At high energy we maintain
E D ≤ 4 (j - 1). For a half of energy y, the expansion around μ = E/2
uses the previous bound on y D only when y > μ/2. Below that point the
squared deviation alone pays for the entire possible deficit.
-/

theorem deficit_quadratic {y μ a D : ℝ} (ha : 0 ≤ a)
    (hy : y ≤ 2*μ) (hd : D ≤ 1) (h : μ/2 < y → y * D ≤ a) :
    μ^2 * D ≤ a * (2*μ-y) + 4 * (y-μ)^2 := by
  have hsq : (y-μ)^2 * D ≤ (y-μ)^2 := mul_le_of_le_one_right (sq_nonneg _) hd
  have hpos : 0 ≤ 2*μ-y := by linarith
  by_cases hl : μ/2 < y
  · have he := mul_le_mul_of_nonneg_right (h hl) hpos
    linarith only [he, hsq, sq_nonneg (y-μ)]
  · have h1 := mul_le_of_le_one_right (sq_nonneg μ) hd
    have h2 := mul_nonneg (show 0 ≤ μ-2*y by linarith) (show 0 ≤ 3*μ-2*y by linarith)
    linarith only [h1, h2, mul_nonneg ha hpos]

theorem project_deficit {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : s.card = 2*m) (hE : 0 < energy x s)
    (hv : ∀ t ∈ powersetCard m s, (F t).Valid) {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ t ∈ powersetCard m s, energy x s / 4 < energy x t →
      energy x t * (1 - (F t).r) ≤ a) :
    energy x s * (1 - (project m s F).r) ≤ 2*a + 4 := by
  let μ := energy x s / 2
  have he (t : Finset ι) (ht : t ∈ powersetCard m s) :
      μ^2 * (1 - (F t).r) ≤
        a * (2*μ - energy x t) + 4 * (energy x t - μ)^2 := by
    apply deficit_quadratic ha
    · have := energy_mono (fun i => (hx i).1) (mem_powersetCard.mp ht).1
      dsimp only [μ]; linarith
    · exact sub_le_self _ (hv t ht).1
    · exact fun h => hd t ht (by dsimp only [μ] at h; linarith)
  have hh := avg_mono he
  rw [avg_mul, avg_sub, avg_const (halves_nonempty hs), avg_add,
      avg_mul, avg_sub, avg_const (halves_nonempty hs), half_energy hs, avg_mul] at hh
  change energy x s * (1 - avg (powersetCard m s) (fun t => (F t).r)) ≤ _
  apply le_of_mul_le_mul_left _ hE
  dsimp only [μ] at hh
  linarith only [hh, half_variance hx hs]

def index (b : ℕ) : ℝ := (2:ℝ)^b
def level (b : ℕ) : ℝ := 256 * (index b)^2
def budget (b : ℕ) : ℝ := 4 * (index b - 1)
def threshold (b : ℕ) : ℕ := 2048 * (2^b)^2

theorem index_ge_one (b : ℕ) : 1 ≤ index b := by
  induction b with
  | zero => simp [index]
  | succ b ih => unfold index at *; rw [pow_succ]; linarith

theorem level_pos (b : ℕ) : 0 < level b := by unfold level index; positivity

theorem budget_nonneg (b : ℕ) : 0 ≤ budget b := by
  unfold budget
  linarith [index_ge_one b]

theorem level_next (b : ℕ) : level (b+1) = 4 * level b := by
  unfold level index
  rw [pow_succ]
  ring

theorem budget_next (b : ℕ) : budget (b+1) = 2 * budget b + 4 := by
  unfold budget index
  rw [pow_succ]
  ring

theorem threshold_next (b : ℕ) : threshold (b+1) = 4 * threshold b := by
  unfold threshold
  rw [pow_succ]
  ring

theorem threshold_cast (b : ℕ) : (threshold b : ℝ) = 8 * level b := by
  unfold threshold level index
  push_cast
  ring

theorem threshold_pos (b : ℕ) : 0 < threshold b := by unfold threshold; positivity

theorem high_pending {E : ℝ} {b : ℕ} (he : level b < E)
    (hd : E * (1 - u.r) ≤ budget b) : 31/32 ≤ u.r := by
  have hE := (level_pos b).trans he
  have hb : 32 * budget b ≤ level b := by
    unfold budget level
    nlinarith [sq_nonneg (index b - 1/4)]
  apply le_of_mul_le_mul_left _ hE
  linarith

/-! ### Compatibility of the stage rules -/

def prob (x : ι → ℝ) (i : ι) := x i / 2

def reserve (x : ι → ℝ) (b : ℕ) (s : Finset ι) : ℝ :=
  tail (prob x) s (threshold b)

def start : State := ⟨0, 1⟩

def issue (a r : ℝ) : State := ⟨(1-r)*a, r⟩

def update (x : ι → ℝ) (A : Finset ι → ℝ) (b : ℕ) (s : Finset ι) (u : State) : State :=
  if energy x s ≤ level b then issue (A s) (reserve x b s) else u

theorem prob_range {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : ι) :
    0 ≤ prob x i ∧ prob x i ≤ 1 := by
  unfold prob
  constructor <;> linarith [(hx i).1, (hx i).2]

theorem mean_marks (x : ι → ℝ) (s : Finset ι) : energy (prob x) s = energy x s / 2 := by
  simp only [energy, prob, sum_div]

variable {x : ι → ℝ} {A : Finset ι → ℝ} {b : ℕ}

theorem reserve_range (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (b : ℕ) (s : Finset ι) :
    0 ≤ reserve x b s ∧ reserve x b s ≤ 1 :=
  tail_range (prob_range hx) s _

theorem low_markov (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (he : energy x s ≤ level b) :
    reserve x b s ≤ 1/16 := by
  have h := tail_markov (prob_range hx) s (threshold b)
  rw [mean_marks, threshold_cast] at h
  unfold reserve
  apply le_of_mul_le_mul_left _ (level_pos b)
  linarith only [h, he]

/-- The reserve here is the low-energy target even at the last stage,
where it bounds the truncation error instead of being kept. -/
structure Ready (x : ι → ℝ) (A : Finset ι → ℝ) (b : ℕ) (s : Finset ι) (u : State) : Prop where
  valid : u.Valid
  high : level b < energy x s → energy x s * (1 - u.r) ≤ budget b
  low : energy x s ≤ level b →
    |A s - u.c| ≤ (1/4) * u.r ∧ 4 * reserve x b s ≤ u.r

theorem ready_start (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (ha : energy x s ≤ 4 * level 0 → |A s| ≤ 1/10) :
    Ready x A 0 s start := by
  constructor
  · norm_num [State.Valid, start]
  · intro _
    simp only [start, sub_self, mul_zero]
    exact budget_nonneg _
  · intro he
    have h := ha (by linarith [level_pos 0])
    simp only [start, sub_zero]
    constructor <;> linarith [low_markov hx he]

theorem issue_gap {a r : ℝ} (ha : |a| ≤ 1/10) (hr : 0 ≤ r) :
    |(issue a r).c - a| ≤ r / 10 := by
  have he : (issue a r).c - a = -(r*a) := by simp only [issue]; ring
  rw [he, abs_neg, abs_mul, abs_of_nonneg hr]
  linarith only [mul_le_mul_of_nonneg_left ha hr]

theorem low_step {a r : ℝ} (ha : |a| ≤ 1/10) (hr : 0 ≤ r)
    (hg : |a - u.c| ≤ (1/4) * u.r) (hb : 4 * r ≤ u.r) :
    Step u (issue a r) := by
  have h := abs_add ((issue a r).c - a) (a - u.c)
  rw [sub_add_sub_cancel] at h
  refine ⟨hr, show r ≤ u.r by linarith, ?_⟩
  change _ ≤ u.r - r
  linarith only [issue_gap ha hr, hg, hb, hr, h]

theorem update_step (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hu : Ready x A b s u) (ha : energy x s ≤ 4 * level b → |A s| ≤ 1/10) :
    Step u (update x A b s u) := by
  unfold update
  split
  · rename_i he
    exact low_step (ha (by linarith [level_pos b])) (reserve_range hx b s).1
      (hu.low he).1 (hu.low he).2
  · exact ⟨hu.valid.1, le_rfl, by simp⟩

theorem last_step {a : ℝ} (hu : Ready x A b s u) (ha : |a| ≤ 1/10)
    (herr : energy x s ≤ level b → |a - A s| ≤ reserve x b s) :
    Step u ⟨a,0⟩ := by
  have h0 := hu.valid.1
  refine ⟨le_rfl, h0, ?_⟩
  change |a - u.c| ≤ u.r - 0
  by_cases he : energy x s ≤ level b
  · obtain ⟨hg, hb⟩ := hu.low he
    have ht := abs_add (a - A s) (A s - u.c)
    rw [sub_add_sub_cancel] at ht
    linarith only [hg, hb, ht, herr he, h0]
  · have hh := high_pending (lt_of_not_ge he) (hu.high (lt_of_not_ge he))
    linarith only [ha, hu.valid.2, hh, abs_sub a u.c]

theorem update_gap (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hu : Ready x A b s u) (ha : |A s| ≤ 1/10) :
    |A s - (update x A b s u).c| ≤ (1/4) * (update x A b s u).r := by
  unfold update
  split
  · rw [abs_sub_comm]
    have hr := (reserve_range hx b s).1
    have hg := issue_gap ha hr
    change _ ≤ (1/4) * reserve x b s
    linarith only [hg, hr]
  · rename_i he
    have hh := high_pending (lt_of_not_ge he) (hu.high (lt_of_not_ge he))
    linarith only [abs_sub (A s) u.c, ha, hu.valid.2, hh]

theorem update_reserve (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hu : Ready x A b s u) :
    (31/32) * reserve x b s ≤ (update x A b s u).r := by
  obtain ⟨h0, h1⟩ := reserve_range hx b s
  unfold update
  split
  · change _ ≤ reserve x b s
    linarith
  · rename_i he
    have hh := high_pending (lt_of_not_ge he) (hu.high (lt_of_not_ge he))
    linarith

theorem ready_next (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hs : s.card = 2*m)
    (hid : avg (powersetCard m s) A = A s)
    (ha : ∀ t ∈ powersetCard m s, energy x t ≤ 4 * level b → |A t| ≤ 1/10)
    (hu : ∀ t ∈ powersetCard m s, Ready x A b t (F t)) :
    Ready x A (b+1) s (project m s (fun t => update x A b t (F t))) := by
  have hv : ∀ t ∈ powersetCard m s, (update x A b t (F t)).Valid :=
    fun t ht => (update_step hx (hu t ht) (ha t ht)).valid (hu t ht).valid
  constructor
  · exact project_valid hs hv
  · intro he
    rw [budget_next]
    apply project_deficit hx hs ((level_pos _).trans he) hv (budget_nonneg b)
    intro t ht het
    rw [level_next] at he
    have h : level b < energy x t := by linarith
    rw [update, if_neg (not_le.mpr h)]
    exact (hu t ht).high h
  · intro he
    rw [level_next] at he
    constructor
    · apply project_gap hid
      intro t ht
      exact update_gap hx (hu t ht) (ha t ht
        ((energy_mono (fun i => (hx i).1) (mem_powersetCard.mp ht).1).trans he))
    · have hμ : 8 * energy (prob x) s ≤ ↑(2 * threshold b : ℕ) := by
        rw [mean_marks, Nat.cast_mul, threshold_cast]
        push_cast
        linarith
      rw [reserve, threshold_next]
      exact (reserve_comparison (prob_range hx) hs (threshold_pos b) hμ
        (fun t => (update x A b t (F t)).r)
        (fun t ht => update_reserve hx (hu t ht))).2

/-! ### Dyadic tables with a fixed kernel

The initial size is q (128 n in the manuscript). Each projection uses
exactly the preceding size. Only the last state's signed target is external.
-/

def size (q b : ℕ) := q * 2^b

def prior (q : ℕ) (x : ι → ℝ) (A : Finset ι → ℝ) : ℕ → Finset ι → State
  | 0, _ => start
  | b+1, s => project (size q b) s (fun t => update x A b t (prior q x A b t))

variable {q h : ℕ} {w : Finset ι → ℝ}

theorem size_next (q b : ℕ) : size q (b+1) = 2 * size q b := by
  unfold size
  rw [pow_succ]
  ring

theorem size_ge (q b : ℕ) : q ≤ size q b := by
  induction b with
  | zero => simp [size]
  | succ b ih => rw [size_next]; omega

/-- The analytic input on the ordinary statistic is restricted to actual
stage sizes up to the given horizon and energies at most four times the level. -/
def Small (q : ℕ) (x : ι → ℝ) (A : Finset ι → ℝ) (B : ℕ) : Prop :=
  ∀ b ≤ B, ∀ s : Finset ι, s.card = size q b → energy x s ≤ 4 * level b → |A s| ≤ 1/10

theorem prior_ready (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hh : h ≤ q)
    (ha : Small q x (stat w h) b) (hs : s.card = size q b) :
    Ready x (stat w h) b s (prior q x (stat w h) b s) := by
  induction b generalizing s with
  | zero => exact ready_start hx (ha 0 le_rfl s hs)
  | succ b ih =>
    rw [prior]
    rw [size_next] at hs
    have hsub : Small q x (stat w h) b :=
      fun c hc => ha c (Nat.le_succ_of_le hc)
    apply ready_next hx hs
    · exact stat_project (by omega) (hh.trans (size_ge _ _)) w
    · exact fun t ht => hsub b le_rfl t (mem_powersetCard.mp ht).2
    · exact fun t ht => ih hsub (mem_powersetCard.mp ht).2

/-- Equation (8) at each preterminal sample, including the high-energy hold. -/
theorem ordinary_compatible (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hh : h ≤ q)
    (ha : Small q x (stat w h) b) (hs : s.card = size q b) :
    let u := prior q x (stat w h) b s
    Step u (update x (stat w h) b s u) :=
  update_step hx (prior_ready hx hh ha hs) (ha b le_rfl s hs)

/-- Equation (8) at the terminal sample. The true tail-sensitive truncation
bound is explicit. A power bound in the energy would not suffice here. -/
theorem terminal_compatible (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hh : h ≤ q)
    (ha : Small q x (stat w h) b) (hs : s.card = size q b)
    {a : ℝ} (hb : |a| ≤ 1/10)
    (herr : energy x s ≤ level b → |a - stat w h s| ≤ reserve x b s) :
    Step (prior q x (stat w h) b s) ⟨a,0⟩ :=
  last_step (prior_ready hx hh ha hs) hb herr

/-! ### Truncation by a common mask

For monomial D, the marks in (6) live on the complement of D.
Use a single product law on all indices and set the marked coordinates
to zero. Each surviving coordinate is divided by its survival probability.
This converts the low-energy estimate on a real polynomial into the
tail-sensitive error needed by the last step.
-/

def mask (p z : ι → ℝ) (d : Finset ι) (i : ι) : ℝ :=
  if i ∈ d then 0 else z i / (1 - p i)

def monomial (c : Finset ι → ℝ) (z : ι → ℝ) (d : Finset ι) : ℝ :=
  c d * ∏ i ∈ d, z i

def marked (p : ι → ℝ) (w : Finset ι → ℝ) (h : ℕ) (s : Finset ι)
    (f : Finset ι → ℝ) : ℝ :=
  stat (fun D => toss p (s \ D) f * w D) h s

def keep (H : ℕ) (d : Finset ι) : ℝ := if d.card ≤ H then 1 else 0

theorem toss_mul (p : ι → ℝ) (s : Finset ι) (a : ℝ) (f : Finset ι → ℝ) :
    toss p s (fun d => a * f d) = a * toss p s f := by
  simp only [toss, mul_sum, mul_left_comm]

theorem toss_avg {α : Type*} (p : ι → ℝ) (s : Finset ι) (u : Finset α)
    (F : Finset ι → α → ℝ) :
    toss p s (fun d => avg u (F d)) = avg u (fun i => toss p s (fun d => F d i)) := by
  unfold avg
  simp_rw [div_eq_inv_mul, toss_mul, toss_sum]

theorem toss_abs_le (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hh : ∀ d ⊆ s, |f d| ≤ g d) :
    |toss p s f| ≤ toss p s g := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  have hm : 0 ≤ mass p s d := by
    apply prod_nonneg
    intro i _
    split
    · exact (hp i).1
    · exact sub_nonneg.mpr (hp i).2
  rw [abs_mul, abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left (hh d (mem_powerset.mp hd)) hm

theorem mask_product (hp : ∀ i, p i < 1) (z : ι → ℝ) (f : Finset ι → ℝ)
    {D : Finset ι} (hD : D ⊆ s) :
    toss p s (fun d => f d * ∏ i ∈ D, mask p z d i) =
      (∏ i ∈ D, z i) * toss p (s \ D) f := by
  induction D using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i D hi ih =>
    obtain ⟨his, hDs⟩ := Finset.insert_subset_iff.mp hD
    have hd : D ⊆ s.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨by rintro rfl; exact hi hj, hDs hj⟩
    have he : s.erase i \ D = s \ insert i D := by
      ext j
      simp [and_assoc, and_left_comm]
    have h0 : 1 - p i ≠ 0 := (sub_pos.mpr (hp i)).ne'
    have h1 : (1 - p i) * toss p (s.erase i) (fun d => f d * ∏ j ∈ insert i D, mask p z d j) =
        z i * toss p (s.erase i) (fun d => f d * ∏ j ∈ D, mask p z d j) := by
      rw [← toss_mul, ← toss_mul]
      apply toss_congr
      intro d h
      have hni : i ∉ d := fun e => not_mem_erase i s (h e)
      rw [prod_insert hi, show mask p z d i = z i / (1 - p i) from if_neg hni]
      rw [mul_left_comm (1 - p i), ← mul_assoc (1 - p i), mul_div_cancel₀ _ h0, mul_left_comm]
    have h2 : toss p (s.erase i)
        (fun d => f (insert i d) * ∏ j ∈ insert i D, mask p z (insert i d) j) = 0 := by
      rw [← toss_const p (s.erase i) 0]
      exact toss_congr fun d _ => by simp [prod_insert hi, mask]
    have h3 := toss_insert p (fun d => f d * ∏ j ∈ insert i D, mask p z d j) (not_mem_erase i s)
    rw [insert_erase his, h1, h2, ih hd, he, mul_zero, add_zero] at h3
    rw [h3, prod_insert hi, mul_assoc]

theorem mask_identity (hp : ∀ i, p i < 1) (z : ι → ℝ) (c : Finset ι → ℝ)
    (h : ℕ) (s : Finset ι) (f : Finset ι → ℝ) :
    toss p s (fun d => f d * stat (monomial c (mask p z d)) h s) =
      marked p (monomial c z) h s f := by
  unfold marked stat
  simp_rw [mul_sum, toss_sum]
  apply sum_congr rfl
  intro k _
  simp_rw [← avg_mul, toss_avg]
  apply avg_congr
  intro D hD
  simp only [monomial]
  have he (d : Finset ι) : f d * (c D * ∏ i ∈ D, mask p z d i) =
      c D * (f d * ∏ i ∈ D, mask p z d i) := mul_left_comm _ _ _
  simp_rw [he, toss_mul, mask_product hp z f (mem_powersetCard.mp hD).1]
  ring

theorem marked_partition (p : ι → ℝ) (w : Finset ι → ℝ) (h H : ℕ) (s : Finset ι) :
    marked p w h s (keep H) + marked p w h s (cut (H+1)) = stat w h s := by
  have he (t : Finset ι) : toss p t (keep H) + toss p t (cut (H+1)) = 1 := by
    rw [← toss_const p t 1]
    unfold toss
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    by_cases ht : d.card ≤ H
    · simp [keep, cut, ht, show ¬H+1 ≤ d.card by omega]
    · simp [keep, cut, ht, show H+1 ≤ d.card by omega]
  unfold marked stat
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [← avg_add]
  apply avg_congr
  intro D _
  rw [← add_mul, he, one_mul]

theorem truncation_identity (hp : ∀ i, p i < 1) (z : ι → ℝ) (c : Finset ι → ℝ)
    (h H : ℕ) (s : Finset ι) :
    stat (monomial c z) h s - marked p (monomial c z) h s (keep H) =
      toss p s (fun d => cut (H+1) d * stat (monomial c (mask p z d)) h s) := by
  rw [mask_identity hp]
  linarith only [marked_partition p (monomial c z) h H s]

def square (z : ι → ℝ) (i : ι) : ℝ := z i ^ 2

variable {z : ι → ℝ} {c : Finset ι → ℝ}

theorem square_range (hz : ∀ i, z i ^ 2 ≤ 1) (i : ι) :
    0 ≤ square z i ∧ square z i ≤ 1 := ⟨sq_nonneg _, hz i⟩

theorem prob_lt (hz : ∀ i, z i ^ 2 ≤ 1) (i : ι) : prob (square z) i < 1 := by
  unfold prob square
  linarith [hz i]

theorem mask_energy (hz : ∀ i, z i ^ 2 ≤ 1) (s d : Finset ι) :
    energy (square (mask (prob (square z)) z d)) s ≤ 4 * energy (square z) s := by
  rw [energy, energy, mul_sum]
  apply sum_le_sum
  intro i _
  have h : 1/2 ≤ 1 - prob (square z) i := by unfold prob square; linarith [hz i]
  change mask (prob (square z)) z d i ^ 2 ≤ 4 * z i ^ 2
  rw [mask]
  split
  · simp; positivity
  · have hpos : 0 < 1 - prob (square z) i := by linarith
    rw [div_pow, div_le_iff (pow_pos hpos 2)]
    have h1 : 1 ≤ 4 * (1 - prob (square z) i)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (z i))]

/-- Uniform bound for the same polynomial on a real Euclidean ball.
The masked inputs can have coordinates outside the original unit interval. -/
def BallBound (c : Finset ι → ℝ) (h b : ℕ) (s : Finset ι) : Prop :=
  ∀ y : ι → ℝ, energy (square y) s ≤ 4 * level b → |stat (monomial c y) h s| ≤ 1/10

def truncated (z : ι → ℝ) (c : Finset ι → ℝ) (h b : ℕ) (s : Finset ι) : ℝ :=
  marked (prob (square z)) (monomial c z) h s (keep (threshold b))

theorem low_truncation (hz : ∀ i, z i ^ 2 ≤ 1) (ha : BallBound c h b s)
    (he : energy (square z) s ≤ level b) :
    |truncated z c h b s| ≤ 1/10 ∧
    |truncated z c h b s - stat (monomial c z) h s| ≤
      (1/10) * tail (prob (square z)) s (threshold b + 1) := by
  have hp := prob_range (square_range hz)
  have hm (d : Finset ι) :
      |stat (monomial c (mask (prob (square z)) z d)) h s| ≤ 1/10 :=
    ha _ ((mask_energy hz s d).trans (by linarith))
  unfold truncated
  constructor
  · rw [← mask_identity (prob_lt hz)]
    calc
      _ ≤ toss (prob (square z)) s (fun _ => 1/10) := by
        apply toss_abs_le hp
        intro d _
        unfold keep
        split
        · rw [one_mul]; exact hm d
        · norm_num
      _ = _ := toss_const _ _ _
  · rw [abs_sub_comm, truncation_identity (prob_lt hz), tail, ← toss_mul]
    apply toss_abs_le hp
    intro d _
    unfold cut
    split
    · rw [one_mul, mul_one]; exact hm d
    · simp

theorem tail_zero (p : ι → ℝ) (hk : s.card < k) : tail p s k = 0 := by
  rw [tail, ← toss_const p s 0]
  apply toss_congr
  exact fun d hd => if_neg (not_le.mpr ((card_le_card hd).trans_lt hk))

theorem marked_exact (p : ι → ℝ) (w : Finset ι → ℝ) (h : ℕ) (hk : s.card ≤ k) :
    marked p w h s (keep k) = stat w h s := by
  have he (D : Finset ι) : toss p (s \ D) (keep k) = 1 := by
    rw [← toss_const p (s \ D) 1]
    apply toss_congr
    exact fun _ hd => if_pos ((card_le_card (Subset.trans hd sdiff_subset)).trans hk)
  simp [marked, he]

/-- When there are fewer indices than the cutoff, the right hand side
of (7) may be positive despite an identically zero reserve. -/
theorem power_gap (p : ι → ℝ) (hk : s.card < k) {E L : ℝ} (he : 0 < E) (hl : 0 < L) :
    tail p s k < (E / (4 * L)) ^ k := by
  rw [tail_zero p hk]
  positivity

theorem masked_unit (i : ι) :
    mask (prob (square (fun _ : ι => 1))) (fun _ => 1) ∅ i = 2 := by
  norm_num [mask, prob, square]

/-- Joint statement for every intermediate decision and the actual marked
terminal statistic. The only analytic inputs are the real-ball estimate
at the sampled sizes and the high-energy bound for the marked statistic. -/
theorem profile_compatible (hz : ∀ i, z i ^ 2 ≤ 1) (hh : h ≤ q)
    (ha : ∀ j ≤ b, ∀ t : Finset ι, t.card = size q j → BallBound c h j t)
    (hb : ∀ t : Finset ι, t.card = size q b → level b < energy (square z) t →
      |truncated z c h b t| ≤ 1/10) :
    let A := stat (monomial c z) h
    let U := prior q (square z) A
    (∀ j < b, ∀ t : Finset ι, t.card = size q j →
      Step (U j t) (update (square z) A j t (U j t))) ∧
    (∀ t : Finset ι, t.card = size q b →
      Step (U b t) ⟨truncated z c h b t, 0⟩) := by
  have hx := square_range hz
  have hsma : Small q (square z) (stat (monomial c z) h) b :=
    fun j hj t ht => ha j hj t ht z
  constructor
  · intro j hj t ht
    have hsmaj : Small q (square z) (stat (monomial c z) h) j :=
      fun i hi => hsma i (hi.trans hj.le)
    exact ordinary_compatible hx hh hsmaj ht
  · intro t ht
    apply terminal_compatible hx hh hsma ht
    · by_cases he : energy (square z) t ≤ level b
      · exact (low_truncation hz (ha b le_rfl t ht) he).1
      · exact hb t ht (lt_of_not_ge he)
    · intro he
      have hp := prob_range hx
      have h1 := (low_truncation hz (ha b le_rfl t ht) he).2
      have h2 := tail_anti hp t (Nat.le_succ (threshold b))
      have h3 := (tail_range hp t (threshold b)).1
      unfold reserve
      linarith only [h1, h2, h3]

/-! ### Sampling interpretation

Exposing a random order backwards removes one uniformly chosen index
at a time. Averaging the remaining set gives the projection used above.
The same pair of action probabilities can be applied on every pending
history contributing to a projected state.
-/

def removeUniform (n : ℕ) (s : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  match n with
  | 0 => f s
  | l+1 => avg s (fun i => removeUniform l (s.erase i) f)

theorem avg_erase (hs : s.card = k+1) (f : Finset ι → ℝ) :
    avg s (fun i => f (s.erase i)) = avg (powersetCard k s) f := by
  have hc : (powersetCard k s).card = s.card := by
    rw [card_powersetCard, hs, ← Nat.choose_symm (Nat.le_succ k), show k.succ - k = 1 by omega,
      Nat.choose_one_right]
  unfold avg
  rw [hc]
  congr 1
  apply sum_bij (fun i _ => s.erase i)
  · exact fun i hi => mem_powersetCard.mpr ⟨erase_subset i s, by rw [card_erase_of_mem hi]; omega⟩
  · intro i hi j _ hij
    by_contra hn
    have h : i ∈ s.erase j := mem_erase.mpr ⟨hn, hi⟩
    rw [← hij] at h
    exact not_mem_erase i s h
  · intro t ht
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
    have hc1 : (s \ t).card = 1 := by rw [card_sdiff hsub]; omega
    obtain ⟨i, hi⟩ := card_eq_one.mp hc1
    have his : i ∈ s := (mem_sdiff.mp (show i ∈ s \ t by simp [hi])).1
    refine ⟨i, his, ?_⟩
    have he := Finset.sdiff_sdiff_eq_self hsub
    rw [hi] at he
    exact Eq.trans (by ext j; simp [and_comm] : s.erase i = s \ {i}) he
  · exact fun _ _ => rfl

theorem uniform_remaining {n : ℕ} (hs : s.card = k+n) (f : Finset ι → ℝ) :
    removeUniform n s f = avg (powersetCard k s) f := by
  induction n generalizing s with
  | zero =>
    rw [Nat.add_zero] at hs
    rw [removeUniform, ← hs, powersetCard_self]
    simp [avg]
  | succ n ih =>
    rw [removeUniform]
    have he (i : ι) (hi : i ∈ s) : removeUniform n (s.erase i) f =
        avg (powersetCard k (s.erase i)) f := ih (by rw [card_erase_of_mem hi]; omega)
    rw [avg_congr he, avg_erase (show s.card = k+n+1 by omega)
      (fun t => avg (powersetCard k t) f)]
    exact avg_degree (by omega) (by omega) f

/-- Conditional probabilities of answering +1 or -1 on a pending path. -/
structure Action where
  plus : ℝ
  minus : ℝ
  hp : 0 ≤ plus
  hm : 0 ≤ minus
  total : plus + minus ≤ 1

def act (a : Action) (u : State) : State :=
  ⟨u.c + (a.plus - a.minus) * u.r, (1 - (a.plus + a.minus)) * u.r⟩

theorem State.equal (hc : u.c = v.c) (hr : u.r = v.r) : u = v := by
  cases u; cases v
  simp_all

theorem step_action (h : Step u v) : ∃ a : Action, act a u = v := by
  obtain ⟨p, n, hp, hn, hr, he, hc⟩ := step_iff_spend.mp h
  by_cases hu : u.r = 0
  · refine ⟨⟨0, 0, le_rfl, le_rfl, by norm_num⟩, ?_⟩
    have h0 : u.c = v.c := by linarith
    have h1 : v.r = 0 := by linarith
    apply State.equal
    · simp [act, h0]
    · simp [act, hu, h1]
  · have hu' : 0 < u.r := lt_of_le_of_ne (by linarith) (Ne.symm hu)
    have ht : p / u.r + n / u.r ≤ 1 := by
      rw [← add_div, div_le_iff hu']; linarith
    refine ⟨⟨p/u.r, n/u.r, div_nonneg hp hu'.le, div_nonneg hn hu'.le, ht⟩, ?_⟩
    have h0 : u.c + (p/u.r - n/u.r) * u.r = v.c := by
      rw [sub_mul, div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu]
      linarith
    have h1 : (1 - (p/u.r + n/u.r)) * u.r = v.r := by
      rw [sub_mul, add_mul, div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu]
      linarith
    exact State.equal h0 h1

theorem act_project (m : ℕ) (s : Finset ι) (F : Finset ι → State) (a : Action) :
    project m s (fun t => act a (F t)) = act a (project m s F) := by
  simp only [project, act, avg_add, avg_mul]

theorem realize_projected (h : Step (project m s F) v) :
    ∃ a : Action, project m s (fun t => act a (F t)) = v := by
  obtain ⟨a, ha⟩ := step_action h
  exact ⟨a, (act_project m s F a).trans ha⟩

/-! ### Translation to falling factorials in (4) and (6) -/

def coefficient (a : ℕ → ℝ) (D : Finset ι) : ℝ := a D.card / D.card.factorial

theorem falling_sum (a : ℕ → ℝ) (w : Finset ι → ℝ) (h : ℕ) (s : Finset ι) :
    stat (fun D => coefficient a D * w D) h s =
    ∑ k ∈ range (h+1), (∑ D ∈ powersetCard k s, a k * w D) / s.card.descFactorial k := by
  apply sum_congr rfl
  intro k _
  rw [avg, card_powersetCard, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    ← div_div, sum_div _ _ (↑k.factorial : ℝ)]
  congr 1
  apply sum_congr rfl
  intro D hd
  rw [coefficient, (mem_powersetCard.mp hd).2, div_mul_eq_mul_div]

theorem ordinary_formula (a : ℕ → ℝ) (z : ι → ℝ) (h : ℕ) (s : Finset ι) :
    stat (monomial (coefficient a) z) h s =
    ∑ k ∈ range (h+1), (∑ D ∈ powersetCard k s, a k * ∏ i ∈ D, z i) /
      s.card.descFactorial k :=
  falling_sum a (fun D => ∏ i ∈ D, z i) h s

theorem marked_formula (a : ℕ → ℝ) (z : ι → ℝ) (h b : ℕ) (s : Finset ι) :
    truncated z (coefficient a) h b s =
    ∑ k ∈ range (h+1), (∑ D ∈ powersetCard k s,
      a k * ((∏ i ∈ D, z i) * toss (prob (square z)) (s \ D) (keep (threshold b)))) /
      s.card.descFactorial k := by
  rw [← falling_sum]
  unfold truncated marked
  congr 1
  funext D
  unfold monomial
  ring

theorem tail_zero_support {u : Finset ι} (hp : ∀ i ∈ s, i ∉ u → p i = 0) (hk : u.card < k) :
    tail p s k = 0 := by
  apply sum_eq_zero
  intro d hd
  by_cases h : k ≤ d.card
  · have hn : ¬d ⊆ u := fun hdu => (not_le.mpr hk) (h.trans (card_le_card hdu))
    obtain ⟨i, hi, hu⟩ := Finset.not_subset.mp hn
    have his := mem_powerset.mp hd hi
    have hm : mass p s d = 0 :=
      Finset.prod_eq_zero his (by simp [hi, hp i his hu])
    rw [hm, zero_mul]
  · simp [cut, h]

/-- This obstruction also occurs for cutoffs far below the sample size.
With a single nonzero squared score the energy is low, the reserve is zero
and the power in (7) is strictly positive. -/
theorem sparse_power_gap {i : ι} (hi : i ∈ s) (b : ℕ) :
    let x : ι → ℝ := fun j => if j = i then 1 else 0
    energy x s ≤ level b ∧ reserve x b s = 0 ∧
      0 < (energy x s / (4 * level b)) ^ threshold b := by
  intro x
  have he : energy x s = 1 := by simp [energy, x, hi]
  have hk : 1 < threshold b := by
    unfold threshold
    have h : 0 < ((2:ℕ)^b)^2 := by positivity
    omega
  have hl := level_pos b
  refine ⟨?_, ?_, ?_⟩
  · rw [he, level]
    nlinarith [index_ge_one b]
  · apply tail_zero_support (u := {i}) _ (by simpa using hk)
    intro j _ hj
    simp only [mem_singleton] at hj
    simp [prob, x, hj]
  · rw [he]
    positivity

/-! ### The coefficient interpretation of the outside marks in (6) -/

def histogram (p : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  toss p s (fun d => if d.card = k then 1 else 0)

theorem histogram_sum (p : ι → ℝ) (s : Finset ι) (H : ℕ) (v : ℝ) :
    (∑ k ∈ range (H+1), v^k * histogram p s k) =
      toss p s (fun d => keep H d * v^d.card) := by
  simp only [histogram, ← toss_mul, ← toss_sum]
  apply toss_congr
  intro d _
  simp [mul_ite, sum_ite_eq, keep, Nat.lt_succ_iff]

theorem histogram_keep (p : ι → ℝ) (s : Finset ι) (H : ℕ) :
    (∑ k ∈ range (H+1), histogram p s k) = toss p s (keep H) := by
  simpa using histogram_sum p s H 1

theorem mark_generator (p : ι → ℝ) (s : Finset ι) (v : ℝ) :
    toss p s (fun d => v^d.card) = ∏ i ∈ s, (1 + (v-1) * p i) := by
  induction s using Finset.induction_on with
  | empty => simp [toss, mass]
  | @insert i s hi ih =>
    have he : toss p s (fun d => v^(insert i d).card) =
        v * toss p s (fun d => v^d.card) := by
      rw [← toss_mul]
      apply toss_congr
      intro d hd
      rw [card_insert_of_not_mem (show i ∉ d from fun h => hi (hd h)), pow_succ, mul_comm]
    rw [toss_insert p _ hi, he, ih, prod_insert hi]
    ring

theorem histogram_product (p : ι → ℝ) (s : Finset ι) (v : ℝ) :
    (∑ k ∈ range (s.card+1), v^k * histogram p s k) = ∏ i ∈ s, (1 + (v-1) * p i) := by
  rw [histogram_sum, ← mark_generator]
  exact toss_congr fun d hd => by simp [keep, card_le_card hd]

#print axioms survival_ratio
#print axioms stat_project
#print axioms half_variance
#print axioms toss_restrict
#print axioms truncated_count
#print axioms tail_eighth
#print axioms half_tail
#print axioms reserve_comparison
#print axioms project_deficit
#print axioms high_pending
#print axioms prior_ready
#print axioms ordinary_compatible
#print axioms terminal_compatible
#print axioms mask_identity
#print axioms low_truncation
#print axioms power_gap
#print axioms sparse_power_gap
#print axioms ordinary_formula
#print axioms marked_formula
#print axioms histogram_keep
#print axioms histogram_product
#print axioms profile_compatible
#print axioms uniform_remaining
#print axioms realize_projected

end UsRes
