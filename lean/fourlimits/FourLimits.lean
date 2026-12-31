import TwoBits

/-! Chapter 4, Corollary 2. A reservation pays for answers before either
address is read. All probabilities, including the four caps, are unconditional
at a fixed input. The optimisation below also works for arbitrary finite
families of sums of positive parts with disjoint over-budget supports. -/

noncomputable section
namespace FourLimits

open Finset
open SquareRead

variable {Y : Type} [Fintype Y]

/-- Probability of making at least one read. -/
def cost (z : Y → ℝ) : ℝ := 1 - ∑ y, z y

section Allocation

variable {I : Type} [Fintype I]

def bill (f : Y → ℝ) (z : Y → ℝ) : ℝ := ∑ y, max (f y + z y) 0

/-- Only those constraints that fail at the largest reservation need disjoint
supports. Other constraints may overlap arbitrarily. -/
def Separated (f : I → Y → ℝ) (a : Y → ℝ) (H : I → ℝ) : Prop :=
  ∀ i j y, H i < bill (f i) a → H j < bill (f j) a →
    0 < f i y + a y → 0 < f j y + a y → i = j

def penalty (f : I → Y → ℝ) (a : Y → ℝ) (H : I → ℝ) : ℝ :=
  ∑ i, max (bill (f i) a - H i) 0

/-- Allocate exactly the excess of one constraint across columns. Each
allocation fits inside the actual decrease from a to z. -/
private theorem single_release {f a z : Y → ℝ} {h : ℝ}
    (hza : z ≤ a) (hz : bill f z ≤ h) :
    ∃ x : Y → ℝ, (∀ y, 0 ≤ x y ∧ x y ≤ max (f y + a y) 0 - max (f y + z y) 0) ∧
      (∑ y, x y) = max (bill f a - h) 0 ∧ (∀ y, 0 < x y → h < bill f a) := by
  have ord (y : Y) : 0 ≤ max (f y + a y) 0 - max (f y + z y) 0 :=
    sub_nonneg.mpr (max_le_max (add_le_add_left (hza y) _) le_rfl)
  rcases lt_or_ge h (bill f a) with he | he
  · rw [max_eq_left (sub_nonneg.mpr he.le)]
    obtain ⟨x, hx, hs⟩ := sum_interval (lo := fun _ => 0) (s := bill f a - h) ord
      (by rw [sum_const_zero]; exact sub_nonneg.mpr he.le)
      (by rw [sum_sub_distrib]; exact sub_le_sub_left hz _)
    exact ⟨x, hx, hs, fun _ _ => he⟩
  · rw [max_eq_right (sub_nonpos.mpr he)]
    exact ⟨fun _ => 0, fun y => ⟨le_rfl, ord y⟩, sum_const_zero,
      fun _ h0 => (lt_irrefl _ h0).elim⟩

/-- Every feasible reservation can be increased coordinatewise to one
with exactly the stated cost. This gives the lower bound and a witness
in the same construction. -/
theorem improve {f : I → Y → ℝ} {a z : Y → ℝ} {H : I → ℝ}
    (sep : Separated f a H) (hza : z ≤ a) (hz : ∀ i, bill (f i) z ≤ H i) :
    ∃ w, z ≤ w ∧ w ≤ a ∧ (∀ i, bill (f i) w ≤ H i) ∧
      cost w = cost a + penalty f a H := by
  classical
  choose x hx hs ha using fun i => single_release hza (hz i)
  let r (y : Y) := ∑ i, x i y
  have hx0 (i : I) (y : Y) := (hx i y).1
  have pos (i : I) (y : Y) (hi : 0 < x i y) : 0 < f i y + a y := by
    have ht := (hx i y).2
    by_contra! hn
    rw [max_eq_right hn] at ht
    linarith only [hi, ht, le_max_right (f i y + z y) 0]
  -- At most one constraint charges this column, so the charges fit.
  have hr (y : Y) : r y ≤ a y - z y := by
    by_cases ex : ∃ i, 0 < x i y
    · obtain ⟨i, hi⟩ := ex
      have eq : r y = x i y := by
        apply sum_eq_single_of_mem i (mem_univ _)
        intro j _ hj
        apply le_antisymm _ (hx0 j y)
        exact le_of_not_gt fun hj' =>
          hj (sep j i y (ha j y hj') (ha i y hi) (pos j y hj') (pos i y hi))
      rw [eq]
      have ht := (hx i y).2
      rw [max_eq_left (pos i y hi).le] at ht
      linarith only [ht, le_max_left (f i y + z y) 0]
    · have empty : r y = 0 := sum_eq_zero fun i _ =>
        le_antisymm (le_of_not_gt fun h => ex ⟨i, h⟩) (hx0 i y)
      rw [empty]
      exact sub_nonneg.mpr (hza y)
  let w (y : Y) := a y - r y
  refine ⟨w, fun y => le_sub_comm.mpr (hr y),
    fun y => sub_le_self _ (sum_nonneg fun i _ => hx0 i y), ?_, ?_⟩
  · intro i
    calc
      bill (f i) w ≤ ∑ y, (max (f i y + a y) 0 - x i y) := by
        apply sum_le_sum
        intro y _
        -- Releasing r y removes at least the charge assigned to i.
        have le : x i y ≤ r y := single_le_sum (f := fun j => x j y)
          (fun j _ => hx0 j y) (mem_univ i)
        dsimp only [w]
        apply max_le
        · linarith only [le, le_max_left (f i y + a y) 0]
        · linarith only [(hx i y).2, le_max_right (f i y + z y) 0]
      _ ≤ H i := by
        rw [sum_sub_distrib, hs i]
        change bill (f i) a - _ ≤ _
        linarith only [le_max_left (bill (f i) a - H i) 0]
  · have total : (∑ y, r y) = penalty f a H := by
      simp only [r, penalty]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => hs i
    simp only [cost, w, sum_sub_distrib, total]
    linarith only

end Allocation

/-! The square, its residual law, and equations (4) and (4a). -/

abbrev Table (Y : Type) := Bool → Bool → Y → ℝ
abbrev Caps := Bool → Bool → ℝ

def common (P : Table Y) (y : Y) : ℝ :=
  min (min (P false false y) (P false true y)) (min (P true false y) (P true true y))

def contrast (P : Table Y) (c : Bool × Bool) (y : Y) : ℝ :=
  P c.1 c.2 y - P (!c.1) c.2 y - P c.1 (!c.2) y

def localBound (P : Table Y) (z : Y → ℝ) (i j : Bool) : ℝ :=
  bill (contrast P (i, j)) z

def diagonals (P : Table Y) (H : Caps) : Prop :=
  ∀ b, D P ≤ H false b + H true (!b)

def limits (P : Table Y) (H : Caps) : Prop := L P ≤ H ∧ diagonals P H

def optimum (P : Table Y) (H : Caps) : ℝ :=
  cost (common P) + ∑ i, ∑ j, max (localBound P (common P) i j - H i j) 0

variable {P Q : Table Y} {H : Caps} {z : Y → ℝ}

theorem common_iff : z ≤ common P ↔ ∀ i j y, z y ≤ P i j y := by
  constructor
  · intro h i j y
    have u := h y
    simp only [common, le_min_iff] at u
    cases i <;> cases j
    exact u.1.1
    exact u.1.2
    exact u.2.1
    exact u.2.2
  · intro h y
    exact le_min (le_min (h _ _ _) (h _ _ _)) (le_min (h _ _ _) (h _ _ _))

theorem common_nonneg (hp : Law P) : 0 ≤ common P :=
  common_iff.mpr hp.nonneg

theorem local_zero (P : Table Y) : localBound P 0 = L P := by
  funext i j
  simp only [localBound, bill, contrast, Pi.zero_apply, add_zero, L]

theorem local_mono {w : Y → ℝ} (h : z ≤ w) : localBound P z ≤ localBound P w :=
  fun _ _ => sum_le_sum fun y _ => max_le_max (add_le_add_left (h y) _) le_rfl

/-- The zero-mass branch may use any normalized law. -/
theorem residual (hp : Law P) (hz : z ≤ common P) :
    0 ≤ cost z ∧ ∃ Q : Table Y, Law Q ∧
      ∀ i j y, P i j y = z y + cost z * Q i j y := by
  have hn (i j : Bool) (y : Y) : 0 ≤ P i j y - z y :=
    sub_nonneg.mpr (common_iff.mp hz i j y)
  have hs (i j : Bool) : (∑ y, (P i j y - z y)) = cost z := by
    rw [sum_sub_distrib, hp.normalized]; rfl
  have hc : 0 ≤ cost z := (sum_nonneg fun y _ => hn false false y).trans_eq (hs _ _)
  refine ⟨hc, ?_⟩
  rcases hc.eq_or_lt with he | hpos
  · refine ⟨P, hp, fun i j y => ?_⟩
    have le : P i j y - z y ≤ cost z :=
      (single_le_sum (f := fun t => P i j t - z t) (fun t _ => hn i j t)
        (mem_univ y)).trans_eq (hs i j)
    rw [← he, zero_mul, add_zero]
    exact le_antisymm (sub_nonpos.mp (le.trans he.ge)) (common_iff.mp hz i j y)
  · refine ⟨fun i j y => (P i j y - z y) / cost z,
      ⟨fun i j y => div_nonneg (hn i j y) hc, fun i j => ?_⟩, fun i j y => ?_⟩
    · rw [← sum_div, hs, div_self hpos.ne']
    · rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel]

/-- Subtracting z preserves diagonal gaps. The remaining local bound
is the bound on the conditional table times the probability of a read. -/
theorem scale (hc : 0 ≤ cost z)
    (mix : ∀ i j y, P i j y = z y + cost z * Q i j y) :
    D P = cost z * D Q ∧ ∀ i j, localBound P z i j = cost z * L Q i j := by
  constructor
  · unfold D
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
    congr 1
    simp only [delta, gap, mix, mul_sub, mul_add]
    linarith only
  · intro i j
    unfold localBound bill L
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
    congr 1
    simp only [contrast, mix, mul_sub]
    linarith only

theorem pair_le (hp : Law P) (hz : z ≤ common P) (b : Bool) :
    localBound P z false b + localBound P z true (!b) ≤ D P := by
  obtain ⟨hc, Q, hq, mix⟩ := residual hp hz
  obtain ⟨d, l⟩ := scale hc mix
  rw [d, l, l, ← mul_add]
  exact mul_le_mul_of_nonneg_left (L_pair_le hq b) hc

/-- A column can be useful on only its strictly larger diagonal. -/
theorem positive_gap {i j : Bool} {y : Y} (hz : z ≤ common P)
    (h : 0 < contrast P (i, j) y + z y) :
    0 < gap P (if i then !j else j) y := by
  have ho := common_iff.mp hz (!i) (!j) y
  cases i <;> simp only [contrast, gap, Bool.not_true, Bool.not_false, Bool.not_not,
    Bool.false_eq_true, if_false, if_true] at h ho ⊢ <;> linarith only [ho, h]

theorem separated (hp : Law P) (hd : diagonals P H) :
    Separated (contrast P) (common P) (Function.uncurry H) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ y hi hk pi pk
  change H i j < localBound P (common P) i j at hi
  change H k l < localBound P (common P) k l at hk
  have g := positive_gap (P := P) (i := i) (j := j) (y := y) le_rfl pi
  have g' := positive_gap (P := P) (i := k) (j := l) (y := y) le_rfl pk
  have same : (if i then !j else j) = (if k then !l else l) := by
    generalize (if i then !j else j) = b at g ⊢
    generalize (if k then !l else l) = c at g' ⊢
    cases b <;> cases c <;> try rfl
    all_goals
      simp only [gap, Bool.not_false, Bool.not_true] at g g'
      linarith only [g, g']
  have unique (b : Bool) (h₁ : H false b < localBound P (common P) false b)
      (h₂ : H true (!b) < localBound P (common P) true (!b)) : False :=
    (not_lt_of_ge ((pair_le hp le_rfl b).trans (hd b))) (add_lt_add h₁ h₂)
  cases i <;> cases k <;> simp at same
  · rw [same]
  · subst j
    exact (unique (!l) hi (by simpa only [Bool.not_not] using hk)).elim
  · subst l
    exact (unique (!j) hk (by simpa only [Bool.not_not] using hi)).elim
  · have e : j = l := by simpa only [Bool.not_not] using congrArg Bool.not same
    rw [e]

/-- A feasible reservation can always be extended to an optimal one. -/
theorem extend (hp : Law P) (hd : diagonals P H) (hz : z ≤ common P)
    (hl : localBound P z ≤ H) :
    ∃ w, z ≤ w ∧ w ≤ common P ∧ localBound P w ≤ H ∧ cost w = optimum P H := by
  obtain ⟨w, hw, hw', h, he⟩ := improve (separated hp hd) hz (fun c => hl c.1 c.2)
  refine ⟨w, hw, hw', fun i j => h (i, j), ?_⟩
  rw [he, penalty, Fintype.sum_prod_type]
  rfl

/-! We keep the original finite private tree model of TwoBits.lean. -/

open SquareFlow (Draw Tree delivered stopped readAgain hit TapeRealizes)

abbrev Tape (Y : Type) := Draw (Tree Bool Bool Y)

def blind (y : Y) (t : Tree Bool Bool Y) : ℝ :=
  Sum.elim (hit y) (fun _ => 0) t.first

def reads (t : Tree Bool Bool Y) : ℝ :=
  Sum.elim (fun _ => 0) (fun _ => 1) t.first

def reservation (d : Tape Y) (y : Y) : ℝ := d.mean (blind y)

def Meets (P : Table Y) (H : Caps) (d : Tape Y) : Prop :=
  (∀ i j y, d.mean (fun t => delivered y (t.run i j)) = P i j y) ∧
  (∀ i j, d.mean (fun t => readAgain (t.run i j)) ≤ H i j)

def prices (P : Table Y) (H : Caps) : Set ℝ :=
  {r | ∃ d : Tape Y, Meets P H d ∧ d.mean reads = r}

theorem first_cost (d : Tape Y) : d.mean reads = cost (reservation d) := by
  have partition (t : Tree Bool Bool Y) : (∑ y, blind y t) + reads t = 1 := by
    rcases ht : t.first with y | b
    · simpa only [blind, reads, ht, Sum.elim_inl, add_zero, delivered]
        using SquareFlow.delivered_sum (false, y)
    · simp [blind, reads, ht]
  apply eq_sub_of_add_eq'
  simp only [reservation, Draw.mean_sum, ← Draw.mean_add, partition, Draw.mean_const]

private theorem blind_le (y : Y) (t : Tree Bool Bool Y) (i j : Bool) :
    0 ≤ blind y t ∧ blind y t ≤ stopped y (t.run i j) := by
  rcases ht : t.first with a | b
  · have eq : t.run i j = (false, a) := by
      unfold SquareFlow.Tree.run
      rw [ht]
    rw [eq]
    simp [blind, ht, stopped, hit]
    split <;> simp
  · simp only [blind, ht, Sum.elim_inr]
    exact ⟨le_rfl, (SquareFlow.stopped_bounds y _).1⟩

/-- The only extra information needed beyond the stopping table is that
blind outputs are included among the stops at every corner. -/
theorem necessary (hp : Law P) {d : Tape Y} (hd : Meets P H d) :
    0 ≤ reservation d ∧ reservation d ≤ common P ∧
    localBound P (reservation d) ≤ H ∧ diagonals P H := by
  let p : Table Y := fun i j y => d.mean (fun t => stopped y (t.run i j))
  have ht : TapeRealizes d P p := ⟨hd.1, fun _ _ _ => rfl⟩
  obtain ⟨hn, hb, _, he⟩ := (SquareFlow.square_tape_iff P p).mp ⟨d, ht⟩
  have sub (i j : Bool) (y : Y) : reservation d y ≤ p i j y :=
    d.mean_mono fun t => (blind_le y t i j).2
  have cap : mass (P - p) ≤ H := by
    intro i j
    rw [residual_mass hp, ← ht.price_eq]
    exact hd.2 i j
  have diag := (lower_bounds hp (h := mass (P - p)) ⟨p, ⟨hn, hb, he⟩, rfl⟩).1
  refine ⟨fun y => ?_, common_iff.mpr fun i j y => (sub i j y).trans (hb i j y),
    fun i j => le_trans ?_ (cap i j),
    fun b => (diag b).trans (add_le_add (cap _ _) (cap _ _))⟩
  · exact (d.mean_const 0).symm.le.trans
      (d.mean_mono fun t => (blind_le y t false false).1)
  · apply sum_le_sum
    intro y _
    apply max_le _ (sub_nonneg.mpr (hb i j y))
    have balance : p i j y + p (!i) (!j) y = p (!i) j y + p i (!j) y := by
      cases i <;> cases j <;> simp only [Bool.not_false, Bool.not_true] <;>
        linarith only [he y]
    simp only [contrast, Pi.sub_apply]
    linarith only [balance, sub (!i) (!j) y, hb (!i) j y, hb i (!j) y]

/-- Select a point on one diagonal of the conditional frontier. This
argument never divides by c when no probability remains. -/
private theorem choose_pair {a b c d x y : ℝ} (hc : 0 ≤ c) (hab : a + b ≤ d)
    (ha : c * a ≤ x) (hb : c * b ≤ y) (hd : c * d ≤ x + y) :
    ∃ u v, u + v = d ∧ a ≤ u ∧ b ≤ v ∧ c * u ≤ x ∧ c * v ≤ y := by
  rcases le_or_gt (c * (d - a)) y with h | h
  · exact ⟨a, d - a, by linarith, le_rfl, by linarith, ha, h⟩
  have pos : 0 < c := hc.lt_of_ne fun e => by
    rw [← e, zero_mul] at h hb
    exact h.not_le hb
  refine ⟨d - y / c, y / c, sub_add_cancel _ _, ?_, ?_, ?_, ?_⟩
  · apply le_sub_comm.mpr
    exact (div_le_iff pos).mpr (by rw [mul_comm]; exact h.le)
  · exact (le_div_iff pos).mpr (by rw [mul_comm]; exact hb)
  · rw [mul_sub, mul_div_cancel₀ _ pos.ne']
    linarith
  · exact (mul_div_cancel₀ _ pos.ne').le

theorem conditional_strategy (hq : Law Q) (hc : 0 ≤ cost z)
    (mix : ∀ i j y, P i j y = z y + cost z * Q i j y)
    (hl : localBound P z ≤ H) (hd : diagonals P H) :
    ∃ g, HasStrategy Q g ∧ ∀ i j, cost z * g i j ≤ H i j := by
  obtain ⟨d, l⟩ := scale hc mix
  have cap (i j : Bool) : cost z * L Q i j ≤ H i j := (l i j).symm.le.trans (hl i j)
  choose u v huv using fun b => choose_pair hc (L_pair_le hq b) (cap false b)
    (cap true (!b)) (d.symm.le.trans (hd b))
  let g : Caps := fun i j => if i then v (!j) else u j
  have hf : Frontier Q g := by
    apply frontier_diagonals.mpr
    intro b
    obtain ⟨eq, lo, hi, _⟩ := huv b
    simpa only [g, Bool.false_eq_true, if_false, if_true, Bool.not_not] using
      And.intro eq (And.intro lo hi)
  refine ⟨g, (strategy_iff hq).mpr (hf.feasible hq), ?_⟩
  intro i j
  cases i
  · exact (huv j).2.2.2.1
  · simpa only [g, if_true, Bool.not_not] using (huv (!j)).2.2.2.2

private def free (y : Y) : Tree Bool Bool Y :=
  ⟨.inl y, fun _ => ⟨some y, fun _ => y⟩, fun _ => ⟨some y, fun _ => y⟩⟩

/-- Root leaves of the conditional strategy must still make a first read.
Reading and ignoring the first bit preserves the output and second-read flag. -/
private def paid (t : Tree Bool Bool Y) : Tree Bool Bool Y :=
  match t.first with
  | .inl y => { free y with first := .inr false }
  | .inr _ => t

private theorem paid_run (t : Tree Bool Bool Y) (i j : Bool) :
    (paid t).run i j = t.run i j := by
  rcases t with ⟨(y|b), u, v⟩ <;> rfl

private theorem paid_blind (y : Y) (t : Tree Bool Bool Y) : blind y (paid t) = 0 := by
  rcases t with ⟨(a|b), u, v⟩ <;> rfl

private def prepend (hz : 0 ≤ z) (hc : 0 ≤ cost z) (d : Tape Y) : Tape Y where
  Seed := Y ⊕ d.Seed
  law := {
    prob := Sum.elim z (fun k => cost z * d.law.prob k)
    nonneg := by
      rintro (y|k)
      · exact hz y
      · exact mul_nonneg hc (d.law.nonneg k)
    mass := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, d.law.mass, mul_one]
      unfold cost
      linarith only }
  decode := Sum.elim free (fun k => paid (d.decode k))

private theorem mean_prepend (hz : 0 ≤ z) (hc : 0 ≤ cost z) (d : Tape Y)
    (f : Tree Bool Bool Y → ℝ) :
    (prepend hz hc d).mean f =
      (∑ y, z y * f (free y)) + cost z * d.mean (fun t => f (paid t)) := by
  simp only [Draw.mean, prepend, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_sum, mul_assoc]

theorem sufficient (hp : Law P) (hz : 0 ≤ z) (hza : z ≤ common P)
    (hl : localBound P z ≤ H) (hd : diagonals P H) :
    ∃ d : Tape Y, Meets P H d ∧ reservation d = z := by
  obtain ⟨hc, Q, hq, mix⟩ := residual hp hza
  obtain ⟨g, ⟨d, hout, hprice⟩, cap⟩ := conditional_strategy hq hc mix hl hd
  refine ⟨prepend hz hc d, ⟨?_, ?_⟩, ?_⟩
  · intro i j y
    rw [mean_prepend]
    simp only [paid_run, hout]
    change (∑ a, z a * hit y a) + cost z * Q i j y = _
    rw [SquareFlow.sum_hit, ← mix]
  · intro i j
    rw [mean_prepend]
    simp only [paid_run, hprice]
    change (∑ a, z a * 0) + cost z * g i j ≤ _
    simpa using cap i j
  · funext y
    unfold reservation
    rw [mean_prepend]
    simp only [paid_blind, Draw.mean_const, mul_zero, add_zero]
    exact SquareFlow.sum_hit z y

theorem fixed_reservation (hp : Law P) :
    (∃ d : Tape Y, Meets P H d ∧ reservation d = z) ↔
    0 ≤ z ∧ z ≤ common P ∧ localBound P z ≤ H ∧ diagonals P H := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact necessary hp hd
  · rintro ⟨hz, hza, hl, hd⟩
    exact sufficient hp hz hza hl hd

/-- Equation (4a), in the original decision-tree model. -/
theorem feasible_iff (hp : Law P) : (prices P H).Nonempty ↔ limits P H := by
  constructor
  · rintro ⟨_, d, hd, rfl⟩
    obtain ⟨hz, _, hl, diag⟩ := necessary hp hd
    refine ⟨?_, diag⟩
    rw [← local_zero]
    exact (local_mono hz).trans hl
  · rintro ⟨hl, hd⟩
    rw [← local_zero] at hl
    obtain ⟨d, hm, _⟩ := sufficient hp (z := 0) le_rfl (common_nonneg hp) hl hd
    exact ⟨_, d, hm, rfl⟩

/-- Equation (4b), with attainment and a lower bound on every finite tape. -/
theorem least_first (hp : Law P) (h : limits P H) :
    IsLeast (prices P H) (optimum P H) := by
  constructor
  · have hl := h.1
    rw [← local_zero] at hl
    obtain ⟨z, hz, hza, hzH, he⟩ := extend hp h.2 (common_nonneg hp) hl
    obtain ⟨d, hd, hd'⟩ := sufficient hp hz hza hzH h.2
    exact ⟨d, hd, by rw [first_cost, hd', he]⟩
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨_, hza, hl, hb⟩ := necessary hp hd
    obtain ⟨w, hw, _, _, he⟩ := extend hp hb hza hl
    rw [first_cost, ← he]
    exact sub_le_sub_left (sum_le_sum fun y _ => hw y) _

/-- The larger local bound at the full reservation on diagonal b. -/
def peak (P : Table Y) (b : Bool) : ℝ :=
  max (localBound P (common P) false b) (localBound P (common P) true (!b))

private theorem combine {u v h : ℝ} (hs : u + v ≤ h + h) :
    max (u - h) 0 + max (v - h) 0 = max (max u v - h) 0 := by
  rcases le_total u v with hle | hle
  · rw [max_eq_right hle, max_eq_right (show u - h ≤ 0 by linarith), zero_add]
  · rw [max_eq_left hle, max_eq_right (show v - h ≤ 0 by linarith), add_zero]

/-- Equation (4c) needs just the diagonal tests as an algebraic identity. -/
theorem uniform_formula (hp : Law P) {h : ℝ} (hd : D P ≤ h + h) :
    optimum P (fun _ _ => h) =
      cost (common P) + max (peak P false - h) 0 + max (peak P true - h) 0 := by
  have pair (b : Bool) := combine ((pair_le hp le_rfl b).trans hd)
  unfold optimum peak
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, ← pair false, ← pair true]
  simp only [Bool.not_false, Bool.not_true]
  ac_rfl

/-- Uniform cap, with feasibility expressed by the threshold (2). -/
theorem uniform_iff (hp : Law P) (h : ℝ) :
    (prices P (fun _ _ => h)).Nonempty ↔ max (D P / 2) (worst (L P)) ≤ h := by
  rw [feasible_iff hp, max_le_iff, worst_le_iff]
  constructor
  · rintro ⟨hl, hd⟩
    have d : D P ≤ h + h := hd false
    exact ⟨by linarith, hl⟩
  · rintro ⟨hd, hl⟩
    exact ⟨hl, fun _ => show D P ≤ h + h by linarith⟩

theorem least_uniform (hp : Law P) {h : ℝ} (hh : max (D P / 2) (worst (L P)) ≤ h) :
    IsLeast (prices P (fun _ _ => h))
      (cost (common P) + max (peak P false - h) 0 + max (peak P true - h) 0) := by
  have hc := (feasible_iff hp).mp ((uniform_iff hp h).mpr hh)
  rw [← uniform_formula hp (show D P ≤ h + h from hc.2 false)]
  exact least_first hp hc

/-- On intervals crossing neither peak, the saving is the interval length
times the number of diagonals still over budget. Endpoints may be peaks. -/
theorem uniform_saving (hp : Law P) {h k : ℝ} (hd : D P ≤ h + h) (hk : h ≤ k)
    (noCross : ∀ b, peak P b ≤ h ∨ k ≤ peak P b) :
    optimum P (fun _ _ => h) - optimum P (fun _ _ => k) =
      ((if h < peak P false then (1 : ℝ) else 0) +
       (if h < peak P true then (1 : ℝ) else 0)) * (k - h) := by
  have diff (b : Bool) : max (peak P b - h) 0 - max (peak P b - k) 0 =
      (if h < peak P b then (1 : ℝ) else 0) * (k - h) := by
    by_cases hb : h < peak P b
    · have he := (noCross b).resolve_left hb.not_le
      rw [if_pos hb, one_mul, max_eq_left (sub_nonneg.mpr hb.le),
        max_eq_left (sub_nonneg.mpr he)]
      linarith only
    · have he := le_of_not_gt hb
      rw [if_neg hb, zero_mul, max_eq_right (sub_nonpos.mpr he),
        max_eq_right (sub_nonpos.mpr (he.trans hk)), sub_zero]
  rw [uniform_formula hp hd, uniform_formula hp (hd.trans (add_le_add hk hk)),
    add_mul, ← diff, ← diff]
  linarith only

/-! Stress test from the three-column example in Chapter 4. -/
namespace Example

/-- Columns are some false, some true, none. -/
def three (i j : Bool) (y : Option Bool) : ℝ :=
  if y = (if i then none else some j) then 1 / 2 else 1 / 4

theorem law : Law three := by
  constructor
  · intro i j y
    unfold three
    split_ifs <;> norm_num
  · intro i j
    cases i <;> cases j <;> norm_num [Fintype.sum_option, Fintype.sum_bool, three]

theorem data :
    D three = 1 / 4 ∧ (∀ i j, L three i j = 0) ∧ cost (common three) = 1 / 4 ∧
      ∀ i j, localBound three (common three) i j = if i then 0 else 1 / 4 := by
  have a : common three = fun _ => 1 / 4 := by
    funext y
    rcases y with _ | (_ | _) <;> norm_num [common, three, min_def]
  rw [a]
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [D, delta, gap, Fintype.sum_option, Fintype.sum_bool, three, max_def]
  · intro i j
    cases i <;> cases j <;>
      norm_num [L, Fintype.sum_option, Fintype.sum_bool, three, max_def]
  · norm_num [cost, Fintype.sum_option, Fintype.sum_bool]
  · intro i j
    cases i <;> cases j <;>
      norm_num [localBound, bill, contrast, Fintype.sum_option, Fintype.sum_bool, three, max_def]

/-- Give each diagonal its required total, putting x and y at the first
two inputs. This leaves two independent parameters, even at fixed totals. -/
def splitCaps (x y : ℝ) (i j : Bool) : ℝ :=
  if i then 1 / 4 - (if j then x else y) else (if j then y else x)

theorem split_cost {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1 / 4) (hy : 0 ≤ y ∧ y ≤ 1 / 4) :
    IsLeast (prices three (splitCaps x y)) (3 / 4 - x - y) := by
  obtain ⟨hd, hl, hq, ha⟩ := data
  have ok : limits three (splitCaps x y) := by
    constructor
    · intro i j
      rw [hl]
      cases i <;> cases j
      · exact hx.1
      · exact hy.1
      · exact sub_nonneg.mpr hy.2
      · exact sub_nonneg.mpr hx.2
    · intro b
      rw [hd]
      cases b <;> simp only [splitCaps, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, if_true, if_false] <;> linarith only
  have val : optimum three (splitCaps x y) = 3 / 4 - x - y := by
    simp only [optimum, hq, Fintype.sum_bool, ha, splitCaps, Bool.false_eq_true,
      if_true, if_false, zero_sub, max_eq_left (sub_nonneg.mpr hx.2),
      max_eq_left (sub_nonneg.mpr hy.2), max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr hx.2)),
      max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr hy.2))]
    linarith only
  rw [← val]
  exact least_first law ok

/-- Four distinct limits, the same multiset and the same diagonal totals.
Swapping opposite corners changes the minimum. -/
theorem reversed_caps :
    IsLeast (prices three (splitCaps 0 (1 / 16))) (11 / 16) ∧
    IsLeast (prices three (splitCaps (1 / 4) (3 / 16))) (5 / 16) := by
  constructor
  · convert split_cost (x := 0) (y := 1 / 16) (by norm_num) (by norm_num) using 1
    norm_num
  · convert split_cost (x := 1 / 4) (y := 3 / 16) (by norm_num) (by norm_num) using 1
    norm_num

/-- Zero local floors do not allow a zero cap. At 1/8 the larger
excess alone predicts 3/8, which no tape can achieve. -/
theorem two_excesses :
    ¬(prices three (fun _ _ => 0)).Nonempty ∧
    IsLeast (prices three (fun _ _ => 1 / 8)) (1 / 2) ∧
    (3 / 8 : ℝ) ∉ prices three (fun _ _ => 1 / 8) := by
  have eq : splitCaps (1 / 8) (1 / 8) = fun _ _ => 1 / 8 := by
    funext i j
    cases i <;> cases j <;> norm_num [splitCaps]
  have h := split_cost (x := 1 / 8) (y := 1 / 8) (by norm_num) (by norm_num)
  rw [eq, show (3 / 4 - 1 / 8 - 1 / 8 : ℝ) = 1 / 2 by norm_num] at h
  refine ⟨?_, h, fun h' => absurd (h.2 h') (by norm_num)⟩
  rw [uniform_iff law, data.1, max_le_iff]
  norm_num

end Example
end FourLimits

#print axioms FourLimits.improve
#print axioms FourLimits.scale
#print axioms FourLimits.separated
#print axioms FourLimits.fixed_reservation
#print axioms FourLimits.feasible_iff
#print axioms FourLimits.least_first
#print axioms FourLimits.uniform_formula
#print axioms FourLimits.uniform_iff
#print axioms FourLimits.least_uniform
#print axioms FourLimits.uniform_saving
#print axioms FourLimits.Example.reversed_caps
#print axioms FourLimits.Example.two_excesses
