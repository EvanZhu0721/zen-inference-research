import Repeated
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Binomial tests for a repeated Bernoulli report

The upper tail uses the convention "at least j". A cut includes all strictly
positive likelihood differences and excludes all strictly negative ones.
No likelihood ratio is formed, even at the boundary of the probability square.
-/

open Finset
noncomputable section
namespace Switch.Repeat.Binomial

variable {a b p : ℝ} {s j i : ℕ}

/-- Likelihood of one particular word having exactly i successes. -/
def word (p : ℝ) (s i : ℕ) : ℝ := p ^ i * (1 - p) ^ (s - i)

/-- Likelihood of the entire count class. -/
def mass (p : ℝ) (s i : ℕ) : ℝ := (s.choose i : ℝ) * word p s i

def tail (p : ℝ) (s j : ℕ) : ℝ :=
  ∑ i ∈ range (s + 1), if j ≤ i then mass p s i else 0

def diff (a b : ℝ) (s j : ℕ) : ℝ := tail a s j - tail b s j

def successes (z : Fin s → Bool) : Finset (Fin s) := univ.filter fun k => z k

private def successEquiv (s : ℕ) : (Fin s → Bool) ≃ Finset (Fin s) where
  toFun := successes
  invFun t k := decide (k ∈ t)
  left_inv z := by funext k; simp [successes]
  right_inv t := by ext k; simp [successes]

theorem iid_word (p : ℝ) (z : Fin s → Bool) :
    iid (bern p) s z = word p s (successes z).card := by
  unfold iid bern word successes
  rw [prod_ite, prod_const, prod_const]
  have h := filter_card_add_filter_neg_card_eq_card (s := univ) (fun k => z k = true)
  rw [card_univ, Fintype.card_fin] at h
  rw [show s - (univ.filter fun k => z k = true).card =
      (univ.filter fun k => ¬ z k = true).card from by omega]

/-- The count decomposition applies to any payoff, including the positive part. -/
theorem sum_by_count (s : ℕ) (f : ℕ → ℝ) :
    ∑ z : Fin s → Bool, f (successes z).card =
      ∑ i ∈ range (s + 1), (s.choose i : ℝ) * f i := by
  rw [show (∑ z : Fin s → Bool, f (successes z).card) =
      ∑ t : Finset (Fin s), f t.card from
      Equiv.sum_comp (successEquiv s) (fun t => f t.card)]
  rw [← powerset_univ, sum_powerset_apply_card, card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]

theorem tail_event (p : ℝ) (s j : ℕ) :
    tail p s j = ∑ z : Fin s → Bool,
      if j ≤ (successes z).card then iid (bern p) s z else 0 := by
  simp_rw [iid_word]
  rw [sum_by_count s (fun i => if j ≤ i then word p s i else 0)]
  simp only [tail, mass, mul_ite, mul_zero]

theorem v_count (a b : ℝ) (s : ℕ) :
    v (bern a) (bern b) s =
      ∑ i ∈ range (s + 1), max (mass a s i - mass b s i) 0 := by
  unfold v tv
  simp_rw [iid_word]
  rw [sum_by_count s (fun i => max (word a s i - word b s i) 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, mul_sub]
  rfl

theorem mass_total (p : ℝ) (s : ℕ) : ∑ i ∈ range (s + 1), mass p s i = 1 := by
  have h := add_pow p (1 - p) s
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans ?_ h.symm
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem v_swap (a b : ℝ) (s : ℕ) :
    v (bern a) (bern b) s = v (bern b) (bern a) s := by
  rw [v_count, v_count, ← sub_eq_zero, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range (s + 1), (mass a s i - mass b s i) := by
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (mass a s i) (mass b s i) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
        ring
    _ = 0 := by rw [sum_sub_distrib, mass_total, mass_total, sub_self]

/-- A threshold is a sign test on the actual word likelihoods. -/
def Cut (a b : ℝ) (s j : ℕ) : Prop :=
  (∀ i, i < j → i ≤ s → word a s i ≤ word b s i) ∧
  (∀ i, j ≤ i → i ≤ s → word b s i ≤ word a s i)

private lemma diff_sum (a b : ℝ) (s j : ℕ) :
    diff a b s j = ∑ i ∈ range (s + 1),
      if j ≤ i then mass a s i - mass b s i else 0 := by
  unfold diff tail
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

private lemma test_le (a b : ℝ) (s j i : ℕ) :
    (if j ≤ i then mass a s i - mass b s i else 0) ≤
      max (mass a s i - mass b s i) 0 := by
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem diff_le_v (a b : ℝ) (s j : ℕ) : diff a b s j ≤ v (bern a) (bern b) s := by
  rw [diff_sum, v_count]
  exact sum_le_sum fun i _ => test_le a b s j i

private lemma mass_le_iff (hi : i ≤ s) : mass a s i ≤ mass b s i ↔ word a s i ≤ word b s i :=
  mul_le_mul_left (by exact_mod_cast Nat.choose_pos hi : 0 < (s.choose i : ℝ))

theorem diff_eq_v_iff : diff a b s j = v (bern a) (bern b) s ↔ Cut a b s j := by
  rw [diff_sum, v_count, sum_eq_sum_iff_of_le (fun i _ => test_le a b s j i)]
  simp only [mem_range, Nat.lt_succ_iff]
  constructor
  · intro h
    constructor
    · intro i hij hi
      have e := h i hi
      rw [if_neg (not_le.mpr hij)] at e
      exact (mass_le_iff hi).mp (sub_nonpos.mp (max_eq_right_iff.mp e.symm))
    · intro i hji hi
      have e := h i hi
      rw [if_pos hji] at e
      exact (mass_le_iff hi).mp (sub_nonneg.mp (max_eq_left_iff.mp e.symm))
  · intro h i hi
    split
    · next hji => exact (max_eq_left (sub_nonneg.mpr ((mass_le_iff hi).mpr (h.2 i hji hi)))).symm
    · next hij =>
        exact (max_eq_right (sub_nonpos.mpr ((mass_le_iff hi).mpr
          (h.1 i (not_le.mp hij) hi)))).symm

/-! ## One additional trial -/

theorem word_hit (p : ℝ) (s i : ℕ) :
    word p (s + 1) (i + 1) = p * word p s i := by
  simp only [word, Nat.add_sub_add_right, pow_succ]
  ring

theorem word_miss (p : ℝ) (hi : i ≤ s) :
    word p (s + 1) i = (1 - p) * word p s i := by
  unfold word
  rw [show s + 1 - i = s - i + 1 from by omega, pow_succ]
  ring

theorem word_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (s i : ℕ) : 0 ≤ word p s i :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

private lemma low_miss (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hi : i ≤ s) (h : word a s i ≤ word b s i) :
    word a (s + 1) i ≤ word b (s + 1) i := by
  rw [word_miss a hi, word_miss b hi]
  exact mul_le_mul (sub_le_sub_left hab 1) h (word_nonneg (hb.trans hab) ha s i)
    (sub_nonneg.mpr (hab.trans ha))

private lemma high_hit (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (h : word b s i ≤ word a s i) :
    word b (s + 1) (i + 1) ≤ word a (s + 1) (i + 1) := by
  rw [word_hit, word_hit]
  exact mul_le_mul hab h (word_nonneg hb (hab.trans ha) s i) (hb.trans hab)

/-- Removing a success preserves a nonpositive difference. Only a, the
larger success probability, needs to be cancelled in the strict case. -/
private lemma low_of_hit (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (h : word a (s + 1) (i + 1) ≤ word b (s + 1) (i + 1)) :
    word a s i ≤ word b s i := by
  rcases hab.eq_or_lt with rfl | hba
  · exact le_rfl
  rw [word_hit, word_hit] at h
  exact (mul_le_mul_left (hb.trans_lt hba)).mp
    (h.trans (mul_le_mul_of_nonneg_right hab (word_nonneg hb (hab.trans ha) s i)))

private lemma high_of_miss (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hi : i ≤ s) (h : word b (s + 1) i ≤ word a (s + 1) i) :
    word b s i ≤ word a s i := by
  rcases hab.eq_or_lt with rfl | hba
  · exact le_rfl
  rw [word_miss b hi, word_miss a hi] at h
  exact (mul_le_mul_left (sub_pos.mpr (hba.trans_le ha))).mp
    (h.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hab 1)
      (word_nonneg (hb.trans hab) ha s i)))

/-- Weak signs propagate even when both word likelihoods vanish. -/
theorem high_up (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (h : word b s j ≤ word a s j) (hji : j ≤ i) (hi : i ≤ s) :
    word b s i ≤ word a s i := by
  induction i, hji using Nat.le_induction with
  | base => exact h
  | succ i _ ih =>
    cases s with
    | zero => omega
    | succ n =>
      exact high_hit hb hab ha (high_of_miss hb hab ha (by omega) (ih (by omega)))

theorem low_down (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (h : word a s j ≤ word b s j) (hij : i ≤ j) (hj : j ≤ s) :
    word a s i ≤ word b s i := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    cases s with
    | zero => omega
    | succ n =>
      exact ih (low_miss hb hab ha (by omega) (low_of_hit hb hab ha h)) (by omega)

/-- Every count except j has its sign determined by the old cut. -/
theorem Cut.step (h : Cut a b s j) (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hj : j ≤ s + 1) :
    (word b (s + 1) j ≤ word a (s + 1) j → Cut a b (s + 1) j) ∧
    (word a (s + 1) j ≤ word b (s + 1) j → Cut a b (s + 1) (j + 1)) := by
  have lo : ∀ i, i < j → word a (s + 1) i ≤ word b (s + 1) i := by
    intro i hij
    exact low_miss hb hab ha (by omega) (h.1 i hij (by omega))
  have hi : ∀ i, j < i → i ≤ s + 1 → word b (s + 1) i ≤ word a (s + 1) i := by
    rintro (_ | i) hji his
    · omega
    · exact high_hit hb hab ha (h.2 i (by omega) (by omega))
  constructor
  · intro e
    refine ⟨fun i hij _ => lo i hij, ?_⟩
    intro i hji his
    rcases hji.eq_or_lt with rfl | hlt
    · exact e
    · exact hi i hlt his
  · intro e
    refine ⟨?_, fun i hji his => hi i hji his⟩
    intro i hij _
    rcases (Nat.le_of_lt_succ hij).eq_or_lt with rfl | hlt
    · exact e
    · exact lo i hlt

theorem Cut.extend (h : Cut a b s j) (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hj : j ≤ s + 1) : Cut a b (s + 1) j ∨ Cut a b (s + 1) (j + 1) :=
  (le_total _ _).imp (h.step hb hab ha hj).1 (h.step hb hab ha hj).2

/-- One comparison per new trial suffices. Keep the previous threshold on
equality. This choice is defined even when a logarithmic formula is singular. -/
def threshold (a b : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let j := threshold a b (n + 1)
    if word b (n + 2) j ≤ word a (n + 2) j then j else j + 1

theorem threshold_step (a b : ℝ) (s : ℕ) :
    threshold a b (s + 1) = threshold a b s ∨
    threshold a b (s + 1) = threshold a b s + 1 := by
  cases s with
  | zero => exact Or.inr rfl
  | succ n =>
    rw [threshold]
    dsimp only
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem threshold_mono (a b : ℝ) : Monotone (threshold a b) := by
  apply monotone_nat_of_le_succ
  intro s
  rcases threshold_step a b s with h | h <;> omega

theorem threshold_spec (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (hs : 0 < s) :
    1 ≤ threshold a b s ∧ threshold a b s ≤ s ∧ Cut a b s (threshold a b s) := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [threshold]
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · intro i hij _
      rw [show i = 0 from by omega]
      simpa [word] using sub_le_sub_left hab 1
    · intro i hj hi
      rw [show i = 1 from by omega]
      simpa [word] using hab
  | succ s _ ih =>
    obtain ⟨hj, hjs, h⟩ := ih
    have step := h.step hb hab ha (by omega)
    cases s with
    | zero => omega
    | succ n =>
      rw [threshold]
      dsimp only
      split
      · next e => exact ⟨hj, by omega, step.1 e⟩
      · next e => exact ⟨by omega, by omega, step.2 (not_le.mp e).le⟩

theorem exists_cut (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (hs : 0 < s) :
    ∃ j, 1 ≤ j ∧ j ≤ s ∧ Cut a b s j :=
  ⟨threshold a b s, threshold_spec hb hab ha hs⟩

theorem threshold_attains (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (s : ℕ) :
    diff a b s (threshold a b s) = v (bern a) (bern b) s := by
  rw [diff_eq_v_iff]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [threshold]
    refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim, ?_⟩
    intro i _ hi
    simp [word, Nat.eq_zero_of_le_zero hi]
  · exact (threshold_spec hb hab ha hs).2.2

/-- Two neighboring counts certify optimality for any threshold in [1,s]. -/
theorem diff_eq_v_iff_local (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hj : 1 ≤ j) (hjs : j ≤ s) :
    diff a b s j = v (bern a) (bern b) s ↔
      word a s (j - 1) ≤ word b s (j - 1) ∧ word b s j ≤ word a s j := by
  rw [diff_eq_v_iff]
  constructor
  · intro h
    exact ⟨h.1 _ (by omega) (by omega), h.2 _ le_rfl hjs⟩
  · rintro ⟨lo, hi⟩
    exact ⟨fun _ hij _ => low_down hb hab ha lo (by omega) (by omega),
      fun _ hji his => high_up hb hab ha hi hji his⟩

/-- Every count separating two different maximizers is tied. -/
theorem tie_between {k : ℕ} (h : diff a b s j = v (bern a) (bern b) s)
    (h' : diff a b s k = v (bern a) (bern b) s)
    (hji : j ≤ i) (hik : i < k) (his : i ≤ s) : word a s i = word b s i :=
  le_antisymm ((diff_eq_v_iff.mp h').1 i hik his) ((diff_eq_v_iff.mp h).2 i hji his)

theorem v_greatest_Icc (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (hs : 0 < s) :
    IsGreatest (diff a b s '' Set.Icc 1 s) (v (bern a) (bern b) s) := by
  obtain ⟨j, hj, hjs, hc⟩ := exists_cut hb hab ha hs
  refine ⟨⟨j, ⟨hj, hjs⟩, diff_eq_v_iff.mpr hc⟩, ?_⟩
  rintro _ ⟨i, _, rfl⟩
  exact diff_le_v a b s i

theorem v_greatest (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (s : ℕ) :
    IsGreatest (Set.range (diff a b s)) (v (bern a) (bern b) s) := by
  refine ⟨⟨threshold a b s, threshold_attains hb hab ha s⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact diff_le_v a b s i

/-- With the rows in either order, take the larger parameter first in the tail. -/
theorem v_greatest_any (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (s : ℕ) : IsGreatest (Set.range (diff (max a b) (min a b) s))
      (v (bern a) (bern b) s) := by
  rcases le_total b a with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact v_greatest hb.1 h ha.2 s
  · rw [max_eq_right h, min_eq_left h, v_swap]
    exact v_greatest ha.1 h hb.2 s

/-- Absolute tail differences give an order-free formulation. -/
theorem v_greatest_abs (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (s : ℕ) : IsGreatest (Set.range (fun j => |diff a b s j|)) (v (bern a) (bern b) s) := by
  have upper : ∀ j, |diff a b s j| ≤ v (bern a) (bern b) s := by
    intro j
    apply abs_le.mpr
    refine ⟨neg_le.mp ?_, diff_le_v a b s j⟩
    rw [v_swap, diff, neg_sub]
    exact diff_le_v b a s j
  obtain ⟨j, e⟩ := (v_greatest_any ha hb s).1
  refine ⟨⟨j, le_antisymm (upper j) ?_⟩, ?_⟩
  · rw [← e]
    rcases le_total b a with h | h
    · rw [max_eq_left h, min_eq_right h]
      exact le_abs_self _
    · rw [max_eq_right h, min_eq_left h, diff, ← neg_sub]
      exact neg_le_abs _
  · rintro _ ⟨i, rfl⟩
    exact upper i

/-- With the wrong orientation no upper tail attains TV in positive length. -/
theorem reversed_strict (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hs : 0 < s) (j : ℕ) : diff a b s j < v (bern a) (bern b) s := by
  refine (diff_le_v a b s j).lt_of_ne fun e => ?_
  rw [diff_eq_v_iff] at e
  by_cases hj : j ≤ s
  · have h := e.2 s hj le_rfl
    simp only [word, tsub_self, pow_zero, mul_one] at h
    exact (not_lt_of_ge h) (pow_lt_pow_left hab ha hs.ne')
  · have h := e.1 0 (by omega) (Nat.zero_le s)
    simp only [word, pow_zero, one_mul, Nat.sub_zero] at h
    exact (not_lt_of_ge h) (pow_lt_pow_left (sub_lt_sub_left hab 1) (sub_nonneg.mpr hb) hs.ne')

/-- Starting with any maximizing j in the usual range gives a maximizing j or
j+1 one trial later. This includes the two degenerate gaps. -/
theorem next_maximizer (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (hj : j ≤ s + 1)
    (h : diff a b s j = v (bern a) (bern b) s) :
    diff a b (s + 1) j = v (bern a) (bern b) (s + 1) ∨
    diff a b (s + 1) (j + 1) = v (bern a) (bern b) (s + 1) := by
  simp only [diff_eq_v_iff] at h ⊢
  exact h.extend hb hab ha hj

private lemma one_pos (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ 1) (hd : a - b < 1)
    (s i : ℕ) : 0 < word a s i ∨ 0 < word b s i := by
  rcases ha.eq_or_lt with rfl | h
  · right
    exact mul_pos (pow_pos (by linarith : 0 < b) _) (pow_pos (sub_pos.mpr hab) _)
  · left
    exact mul_pos (pow_pos (hb.trans_lt hab) _) (pow_pos (sub_pos.mpr h) _)

/-- For a nontrivial gap the step bound holds for *every* pair of maximizing
thresholds. No uniqueness or exclusion of tied counts is required. -/
theorem adjacent_maximizers {k : ℕ} (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ 1)
    (hd : a - b < 1) (hj : j ≤ s + 1)
    (h : diff a b s j = v (bern a) (bern b) s)
    (h' : diff a b (s + 1) k = v (bern a) (bern b) (s + 1)) :
    k = j ∨ k = j + 1 := by
  rw [diff_eq_v_iff] at h h'
  have lo : j ≤ k := by
    by_contra! hkj
    have e := h.1 k hkj (by omega)
    have pos := (one_pos hb hab ha hd s k).elim (fun hp => hp.trans_le e) id
    have f := h'.2 k le_rfl (by omega)
    rw [word_miss b (by omega : k ≤ s), word_miss a (by omega : k ≤ s)] at f
    exact (not_lt_of_ge f) ((mul_le_mul_of_nonneg_left e (sub_nonneg.mpr ha)).trans_lt
      (mul_lt_mul_of_pos_right (sub_lt_sub_left hab 1) pos))
  have hi : k ≤ j + 1 := by
    by_contra! hjk
    have hj' : j ≤ s := by
      by_contra! hsj
      have f := h'.1 (s + 1) (by omega) le_rfl
      simp only [word, tsub_self, pow_zero, mul_one] at f
      exact (not_lt_of_ge f) (pow_lt_pow_left hab hb (by omega))
    have e := h.2 j le_rfl hj'
    have pos := (one_pos hb hab ha hd s j).elim id (fun hp => hp.trans_le e)
    have f := h'.1 (j + 1) hjk (by omega)
    rw [word_hit, word_hit] at f
    exact (not_lt_of_ge f) ((mul_le_mul_of_nonneg_left e hb).trans_lt
      (mul_lt_mul_of_pos_right hab pos))
  omega

/-- At gap zero, unrestricted independent choices can violate adjacency. -/
theorem equal_all (p : ℝ) (s j : ℕ) : diff p p s j = v (bern p) (bern p) s :=
  diff_eq_v_iff.mpr ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩

/-- At gap one every threshold from 1 through s is optimal. -/
theorem separated_all (hj : 1 ≤ j) (hjs : j ≤ s) :
    diff 1 0 s j = v (bern 1) (bern 0) s := by
  rw [diff_eq_v_iff]
  constructor
  · intro i hij _
    have h : word 1 s i = 0 := by
      simp [word, zero_pow (by omega : s - i ≠ 0)]
    rw [h]
    exact word_nonneg le_rfl zero_le_one _ _
  · intro i hji _
    have h : word 0 s i = 0 := by
      simp [word, zero_pow (by omega : i ≠ 0)]
    rw [h]
    exact word_nonneg zero_le_one le_rfl _ _

/-! ## Adding a trial to a fixed test -/

theorem tail_zero (p : ℝ) (s : ℕ) : tail p s 0 = 1 := by
  simpa [tail] using mass_total p s

theorem tail_split (p : ℝ) (hj : j ≤ s) :
    tail p s j = tail p s (j + 1) + mass p s j := by
  have one : (∑ i ∈ range (s + 1), if i = j then mass p s i else 0) = mass p s j := by
    rw [sum_ite_eq', if_pos (mem_range.mpr (Nat.lt_succ_of_le hj))]
  unfold tail
  rw [← one, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.ne, not_le.mpr h, show ¬ j + 1 ≤ i from by omega]
  · simp
  · simp [h.le, show j + 1 ≤ i from h, h.ne']

theorem mass_step (p : ℝ) (s i : ℕ) :
    mass p (s + 1) (i + 1) = p * mass p s i + (1 - p) * mass p s (i + 1) := by
  unfold mass
  rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, word_hit]
  by_cases hi : i + 1 ≤ s
  · have h := word_miss p hi
    rw [word_hit] at h
    rw [mul_left_comm (1 - p), ← h, mul_left_comm p]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hi), Nat.cast_zero]
    ring

/-- Conditional on the final trial, the previous threshold is j or j+1. -/
theorem tail_step (p : ℝ) (s j : ℕ) :
    tail p (s + 1) (j + 1) = p * tail p s j + (1 - p) * tail p s (j + 1) := by
  have shift : tail p s (j + 1) =
      ∑ i ∈ range (s + 1), if j ≤ i then mass p s (i + 1) else 0 := by
    have e := sum_range_succ' (fun i => if j + 1 ≤ i then mass p s i else 0) (s + 1)
    rw [sum_range_succ] at e
    simpa [tail, mass] using e
  rw [shift]
  unfold tail
  rw [sum_range_succ', mul_sum, mul_sum, ← sum_add_distrib]
  simp only [Nat.succ_le_succ_iff, if_neg (show ¬ j + 1 ≤ 0 from by omega), add_zero]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : j ≤ i <;> simp [h, mass_step]

/-- Only words one success short can change the event. -/
theorem tail_increment (p : ℝ) (hj : j ≤ s) :
    tail p (s + 1) (j + 1) = tail p s (j + 1) + p * mass p s j := by
  rw [tail_step, tail_split p hj]
  ring

theorem diff_increment (a b : ℝ) (hj : j ≤ s) :
    diff a b (s + 1) (j + 1) = diff a b s (j + 1) +
      (a * mass a s j - b * mass b s j) := by
  unfold diff
  rw [tail_increment a hj, tail_increment b hj]
  ring

/-! ## Equal likelihoods at a count -/

/-- An equality at j is equivalent to both neighboring cuts being optimal.
This includes zero-probability counts. -/
theorem tie_iff (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (hj : j ≤ s) :
    word a s j = word b s j ↔ Cut a b s j ∧ Cut a b s (j + 1) := by
  constructor
  · intro e
    exact ⟨⟨fun _ h _ => low_down hb hab ha e.le h.le hj,
      fun _ h hi => high_up hb hab ha e.ge h hi⟩,
      ⟨fun _ h _ => low_down hb hab ha e.le (Nat.le_of_lt_succ h) hj,
       fun _ h hi => high_up hb hab ha e.ge (by omega) hi⟩⟩
  · rintro ⟨h, h'⟩
    exact le_antisymm (h'.1 j (Nat.lt_succ_self _) hj) (h.2 j le_rfl hj)

theorem tie_prev_cut (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hj : j ≤ s + 1) (e : word a (s + 1) j = word b (s + 1) j) :
    Cut a b s j := by
  obtain ⟨h, h'⟩ := (tie_iff hb hab ha hj).mp e
  constructor
  · intro i hij hi
    exact low_of_hit hb hab ha (h'.1 (i + 1) (by omega) (by omega))
  · intro i hji hi
    exact high_of_miss hb hab ha hi (h.2 i hji (by omega))

theorem tie_next_cut (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hj : j ≤ s) (e : word a s j = word b s j) :
    Cut a b (s + 1) (j + 1) := by
  have h := ((tie_iff hb hab ha hj).mp e).1
  exact (h.step hb hab ha (by omega)).2 (low_miss hb hab ha hj e.le)

/-- The change in the threshold-j event cancels exactly at a tie in s trials. -/
theorem v_prev_of_tie (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hj : 1 ≤ j) (hjs : j ≤ s) (e : word a s j = word b s j) :
    v (bern a) (bern b) (s - 1) = v (bern a) (bern b) s := by
  cases s with
  | zero => omega
  | succ n =>
    cases j with
    | zero => omega
    | succ r =>
      have h := ((tie_iff hb hab ha hjs).mp e).1
      have h' := tie_prev_cut hb hab ha hjs e
      rw [Nat.add_sub_cancel, ← diff_eq_v_iff.mpr h', ← diff_eq_v_iff.mpr h,
        diff_increment a b (by omega : r ≤ n)]
      rw [word_hit, word_hit] at e
      unfold mass
      rw [mul_left_comm a, mul_left_comm b, e, sub_self, add_zero]

theorem v_next_of_tie (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hj : j ≤ s) (e : word a s j = word b s j) :
    v (bern a) (bern b) (s + 1) = v (bern a) (bern b) s + (a - b) * mass a s j := by
  have h := ((tie_iff hb hab ha hj).mp e).2
  have h' := tie_next_cut hb hab ha hj e
  rw [← diff_eq_v_iff.mpr h', ← diff_eq_v_iff.mpr h, diff_increment a b hj]
  unfold mass
  rw [e, sub_mul]

/-- The two discrete equalities of (B), in the notation of the review. -/
theorem tie_identities (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hj : 1 ≤ j) (hjs : j < s)
    (e : a ^ j * (1 - a) ^ (s - j) = b ^ j * (1 - b) ^ (s - j)) :
    v (bern a) (bern b) (s - 1) = v (bern a) (bern b) s ∧
    v (bern a) (bern b) (s + 1) = v (bern a) (bern b) s +
      (a - b) * s.choose j * a ^ j * (1 - a) ^ (s - j) := by
  refine ⟨v_prev_of_tie hb hab ha hj hjs.le e, ?_⟩
  rw [v_next_of_tie hb hab ha hjs.le e]
  simp only [mass, word, mul_assoc]

theorem flip_tie (d : ℝ) (j : ℕ) :
    word ((1 + d) / 2) (2 * j) j = word ((1 - d) / 2) (2 * j) j := by
  unfold word
  rw [show 2 * j - j = j from by omega,
    show 1 - (1 + d) / 2 = (1 - d) / 2 from by ring,
    show 1 - (1 - d) / 2 = (1 + d) / 2 from by ring, mul_comm]

theorem fv_even {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (j : ℕ) :
    fv d (2 * j) = fv d (2 * j - 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  exact (v_prev_of_tie (by linarith) (by linarith) (by linarith) hj
    (by omega) (flip_tie d j)).symm

theorem fv_odd {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (j : ℕ) :
    fv d (2 * j + 1) = fv d (2 * j) + d * mass ((1 + d) / 2) (2 * j) j := by
  have h := v_next_of_tie (by linarith) (by linarith) (by linarith) (by omega) (flip_tie d j)
  rw [show (1 + d) / 2 - (1 - d) / 2 = d from by ring] at h
  exact h

/-! ## The beta kernel

The derivative of a count mass is a difference of consecutive masses of
one lower degree. This telescopes as the threshold increases. All identities
are polynomial, so no limiting argument is needed at 0 or 1.
-/

theorem hasDerivAt_mass_succ (s j : ℕ) (x : ℝ) :
    HasDerivAt (fun p => mass p (s + 1) (j + 1))
      (((s + 1 : ℕ) : ℝ) * mass x s j - ((s + 1 : ℕ) : ℝ) * mass x s (j + 1)) x := by
  have c₁ : ((s + 1 : ℕ) : ℝ) * s.choose j =
      ((s + 1).choose (j + 1) : ℝ) * (↑(j + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_mul_choose_eq s j
  have c₂ : ((s + 1 : ℕ) : ℝ) * s.choose (j + 1) =
      ((s + 1).choose (j + 1) : ℝ) * (↑(s - j) : ℝ) := by
    rw [mul_comm]
    have h := Nat.choose_mul_succ_eq s (j + 1)
    rw [Nat.add_sub_add_right] at h
    exact_mod_cast h
  have h := ((hasDerivAt_pow (j + 1) x).mul
    (((hasDerivAt_id' x).const_sub 1).pow (s - j))).const_mul
      ((s + 1).choose (j + 1) : ℝ)
  simp only [mass, word, Nat.add_sub_add_right]
  rw [← mul_assoc, c₁, ← mul_assoc _ _ (x ^ (j + 1) * _), c₂]
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.sub_sub]
  ring

theorem hasDerivAt_tail (hj : j ≤ s) (x : ℝ) :
    HasDerivAt (fun p => tail p (s + 1) (j + 1))
      (((s + 1 : ℕ) : ℝ) * mass x s j) x := by
  induction j with
  | zero =>
    have h : (fun p => tail p (s + 1) 1) = (fun p : ℝ => 1 - (1 - p) ^ (s + 1)) := by
      funext p
      have e := tail_split p (Nat.zero_le (s + 1))
      rw [tail_zero] at e
      rw [eq_sub_of_add_eq e.symm]
      simp [mass, word]
    rw [h]
    simpa [mass, word] using ((((hasDerivAt_id' x).const_sub 1).pow (s + 1)).const_sub 1)
  | succ j ih =>
    have h : (fun p => tail p (s + 1) (j + 1 + 1)) =
        (fun p => tail p (s + 1) (j + 1) - mass p (s + 1) (j + 1)) := by
      funext p
      exact eq_sub_of_add_eq (tail_split p (by omega : j + 1 ≤ s + 1)).symm
    rw [h]
    simpa only [sub_sub_cancel] using
      (ih (by omega)).sub (hasDerivAt_mass_succ s j x)

theorem diff_integral_mass (a b : ℝ) (hj : j ≤ s) :
    diff a b (s + 1) (j + 1) = ((s + 1 : ℕ) : ℝ) * ∫ x in b..a, mass x s j := by
  rw [← intervalIntegral.integral_const_mul]
  unfold diff
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_tail hj x)
  exact (continuous_const.mul (continuous_const.mul
    ((continuous_id.pow _).mul
      ((continuous_const.sub continuous_id).pow _)))).intervalIntegrable b a

/-- Formula for D in §3.1. The integral is oriented and the endpoints can
be arbitrary real numbers. -/
theorem diff_beta (a b : ℝ) (hj : 1 ≤ j) (hjs : j ≤ s) :
    diff a b s j = (s : ℝ) * (s - 1).choose (j - 1) *
      ∫ x in b..a, x ^ (j - 1) * (1 - x) ^ (s - j) := by
  cases s with
  | zero => omega
  | succ n =>
    cases j with
    | zero => omega
    | succ r =>
      rw [diff_integral_mass a b (by omega : r ≤ n)]
      simp only [mass, word, Nat.add_sub_cancel, Nat.add_sub_add_right,
        intervalIntegral.integral_const_mul, mul_assoc]

theorem v_next_integral_of_tie (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hj : j ≤ s) (e : word a s j = word b s j) :
    v (bern a) (bern b) (s + 1) = ((s + 1 : ℕ) : ℝ) * ∫ x in b..a, mass x s j := by
  rw [← diff_eq_v_iff.mpr (tie_next_cut hb hab ha hj e), diff_integral_mass a b hj]

/-! ## Dependency audit -/

#print axioms tail_event
#print axioms v_count
#print axioms diff_eq_v_iff
#print axioms diff_eq_v_iff_local
#print axioms threshold_attains
#print axioms threshold_step
#print axioms threshold_mono
#print axioms tie_between
#print axioms v_greatest_Icc
#print axioms v_greatest
#print axioms v_greatest_any
#print axioms v_greatest_abs
#print axioms reversed_strict
#print axioms next_maximizer
#print axioms adjacent_maximizers
#print axioms equal_all
#print axioms separated_all
#print axioms diff_increment
#print axioms tie_iff
#print axioms tie_identities
#print axioms fv_even
#print axioms fv_odd
#print axioms hasDerivAt_tail
#print axioms diff_beta
#print axioms v_next_integral_of_tie

end Switch.Repeat.Binomial
end
