import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Chapter 11, Proposition 5

Compare the overlap prices for a visible branch and either a tuple of
conditionally independent draws or the entire conditional probability law.
The output alphabet for the second experiment is the actual range of the
law table. No read protocol or operational optimum enters these definitions.
-/

noncomputable section

open Finset Filter
open scoped Classical Topology

namespace HandLaw

variable {I U V X : Type*}

/-- One row per record. Even a null branch has a normalized conditional row. -/
structure Model (I U V : Type*) [Fintype U] [Fintype V] where
  P : I → U → ℝ
  Q : I → U → V → ℝ
  P_nonneg : ∀ i u, 0 ≤ P i u
  Q_nonneg : ∀ i u v, 0 ≤ Q i u v
  P_sum : ∀ i, ∑ u, P i u = 1
  Q_sum : ∀ i u, ∑ v, Q i u v = 1

variable [Fintype I] [Nonempty I]

/-- Largest mass common to all entries of one output column. -/
def column (f : I → ℝ) : ℝ := univ.inf' univ_nonempty f

theorem column_le (f : I → ℝ) (i : I) : column f ≤ f i :=
  inf'_le f (mem_univ i)

theorem column_attained (f : I → ℝ) : ∃ i, column f = f i := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_inf' univ_nonempty f
  exact ⟨i, h⟩

theorem le_column {a : ℝ} {f : I → ℝ} (h : ∀ i, a ≤ f i) : a ≤ column f :=
  le_inf' _ _ fun i _ => h i

theorem column_mul (f : I → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    column (fun i => f i * c) = column f * c := by
  obtain ⟨j, hj⟩ := column_attained f
  apply le_antisymm
  · rw [hj]
    exact column_le _ j
  · exact le_column fun i => mul_le_mul_of_nonneg_right (column_le f i) hc

/-- Complement of the total columnwise overlap, for any finite output alphabet. -/
def price [Fintype X] (A : I → X → ℝ) : ℝ :=
  1 - ∑ x, column (fun i => A i x)

theorem price_mem_unit [Fintype X] (A : I → X → ℝ)
    (hn : ∀ i x, 0 ≤ A i x) (hs : ∀ i, ∑ x, A i x = 1) :
    price A ∈ Set.Icc (0 : ℝ) 1 := by
  let j := Classical.arbitrary I
  constructor
  · apply sub_nonneg.mpr
    exact (sum_le_sum (fun x _ => column_le (fun i => A i x) j)).trans_eq (hs j)
  · exact sub_le_self _ (sum_nonneg fun x _ => le_column fun i => hn i x)

/-- A product over coordinates, including the empty product. -/
def iid (q : V → ℝ) {k : ℕ} (t : Fin k → V) : ℝ := ∏ j, q (t j)

theorem iid_nonneg {q : V → ℝ} (h : ∀ v, 0 ≤ q v) {k : ℕ} (t : Fin k → V) :
    0 ≤ iid q t := prod_nonneg fun j _ => h (t j)

theorem sum_iid [Fintype V] (q : V → ℝ) (k : ℕ) :
    ∑ t : Fin k → V, iid q t = (∑ v, q v) ^ k := by
  simpa only [iid, prod_const, card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (κ := fun _ : Fin k => V) (fun _ => q)).symm

namespace Model

variable [Fintype U] [Fintype V] (M : Model I U V)

/-- First-answer overlap, written C(u) in the chapter. -/
def C (u : U) : ℝ := column fun i => M.P i u

def varies (u : U) : Prop := ∃ a b, M.Q a u ≠ M.Q b u

def D : Finset U := univ.filter fun u => 0 < M.C u ∧ M.varies u

theorem mem_D (u : U) : u ∈ M.D ↔ 0 < M.C u ∧ M.varies u := by
  simp [D]

/-- Joint probability of the visible first answer and the whole tuple. -/
def drawRow (k : ℕ) (i : I) (x : U × (Fin k → V)) : ℝ :=
  M.P i x.1 * iid (M.Q i x.1) x.2

/-- Equal functions have the same label, even across different records. -/
abbrev Label := ↥(Set.range fun x : I × U => M.Q x.1 x.2)

def code (i : I) (u : U) : M.Label := ⟨M.Q i u, (i, u), rfl⟩

def lawRow (i : I) (x : U × M.Label) : ℝ :=
  if M.code i x.1 = x.2 then M.P i x.1 else 0

def drawPrice (k : ℕ) : ℝ := price (M.drawRow k)

def lawPrice : ℝ := price M.lawRow

def drawBranch (u : U) (k : ℕ) : ℝ :=
  ∑ t : Fin k → V, column (fun i => M.drawRow k i (u, t))

def lawBranch (u : U) : ℝ :=
  ∑ l : M.Label, column (fun i => M.lawRow i (u, l))

theorem drawRow_nonneg (k : ℕ) (i : I) (x : U × (Fin k → V)) :
    0 ≤ M.drawRow k i x :=
  mul_nonneg (M.P_nonneg i x.1) (iid_nonneg (M.Q_nonneg i x.1) x.2)

theorem lawRow_nonneg (i : I) (x : U × M.Label) : 0 ≤ M.lawRow i x := by
  unfold lawRow
  split
  · exact M.P_nonneg i x.1
  · exact le_rfl

theorem drawRow_marginal (k : ℕ) (i : I) (u : U) :
    ∑ t, M.drawRow k i (u, t) = M.P i u := by
  simp only [drawRow, ← mul_sum, sum_iid, M.Q_sum, one_pow, mul_one]

theorem lawRow_marginal (i : I) (u : U) :
    ∑ l, M.lawRow i (u, l) = M.P i u := by
  simp [lawRow]

theorem drawRow_sum (k : ℕ) (i : I) : ∑ x, M.drawRow k i x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [M.drawRow_marginal, M.P_sum]

theorem lawRow_sum (i : I) : ∑ x, M.lawRow i x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [M.lawRow_marginal, M.P_sum]

theorem drawPrice_mem_unit (k : ℕ) : M.drawPrice k ∈ Set.Icc (0 : ℝ) 1 :=
  price_mem_unit _ (M.drawRow_nonneg k) (M.drawRow_sum k)

theorem lawPrice_mem_unit : M.lawPrice ∈ Set.Icc (0 : ℝ) 1 :=
  price_mem_unit _ M.lawRow_nonneg M.lawRow_sum

/-! ### Removing the branches that agree -/

theorem C_nonneg (u : U) : 0 ≤ M.C u :=
  le_column fun i => M.P_nonneg i u

theorem drawBranch_nonneg (u : U) (k : ℕ) : 0 ≤ M.drawBranch u k :=
  sum_nonneg fun t _ => le_column fun i => M.drawRow_nonneg k i (u, t)

theorem drawBranch_le_C (u : U) (k : ℕ) : M.drawBranch u k ≤ M.C u := by
  apply le_column
  intro i
  exact (sum_le_sum fun t _ => column_le (fun j => M.drawRow k j (u, t)) i).trans_eq
    (M.drawRow_marginal k i u)

theorem drawBranch_zero (u : U) : M.drawBranch u 0 = M.C u := by
  simp [drawBranch, drawRow, iid, C]

theorem drawBranch_constant {u : U} (h : ¬ M.varies u) (k : ℕ) :
    M.drawBranch u k = M.C u := by
  let a := Classical.arbitrary I
  have he : ∀ i, M.Q i u = M.Q a u := fun i => by
    by_contra hne
    exact h ⟨i, a, hne⟩
  calc
    M.drawBranch u k = ∑ t : Fin k → V, M.C u * iid (M.Q a u) t := by
      apply sum_congr rfl
      intro t _
      simp only [drawRow, he]
      exact column_mul _ (iid_nonneg (M.Q_nonneg a u) t)
    _ = M.C u := by rw [← mul_sum, sum_iid, M.Q_sum, one_pow, mul_one]

theorem lawBranch_constant {u : U} (h : ¬ M.varies u) :
    M.lawBranch u = M.C u := by
  let a := Classical.arbitrary I
  have he : ∀ i, M.code i u = M.code a u := fun i => by
    apply Subtype.ext
    change M.Q i u = M.Q a u
    by_contra hne
    exact h ⟨i, a, hne⟩
  calc
    M.lawBranch u = ∑ l : M.Label, if M.code a u = l then M.C u else 0 := by
      apply sum_congr rfl
      intro l _
      by_cases hl : M.code a u = l
      · simp only [lawRow, he, if_pos hl, C]
      · simp only [lawRow, he, if_neg hl]
        obtain ⟨_, hz⟩ := column_attained (fun _ : I => (0 : ℝ))
        exact hz
    _ = M.C u := by simp

theorem lawBranch_varies {u : U} (h : M.varies u) : M.lawBranch u = 0 := by
  obtain ⟨a, b, hab⟩ := h
  apply sum_eq_zero
  intro l _
  have hw : ∃ i, M.code i u ≠ l := by
    by_cases ha : M.code a u = l
    · exact ⟨b, fun hb => hab (congrArg Subtype.val (ha.trans hb.symm))⟩
    · exact ⟨a, ha⟩
  obtain ⟨i, hi⟩ := hw
  apply le_antisymm
  · exact (column_le (fun j => M.lawRow j (u, l)) i).trans_eq (if_neg hi)
  · exact le_column fun j => M.lawRow_nonneg j (u, l)

theorem branch_difference (u : U) (k : ℕ) :
    M.drawBranch u k - M.lawBranch u = if u ∈ M.D then M.drawBranch u k else 0 := by
  by_cases hv : M.varies u
  · rw [M.lawBranch_varies hv, sub_zero]
    by_cases hp : 0 < M.C u
    · exact (if_pos ((M.mem_D u).mpr ⟨hp, hv⟩)).symm
    · have hz := le_antisymm ((M.drawBranch_le_C u k).trans (le_of_not_gt hp))
        (M.drawBranch_nonneg u k)
      simp [hz]
  · have hn : u ∉ M.D := fun hm => hv ((M.mem_D u).mp hm).2
    rw [if_neg hn, M.drawBranch_constant hv, M.lawBranch_constant hv, sub_self]

theorem drawPrice_eq (k : ℕ) : M.drawPrice k = 1 - ∑ u, M.drawBranch u k := by
  unfold drawPrice price
  rw [Fintype.sum_prod_type]
  rfl

theorem lawPrice_eq : M.lawPrice = 1 - ∑ u, M.lawBranch u := by
  unfold lawPrice price
  rw [Fintype.sum_prod_type]
  rfl

/-- Equation (11), also valid for the empty tuple. -/
theorem gap_formula (k : ℕ) :
    M.lawPrice - M.drawPrice k = ∑ u ∈ M.D, M.drawBranch u k := by
  rw [M.lawPrice_eq, M.drawPrice_eq, sub_sub_sub_cancel_left, ← sum_sub_distrib]
  simp only [M.branch_difference, ← sum_filter]
  simp only [D, filter_filter, mem_filter, mem_univ, true_and]

theorem gap_nonneg (k : ℕ) : 0 ≤ M.lawPrice - M.drawPrice k := by
  rw [M.gap_formula]
  exact sum_nonneg fun u _ => M.drawBranch_nonneg u k

theorem law_surcharge : M.lawPrice - M.drawPrice 0 = ∑ u ∈ M.D, M.C u := by
  simp only [M.gap_formula, M.drawBranch_zero]

/-! ### Marginalizing one coordinate before taking the minimum -/

theorem drawBranch_succ_le (u : U) (k : ℕ) :
    M.drawBranch u (k + 1) ≤ M.drawBranch u k := by
  unfold drawBranch
  rw [← (Equiv.piFinSucc k V).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_le_sum
  intro t _
  apply le_column
  intro i
  refine (sum_le_sum fun v _ => column_le _ i).trans_eq ?_
  simp only [Equiv.piFinSucc_symm_apply, drawRow, iid, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, ← mul_sum, ← sum_mul, M.Q_sum, one_mul]

theorem drawPrice_monotone : Monotone M.drawPrice := by
  apply monotone_nat_of_le_succ
  intro k
  rw [M.drawPrice_eq, M.drawPrice_eq]
  exact sub_le_sub_left (sum_le_sum fun u _ => M.drawBranch_succ_le u k) 1

end Model

theorem positive_sum_iff {s : Finset X} {f : X → ℝ} (h : ∀ x ∈ s, 0 ≤ f x) :
    0 < ∑ x ∈ s, f x ↔ ∃ x ∈ s, 0 < f x := by
  refine ⟨fun hs => ?_, sum_pos' h⟩
  by_contra hn
  have hz : ∑ x ∈ s, f x = 0 := by
    apply sum_eq_zero
    intro x hx
    exact le_antisymm (le_of_not_gt fun hp => hn ⟨x, hx, hp⟩) (h x hx)
  exact hs.ne' hz

namespace Model

variable [Fintype U] [Fintype V] (M : Model I U V)

/-! ### A shared support point is necessary and sufficient at every positive horizon -/

theorem drawBranch_pos_iff (u : U) {k : ℕ} (hk : 0 < k) :
    0 < M.drawBranch u k ↔ 0 < M.C u ∧ ∃ v, ∀ i, 0 < M.Q i u v := by
  have hn : ∀ t ∈ (univ : Finset (Fin k → V)),
      0 ≤ column (fun i => M.drawRow k i (u, t)) :=
    fun t _ => le_column fun i => M.drawRow_nonneg k i (u, t)
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := (positive_sum_iff hn).mp h
    let j : Fin k := ⟨0, hk⟩
    refine ⟨h.trans_le (M.drawBranch_le_C u k), t j, fun i => ?_⟩
    have hp := ht.trans_le (column_le (fun a => M.drawRow k a (u, t)) i)
    by_contra hv
    have hz := le_antisymm (le_of_not_gt hv) (M.Q_nonneg i u (t j))
    have hz' : iid (M.Q i u) t = 0 := prod_eq_zero (mem_univ j) hz
    exact hp.ne' (by simp only [drawRow, hz', mul_zero])
  · rintro ⟨hc, v, hv⟩
    let t : Fin k → V := fun _ => v
    apply (positive_sum_iff hn).mpr
    refine ⟨t, mem_univ _, ?_⟩
    obtain ⟨i, hi⟩ := column_attained (fun a => M.drawRow k a (u, t))
    rw [hi]
    exact mul_pos (hc.trans_le (column_le (fun a => M.P a u) i))
      (prod_pos fun _ _ => hv i)

theorem gap_pos_iff {k : ℕ} (hk : 0 < k) :
    0 < M.lawPrice - M.drawPrice k ↔
      ∃ u ∈ M.D, ∃ v, ∀ i, 0 < M.Q i u v := by
  rw [M.gap_formula, positive_sum_iff (fun u _ => M.drawBranch_nonneg u k)]
  constructor
  · rintro ⟨u, hu, hp⟩
    exact ⟨u, hu, ((M.drawBranch_pos_iff u hk).mp hp).2⟩
  · rintro ⟨u, hu, hv⟩
    exact ⟨u, hu, (M.drawBranch_pos_iff u hk).mpr ⟨((M.mem_D u).mp hu).1, hv⟩⟩

theorem gap_zero_iff_one {k : ℕ} (hk : 0 < k) :
    M.lawPrice - M.drawPrice k = 0 ↔ M.lawPrice - M.drawPrice 1 = 0 := by
  have hp := (M.gap_pos_iff hk).trans (M.gap_pos_iff Nat.one_pos).symm
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun h1 => (hp.mpr h1).ne' h) (M.gap_nonneg 1)
  · intro h
    exact le_antisymm (le_of_not_gt fun hk' => (hp.mp hk').ne' h) (M.gap_nonneg k)

theorem finite_equality_iff :
    (∃ k : ℕ, 0 < k ∧ M.drawPrice k = M.lawPrice) ↔ M.drawPrice 1 = M.lawPrice := by
  constructor
  · rintro ⟨k, hk, he⟩
    exact (sub_eq_zero.mp ((M.gap_zero_iff_one hk).mp (sub_eq_zero.mpr he.symm))).symm
  · exact fun he => ⟨1, Nat.one_pos, he⟩

end Model

/-! ### A pair of distinct rows gives exponential decay -/

def affinity [Fintype V] (p q : V → ℝ) : ℝ := ∑ v, Real.sqrt (p v * q v)

theorem affinity_nonneg [Fintype V] (p q : V → ℝ) : 0 ≤ affinity p q :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- Pointwise AM-GM is strict at a coordinate where the rows differ. -/
theorem affinity_lt_one [Fintype V] {p q : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v)
    (sp : ∑ v, p v = 1) (sq : ∑ v, q v = 1) (hne : p ≠ q) :
    affinity p q < 1 := by
  have hle (v : V) : Real.sqrt (p v * q v) ≤ (p v + q v) / 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨div_nonneg (add_nonneg (hp v) (hq v)) zero_le_two, by nlinarith only [sq_nonneg (p v - q v)]⟩
  obtain ⟨w, hw⟩ := Classical.not_forall.mp (mt funext hne)
  have hlt : Real.sqrt (p w * q w) < (p w + q w) / 2 := by
    apply lt_of_pow_lt_pow_left 2 (div_nonneg (add_nonneg (hp w) (hq w)) zero_le_two)
    rw [Real.sq_sqrt (mul_nonneg (hp w) (hq w))]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hw)]
  calc
    affinity p q < ∑ v, (p v + q v) / 2 :=
      sum_lt_sum (fun v _ => hle v) ⟨w, mem_univ _, hlt⟩
    _ = 1 := by rw [← sum_div, sum_add_distrib, sp, sq]; norm_num

theorem column_le_geometric {f : I → ℝ} (h : ∀ i, 0 ≤ f i) (a b : I) :
    column f ≤ Real.sqrt (f a * f b) := by
  calc
    column f = Real.sqrt (column f * column f) := (Real.sqrt_mul_self (le_column h)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul (column_le f a) (column_le f b)
      (le_column h) (h a))

theorem iid_geometric {p q : V → ℝ} (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v)
    {k : ℕ} (t : Fin k → V) :
    Real.sqrt (iid p t * iid q t) = iid (fun v => Real.sqrt (p v * q v)) t := by
  have he : iid p t * iid q t = iid (fun v => Real.sqrt (p v * q v)) t ^ 2 := by
    unfold iid
    rw [← prod_mul_distrib, ← prod_pow]
    apply prod_congr rfl
    intro j _
    exact (Real.sq_sqrt (mul_nonneg (hp (t j)) (hq (t j)))).symm
  rw [he, Real.sqrt_sq (iid_nonneg (fun _ => Real.sqrt_nonneg _) t)]

namespace Model

variable [Fintype U] [Fintype V] (M : Model I U V)

/-- The chapter's branch bound, valid for every pair, including coincident rows. -/
theorem drawBranch_le_pair (u : U) (a b : I) (k : ℕ) :
    M.drawBranch u k ≤ Real.sqrt (M.P a u * M.P b u) *
      affinity (M.Q a u) (M.Q b u) ^ k := by
  unfold affinity
  rw [← sum_iid, mul_sum]
  apply sum_le_sum
  intro t _
  refine (column_le_geometric (fun i => M.drawRow_nonneg k i (u, t)) a b).trans_eq ?_
  simp only [drawRow]
  rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg (M.P_nonneg a u) (M.P_nonneg b u)),
    iid_geometric (M.Q_nonneg a u) (M.Q_nonneg b u)]

theorem P_le_one (i : I) (u : U) : M.P i u ≤ 1 :=
  (single_le_sum (fun v _ => M.P_nonneg i v) (mem_univ u)).trans_eq (M.P_sum i)

theorem branch_rate {u : U} (hu : M.varies u) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, M.drawBranch u k ≤ r ^ k := by
  obtain ⟨a, b, hab⟩ := hu
  refine ⟨affinity (M.Q a u) (M.Q b u), affinity_nonneg _ _,
    affinity_lt_one (M.Q_nonneg a u) (M.Q_nonneg b u) (M.Q_sum a u) (M.Q_sum b u) hab,
    fun k => (M.drawBranch_le_pair u a b k).trans ?_⟩
  have hp : Real.sqrt (M.P a u * M.P b u) ≤ 1 := by
    have hm := mul_le_mul (M.P_le_one a u) (M.P_le_one b u) (M.P_nonneg b u) zero_le_one
    simpa only [one_mul, Real.sqrt_one] using Real.sqrt_le_sqrt hm
  exact mul_le_of_le_one_left (pow_nonneg (affinity_nonneg _ _) k) hp

end Model

/-- A finite family admits a single rate. The empty family uses rate zero. -/
theorem uniform_rate (s : Finset U) (f : U → ℕ → ℝ)
    (h : ∀ u ∈ s, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, f u k ≤ r ^ k) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ u ∈ s, ∀ k : ℕ, f u k ≤ r ^ k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, zero_lt_one, by simp⟩
  | @insert u s _ ih =>
    obtain ⟨r, hr, hr', hfr⟩ := h u (mem_insert_self u s)
    obtain ⟨t, ht, ht', hft⟩ := ih (fun v hv => h v (mem_insert_of_mem hv))
    refine ⟨max r t, hr.trans (le_max_left _ _), max_lt hr' ht', ?_⟩
    intro v hv k
    rcases mem_insert.mp hv with rfl | hv'
    · exact (hfr k).trans (pow_le_pow_left hr (le_max_left _ _) k)
    · exact (hft v hv' k).trans (pow_le_pow_left ht (le_max_right _ _) k)

namespace Model

variable [Fintype U] [Fintype V] (M : Model I U V)

/-- The rate depends on the fixed model, never on the number of draws. -/
theorem gap_exponential :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ,
      M.lawPrice - M.drawPrice k ≤ (M.D.card : ℝ) * r ^ k := by
  obtain ⟨r, hr, hr', hf⟩ := uniform_rate M.D M.drawBranch
    (fun u hu => M.branch_rate ((M.mem_D u).mp hu).2)
  refine ⟨r, hr, hr', fun k => ?_⟩
  rw [M.gap_formula]
  simpa only [nsmul_eq_mul] using
    sum_le_card_nsmul M.D (fun u => M.drawBranch u k) (r ^ k) (fun u hu => hf u hu k)

theorem gap_tendsto_zero :
    Tendsto (fun k => M.lawPrice - M.drawPrice k) atTop (𝓝 0) := by
  obtain ⟨r, hr, hr', h⟩ := M.gap_exponential
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (M.D.card : ℝ)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht M.gap_nonneg h

theorem drawPrice_tendsto : Tendsto M.drawPrice atTop (𝓝 M.lawPrice) := by
  simpa only [sub_sub_cancel, sub_zero] using M.gap_tendsto_zero.const_sub M.lawPrice

/-- Proposition 5 at the level of the two overlap prices. -/
theorem proposition_five :
    Monotone M.drawPrice ∧ Tendsto M.drawPrice atTop (𝓝 M.lawPrice) ∧
    (∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ,
      M.lawPrice - M.drawPrice k ≤ (M.D.card : ℝ) * r ^ k) ∧
    ((∃ k : ℕ, 0 < k ∧ M.drawPrice k = M.lawPrice) ↔ M.drawPrice 1 = M.lawPrice) :=
  ⟨M.drawPrice_monotone, M.drawPrice_tendsto, M.gap_exponential, M.finite_equality_iff⟩

/-! ### Correctness conditional on each visible message -/

variable {W : Type*} [Fintype W]

/-- The recipient uses just the visible pair (u,w). Every positive-probability
message must induce the required continuation law for that record. -/
def ExactMessages (A : I → U × W → ℝ) (out : U → W → V → ℝ) : Prop :=
  (∀ i x, 0 ≤ A i x) ∧ (∀ i u, ∑ w, A i (u, w) = M.P i u) ∧
  ∀ i u w, 0 < A i (u, w) → out u w = M.Q i u

theorem lawRow_exact : M.ExactMessages M.lawRow (fun _ l => l.val) := by
  refine ⟨M.lawRow_nonneg, M.lawRow_marginal, ?_⟩
  intro i u l hp
  by_cases h : M.code i u = l
  · exact congrArg Subtype.val h.symm
  · simp only [lawRow, if_neg h, lt_self_iff_false] at hp

/-- A randomized message cannot improve the law price under this stronger promise. -/
theorem lawPrice_le_of_exact {A : I → U × W → ℝ} {out : U → W → V → ℝ}
    (h : M.ExactMessages A out) : M.lawPrice ≤ price A := by
  obtain ⟨_, hm, ho⟩ := h
  rw [M.lawPrice_eq]
  unfold price
  rw [Fintype.sum_prod_type]
  apply sub_le_sub_left
  apply sum_le_sum
  intro u _
  by_cases hv : M.varies u
  · rw [M.lawBranch_varies hv]
    apply sum_nonpos
    intro w _
    apply le_of_not_gt
    intro hp
    have he (i : I) := ho i u w (hp.trans_le (column_le (fun j => A j (u, w)) i))
    obtain ⟨a, b, hab⟩ := hv
    exact hab ((he a).symm.trans (he b))
  · rw [M.lawBranch_constant hv]
    apply le_column
    intro i
    exact (sum_le_sum fun w _ => column_le (fun j => A j (u, w)) i).trans_eq (hm i u)

/-- Sending the full record as the cache is sufficient for the three-price example. -/
def recordRow (i : I) (x : U × I) : ℝ :=
  if i = x.2 then M.P i x.1 else 0

theorem recordRow_exact : M.ExactMessages M.recordRow (fun u i => M.Q i u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i x
    simp only [recordRow]
    split
    · exact M.P_nonneg _ _
    · exact le_rfl
  · intro i u
    simp [recordRow]
  · intro i u j h
    by_cases e : i = j
    · rw [e]
    · simp only [recordRow, if_neg e, lt_self_iff_false] at h

theorem recordPrice_one [Nontrivial I] : price M.recordRow = 1 := by
  unfold price
  have he (x : U × I) : column (fun i => M.recordRow i x) = 0 := by
    obtain ⟨j, hj⟩ := exists_ne x.2
    apply le_antisymm
    · exact (column_le (fun i => M.recordRow i x) j).trans_eq (if_neg hj)
    · exact le_column fun i => M.recordRow_exact.1 i x
  simp only [he, sum_const_zero, sub_zero]

end Model

/-! ### The two signs in the chapter, with general Bernoulli parameter p -/

def tv [Fintype X] (p q : X → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

theorem column_bool (f : Bool → ℝ) : column f = (f false + f true - |f false - f true|) / 2 := by
  have hm : column f = min (f false) (f true) := by
    apply le_antisymm (le_min (column_le f false) (column_le f true))
    apply le_column
    intro i
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  rw [hm]
  rcases le_total (f false) (f true) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem price_bool [Fintype X] (A : Bool → X → ℝ) (hs : ∀ i, ∑ x, A i x = 1) :
    price A = tv (A false) (A true) := by
  simp only [price, tv, column_bool, ← sum_div, sum_sub_distrib, sum_add_distrib, hs]
  ring

namespace TwoSigns

def coin (p : ℝ) (v : Bool) : ℝ := if v then p else 1 - p

def model (p : ℝ) (h : p ∈ Set.Icc (0 : ℝ) 1) : Model Bool Bool Bool where
  P _ _ := 1 / 2
  Q i u := if u then coin (if i then 1 - p else p) else coin (1 / 2)
  P_nonneg := by intros; norm_num
  Q_nonneg := by
    obtain ⟨hl, hr⟩ := h
    intro i u v
    cases i <;> cases u <;> cases v <;> norm_num [coin] <;> linarith
  P_sum := by intro i; norm_num [Fintype.sum_bool]
  Q_sum := by
    intro i u
    cases u <;> simp [Fintype.sum_bool, coin]

variable (p : ℝ) (h : p ∈ Set.Icc (0 : ℝ) 1)

theorem branch_C (u : Bool) : (model p h).C u = 1 / 2 := by
  obtain ⟨_, he⟩ := column_attained (fun i => (model p h).P i u)
  exact he

theorem fair_constant : ¬ (model p h).varies false := by
  rintro ⟨_, _, hne⟩
  exact hne rfl

theorem varies_true (hne : p ≠ 1 / 2) : (model p h).varies true := by
  refine ⟨false, true, ?_⟩
  intro he
  have he' : p = 1 - p := congrFun he true
  exact hne (by linarith)

theorem law_half (hne : p ≠ 1 / 2) : (model p h).lawPrice = 1 / 2 := by
  rw [Model.lawPrice_eq, Fintype.sum_bool, Model.lawBranch_varies _ (varies_true p h hne),
    Model.lawBranch_constant _ (fair_constant p h), branch_C]
  norm_num

theorem draw_tv (k : ℕ) :
    (model p h).drawPrice k = 1 / 2 * tv
      (fun t : Fin k → Bool => iid (coin p) t)
      (fun t : Fin k → Bool => iid (coin (1 - p)) t) := by
  let A (i : Bool) (t : Fin k → Bool) := iid ((model p h).Q i true) t
  have hs (i) : ∑ t, A i t = 1 := by
    dsimp only [A]
    rw [sum_iid, Model.Q_sum, one_pow]
  have ht : (model p h).drawBranch true k = (∑ t, column (fun i => A i t)) * (1 / 2) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro t _
    change column (fun i => 1 / 2 * A i t) = _
    simp only [mul_comm (1 / 2 : ℝ)]
    exact column_mul _ (by norm_num)
  rw [Model.drawPrice_eq, Fintype.sum_bool, Model.drawBranch_constant _ (fair_constant p h),
    branch_C, ht]
  change _ = 1 / 2 * tv (A false) (A true)
  rw [← price_bool A hs]
  unfold price
  ring

theorem sum_tuple_succ {k : ℕ} (F : (Fin (k + 1) → Bool) → ℝ) :
    ∑ t, F t = (∑ t : Fin k → Bool, F (Fin.cons true t)) +
      ∑ t : Fin k → Bool, F (Fin.cons false t) := by
  rw [← (Equiv.piFinSucc k Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Equiv.piFinSucc_symm_apply]

theorem draw_one : (model p h).drawPrice 1 = |p - (1 - p)| / 2 := by
  rw [draw_tv]
  simp only [tv, sum_tuple_succ, Fintype.sum_unique, iid, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty, prod_empty, mul_one, coin,
    if_true, Bool.false_eq_true, if_false, sub_sub_cancel]
  rw [abs_sub_comm (1 - p) p]
  ring

theorem draw_two : (model p h).drawPrice 2 = (model p h).drawPrice 1 := by
  rw [draw_one, draw_tv]
  simp only [tv, sum_tuple_succ, Fintype.sum_unique, iid, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty, prod_empty, mul_one, coin,
    if_true, Bool.false_eq_true, if_false, sub_sub_cancel]
  rw [abs_sub_comm ((1 - p) * (1 - p)) (p * p),
    show p * p - (1 - p) * (1 - p) = p - (1 - p) by ring,
    mul_comm (1 - p) p, sub_self, abs_zero]
  ring

theorem draw_zero : (model p h).drawPrice 0 = 0 := by
  rw [Model.drawPrice_eq, Fintype.sum_bool, Model.drawBranch_zero, Model.drawBranch_zero,
    branch_C, branch_C]
  norm_num

/-- Positive overlap at the informative branch keeps every finite positive price
strictly below the law price, even though they converge to it. -/
theorem strict_saving (hl : 0 < p) (hr : p < 1) (hne : p ≠ 1 / 2)
    {k : ℕ} (hk : 0 < k) : (model p h).drawPrice k < (model p h).lawPrice := by
  apply sub_pos.mp
  apply (Model.gap_pos_iff _ hk).mpr
  refine ⟨true, (Model.mem_D _ _).mpr ⟨?_, varies_true p h hne⟩, true, ?_⟩
  · rw [branch_C]
    norm_num
  · intro i
    cases i
    · exact hl
    · exact sub_pos.mpr hr

/-- The numerical example and its two-draw plateau. -/
theorem chapter_prices :
    let N := model (1 / 3) (by constructor <;> norm_num)
    N.drawPrice 1 = 1 / 6 ∧ N.drawPrice 2 = 1 / 6 ∧ N.lawPrice = 1 / 2 ∧
      price N.recordRow = 1 := by
  dsimp only
  rw [draw_two, draw_one, law_half _ _ (by norm_num), Model.recordPrice_one]
  norm_num [abs_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)]

/-- The positive-horizon qualification is necessary. At p = 0 one draw
identifies the sign on the informative branch. The empty tuple carries no information. -/
theorem zero_horizon_counterexample :
    let N := model 0 (by constructor <;> norm_num)
    N.drawPrice 0 < N.lawPrice ∧ N.drawPrice 1 = N.lawPrice := by
  dsimp only
  rw [draw_zero, draw_one, law_half _ _ (by norm_num)]
  norm_num

end TwoSigns
end HandLaw

/- Print the dependencies of every theorem declared above. -/
#print axioms HandLaw.column_le
#print axioms HandLaw.column_attained
#print axioms HandLaw.le_column
#print axioms HandLaw.column_mul
#print axioms HandLaw.price_mem_unit
#print axioms HandLaw.iid_nonneg
#print axioms HandLaw.sum_iid
#print axioms HandLaw.Model.mem_D
#print axioms HandLaw.Model.drawRow_nonneg
#print axioms HandLaw.Model.lawRow_nonneg
#print axioms HandLaw.Model.drawRow_marginal
#print axioms HandLaw.Model.lawRow_marginal
#print axioms HandLaw.Model.drawRow_sum
#print axioms HandLaw.Model.lawRow_sum
#print axioms HandLaw.Model.drawPrice_mem_unit
#print axioms HandLaw.Model.lawPrice_mem_unit
#print axioms HandLaw.Model.C_nonneg
#print axioms HandLaw.Model.drawBranch_nonneg
#print axioms HandLaw.Model.drawBranch_le_C
#print axioms HandLaw.Model.drawBranch_zero
#print axioms HandLaw.Model.drawBranch_constant
#print axioms HandLaw.Model.lawBranch_constant
#print axioms HandLaw.Model.lawBranch_varies
#print axioms HandLaw.Model.branch_difference
#print axioms HandLaw.Model.drawPrice_eq
#print axioms HandLaw.Model.lawPrice_eq
#print axioms HandLaw.Model.gap_formula
#print axioms HandLaw.Model.gap_nonneg
#print axioms HandLaw.Model.law_surcharge
#print axioms HandLaw.Model.drawBranch_succ_le
#print axioms HandLaw.Model.drawPrice_monotone
#print axioms HandLaw.positive_sum_iff
#print axioms HandLaw.Model.drawBranch_pos_iff
#print axioms HandLaw.Model.gap_pos_iff
#print axioms HandLaw.Model.gap_zero_iff_one
#print axioms HandLaw.Model.finite_equality_iff
#print axioms HandLaw.affinity_nonneg
#print axioms HandLaw.affinity_lt_one
#print axioms HandLaw.column_le_geometric
#print axioms HandLaw.iid_geometric
#print axioms HandLaw.Model.drawBranch_le_pair
#print axioms HandLaw.Model.P_le_one
#print axioms HandLaw.Model.branch_rate
#print axioms HandLaw.uniform_rate
#print axioms HandLaw.Model.gap_exponential
#print axioms HandLaw.Model.gap_tendsto_zero
#print axioms HandLaw.Model.drawPrice_tendsto
#print axioms HandLaw.Model.proposition_five
#print axioms HandLaw.Model.lawRow_exact
#print axioms HandLaw.Model.lawPrice_le_of_exact
#print axioms HandLaw.Model.recordRow_exact
#print axioms HandLaw.Model.recordPrice_one
#print axioms HandLaw.column_bool
#print axioms HandLaw.price_bool
#print axioms HandLaw.TwoSigns.branch_C
#print axioms HandLaw.TwoSigns.fair_constant
#print axioms HandLaw.TwoSigns.varies_true
#print axioms HandLaw.TwoSigns.law_half
#print axioms HandLaw.TwoSigns.draw_tv
#print axioms HandLaw.TwoSigns.sum_tuple_succ
#print axioms HandLaw.TwoSigns.draw_one
#print axioms HandLaw.TwoSigns.draw_two
#print axioms HandLaw.TwoSigns.draw_zero
#print axioms HandLaw.TwoSigns.strict_saving
#print axioms HandLaw.TwoSigns.chapter_prices
#print axioms HandLaw.TwoSigns.zero_horizon_counterexample
