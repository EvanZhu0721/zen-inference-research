import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniform prices, lower bound

The vertices are all Boolean functions on a finite set of coordinates.
An arbitrary real test vector is allowed. All sums and costs are real.
The component model is the one in §1 of vanishing.md. Evidence need only
be nonnegative, so the proof also applies to lattice-valued evidence.
-/

open Finset Real

noncomputable section
namespace PriceRepair

abbrev Cube (I : Type*) := I → Bool

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ## Product rows and columns -/

def diff (x z : Cube I) : Finset I := univ.filter fun i => x i ≠ z i

def dist (t : I → ℝ) (x z : Cube I) : ℝ := ∑ i ∈ diff x z, t i

def entry (p : I → ℝ) (x z : Cube I) : ℝ := ∏ i ∈ diff x z, p i

def Z (p : I → ℝ) : ℝ := ∏ i, (1 + p i)

def off (p : I → ℝ) (x z : Cube I) : ℝ := if x = z then 0 else entry p x z

@[simp] theorem diff_self (x : Cube I) : diff x x = ∅ := by simp [diff]

theorem diff_symm (x z : Cube I) : diff x z = diff z x := by
  ext i
  simp [diff, ne_comm]

theorem diff_nonempty {x z : Cube I} (h : x ≠ z) : (diff x z).Nonempty := by
  by_contra hn
  apply h
  funext i
  by_contra hi
  exact hn ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

theorem dist_nonneg {t : I → ℝ} (ht : ∀ i, 0 ≤ t i) (x z : Cube I) :
    0 ≤ dist t x z := sum_nonneg fun i _ => ht i

theorem dist_triangle {t : I → ℝ} (ht : ∀ i, 0 ≤ t i) (x y z : Cube I) :
    dist t x z ≤ dist t x y + dist t y z := by
  unfold dist diff
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : x i = y i
  · simp [h]
  by_cases k : y i = z i
  · simp [k]
  by_cases l : x i = z i <;> simp [h, k, l, Ne.symm k, ht i, add_nonneg (ht i) (ht i)]

theorem row_sum (p : I → ℝ) (x : Cube I) : ∑ z, entry p x z = Z p := by
  let f := fun (i : I) (b : Bool) => if x i ≠ b then p i else 1
  calc
    _ = ∑ z : Cube I, ∏ i, f i (z i) := by simp only [entry, diff, prod_filter, f]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ = Z p := by
      apply prod_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      dsimp [f]
      cases x i <;> simp [add_comm]

theorem off_row (p : I → ℝ) (x : Cube I) : ∑ z, off p x z = Z p - 1 := by
  have h := sum_erase_eq_sub (f := entry p x) (mem_univ x)
  rw [row_sum] at h
  calc
    _ = ∑ z ∈ univ.erase x, entry p x z := by
      rw [← add_sum_erase _ _ (mem_univ x)]
      simp only [off, if_true, zero_add]
      exact sum_congr rfl fun z hz => if_neg (Ne.symm (mem_erase.mp hz).1)
    _ = Z p - 1 := by simpa [entry] using h

theorem off_symm (p : I → ℝ) (x z : Cube I) : off p x z = off p z x := by
  unfold off entry
  rw [diff_symm x z]
  by_cases h : x = z
  · simp [h]
  · simp [h, Ne.symm h]

theorem off_column (p : I → ℝ) (z : Cube I) : ∑ x, off p x z = Z p - 1 := by
  rw [← off_row p z]
  exact sum_congr rfl fun x _ => off_symm p x z

theorem off_nonneg {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (x z : Cube I) :
    0 ≤ off p x z := by
  unfold off
  split
  · exact le_rfl
  · exact prod_nonneg fun i _ => hp i

theorem Z_pos {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) : 0 < Z p :=
  prod_pos fun i _ => add_pos_of_pos_of_nonneg one_pos (hp i)

theorem Z_le_exp {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) : Z p ≤ exp (∑ i, p i) := by
  rw [exp_sum]
  exact prod_le_prod (fun i _ => add_nonneg zero_le_one (hp i))
    fun i _ => by rw [add_comm]; exact add_one_le_exp _

/-! ## Component law and its likelihood comparison -/

structure Component (I : Type*) where
  centre : Cube I
  t : I → ℝ
  ht : ∀ i, 0 ≤ t i

namespace Component

def flat : Component I := ⟨fun _ => false, fun _ => 0, fun _ => le_rfl⟩

variable (c : Component I)

def K (x : Cube I) : ℝ := exp (-dist c.t c.centre x) / Z (fun i => exp (-c.t i))

theorem K_pos (x : Cube I) : 0 < c.K x :=
  div_pos (exp_pos _) (Z_pos fun _ => (exp_pos _).le)

theorem K_sum : ∑ x, c.K x = 1 := by
  unfold K
  rw [← sum_div]
  simp only [dist, ← sum_neg_distrib, exp_sum]
  rw [show (∑ x, ∏ i ∈ diff c.centre x, exp (-c.t i)) = Z (fun i => exp (-c.t i))
        from row_sum _ _]
  exact div_self (Z_pos fun _ => (exp_pos _).le).ne'

theorem likelihood (x z : Cube I) : c.K x * exp (-dist c.t x z) ≤ c.K z := by
  unfold K
  rw [div_mul_eq_mul_div, ← exp_add]
  apply div_le_div_of_nonneg_right _ (Z_pos fun _ => (exp_pos _).le).le
  exact exp_le_exp.mpr (by linarith only [dist_triangle c.ht c.centre x z])

end Component

/-! ## Cost comparison and normalization -/

theorem evidence_loss (t : ℝ) :
    t * (1 - tanh (t / 2)) ≤ 2 / exp 1 := by
  have he := exp_pos t
  have hid : tanh (t / 2) = (exp t - 1) / (exp t + 1) := by
    rw [tanh_eq_sinh_div_cosh]
    apply (div_eq_div_iff (cosh_pos _).ne' (by linarith only [he])).mpr
    rw [sinh_eq, cosh_eq]
    have h : exp t * exp (-(t / 2)) = exp (t / 2) := by
      rw [← exp_add, show t + -(t / 2) = t / 2 by ring]
    linarith only [h]
  have hte : t * exp 1 ≤ exp t := by
    rw [← le_div_iff (exp_pos _), ← exp_sub]
    linarith only [add_one_le_exp (t - 1)]
  rw [hid]
  have he' : 0 < exp t + 1 := by linarith only [he]
  rw [one_sub_div he'.ne', ← mul_div_assoc]
  apply (div_le_div_iff he' (exp_pos _)).mpr
  linarith only [hte]

structure Prices (I : Type*) where
  w : I → ℝ
  hw : ∀ i, 0 < w i
  ρ : Cube I → ℝ
  hρ : ∀ x, 0 < ρ x
  v : Cube I → ℝ

namespace Prices

variable (d : Prices I)

def W : ℝ := ∑ i, d.w i

def γ : ℝ := 4 * d.W

def p (i : I) : ℝ := d.w i / d.W

def shift (i : I) : ℝ := log (1 / d.p i)

def H : ℝ := ∑ i, d.p i * d.shift i

def cost (t : I → ℝ) : ℝ := ∑ i, d.w i * t i

def C (c : Component I) : ℝ := ∑ i, d.w i * c.t i * tanh (c.t i / 2)

theorem cost_comparison (c : Component I) :
    d.cost c.t - 2 * d.W / exp 1 ≤ d.C c := by
  have h : d.cost c.t - d.C c ≤ d.W * (2 / exp 1) := by
    unfold cost C W
    rw [← sum_sub_distrib, sum_mul]
    apply sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left (evidence_loss (c.t i)) (d.hw i).le using 1
    ring
  rw [← mul_div_assoc, mul_comm d.W] at h
  linarith only [h]

variable [Nonempty I]

theorem W_pos : 0 < d.W := sum_pos (fun i _ => d.hw i) univ_nonempty

theorem γ_pos : 0 < d.γ := mul_pos (by norm_num) d.W_pos

theorem p_pos (i : I) : 0 < d.p i := div_pos (d.hw i) d.W_pos

theorem p_sum : ∑ i, d.p i = 1 := by
  unfold p
  rw [← sum_div]
  exact div_self d.W_pos.ne'

theorem Z_bound : Z d.p ≤ exp 1 := by
  simpa only [d.p_sum] using Z_le_exp (fun i => (d.p_pos i).le)

theorem shift_nonneg (i : I) : 0 ≤ d.shift i := by
  apply log_nonneg
  rw [le_div_iff (d.p_pos i), one_mul, ← d.p_sum]
  exact single_le_sum (f := d.p) (fun j _ => (d.p_pos j).le) (mem_univ i)

theorem shift_exp (x z : Cube I) : exp (-dist d.shift x z) = entry d.p x z := by
  unfold dist entry
  rw [← sum_neg_distrib, exp_sum]
  apply prod_congr rfl
  intro i _
  simp [shift, exp_log (d.p_pos i)]

theorem shift_cost : d.cost d.shift = d.W * d.H := by
  unfold cost H
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc, p, mul_div_cancel₀ _ d.W_pos.ne']

/-! ## The covering program and a feasible repair -/

def cap (x z : Cube I) : ℝ :=
  max 1 (max (d.ρ x / d.ρ z) ((d.v x - d.v z) / d.γ))

def b (x z : Cube I) : ℝ := log (d.cap x z)

def Feasible (x : Cube I) (u : I → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ ∀ z, z ≠ x → d.b x z ≤ dist u x z

def values (x : Cube I) : Set ℝ := {r | ∃ u, d.Feasible x u ∧ d.cost u = r}

def F (x : Cube I) : ℝ := sInf (d.values x)

def η : ℝ := univ.sup' univ_nonempty fun x => |d.v x - d.F x|

def T' (t : I → ℝ) : ℝ := d.cost t + d.W * d.H + d.η

/-- The diagonal contributes exactly zero. -/
def a (t : I → ℝ) (x : Cube I) : ℝ :=
  univ.sup' univ_nonempty fun z =>
    max (d.b x z - dist t x z - dist d.shift x z) 0

def repair (t : I → ℝ) (x : Cube I) (i : I) : ℝ := t i + d.shift i + d.a t x

@[simp] theorem b_self (x : Cube I) : d.b x x = 0 := by
  simp [b, cap, div_self (d.hρ x).ne']

theorem a_dominates (t : I → ℝ) (x z : Cube I) :
    max (d.b x z - dist t x z - dist d.shift x z) 0 ≤ d.a t x :=
  le_sup' (fun y => max (d.b x y - dist t x y - dist d.shift x y) 0) (mem_univ z)

theorem a_nonneg (t : I → ℝ) (x : Cube I) : 0 ≤ d.a t x :=
  le_trans (le_max_right _ _) (d.a_dominates t x x)

theorem a_witness (t : I → ℝ) (x : Cube I) (ha : 0 < d.a t x) :
    ∃ z, x ≠ z ∧ d.a t x = d.b x z - dist t x z - dist d.shift x z := by
  obtain ⟨z, _, hz⟩ := exists_mem_eq_sup' univ_nonempty
    (fun y => max (d.b x y - dist t x y - dist d.shift x y) 0)
  change d.a t x = max (d.b x z - dist t x z - dist d.shift x z) 0 at hz
  rw [hz] at ha
  have hp := (lt_max_iff.mp ha).resolve_right (lt_irrefl _)
  refine ⟨z, ?_, hz.trans (max_eq_left hp.le)⟩
  intro h
  subst z
  simp [dist] at hp

theorem feasible_repair (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (x : Cube I) :
    d.Feasible x (d.repair t x) := by
  refine ⟨fun i => add_nonneg (add_nonneg (ht i) (d.shift_nonneg i)) (d.a_nonneg t x), ?_⟩
  intro z hzx
  obtain ⟨i, hi⟩ := diff_nonempty (Ne.symm hzx)
  have hsum : d.a t x ≤ ∑ _j ∈ diff x z, d.a t x :=
    single_le_sum (f := fun _ => d.a t x) (fun _ _ => d.a_nonneg t x) hi
  have h := (le_max_left _ _).trans (d.a_dominates t x z)
  unfold dist at h ⊢
  simp only [repair, sum_add_distrib]
  linarith only [h, hsum]

theorem repair_cost (t : I → ℝ) (x : Cube I) :
    d.cost (d.repair t x) = d.cost t + d.W * d.H + d.W * d.a t x := by
  rw [← d.shift_cost]
  simp only [cost, repair, mul_add, sum_add_distrib, W, sum_mul]

theorem F_le (x : Cube I) (u : I → ℝ) (hu : d.Feasible x u) : d.F x ≤ d.cost u := by
  apply csInf_le _ (show d.cost u ∈ d.values x from ⟨u, hu, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact sum_nonneg fun i _ => mul_nonneg (d.hw i).le (ht.1 i)

theorem repaired_price (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (x : Cube I) :
    d.v x - d.T' t ≤ d.W * d.a t x := by
  have hr := d.F_le x _ (d.feasible_repair t ht x)
  rw [d.repair_cost] at hr
  have hη : |d.v x - d.F x| ≤ d.η :=
    le_sup' (fun y => |d.v y - d.F y|) (mem_univ x)
  unfold T'
  linarith only [hr, (le_abs_self _).trans hη]

/-- The infimum in F is the actual minimum in (1). A feasible point
bounds each coordinate of every competitor with no greater cost. -/
theorem F_min (x : Cube I) : IsLeast (d.values x) (d.F x) := by
  let u₀ := d.repair (fun _ => 0) x
  have h₀ : d.Feasible x u₀ := d.feasible_repair _ (fun _ => le_rfl) x
  let box := Set.Icc (0 : I → ℝ) (fun i => d.cost u₀ / d.w i)
  have hbox : ∀ u, d.Feasible x u → d.cost u ≤ d.cost u₀ → u ∈ box := by
    intro u hu h
    refine ⟨hu.1, fun i => ?_⟩
    apply (le_div_iff (d.hw i)).mpr
    rw [mul_comm]
    exact le_trans (single_le_sum (f := fun j => d.w j * u j)
      (fun j _ => mul_nonneg (d.hw j).le (hu.1 j)) (mem_univ i)) h
  have hclosed : IsClosed {u | d.Feasible x u} := by
    rw [show {u | d.Feasible x u} =
      (⋂ i, {u : I → ℝ | 0 ≤ u i}) ∩
      (⋂ z, ⋂ _ : z ≠ x, {u | d.b x z ≤ dist u x z}) by ext u; simp [Feasible]]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · refine isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le continuous_const ?_
      exact continuous_finset_sum _ fun i _ => continuous_apply i
  have hcost : Continuous d.cost :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hcompact : IsCompact (box ∩ {u | d.Feasible x u}) := isCompact_Icc.inter_right hclosed
  have hu₀ : u₀ ∈ box ∩ {u | d.Feasible x u} := ⟨hbox u₀ h₀ le_rfl, h₀⟩
  obtain ⟨u, hu, hmin⟩ := hcompact.exists_isMinOn ⟨u₀, hu₀⟩ hcost.continuousOn
  have hleast : IsLeast (d.values x) (d.cost u) := by
    refine ⟨⟨u, hu.2, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rcases le_total (d.cost v) (d.cost u₀) with h | h
    · exact hmin ⟨hbox v hv h, hv⟩
    · have hbase : d.cost u ≤ d.cost u₀ := hmin hu₀
      exact hbase.trans h
  unfold F
  rw [hleast.csInf_eq]
  exact hleast

/-! ## Transfer at a positive maximum -/

/-- The price branch must pay at least half of the gap at its destination. -/
theorem gap_half {W a t s Δ T vx vz : ℝ} (hW : 0 < W) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hprice : vx - T ≤ W * a) (hΔ : Δ = vx - vz)
    (hgap : Δ / (4 * W) = exp (a + t + s)) :
    Δ / 2 ≤ T - vz := by
  have he : a ≤ exp (a + t + s) := by
    linarith only [ht, hs, add_one_le_exp (a + t + s)]
  have h := (le_div_iff (mul_pos (by norm_num : (0:ℝ) < 4) hW)).mp
    (he.trans_eq hgap.symm)
  have hpos : 0 < Δ := by
    have hd := (div_eq_iff (mul_pos (by norm_num : (0:ℝ) < 4) hW).ne').mp hgap
    exact hd.symm ▸ mul_pos (exp_pos _) (mul_pos (by norm_num) hW)
  linarith only [h, hpos, hprice, hΔ]

theorem transfer_cap (c : Component I) (x z : Cube I)
    (hz : d.a c.t x = d.b x z - dist c.t x z - dist d.shift x z) :
    c.K x * exp (d.a c.t x) ≤ entry d.p x z * d.cap x z * c.K z := by
  have hp : 0 < d.cap x z := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [hz, b, sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, exp_log hp, d.shift_exp]
  have hentry : 0 ≤ entry d.p x z := prod_nonneg fun i _ => (d.p_pos i).le
  convert mul_le_mul_of_nonneg_left (c.likelihood x z) (mul_nonneg hentry hp.le) using 1
  ring

/-- The two alternatives are the two local inequalities of §2. -/
theorem local_transfer (c : Component I) (x : Cube I) (ha : 0 < d.a c.t x) :
    ∃ z, x ≠ z ∧ d.a c.t x = d.b x z - dist c.t x z - dist d.shift x z ∧
      (c.K x * exp (d.a c.t x) ≤ entry d.p x z * (d.ρ x / d.ρ z) * c.K z ∨
       c.K x * exp (d.a c.t x) ≤
        (2 / d.γ) * entry d.p x z * (c.K z * max (d.T' c.t - d.v z) 0)) := by
  obtain ⟨z, hne, hz⟩ := d.a_witness _ _ ha
  refine ⟨z, hne, hz, ?_⟩
  have ht := dist_nonneg c.ht x z
  have hs := dist_nonneg d.shift_nonneg x z
  have hc : d.cap x z = exp (d.a c.t x + dist c.t x z + dist d.shift x z) := by
    have he : d.a c.t x + dist c.t x z + dist d.shift x z = d.b x z := by
      linarith only [hz]
    have hp : 0 < d.cap x z := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [he, b, exp_log hp]
  have hgt : 1 < d.cap x z := by
    rw [hc]
    exact one_lt_exp_iff.mpr (by linarith only [ha, ht, hs])
  have hm : d.cap x z = max (d.ρ x / d.ρ z) ((d.v x - d.v z) / d.γ) := by
    unfold cap at *
    exact max_eq_right ((lt_max_iff.mp hgt).resolve_left (lt_irrefl _)).le
  have htrans := d.transfer_cap c x z hz
  rcases le_total ((d.v x - d.v z) / d.γ) (d.ρ x / d.ρ z) with h | h
  · left
    rwa [hm, max_eq_left h] at htrans
  · right
    rw [max_eq_right h] at hm
    have hh := gap_half d.W_pos ht hs (d.repaired_price _ c.ht x) rfl (hm.symm.trans hc)
    have hbound : d.cap x z ≤ (2 / d.γ) * max (d.T' c.t - d.v z) 0 := by
      rw [hm, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ d.γ_pos.le
      linarith only [hh, le_max_left (d.T' c.t - d.v z) 0]
    have he : 0 ≤ entry d.p x z := prod_nonneg fun i _ => (d.p_pos i).le
    refine htrans.trans ?_
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound he)
      (c.K_pos z).le using 1
    ring

/-! ## Eliminate the two product sums in opposite orders -/

def ratioCharge (x z : Cube I) : ℝ := off d.p x z * (d.ρ x / d.ρ z)

def columnPrice (z : Cube I) : ℝ := ∑ x, d.ratioCharge x z

def deficit (c : Component I) (z : Cube I) : ℝ := c.K z * max (d.T' c.t - d.v z) 0

def payment (c : Component I) (x z : Cube I) : ℝ :=
  d.ratioCharge x z * c.K z + (2 / d.γ) * off d.p x z * d.deficit c z

theorem deficit_nonneg (c : Component I) (z : Cube I) : 0 ≤ d.deficit c z :=
  mul_nonneg (c.K_pos z).le (le_max_right _ _)

theorem payment_parts (c : Component I) (x z : Cube I) :
    0 ≤ d.ratioCharge x z * c.K z ∧
    0 ≤ (2 / d.γ) * off d.p x z * d.deficit c z := by
  have ho := off_nonneg (fun i => (d.p_pos i).le) x z
  exact ⟨mul_nonneg (mul_nonneg ho (div_pos (d.hρ x) (d.hρ z)).le) (c.K_pos z).le,
    mul_nonneg (mul_nonneg (div_pos (by norm_num) d.γ_pos).le ho) (d.deficit_nonneg c z)⟩

theorem row_payment (c : Component I) (x : Cube I) :
    c.K x * exp (d.a c.t x) ≤ c.K x + ∑ z, d.payment c x z := by
  have hn : ∀ z ∈ (univ : Finset (Cube I)), 0 ≤ d.payment c x z := fun z _ =>
    add_nonneg (d.payment_parts c x z).1 (d.payment_parts c x z).2
  rcases (d.a_nonneg c.t x).eq_or_lt with h | h
  · rw [← h, exp_zero, mul_one]
    exact le_add_of_nonneg_right (sum_nonneg hn)
  obtain ⟨z, hne, _, hlocal⟩ := d.local_transfer c x h
  refine le_trans ?_ (le_add_of_nonneg_left (c.K_pos x).le)
  refine le_trans ?_ (single_le_sum hn (mem_univ z))
  unfold payment
  rcases hlocal with hratio | hprice
  · apply le_trans _ (le_add_of_nonneg_right (d.payment_parts c x z).2)
    simpa only [ratioCharge, off, if_neg hne] using hratio
  · apply le_trans _ (le_add_of_nonneg_left (d.payment_parts c x z).1)
    simpa only [deficit, off, if_neg hne] using hprice

def moment (c : Component I) : ℝ := ∑ x, c.K x * exp (d.a c.t x)

def Y (c : Component I) : ℝ := ∑ z, d.deficit c z

def slope : ℝ := (2 / d.γ) * (Z d.p - 1)

def mean (f : Cube I → ℝ) (c : Component I) : ℝ := ∑ z, c.K z * f z

theorem payment_sum (c : Component I) :
    (∑ x, ∑ z, d.payment c x z) = mean d.columnPrice c + d.slope * d.Y c := by
  rw [sum_comm]
  unfold mean Y
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  unfold payment columnPrice slope
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, off_column, mul_comm (c.K z)]

theorem component_moment (c : Component I) :
    d.moment c ≤ 1 + mean d.columnPrice c + d.slope * d.Y c := by
  have h := sum_le_sum (s := univ) fun x _ => d.row_payment c x
  rw [sum_add_distrib, c.K_sum, d.payment_sum, ← add_assoc] at h
  exact h

theorem ratio_cancel (hmass : ∑ x, d.ρ x = 1) :
    ∑ z, d.ρ z * d.columnPrice z = Z d.p - 1 := by
  calc
    _ = ∑ z, ∑ x, d.ρ x * off d.p x z := by
      apply sum_congr rfl
      intro z _
      unfold columnPrice
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      unfold ratioCharge
      rw [mul_left_comm, mul_div_cancel₀ _ (d.hρ z).ne', mul_comm]
    _ = Z d.p - 1 := by
      rw [sum_comm]
      simp only [← mul_sum, off_row, ← sum_mul, hmass, one_mul]

/-- A check against premature cancellation. For every nonconstant target,
the zero-evidence component strictly exceeds the proposed ratio budget.
This concerns the ratio term alone, before the law is mixed. -/
theorem flat_charge_strict (u v : Cube I) (hne : d.ρ u ≠ d.ρ v) :
    Z d.p - 1 < mean d.columnPrice (Component.flat (I := I)) := by
  let c := Component.flat (I := I)
  let base := fun x z => c.K z * off d.p x z
  let bill := fun x z => c.K z * d.ratioCharge x z
  have hpair (x z : Cube I) :
      bill x z + bill z x = base x z * (d.ρ x / d.ρ z + d.ρ z / d.ρ x) := by
    have he : c.K x = c.K z := by simp [c, Component.K, Component.flat, dist]
    dsimp only [bill, base, ratioCharge]
    rw [he, off_symm _ z x]
    ring
  have hle (x z : Cube I) : base x z * 2 ≤ bill x z + bill z x := by
    rw [hpair]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (c.K_pos z).le
      (off_nonneg (fun i => (d.p_pos i).le) x z))
    rw [div_add_div _ _ (d.hρ z).ne' (d.hρ x).ne', le_div_iff (mul_pos (d.hρ z) (d.hρ x))]
    nlinarith only [sq_nonneg (d.ρ x - d.ρ z)]
  have hlt : base u v * 2 < bill u v + bill v u := by
    rw [hpair]
    have hp : 0 < off d.p u v := by
      rw [off, if_neg (fun h => hne (congrArg d.ρ h))]
      exact prod_pos fun i _ => d.p_pos i
    apply mul_lt_mul_of_pos_left _ (mul_pos (c.K_pos v) hp)
    rw [div_add_div _ _ (d.hρ v).ne' (d.hρ u).ne', lt_div_iff (mul_pos (d.hρ v) (d.hρ u))]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hs : (∑ z, ∑ x, base x z * 2) < ∑ z, ∑ x, (bill x z + bill z x) :=
    sum_lt_sum (fun z _ => sum_le_sum fun x _ => hle x z)
      ⟨v, mem_univ _, sum_lt_sum (fun x _ => hle x v) ⟨u, mem_univ _, hlt⟩⟩
  have hb : (∑ z, ∑ x, base x z) = Z d.p - 1 := by
    simp only [base, ← mul_sum, off_column, ← sum_mul, c.K_sum, one_mul]
  have hbill : (∑ z, ∑ x, bill x z) = mean d.columnPrice c := by
    simp only [mean, columnPrice, bill, mul_sum]
  simp only [← sum_mul, hb, sum_add_distrib, hbill] at hs
  rw [sum_comm (f := bill), hbill] at hs
  change Z d.p - 1 < mean d.columnPrice c
  linarith only [hs]

section Finite

variable {J : Type*} [Fintype J] (μ : J → ℝ) (c : J → Component I)

/-- No normalization of the target needs to be assumed separately. -/
theorem mix_mass (hμ : ∑ j, μ j = 1)
    (hfit : ∀ z, ∑ j, μ j * (c j).K z = d.ρ z) : ∑ z, d.ρ z = 1 := by
  simp_rw [← hfit]
  rw [sum_comm]
  simp only [← mul_sum, Component.K_sum, mul_one, hμ]

theorem mix_mean (hfit : ∀ z, ∑ j, μ j * (c j).K z = d.ρ z) (f : Cube I → ℝ) :
    ∑ j, μ j * mean f (c j) = ∑ z, d.ρ z * f z := by
  unfold mean
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, hfit]

/-- The first displayed mixture inequality of §2, with 1 + (Z - 1) combined. -/
theorem finite_moment (hn : ∀ j, 0 ≤ μ j) (hμ : ∑ j, μ j = 1)
    (hfit : ∀ z, ∑ j, μ j * (c j).K z = d.ρ z) :
    ∑ j, μ j * d.moment (c j) ≤ Z d.p + d.slope * ∑ j, μ j * d.Y (c j) := by
  have h := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (d.component_moment (c j)) (hn j)
  simp only [mul_add, mul_one, mul_left_comm (μ _) d.slope, sum_add_distrib,
    hμ, d.mix_mean μ c hfit, ← mul_sum, d.ratio_cancel (d.mix_mass μ c hμ hfit)] at h
  simpa only [add_sub_cancel] using h

end Finite

/-! ## Jensen's inequality by a supporting line

The line can be chosen before averaging over components. This will also
give a certificate for countable mixtures without taking the expectation
of the exponential separately.
-/

def excess (c : Component I) : ℝ :=
  ∑ x, c.K x * max (d.v x - d.T' c.t) 0

theorem tangent (a : ℝ) {r : ℝ} (hr : 0 < r) :
    a ≤ log r + (exp a - r) / r := by
  have h := add_one_le_exp (a - log r)
  rw [exp_sub, exp_log hr] at h
  rw [sub_div, div_self hr.ne']
  linarith only [h]

theorem component_tangent (c : Component I) {r : ℝ} (hr : 0 < r) :
    d.excess c ≤ d.W * log r + d.W / r * (d.moment c - r) := by
  calc
    _ ≤ ∑ x, c.K x * (d.W * log r + d.W / r * (exp (d.a c.t x) - r)) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (c.K_pos x).le
      have hp : max (d.v x - d.T' c.t) 0 ≤ d.W * d.a c.t x :=
        max_le (d.repaired_price _ c.ht x) (mul_nonneg d.W_pos.le (d.a_nonneg _ _))
      refine hp.trans ?_
      convert mul_le_mul_of_nonneg_left (tangent (d.a c.t x) hr) d.W_pos.le using 1
      ring
    _ = _ := by
      simp only [mul_add, mul_left_comm (c.K _) (d.W / r), mul_sub, sum_add_distrib,
        sum_sub_distrib, ← sum_mul, c.K_sum, one_mul, ← mul_sum, moment]
      rw [mul_sum]
      exact congrArg (fun y => d.W * log r + (y - d.W / r * r))
        (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem Y_nonneg (c : Component I) : 0 ≤ d.Y c :=
  sum_nonneg fun z _ => d.deficit_nonneg c z

theorem normalizer_pos : 0 < Z d.p := Z_pos fun i => (d.p_pos i).le

theorem log_bound : log (Z d.p) ≤ 1 := (log_le_iff_le_exp d.normalizer_pos).mpr d.Z_bound

theorem slope_bound : d.W / Z d.p * d.slope ≤ 1 / 2 := by
  unfold slope γ
  calc
    _ = (Z d.p - 1) / (2 * Z d.p) := by
      field_simp [d.W_pos.ne', d.normalizer_pos.ne']
      ring
    _ ≤ 1 / 2 := by
      apply (div_le_iff (mul_pos (by norm_num) d.normalizer_pos)).mpr
      linarith only

theorem excess_sub_Y (c : Component I) :
    d.excess c - d.Y c = mean d.v c - d.T' c.t := by
  have h : d.excess c - d.Y c = ∑ x, (c.K x * d.v x - c.K x * d.T' c.t) := by
    unfold excess Y deficit
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [← mul_sub, ← mul_sub]
    rcases le_total (d.v x) (d.T' c.t) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  rw [h, sum_sub_distrib, ← sum_mul, c.K_sum, one_mul]
  rfl

section FiniteJensen

variable {J : Type*} [Fintype J] (μ : J → ℝ) (c : J → Component I)

theorem finite_tangent (hn : ∀ j, 0 ≤ μ j) (hμ : ∑ j, μ j = 1) {r : ℝ} (hr : 0 < r) :
    ∑ j, μ j * d.excess (c j) ≤
      d.W * log r + d.W / r * ((∑ j, μ j * d.moment (c j)) - r) := by
  have h := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (d.component_tangent (c j) hr) (hn j)
  simpa only [mul_add, mul_left_comm (μ _) (d.W / r), mul_sub, sum_add_distrib,
    sum_sub_distrib, ← sum_mul, hμ, one_mul, ← mul_sum] using h

theorem finite_jensen (hn : ∀ j, 0 ≤ μ j) (hμ : ∑ j, μ j = 1) :
    ∑ j, μ j * d.excess (c j) ≤ d.W * log (∑ j, μ j * d.moment (c j)) := by
  have hpos : 0 < ∑ j, μ j * d.moment (c j) := by
    have h1 : ∀ j, 1 ≤ d.moment (c j) := by
      intro j
      calc
        _ = ∑ x, (c j).K x := (c j).K_sum.symm
        _ ≤ _ := sum_le_sum fun x _ => le_mul_of_one_le_right ((c j).K_pos x).le
          (one_le_exp_iff.mpr (d.a_nonneg _ _))
    refine lt_of_lt_of_le (by rw [hμ]; exact one_pos : 0 < ∑ j, μ j) ?_
    exact sum_le_sum fun j _ => le_mul_of_one_le_right (hn j) (h1 j)
  simpa only [sub_self, mul_zero, add_zero] using d.finite_tangent μ c hn hμ hpos

theorem finite_excess (hn : ∀ j, 0 ≤ μ j) (hμ : ∑ j, μ j = 1)
    (hfit : ∀ z, ∑ j, μ j * (c j).K z = d.ρ z) :
    ∑ j, μ j * d.excess (c j) ≤ d.W * log (Z d.p) + (∑ j, μ j * d.Y (c j)) / 2 := by
  have hy : 0 ≤ ∑ j, μ j * d.Y (c j) :=
    sum_nonneg fun j _ => mul_nonneg (hn j) (d.Y_nonneg _)
  refine (d.finite_tangent μ c hn hμ d.normalizer_pos).trans ?_
  apply add_le_add_left
  have hh := sub_le_iff_le_add'.mpr (d.finite_moment μ c hn hμ hfit)
  refine (mul_le_mul_of_nonneg_left hh (div_pos d.W_pos d.normalizer_pos).le).trans ?_
  rw [← mul_assoc]
  convert mul_le_mul_of_nonneg_right d.slope_bound hy using 1
  ring

end FiniteJensen

/-! ## Lower bound for finite mixtures -/

/-- Keep the sharper log Z and the credit for the negative part. -/
theorem finite_lower_sharp {J : Type*} [Fintype J] (μ : J → ℝ) (c : J → Component I)
    (hn : ∀ j, 0 ≤ μ j) (hμ : ∑ j, μ j = 1)
    (hfit : ∀ z, ∑ j, μ j * (c j).K z = d.ρ z) :
    (∑ x, d.ρ x * d.v x) - d.W * (d.H + log (Z d.p) + 2 / exp 1) - d.η
      + (∑ j, μ j * d.Y (c j)) / 2 ≤ ∑ j, μ j * d.C (c j) := by
  have h : ∀ j, mean d.v (c j) + d.Y (c j) ≤
      d.excess (c j) + d.C (c j) + (d.W * d.H + d.η + d.W * (2 / exp 1)) := by
    intro j
    have he := d.excess_sub_Y (c j)
    unfold T' at he
    have hc := d.cost_comparison (c j)
    rw [← mul_div_assoc, mul_comm d.W 2]
    linarith only [he, hc]
  have hs := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j) (hn j)
  simp only [mul_add (μ _), sum_add_distrib, ← sum_mul, hμ, one_mul, d.mix_mean μ c hfit] at hs
  linarith only [hs, d.finite_excess μ c hn hμ hfit]

def lower : ℝ := (∑ x, d.ρ x * d.v x) - d.W * (d.H + 1 + 2 / exp 1) - d.η

theorem finite_lower {J : Type*} [Fintype J] (μ : J → ℝ) (c : J → Component I)
    (hn : ∀ j, 0 ≤ μ j) (hμ : ∑ j, μ j = 1)
    (hfit : ∀ z, ∑ j, μ j * (c j).K z = d.ρ z) :
    d.lower ≤ ∑ j, μ j * d.C (c j) := by
  have hy : 0 ≤ ∑ j, μ j * d.Y (c j) :=
    sum_nonneg fun j _ => mul_nonneg (hn j) (d.Y_nonneg _)
  unfold lower
  linarith only [d.finite_lower_sharp μ c hn hμ hfit, hy,
    mul_le_mul_of_nonneg_left d.log_bound d.W_pos.le]

/-! ## A component certificate for arbitrary discrete mixtures -/

/-- Apply the tangent *before* mixing. Only linear statistics of K and
the actual component cost remain, even for infinitely many components. -/
theorem component_certificate (c : Component I) :
    mean d.v c ≤ d.C c + (d.W * (d.H + 1 + 2 / exp 1) + d.η)
      + d.W / Z d.p * (mean d.columnPrice c - (Z d.p - 1)) := by
  have hy := d.Y_nonneg c
  have hm := mul_le_mul_of_nonneg_left (d.component_moment c)
    (div_pos d.W_pos d.normalizer_pos).le
  have hs := mul_le_mul_of_nonneg_right d.slope_bound hy
  have he := d.excess_sub_Y c
  unfold T' at he
  have hc := d.cost_comparison c
  rw [mul_add d.W, mul_add d.W, ← mul_div_assoc d.W 2, mul_comm d.W 2]
  linarith only [hy, hm, hs, he, hc, d.component_tangent c d.normalizer_pos,
    mul_le_mul_of_nonneg_left d.log_bound d.W_pos.le]

section Discrete

variable {J : Type*} (μ : J → ℝ) (c : J → Component I)

theorem hasSum_mean (hfit : ∀ z, HasSum (fun j => μ j * (c j).K z) (d.ρ z))
    (f : Cube I → ℝ) :
    HasSum (fun j => μ j * mean f (c j)) (∑ z, d.ρ z * f z) := by
  have h := hasSum_sum (s := univ) (fun z _ => (hfit z).mul_right (f z))
  simpa only [mean, mul_sum, ← mul_assoc] using h

theorem discrete_lower {costSum : ℝ} (hn : ∀ j, 0 ≤ μ j) (hμ : HasSum μ 1)
    (hfit : ∀ z, HasSum (fun j => μ j * (c j).K z) (d.ρ z))
    (hc : HasSum (fun j => μ j * d.C (c j)) costSum) : d.lower ≤ costSum := by
  have hmass : ∑ x, d.ρ x = 1 := by
    have h := d.hasSum_mean μ c hfit (fun _ => 1)
    simp only [mean, mul_one, Component.K_sum] at h
    exact h.unique hμ
  have hp := d.hasSum_mean μ c hfit d.columnPrice
  rw [d.ratio_cancel hmass] at hp
  have hzero := (hp.sub (hμ.mul_right (Z d.p - 1))).mul_left (d.W / Z d.p)
  have hr := (hc.add (hμ.mul_right (d.W * (d.H + 1 + 2 / exp 1) + d.η))).add hzero
  have h := hasSum_le (fun j => by
    convert mul_le_mul_of_nonneg_left (d.component_certificate (c j)) (hn j) using 1
    ring) (d.hasSum_mean μ c hfit d.v) hr
  simp only [one_mul, sub_self, mul_zero, add_zero] at h
  unfold lower
  linarith only [h]

end Discrete

/-- Countable lattice mixtures, including zero-weight padding for finite ones.
The channel identities for w and ℓ are not needed in this direction. -/
def latticeCosts (ℓ : I → ℝ) : Set ℝ :=
  {r | ∃ (μ : ℕ → ℝ) (c : ℕ → Component I),
    (∀ j i, ∃ k : ℕ, (c j).t i = ℓ i * k) ∧
    (∀ j, 0 ≤ μ j) ∧ HasSum μ 1 ∧
    (∀ z, HasSum (fun j => μ j * (c j).K z) (d.ρ z)) ∧
    HasSum (fun j => μ j * d.C (c j)) r}

/-- The infimum is real, so there must be at least one finite-cost mixture. -/
theorem lattice_inf_lower (ℓ : I → ℝ) (hne : (d.latticeCosts ℓ).Nonempty) :
    d.lower ≤ sInf (d.latticeCosts ℓ) := by
  apply le_csInf hne
  rintro r ⟨μ, c, _, hn, hμ, hfit, hc⟩
  exact d.discrete_lower μ c hn hμ hfit hc

end Prices

#print axioms off_row
#print axioms off_column
#print axioms Component.likelihood
#print axioms Prices.cost_comparison
#print axioms Prices.F_min
#print axioms Prices.repaired_price
#print axioms Prices.local_transfer
#print axioms Prices.ratio_cancel
#print axioms Prices.flat_charge_strict
#print axioms Prices.finite_moment
#print axioms Prices.finite_jensen
#print axioms Prices.finite_excess
#print axioms Prices.finite_lower_sharp
#print axioms Prices.finite_lower
#print axioms Prices.component_certificate
#print axioms Prices.discrete_lower
#print axioms Prices.lattice_inf_lower

end PriceRepair
