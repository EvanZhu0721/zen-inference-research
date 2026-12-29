import ConeAlt
import ClipPrice

/-! Common marginals characterize the best uniform probability of
finishing without a second read. The dummy plan is a joint distribution
on input pairs. It defines the two common marginals but has zero cost. -/

noncomputable section
open Finset
open scoped Classical

namespace Matched
namespace LP
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]

abbrev Var (I J Y : Type) := Option ((Y × I) ⊕ (Y × J))
abbrev Row (I J Y : Type) := Option Y × I × J

def weight (o : Option Y) (y : Y) : ℝ :=
  match o with
  | none => -1
  | some z => if z = y then 1 else 0

def price : Var I J Y → ℝ
  | none => 1
  | some _ => 0

def mat (r : Row I J Y) : Var I J Y → ℝ
  | none => if r.1 = none then 1 else 0
  | some (.inl (y,i)) => if r.2.1 = i then weight r.1 y else 0
  | some (.inr (y,j)) => if r.2.2 = j then weight r.1 y else 0

def rhs (c : Y → I → J → ℝ) (r : Row I J Y) : ℝ :=
  match r.1 with
  | none => 0
  | some y => c y r.2.1 r.2.2

def left (x : Var I J Y → ℝ) (y : Y) (i : I) := x (some (.inl (y,i)))
def right (x : Var I J Y → ℝ) (y : Y) (j : J) := x (some (.inr (y,j)))

theorem primal_price (x : Var I J Y → ℝ) :
    (∑ a, price a * x a) = x none := by
  simp [Fintype.sum_option, price]

theorem cell (x : Var I J Y → ℝ) (y : Y) (i : I) (j : J) :
    (∑ a, mat (some y,i,j) a * x a) = left x y i + right x y j := by
  simp [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    mat, weight, ite_mul, left, right]

theorem floor (x : Var I J Y → ℝ) (i : I) (j : J) :
    (∑ a, mat (none,i,j) a * x a) = x none - ∑ y, (left x y i + right x y j) := by
  simp [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
    mat, weight, ite_mul, left, right, sum_add_distrib, sub_eq_add_neg, neg_add]
  rw [add_comm]

theorem mass (d : Row I J Y → ℝ) :
    (∑ r, d r * mat r none) = ∑ i, ∑ j, d (none,i,j) := by
  simp [Fintype.sum_prod_type, Fintype.sum_option, mat]

theorem row (d : Row I J Y → ℝ) (y : Y) (i : I) :
    (∑ r, d r * mat r (some (.inl (y,i)))) =
      -(∑ j, d (none,i,j)) + ∑ j, d (some y,i,j) := by
  simp [Fintype.sum_prod_type, Fintype.sum_option, mat, weight, mul_ite, sum_ite_irrel]

theorem col (d : Row I J Y → ℝ) (y : Y) (j : J) :
    (∑ r, d r * mat r (some (.inr (y,j)))) =
      -(∑ i, d (none,i,j)) + ∑ i, d (some y,i,j) := by
  simp [Fintype.sum_prod_type, Fintype.sum_option, mat, weight, mul_ite, sum_ite_irrel]

theorem cost (d : Row I J Y → ℝ) (c : Y → I → J → ℝ) :
    (∑ r, d r * rhs c r) =
      ∑ y, ∑ i, ∑ j, d (some y,i,j) * c y i j := by
  simp [Fintype.sum_prod_type, Fintype.sum_option, rhs]


def Signed (c : Y → I → J → ℝ) (t : ℝ) : Prop :=
  ∃ (u : Y → I → ℝ) (v : Y → J → ℝ),
    (∀ y i j, u y i + v y j ≤ c y i j) ∧ ∀ i j, t ≤ ∑ y, (u y i + v y j)

theorem primal (c : Y → I → J → ℝ) (t : ℝ) : Signed c t ↔
    ∃ x : Var I J Y → ℝ, (∀ r, (∑ a, mat r a * x a) ≤ rhs c r) ∧
      t ≤ ∑ a, price a * x a := by
  constructor
  · rintro ⟨u,v,hc,ht⟩
    let x : Var I J Y → ℝ
      | none => t
      | some (.inl (y,i)) => u y i
      | some (.inr (y,j)) => v y j
    refine ⟨x,?_,(primal_price x).ge⟩
    rintro ⟨_|y,i,j⟩
    · rw [floor]
      exact sub_nonpos.mpr (ht i j)
    · rw [cell]
      exact hc y i j
  · rintro ⟨x,hx,ht⟩
    rw [primal_price] at ht
    refine ⟨left x,right x,?_,?_⟩
    · intro y i j
      rw [← cell]
      exact hx (some y,i,j)
    · intro i j
      have h := hx (none,i,j)
      rw [floor] at h
      exact ht.trans (sub_nonpos.mp h)

end LP

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]

def Common (w : Y → I → J → ℝ) : Prop :=
  (∀ y i j, 0 ≤ w y i j) ∧
  (∀ y, ∑ i, ∑ j, w y i j = 1) ∧
  (∀ y z i, ∑ j, w y i j = ∑ j, w z i j) ∧
  (∀ y z j, ∑ i, w y i j = ∑ i, w z i j)

def Tests (c : Y → I → J → ℝ) (t : ℝ) : Prop :=
  ∀ w : Y → I → J → ℝ, Common w → t ≤ ∑ y, ∑ i, ∑ j, w y i j * c y i j

namespace LP

theorem dual [Nonempty Y] (c : Y → I → J → ℝ) (t : ℝ) :
    Tests c t ↔ ∀ d : Row I J Y → ℝ, (∀ r, 0 ≤ d r) →
       (∀ a, ∑ r, d r * mat r a = price a) → t ≤ ∑ r, d r * rhs c r := by
  constructor
  · intro ht d hd hb
    have hm : (∑ i, ∑ j, d (none,i,j)) = 1 := by rw [← mass]; exact hb none
    have hr (y : Y) (i : I) : (∑ j, d (some y,i,j)) = ∑ j, d (none,i,j) := by
      have h := hb (some (.inl (y,i)))
      rw [row] at h
      exact (neg_add_eq_zero.mp h).symm
    have hs (y : Y) (j : J) : (∑ i, d (some y,i,j)) = ∑ i, d (none,i,j) := by
      have h := hb (some (.inr (y,j)))
      rw [col] at h
      exact (neg_add_eq_zero.mp h).symm
    rw [cost]
    apply ht (fun y i j => d (some y,i,j))
    exact ⟨fun _ _ _ => hd _, fun y => by simp_rw [hr y]; exact hm,
      fun y z i => (hr y i).trans (hr z i).symm,fun y z j => (hs y j).trans (hs z j).symm⟩
  · intro ht w hw
    obtain ⟨hn,hm,hr,hs⟩ := hw
    obtain ⟨z⟩ := (inferInstance : Nonempty Y)
    let d : Row I J Y → ℝ := fun r => w (r.1.getD z) r.2.1 r.2.2
    have eq : (∑ r, d r * rhs c r) = (∑ y, ∑ i, ∑ j, w y i j * c y i j) := cost d c
    rw [← eq]
    apply ht d (fun _ => hn _ _ _)
    rintro (_|⟨⟨y,i⟩|⟨y,j⟩⟩)
    · rw [mass]
      exact hm z
    · rw [row]
      exact neg_add_eq_zero.mpr (hr z y i)
    · rw [col]
      exact neg_add_eq_zero.mpr (hs z y j)

end LP

theorem signed_iff [Nonempty Y] (c : Y → I → J → ℝ) (hc : ∀ y i j, 0 ≤ c y i j)
    (t : ℝ) : LP.Signed c t ↔ Tests c t := by
  rw [LP.primal,LP.dual]
  apply coneAlt_threshold
  refine ⟨fun _ => 0, ?_⟩
  rintro ⟨_|y,i,j⟩
  · simp [LP.rhs]
  · simpa [LP.rhs] using hc y i j

variable [Nonempty I] [Nonempty J] [Nonempty Y]

theorem common_marginals (p : Y → I → J → ℝ) (hp : ∀ y i j, 0 ≤ p y i j) (t : ℝ) :
    (∃ (u : Y → I → ℝ) (v : Y → J → ℝ),
      (∀ y i, 0 ≤ u y i) ∧ (∀ y j, 0 ≤ v y j) ∧
      (∀ y i j, u y i + v y j ≤ p y i j) ∧ ∀ i j, t ≤ ∑ y, (u y i + v y j)) ↔
    Tests (fun y => clipped (p y)) t := by
  rw [← clip_table p hp t]
  apply signed_iff
  intro y i j
  unfold clipped
  exact le_min (hp y i j)
    (add_nonneg (le_inf' _ _ (fun j _ => hp y i j)) (le_inf' _ _ (fun i _ => hp y i j)))

theorem equal_cost (p : Y → I → J → ℝ) (hp : ∀ y i j, 0 ≤ p y i j)
    (t : ℝ) (ht : 0 ≤ t) :
    Tests (fun y => clipped (p y)) t ↔
    ∃ (f : Y → I → ℝ) (g : Y → J → ℝ) (a b : ℝ),
      (∀ y i, 0 ≤ f y i) ∧ (∀ y j, 0 ≤ g y j) ∧
      (∀ y i j, f y i + g y j ≤ p y i j) ∧
      0 ≤ a ∧ 0 ≤ b ∧ a + b = t ∧
      (∀ i, (∑ y, f y i) = a) ∧ (∀ j, (∑ y, g y j) = b) ∧
      ∀ i j, (∑ y, (f y i + g y j)) = t := by
  rw [← common_marginals p hp t,← clip_table p hp t]
  exact clip_table_exact p hp t ht

end Matched
