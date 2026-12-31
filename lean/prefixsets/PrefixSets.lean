import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Prefix likelihoods and exact read sets

Appendix G, (6a). Fix the controller tape and one history. The index type
enumerates the blocks, not the requests. All masses include reaching the
history. No conditioning on a possibly null history is needed.
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace PrefixSets

variable {I : Type*} [DecidableEq I]

/-- The alternating sum in Appendix G, (3). -/
def mobius (b : Finset I → ℝ) (S : Finset I) : ℝ :=
  ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * b A

/-- Inversion for signed masses. Pair the sets with and without the new address. -/
theorem recover (m : Finset I → ℝ) (S : Finset I) :
    mobius (fun A => ∑ T ∈ A.powerset, m T) S = m S := by
  induction S using Finset.induction_on generalizing m with
  | empty => simp [mobius]
  | @insert j S hj ih =>
    refine Eq.trans ?_ (ih (fun T => m (insert j T)))
    unfold mobius
    rw [sum_powerset_insert hj, ← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    have h := mem_powerset.mp hA
    have hjA : j ∉ A := fun ha => hj (h ha)
    dsimp only
    rw [card_insert_of_not_mem hj, card_insert_of_not_mem hjA,
      Nat.add_sub_add_right, Nat.succ_sub (card_le_card h), pow_succ,
      sum_powerset_insert hjA, mul_neg_one, neg_mul, mul_add, neg_add_cancel_left]

variable [Fintype I]

/-- The unnormalized mass of this history at a complete input. -/
def likelihood (p : I → Bool → ℝ) (x : I → Bool) : ℝ := ∏ j, p j (x j)

/-- All tables agreeing at the disclosed addresses. -/
def completions (x : I → Bool) (A : Finset I) : Set (I → Bool) :=
  {z | ∀ j ∈ A, z j = x j}

/-- Appendix G, (1), applied to any event with likelihood L. -/
def bound (L : (I → Bool) → ℝ) (x : I → Bool) (A : Finset I) : ℝ :=
  sInf (L '' completions x A)

def common (p : I → Bool → ℝ) (j : I) : ℝ := min (p j false) (p j true)

/-- Chapter 9 immediately before (17). S records distinct reads. -/
def readMass (p : I → Bool → ℝ) (x : I → Bool) (S : Finset I) : ℝ :=
  (∏ j ∈ S, (p j (x j) - common p j)) * ∏ j ∈ Sᶜ, common p j

variable (p : I → Bool → ℝ) (x : I → Bool)

theorem common_le (j : I) (b : Bool) : common p j ≤ p j b := by
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem readMass_nonneg (hp : ∀ j b, 0 ≤ p j b) (S : Finset I) : 0 ≤ readMass p x S :=
  mul_nonneg (prod_nonneg fun j _ => sub_nonneg.mpr (common_le p j (x j)))
    (prod_nonneg fun j _ => le_min (hp j false) (hp j true))

/-- The algebraic step of (6a) holds even for signed factors. -/
theorem sum_readMass (A : Finset I) :
    ∑ S ∈ A.powerset, readMass p x S =
      (∏ j ∈ A, p j (x j)) * ∏ j ∈ Aᶜ, common p j := by
  have expand := Finset.prod_add (fun j => p j (x j) - common p j) (common p) A
  simp only [sub_add_cancel] at expand
  rw [expand, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  have sub : Aᶜ ⊆ Sᶜ := compl_le_compl (mem_powerset.mp hS)
  have split : Sᶜ \ Aᶜ = A \ S := by
    ext j
    simp [and_comm]
  unfold readMass
  rw [mul_assoc, ← split, prod_sdiff sub]

/-- A minimizing table is obtained by choosing one minimizing bit per free block. -/
theorem least_completion (hp : ∀ j b, 0 ≤ p j b) (A : Finset I) :
    IsLeast (likelihood p '' completions x A)
      ((∏ j ∈ A, p j (x j)) * ∏ j ∈ Aᶜ, common p j) := by
  have factor : ∀ z ∈ completions x A, likelihood p z =
      (∏ j ∈ A, p j (x j)) * ∏ j ∈ Aᶜ, p j (z j) := by
    intro z hz
    unfold likelihood
    rw [← prod_mul_prod_compl A]
    exact congrArg (· * _) (prod_congr rfl fun j hj => congrArg (p j) (hz j hj))
  constructor
  · let z := fun j => if j ∈ A then x j else decide (p j true ≤ p j false)
    have hz : z ∈ completions x A := fun j hj => if_pos hj
    refine ⟨z, hz, (factor z hz).trans ?_⟩
    refine congrArg (_ * ·) (prod_congr rfl fun j hj => ?_)
    have h := mem_compl.mp hj
    by_cases ht : p j true ≤ p j false
    · simp [z, h, ht, common, min_eq_right ht]
    · simp [z, h, ht, common, min_eq_left (le_of_not_ge ht)]
  · rintro _ ⟨z, hz, rfl⟩
    rw [factor z hz]
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod (fun j _ => le_min (hp j false) (hp j true))
        (fun j _ => common_le p j (z j))) (prod_nonneg fun j _ => hp j (x j))

/-- Equation (6a), including zero factors, empty A and the empty index type. -/
theorem prefix_sets (hp : ∀ j b, 0 ≤ p j b) (A : Finset I) :
    ∑ S ∈ A.powerset, readMass p x S = bound (likelihood p) x A :=
  (sum_readMass p x A).trans (least_completion p x hp A).csInf_eq.symm

/-- The same bound written with one factor per address. -/
theorem bound_product (hp : ∀ j b, 0 ≤ p j b) (A : Finset I) :
    bound (likelihood p) x A = ∏ j, if j ∈ A then p j (x j) else common p j := by
  have outside : (univ.filter fun j => j ∉ A) = Aᶜ := by ext; simp
  have inside : (univ.filter fun j => j ∈ A) = A := by ext; simp
  rw [← prefix_sets p x hp, sum_readMass, prod_ite, outside, inside]

/-- A signed candidate saturates all set bounds iff it is this exact-set mass. -/
theorem unique_readMass (hp : ∀ j b, 0 ≤ p j b) (m : Finset I → ℝ) :
    (∀ A : Finset I, ∑ S ∈ A.powerset, m S = bound (likelihood p) x A) ↔
      m = readMass p x := by
  constructor
  · intro hm
    funext S
    rw [← recover m S, ← recover (readMass p x) S, funext hm, funext (prefix_sets p x hp)]
  · rintro rfl
    exact prefix_sets p x hp

theorem coefficient (hp : ∀ j b, 0 ≤ p j b) (S : Finset I) :
    mobius (bound (likelihood p) x) S = readMass p x S := by
  rw [← funext (prefix_sets p x hp), recover]

/-! ## From the Boolean flags in the simulator to the event in (6a) -/

/-- Indicator test on the full mask in the notation of the interleaved simulator. -/
theorem mask_event (hp : ∀ j b, 0 ≤ p j b) (A : Finset I) :
    (∑ a : I → Bool, (∏ j, if a j then p j (x j) - common p j else common p j) *
      (if (univ.filter fun j => a j) ⊆ A then (1 : ℝ) else 0)) =
        bound (likelihood p) x A := by
  rw [← prefix_sets p x hp A]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  have back (S : Finset I) : (univ.filter fun j => decide (j ∈ S)) = S := by
    ext; simp
  refine sum_bij' (fun a _ => univ.filter fun j => a j)
    (fun S _ j => decide (j ∈ S)) ?_ ?_ ?_ (fun S _ => back S) ?_
  · exact fun _ ha => mem_powerset.mpr (mem_filter.mp ha).2
  · intro S hS
    exact mem_filter.mpr ⟨mem_univ _, by rw [back]; exact mem_powerset.mp hS⟩
  · intro a _
    funext j
    simp
  · intro a _
    have c : (univ.filter fun j => a j)ᶜ = univ.filter fun j => ¬ a j := by
      ext; simp
    rw [readMass, prod_ite, c]

/-! ## What survives merging answers?

Here L can be any family of real functions. The same completion must work
for every term in a tie. The minimizing completion can depend on x and A.
-/

theorem bound_least (L : (I → Bool) → ℝ) (A : Finset I) :
    IsLeast (L '' completions x A) (bound L x A) := by
  classical
  let D := univ.filter fun z => z ∈ completions x A
  have mem (z) : z ∈ D ↔ z ∈ completions x A := by simp [D]
  have existsTable : D.Nonempty := ⟨x, (mem x).mpr fun _ _ => rfl⟩
  obtain ⟨z, hz, hmin⟩ := exists_min_image D L existsTable
  have least : IsLeast (L '' completions x A) (L z) := by
    refine ⟨⟨z, (mem z).mp hz, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hmin w ((mem w).mpr hw)
  unfold bound
  rw [least.csInf_eq]
  exact least

variable {Y : Type*} (L : Y → (I → Bool) → ℝ) (A : Finset I) (C : Finset Y)

theorem sum_bound_le :
    ∑ y ∈ C, bound (L y) x A ≤ bound (fun z => ∑ y ∈ C, L y z) x A := by
  obtain ⟨z, hz, he⟩ := (bound_least x (fun z => ∑ y ∈ C, L y z) A).1
  rw [← he]
  exact sum_le_sum fun y _ => (bound_least x (L y) A).2 ⟨z, hz, rfl⟩

/-- Merging gains strictly unless the component minima share a witness. -/
theorem merge_eq_iff :
    ∑ y ∈ C, bound (L y) x A = bound (fun z => ∑ y ∈ C, L y z) x A ↔
      ∃ z ∈ completions x A, ∀ y ∈ C, bound (L y) x A = L y z := by
  constructor
  · intro he
    obtain ⟨z, hz, hm⟩ := (bound_least x (fun z => ∑ y ∈ C, L y z) A).1
    have hle : ∀ y ∈ C, bound (L y) x A ≤ L y z :=
      fun y _ => (bound_least x (L y) A).2 ⟨z, hz, rfl⟩
    exact ⟨z, hz, (sum_eq_sum_iff_of_le hle).mp (he.trans hm.symm)⟩
  · rintro ⟨z, hz, hmin⟩
    refine le_antisymm (sum_bound_le x L A C) ?_
    rw [sum_congr rfl hmin]
    exact (bound_least x _ A).2 ⟨z, hz, rfl⟩

/-! ## A reader designed for one reference input

Pick (answer, S) before seeing the input. Read S and compare it with x.
On a mismatch read all remaining bits and draw a fresh answer. Only this
second lottery may depend directly on the complete actual input z.
-/

section Check
variable [Fintype Y]

def agreement (z : I → Bool) : Finset I := univ.filter fun i => z i = x i

/-- Testing a proposed S requires only the coordinates in S. -/
theorem agreement_iff (z : I → Bool) (S : Finset I) :
    S ⊆ agreement x z ↔ z ∈ completions x S :=
  ⟨fun h _ hi => (mem_filter.mp (h hi)).2,
   fun h i hi => mem_filter.mpr ⟨mem_univ i, h i hi⟩⟩

structure CheckPlan (J V : Type*) [Fintype J] [Fintype V] where
  pick : V → Finset J → ℝ
  retry : (J → Bool) → V → ℝ
  pick_nn : ∀ v S, 0 ≤ pick v S
  pick_total : ∑ v, ∑ S ∈ (univ : Finset J).powerset, pick v S = 1
  retry_nn : ∀ z v, 0 ≤ retry z v
  retry_total : ∀ z, ∑ v, retry z v = 1

/-- Joint probability of answer y and reads contained in B. Successful
checks must be inside B and agree. Failures finish with read set univ. -/
def CheckPlan.mass (k : CheckPlan I Y) (ref z : I → Bool) (B : Finset I) (y : Y) : ℝ :=
  (∑ S ∈ (univ : Finset I).powerset,
    if S ⊆ B ∧ S ⊆ agreement ref z then k.pick y S else 0) +
  ∑ v, ∑ S ∈ (univ : Finset I).powerset,
    if S ⊆ agreement ref z then 0 else
      if B = univ then k.pick v S * k.retry z y else 0

theorem CheckPlan.mass_eq (k : CheckPlan I Y) (ref z : I → Bool) (B : Finset I) (y : Y) :
    k.mass ref z B y =
      (∑ S ∈ (B ∩ agreement ref z).powerset, k.pick y S) +
      if B = univ then
        (1 - ∑ v, ∑ S ∈ (agreement ref z).powerset, k.pick v S) * k.retry z y
      else 0 := by
  have selectSets (D : Finset I) (v : Y) :
      (∑ S ∈ (univ : Finset I).powerset, if S ⊆ D then k.pick v S else 0) =
        ∑ S ∈ D.powerset, k.pick v S := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp
  unfold mass
  simp_rw [← subset_inter_iff, selectSets]
  by_cases h : B = univ
  · rw [if_pos h, ← k.pick_total, ← sum_sub_distrib, sum_mul]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun v _ => ?_
    rw [← selectSets (agreement ref z) v, ← sum_sub_distrib, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    by_cases hs : S ⊆ agreement ref z <;> simp [h, hs]
  · simp [h]

/-- On an unreachable retry branch use the original answer law. -/
private theorem normalize (r d : Y → ℝ) (hr : ∀ y, 0 ≤ r y)
    (hd : ∀ y, 0 ≤ d y) (ht : ∑ y, d y = 1) :
    ∃ k : Y → ℝ, (∀ y, 0 ≤ k y) ∧ (∑ y, k y = 1) ∧
      ∀ y, (∑ v, r v) * k y = r y := by
  by_cases h : ∑ v, r v = 0
  · refine ⟨d, hd, ht, fun y => ?_⟩
    have hy := (sum_eq_zero_iff_of_nonneg (fun i _ => hr i)).mp h y (mem_univ y)
    rw [h, zero_mul, hy]
  · refine ⟨fun y => r y / ∑ v, r v,
      fun y => div_nonneg (hr y) (sum_nonneg fun i _ => hr i), ?_, ?_⟩
    · rw [← sum_div, div_self h]
    · exact fun y => mul_div_cancel₀ (r y) h

/-- For a normalized product channel, a single reference x can be optimized
simultaneously for every subset and answer while remaining exact at every z. -/
theorem designated_reader (f : Y → I → Bool → ℝ) (hn : ∀ y i b, 0 ≤ f y i b)
    (ht : ∀ z, ∑ y, likelihood (f y) z = 1) :
    ∃ k : CheckPlan I Y,
      (∀ z y, k.mass x z univ y = likelihood (f y) z) ∧
      ∀ B y, k.mass x x B y = bound (likelihood (f y)) x B := by
  let m := fun y => readMass (f y) x
  have total : ∑ y, ∑ S ∈ (univ : Finset I).powerset, m y S = 1 := by
    refine Eq.trans (sum_congr rfl fun y _ => ?_) (ht x)
    dsimp only [m]
    rw [sum_readMass]
    simp [likelihood]
  let passed := fun z y => ∑ S ∈ (agreement x z).powerset, m y S
  let r := fun z y => likelihood (f y) z - passed z y
  have nn (z y) : 0 ≤ r z y := by
    apply sub_nonneg.mpr
    have hz := (agreement_iff x z _).mp (Finset.Subset.refl (agreement x z))
    exact (prefix_sets (f y) x (hn y) _).le.trans
      ((bound_least x _ _).2 ⟨z, hz, rfl⟩)
  choose retry retry_nn retry_total retry_mass using fun z =>
    normalize (r z) (fun y => likelihood (f y) z) (nn z)
      (fun y => prod_nonneg fun i _ => hn y i (z i)) (ht z)
  let k : CheckPlan I Y :=
    ⟨m, retry, fun y => readMass_nonneg (f y) x (hn y), total, retry_nn, retry_total⟩
  refine ⟨k, ?_, ?_⟩
  · intro z y
    have fail : ∑ v, r z v = 1 - ∑ v, passed z v := by
      dsimp only [r]
      rw [sum_sub_distrib, ht]
    rw [CheckPlan.mass_eq, univ_inter, if_pos rfl]
    change passed z y + (1 - ∑ v, passed z v) * retry z y = _
    rw [← fail, retry_mass]
    exact add_sub_cancel _ _
  · intro B y
    have all : agreement x x = univ := by ext; simp [agreement]
    rw [CheckPlan.mass_eq, all, inter_univ]
    change (∑ S ∈ B.powerset, m y S) +
      (if B = univ then (1 - ∑ v, ∑ S ∈ univ.powerset, m v S) * retry x y else 0) = _
    rw [total, sub_self, zero_mul, ite_self, add_zero]
    exact prefix_sets _ _ (hn y) _

end Check

/-! ## A necessary condition on a single reader

Erase output labels. The inequality concerns only read events, so it
even applies to trees under no constraint on what they return.
-/

inductive Tree (J : Type*) where
  | stop
  | ask (i : J) (next : Bool → Tree J)

def Tree.reads : Tree I → (I → Bool) → Finset I
  | .stop, _ => ∅
  | .ask i next, z => insert i ((next (z i)).reads z)

variable {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (t : Ω → Tree I)

/-- The same lottery of deterministic trees is used at every input. -/
def stay (z : I → Bool) (B : Finset I) : ℝ :=
  ∑ w, if (t w).reads z ⊆ B then q w else 0

/-- Compare one run on x with a potentially different test input for each address. -/
theorem first_read_cut (hq : ∀ w, 0 ≤ q w) (norm : ∑ w, q w = 1)
    (test : I → I → Bool) :
    1 - stay q t x ∅ ≤ ∑ i, (1 - stay q t (test i) {i}ᶜ) := by
  have cost (z : I → Bool) (B : Finset I) :
      1 - stay q t z B = ∑ w, if (t w).reads z ⊆ B then 0 else q w := by
    rw [← norm, stay, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    split <;> simp
  simp_rw [cost]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  have nn (i : I) (_ : i ∈ univ) :
      0 ≤ if (t w).reads (test i) ⊆ {i}ᶜ then 0 else q w := by
    split
    · exact le_rfl
    · exact hq w
  cases h : t w with
  | stop => simp [Tree.reads]
  | ask i next =>
    have hi : ¬ (t w).reads (test i) ⊆ {i}ᶜ := by
      intro hs
      have hm : i ∈ (t w).reads (test i) := by simp [h, Tree.reads]
      exact mem_compl.mp (hs hm) (mem_singleton_self _)
    have hsingle := single_le_sum nn (mem_univ i)
    rw [if_neg hi, h] at hsingle
    have he : ¬ (Tree.ask i next).reads x ⊆ ∅ := fun hs =>
      not_mem_empty i (hs (mem_insert_self i _))
    rw [if_neg he]
    exact hsingle

namespace Five

abbrev Addr := Fin 3
abbrev Input := Addr → Bool
abbrev Cell := Fin 5
abbrev Reply := Bool × Bool × Bool

def bit (r b : Bool) : ℝ := if r = b then 3 / 4 else 1 / 4

/-- The fibers in order are 000, *01, 1*0, 01*, 111. -/
def label : Reply → Cell
  | (false, false, false) => 0
  | (_, false, true) => 1
  | (true, _, false) => 2
  | (false, true, _) => 3
  | (true, true, true) => 4

def atom (r : Reply) (z : Input) : ℝ :=
  bit r.1 (z 0) * bit r.2.1 (z 1) * bit r.2.2 (z 2)

def law (y : Cell) (z : Input) : ℝ :=
  ∑ r : Reply, if label r = y then atom r z else 0

private theorem bit_sum (b : Bool) : bit true b + bit false b = 1 := by
  cases b <;> norm_num [bit]

theorem law_sum (z : Input) : ∑ y, law y z = 1 := by
  unfold law
  rw [sum_comm]
  simp [Fintype.sum_prod_type, Fintype.sum_bool, atom, ← add_mul, ← mul_add, bit_sum]

/-- Compute factors independently of the definition by summation. -/
def factors : Cell → Addr → Bool → ℝ :=
  ![![bit false, bit false, bit false],
    ![fun _ => 1, bit false, bit true],
    ![bit true, fun _ => 1, bit false],
    ![bit false, bit true, fun _ => 1],
    ![bit true, bit true, bit true]]

theorem law_product (y : Cell) : law y = likelihood (factors y) := by
  funext z
  fin_cases y <;>
    simp (config := { decide := true }) [law, atom, label, likelihood, factors,
      Fin.prod_univ_three, Fintype.sum_prod_type, Fintype.sum_bool,
      ← add_mul, ← mul_add, bit_sum]

theorem factors_nonneg (y : Cell) (i : Addr) (b : Bool) : 0 ≤ factors y i b := by
  have h (r : Bool) : 0 ≤ bit r b := by unfold bit; split <;> norm_num
  fin_cases y <;> fin_cases i <;> simp [factors, h]

/-- The local coefficients pass (3) at every designated input. -/
theorem local_pass (z : Input) (y : Cell) (S : Finset Addr) :
    0 ≤ mobius (bound (law y) z) S := by
  rw [law_product, coefficient _ _ (factors_nonneg y)]
  exact readMass_nonneg _ _ (factors_nonneg y) S

theorem local_reader (z : Input) :
    ∃ k : CheckPlan Addr Cell, (∀ v y, k.mass z v univ y = law y v) ∧
      ∀ B y, k.mass z z B y = bound (law y) z B := by
  simp_rw [law_product]
  apply designated_reader z factors factors_nonneg
  intro v
  simp_rw [← law_product]
  exact law_sum v

/-- The allowed set B is the complement of the set whose hit is charged. -/
def allowance (z : Input) (B : Finset Addr) : ℝ := ∑ y, bound (law y) z B

theorem cell_bound (z : Input) (B : Finset Addr) (y : Cell) :
    bound (law y) z B =
      ∏ j, if j ∈ B then factors y j (z j) else common (factors y) j := by
  rw [law_product, bound_product _ _ (factors_nonneg y)]

/-- No reads. The five cells contribute 1,4,4,4,1 tickets in order. -/
theorem empty_allowance (z : Input) : allowance z ∅ = 14 / 64 := by
  norm_num [allowance, cell_bound, Fin.sum_univ_five, Fin.prod_univ_three,
    common, factors, bit, min_def]

/-- Rows 001, 100, 010 match the two specified bits of the corresponding star. -/
def testRow : Addr → Input :=
  ![![false, false, true], ![true, false, false], ![false, true, false]]

theorem skip_allowance (i : Addr) : allowance (testRow i) {i}ᶜ = 50 / 64 := by
  fin_cases i <;>
    simp (config := { decide := true }) [allowance, cell_bound, Fin.sum_univ_five,
      Fin.prod_univ_three] <;>
    norm_num [common, factors, bit, testRow, min_def]

/-- Fix the last two bits, leaving the first one free. -/
theorem atom_bound (z : Input) (r : Reply) :
    bound (atom r) z {0}ᶜ = 1 / 4 * bit r.2.1 (z 1) * bit r.2.2 (z 2) := by
  let f : Addr → Bool → ℝ := ![bit r.1, bit r.2.1, bit r.2.2]
  have eq : atom r = likelihood f := by
    funext v
    simp [likelihood, Fin.prod_univ_three, f, atom]
  have hn : ∀ i b, 0 ≤ f i b := by
    intro i b
    have h (a : Bool) : 0 ≤ bit a b := by unfold bit; split <;> norm_num
    fin_cases i <;> simp [f, h]
  have hc : common f 0 = 1 / 4 := by
    cases hr : r.1 <;> norm_num [common, f, hr, bit, min_def]
  rw [eq, bound_product _ _ hn, Fin.prod_univ_three]
  simp (config := { decide := true }) [hc]
  rfl

/-- Full replies allow 32 tickets. The cell *01 alone changes 18 into 36. -/
theorem merge_tickets :
    (∑ r, bound (atom r) (testRow 0) {0}ᶜ) = 32 / 64 ∧
    (∑ r ∈ univ.filter (fun r => label r = 1),
      bound (atom r) (testRow 0) {0}ᶜ) = 18 / 64 ∧
    bound (law 1) (testRow 0) {0}ᶜ = 36 / 64 := by
  rw [sum_filter, cell_bound]
  simp (config := { decide := true }) [Fintype.sum_prod_type, Fintype.sum_bool, label,
    atom_bound, Fin.prod_univ_three]
  norm_num [common, factors, bit, testRow, min_def]

/-- At the three test rows the total permitted hit probability is only 42/64. -/
theorem ticket_gap (z : Input) :
    1 - allowance z ∅ = 50 / 64 ∧
    (∀ i, 1 - allowance (testRow i) {i}ᶜ = 14 / 64) ∧
    ∑ i, (1 - allowance (testRow i) {i}ᶜ) = 42 / 64 := by
  norm_num [empty_allowance, skip_allowance, Fin.sum_univ_three]

/-- Even four aggregate requirements contradict the first-read inequality. -/
theorem no_shared_tree (trees : Ω → Tree Addr) (hq : ∀ w, 0 ≤ q w)
    (norm : ∑ w, q w = 1) :
    ¬ ∀ (z : Input) (B : Finset Addr), stay q trees z B = allowance z B := by
  intro hits
  have h := first_read_cut (testRow 0) q trees hq norm testRow
  obtain ⟨anyRead, _, total⟩ := ticket_gap (testRow 0)
  simp_rw [hits, anyRead, total] at h
  norm_num at h

end Five

#print axioms readMass_nonneg
#print axioms least_completion
#print axioms prefix_sets
#print axioms unique_readMass
#print axioms coefficient
#print axioms mask_event
#print axioms merge_eq_iff
#print axioms designated_reader
#print axioms first_read_cut
#print axioms Five.law_sum
#print axioms Five.local_pass
#print axioms Five.local_reader
#print axioms Five.merge_tickets
#print axioms Five.ticket_gap
#print axioms Five.no_shared_tree

end PrefixSets
