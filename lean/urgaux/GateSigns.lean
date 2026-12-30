import GateHeight
import PriceLift
import GateLaw

/-!
# Exact splitting and signs of the three-child correction

Only the product term survives at k = 0. Its split identity is algebraic,
whereas its sign uses the price recurrence. Neither uses a price certificate.

The singleton analysis identifies the support at every height. It also
locates the first obstruction to exact splits in the nonstationary recurrence
and gives the exact absolute mass of the signed correction.
-/

noncomputable section
namespace Unread
open Finset

namespace GateSigns

/-- A single row of a product law is separately additive in the child masses. -/
theorem row_split {I : Type} [Fintype I] [DecidableEq I] {m l r : I → V}
    {i : I} (h : Branch m l r i) (y : Bits I) :
    (∏ j, l j (y j)) + (∏ j, r j (y j)) = ∏ j, m j (y j) := by
  have same (v : I → V) (hv : ∀ j, j ≠ i → v j = m j) :
      (∏ j, v j (y j)) = v i (y i) * ∏ j ∈ univ.erase i, m j (y j) := by
    rw [← mul_prod_erase univ (fun j => v j (y j)) (mem_univ i)]
    congr 1
    exact prod_congr rfl fun j hj => by rw [hv j (mem_erase.mp hj).1]
  rw [same l h.left, same r h.right, ← add_mul, h.change]
  exact mul_prod_erase univ (fun j => m j (y j)) (mem_univ i)

theorem D3_zero (A B : ℝ) (m : Fin 3 → V) (b : Bool) :
    D3 0 A B m b = (A + B) * (∏ j, m j b) / 3 := by
  simp only [D3, zero_mul, sub_zero]

/-- Neither a price bound nor a sign restriction on A or B is required. -/
theorem D3_linear (A B : ℝ) : LinearStep (D3 0 A B) := by
  intro m l r i h b
  simp only [D3_zero, ← add_div, ← mul_add, row_split h (fun _ => b)]

theorem price_pos (h : ℕ) : 0 < (seq3 0 h).1 + (seq3 0 h).2 := by
  obtain ⟨ha,hb,_⟩ := seq3_bounds (k := 0) le_rfl (by norm_num) h
  exact add_pos_of_pos_of_nonneg ha hb

theorem iter_prob {n : ℕ} {w : Law (Fin n)} (hw : Probability w) (h : ℕ) :
    Probability (iterLaw w h) := by
  induction h with
  | zero => exact bit_prob
  | succ _ ih => exact prob_lift hw ih

end GateSigns

open GateSigns

/-- Equality for each label at every bit, including repeated or inconsistent pins. -/
theorem K3_add (h : ℕ) : Additive (K3 0 h) := by
  induction h with
  | zero => intro _ _ _; simp [K3, zeroK]
  | succ h ih => exact lift_additive w3_prob (iter_prob w3_prob h) ih (D3_linear _ _)

/-- Every mask has a nonnegative correction for each label. -/
theorem K3_nn (h : ℕ) : Componentwise (K3 0 h) := by
  induction h with
  | zero => intro _ _; exact le_rfl
  | succ h ih =>
    refine liftK_nonneg w3_prob (iter_prob w3_prob h) ih ?_
    intro m hm b
    rw [D3_zero]
    exact div_nonneg (mul_nonneg (price_pos h).le (prod_nonneg fun j _ => hm j b))
      (by norm_num)

namespace GateSigns

variable {Q : Type}

/-- A fully specified assignment, in the same mask language as the splits. -/
def point (x : Bits Q) : Mask Q := fun q a => a == x q

theorem inside_point (x y : Bits Q) : inside (point x) y = true ↔ y = x := by
  simp only [inside, point, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun h => funext h, fun h => congrFun h⟩

theorem mass_point [Fintype Q] [DecidableEq Q] (μ : Law Q) (x : Bits Q) (b : Bool) :
    mass μ (point x) b = μ b x := by
  simp [mass, M3Paid.mass, inside_point]

/-- On a finite cube, exact pin splits alone determine all mask values from
singleton weights, even for signed corrections and inconsistent records. -/
theorem of_points [Fintype Q] [DecidableEq Q] {K : Mask Q → V} (hk : Additive K)
    (M : Mask Q) (b : Bool) :
    K M b = mass (fun a x => K (point x) a) M b := by
  let μ : Law Q := fun a x => K (point x) a
  suffices step : ∀ s : Finset Q, ∀ T : Mask Q,
      (∀ q, q ∉ s → ¬(T q false = true ∧ T q true = true)) →
      K T b = mass μ T b from step univ M (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro T ht
    by_cases empty : ∃ q, T q false = false ∧ T q true = false
    · obtain ⟨q,hf,hu⟩ := empty
      have fix (a : Bool) : pin T q a = T := by
        funext j c
        by_cases hj : j = q
        · subst j
          cases c <;> simp [pin, hf, hu]
        · simp [pin, hj]
      have e := hk T q b
      have f := split_mass μ T q b
      simp only [fix] at e f
      linarith only [e,f]
    · let x : Bits Q := fun q => T q true
      have e : T = point x := by
        funext q a
        have h := ht q (not_mem_empty q)
        have hn : ¬(T q false = false ∧ T q true = false) := fun e => empty ⟨q,e⟩
        change T q a = (a == T q true)
        cases a <;> cases hf : T q false <;> cases hu : T q true <;>
          simp [hf,hu] at h hn ⊢
      rw [e, mass_point]
  | @insert i s _ ih =>
    intro T ht
    rw [← hk T i b, ← split_mass μ T i b]
    have sub (a : Bool) : K (pin T i a) b = mass μ (pin T i a) b := by
      apply ih
      intro q hq
      by_cases e : q = i
      · subst q
        cases a <;> simp [pin]
      · simpa [pin,e] using ht q (by simp [e,hq])
    rw [sub,sub]

section Rows

variable {I : Type} [Fintype I] [DecidableEq I] {v : Bits I} {m : I → V}

/-- A singleton input fixes the only row that can contribute. -/
theorem forced_row (w : Law I) (b : Bool)
    (hm : ∀ i a, m i a ≠ 0 → v i = a) :
    rowMass w m b = w b v * ∏ i, m i (v i) := by
  apply Fintype.sum_eq_single v
  intro y hy
  by_contra h
  exact hy (funext fun i => (hm i _ (prod_ne_zero_iff.mp
    (right_ne_zero_of_mul h) i (mem_univ i))).symm)

/-- Replacing one child by a correction preserves the forced row if the
correction is also supported on the child's true label. -/
theorem forced_child (w : Law I) (b : Bool) (i : I) (z : V)
    (hm : ∀ j a, m j a ≠ 0 → v j = a) (hz : ∀ a, z a ≠ 0 → v i = a) :
    inner (coef w m b i) z =
      w b v * (∏ j ∈ univ.erase i, m j (v j)) * z (v i) := by
  have e : inner (coef w m b i) z =
      ∑ y, w b y * (∏ j ∈ univ.erase i, m j (y j)) * z (y i) := by
    unfold inner coef
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    cases hy : y i <;> simp [hy]
  rw [e]
  apply Fintype.sum_eq_single v
  intro y hy
  by_contra h
  apply hy
  funext j
  by_cases hj : j = i
  · subst j
    exact (hz _ (right_ne_zero_of_mul h)).symm
  · exact (hm j _ (prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul h))
      j (mem_erase.mpr ⟨hj,mem_univ j⟩))).symm

private theorem count_zero (n : I → ℕ) :
    (∑ j, n j) = 0 ↔ ∀ j, n j = 0 := by
  simp only [sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (n j)),
    mem_univ, forall_true_left]

private theorem count_one (n : I → ℕ) :
    (∑ j, n j) = 1 ↔ ∃ i, n i = 1 ∧ ∀ j, j ≠ i → n j = 0 := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j, n j) ≠ 0 from h ▸ one_ne_zero)
    rw [← add_sum_erase univ n (mem_univ i)] at h
    have he : (∑ j ∈ univ.erase i, n j) = 0 := by omega
    refine ⟨i, by omega, fun j hj => ?_⟩
    exact (sum_eq_zero_iff_of_nonneg (fun a _ => Nat.zero_le (n a))).mp he j
      (mem_erase.mpr ⟨hj,mem_univ j⟩)
  · rintro ⟨i,hi,hs⟩
    exact (Fintype.sum_eq_single i hs).trans hi

private theorem sum_support {α : Type} [Fintype α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    (∑ a, f a) ≠ 0 ↔ ∃ a, f a ≠ 0 := by
  simp only [Ne, sum_eq_zero_iff_of_nonneg (fun a _ => h a), mem_univ, forall_true_left,
    not_forall]

/-- Only the unique child containing the counted gate can contribute.
Consequently this support calculation needs no sign or cancellation estimate. -/
private theorem marked_sum {n : I → ℕ} {f : I → ℝ} {P : Prop}
    (hf : ∀ i, f i ≠ 0 ↔ P ∧ n i = 1 ∧ ∀ j, j ≠ i → n j = 0) :
    (∑ i, f i) ≠ 0 ↔ P ∧ (∑ i, n i) = 1 := by
  rw [count_one]
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨((hf i).mp hi).1, i, ((hf i).mp hi).2⟩
  · rintro ⟨hp,i,hi,hs⟩
    rw [Fintype.sum_eq_single i]
    · exact (hf i).mpr ⟨hp,hi,hs⟩
    · intro j hj
      by_contra h
      exact zero_ne_one ((hs j hj).symm.trans ((hf j).mp h).2.1)

end Rows

/-- The indicator counts the gate itself, regardless of its output label. -/
def gateCount (y : Bits (Fin 3)) : ℕ := if ∀ i, y i = truth3 y then 1 else 0

theorem gateCount_iff (y : Bits (Fin 3)) :
    gateCount y = 1 ↔ ∀ i j, y i = y j := by
  have e : (∀ i, y i = truth3 y) ↔ ∀ i j, y i = y j := by
    constructor
    · exact fun h i j => (h i).trans (h j).symm
    · intro h i
      rw [truth3, if_pos (h 0 1)]
      exact h i 0
  simp [gateCount, e]

/-- Count over all internal vertices, including descendants of unanimous gates. -/
def unanimousCount : (h : ℕ) → Bits (Addr 3 h) → ℕ
  | 0 => fun _ => 0
  | h+1 => fun x => gateCount (Color.labels (root truth3 h) x) +
      ∑ i, unanimousCount h (Color.block x i)

private theorem support_w3 (b : Bool) (y : Bits (Fin 3)) :
    w3 b y ≠ 0 ↔ truth3 y = b ∧ ¬ ∀ i, y i = truth3 y := by
  have atoms : w3 b y ≠ 0 ↔
      y = ![!b,b,b] ∨ y = ![b,!b,b] ∨ y = ![b,b,!b] := by
    unfold w3 atom
    split_ifs <;> simp_all
    norm_num
  rw [atoms]
  have e : y = ![y 0,y 1,y 2] := by
    funext i
    revert i
    simp [Fin.forall_fin_succ]
  rw [e]
  cases b <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide

/-- Transfer the two support formulas through a single three-child gate.
The two contributions to the correction are mutually exclusive. -/
theorem gate_support {v : Bits (Fin 3)} {n : Fin 3 → ℕ} {m z : Fin 3 → V}
    {A B : ℝ} (hp : A + B ≠ 0)
    (hm : ∀ i a, m i a ≠ 0 ↔ v i = a ∧ n i = 0)
    (hz : ∀ i a, z i a ≠ 0 ↔ v i = a ∧ n i = 1) (b : Bool) :
    (rowMass w3 m b ≠ 0 ↔ truth3 v = b ∧ gateCount v + (∑ i, n i) = 0) ∧
    ((∑ i, inner (coef w3 m b i) (z i)) + D3 0 A B m b ≠ 0 ↔
      truth3 v = b ∧ gateCount v + (∑ i, n i) = 1) := by
  have label (i a) (h : m i a ≠ 0) := ((hm i a).mp h).1
  have law : rowMass w3 m b ≠ 0 ↔ w3 b v ≠ 0 ∧ (∑ i, n i) = 0 := by
    simp [forced_row w3 b label, mul_ne_zero_iff, prod_ne_zero_iff, hm, count_zero]
  have child : (∑ i, inner (coef w3 m b i) (z i)) ≠ 0 ↔
      w3 b v ≠ 0 ∧ (∑ i, n i) = 1 := by
    apply marked_sum
    intro i
    rw [forced_child w3 b i (z i) label (fun a h => ((hz i a).mp h).1)]
    simp [mul_ne_zero_iff, prod_ne_zero_iff, hm, hz, and_assoc, and_left_comm, and_comm]
  have top : D3 0 A B m b ≠ 0 ↔ (∀ i, v i = b) ∧ (∑ i, n i) = 0 := by
    rw [D3_zero, div_ne_zero_iff, mul_ne_zero_iff, prod_ne_zero_iff, count_zero]
    simp [hp, hm, forall_and]
  have mono : (∀ i, v i = b) ↔ truth3 v = b ∧ ∀ i, v i = truth3 v := by
    constructor
    · intro h
      have e : truth3 v = b := by simp [truth3,h]
      exact ⟨e, fun i => (h i).trans e.symm⟩
    · rintro ⟨e,h⟩ i
      exact (h i).trans e
  rw [support_w3] at law child
  rw [mono] at top
  by_cases h : ∀ i, v i = truth3 v
  · have zero : (∑ i, inner (coef w3 m b i) (z i)) = 0 := by simpa [h] using child
    simp [law, zero, top, gateCount, h]
  · have zero : D3 0 A B m b = 0 := by simpa [h] using top
    simp [law, zero, child, gateCount, h]

/-- A zero base and the product recurrence suffice for exact support.
The two prices may vary arbitrarily with height provided their sum never vanishes. -/
theorem iter_support (K : ∀ h, Mask (Addr 3 h) → V) (base : K 0 = zeroK Unit)
    (step : ∀ h, ∃ A B : ℝ, A + B ≠ 0 ∧
      K (h+1) = liftK w3 (iterLaw w3 h) (K h) (D3 0 A B))
    (h : ℕ) (x : Bits (Addr 3 h)) (b : Bool) :
    (iterLaw w3 h b x ≠ 0 ↔ root truth3 h x = b ∧ unanimousCount h x = 0) ∧
    (K h (point x) b ≠ 0 ↔ root truth3 h x = b ∧ unanimousCount h x = 1) := by
  induction h generalizing b with
  | zero =>
    rw [base]
    simp [iterLaw, bitLaw, zeroK, root, unanimousCount]
  | succ h ih =>
    obtain ⟨A,B,hp,eq⟩ := step h
    let v := Color.labels (root truth3 h) x
    let n := fun i => unanimousCount h (Color.block x i)
    let m := parts (iterLaw w3 h) (point x)
    let z := fun i => K h (point (Color.block x i))
    have hm (i a) : m i a ≠ 0 ↔ v i = a ∧ n i = 0 := by
      change mass (iterLaw w3 h) (point (Color.block x i)) a ≠ 0 ↔ _
      rw [mass_point]
      exact (ih _ a).1
    have hz (i a) : z i a ≠ 0 ↔ v i = a ∧ n i = 1 := (ih _ a).2
    rw [eq, ← mass_point (iterLaw w3 (h+1)) x b, iterLaw, mass_lift]
    exact gate_support hp hm hz b

/-- The hard law and the correction live on distinct levels of the count. -/
theorem K3_support (h : ℕ) (x : Bits (Addr 3 h)) (b : Bool) :
    (iterLaw w3 h b x ≠ 0 ↔ root truth3 h x = b ∧ unanimousCount h x = 0) ∧
    (K3 0 h (point x) b ≠ 0 ↔ root truth3 h x = b ∧ unanimousCount h x = 1) := by
  apply iter_support (K3 0) rfl _ h x b
  exact fun j => ⟨_, _, (price_pos j).ne', rfl⟩

/-- Exact support on arbitrary cylinders, including the empty cylinder. -/
theorem K3_mask (h : ℕ) (M : Mask (Addr 3 h)) (b : Bool) :
    K3 0 h M b ≠ 0 ↔ ∃ x, inside M x = true ∧ root truth3 h x = b ∧
      unanimousCount h x = 1 := by
  rw [of_points (K3_add h) M b]
  unfold mass M3Paid.mass
  have nn (x : Bits (Addr 3 h)) :
      0 ≤ if inside M x then K3 0 h (point x) b else 0 := by
    split
    · exact K3_nn h _ _
    · exact le_rfl
  rw [sum_support nn]
  refine exists_congr fun x => ?_
  cases hx : inside M x <;> simp [hx, (K3_support h x b).2]

section Boundary

/-- If the two labels have disjoint supports, a point either kills the hinge
or doubles that child's mass. Three children therefore give a factor of eight. -/
private theorem D3_point [Fintype Q] [DecidableEq Q] {μ : Law Q} (hμ : Probability μ)
    (disj : ∀ a x, μ a x ≠ 0 → μ (!a) x = 0)
    (k A B : ℝ) (x : Bits (Fin 3 × Q)) (b : Bool) :
    D3 k A B (parts μ (point x)) b =
      D3 0 (A - 8*k*B) B (parts μ (point x)) b := by
  let m := parts μ (point x)
  have eval (j a) : m j a = μ a (Color.block x j) := mass_point μ _ _
  have hinge (j) : max (2*m j b - m j (!b)) 0 = 2*m j b := by
    simp only [eval]
    by_cases h : μ b (Color.block x j) = 0
    · rw [h, mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr (hμ.nn _ _))]
    · rw [disj _ _ h, sub_zero, max_eq_left (mul_nonneg (by norm_num) (hμ.nn _ _))]
  change D3 k A B m b = D3 0 (A - 8*k*B) B m b
  rw [D3_zero]
  unfold D3
  simp only [hinge, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  ring

/-- For disjoint probability laws this is the exact obstruction on *actual*
bit masks. Comparing the whole cube with all its singletons avoids choosing a
particular bad split. No assumption about realizability of arbitrary rows is used. -/
theorem lift_additive_iff [Fintype Q] [DecidableEq Q] {μ : Law Q} {K : Mask Q → V}
    {w : Law (Fin 3)} (hw : Probability w) (hμ : Probability μ) (disj : ∀ a x, μ a x ≠ 0 → μ (!a) x = 0)
    (hk : Additive K) (k A B : ℝ) :
    Additive (liftK w μ K (D3 k A B)) ↔ k * B = 0 := by
  constructor
  · intro h
    let T := liftK w μ K (D3 0 (A - 8*k*B) B)
    have ht : Additive T := lift_additive hw hμ hk (D3_linear _ _)
    have e : (fun a x => liftK w μ K (D3 k A B) (point x) a) =
        (fun a x => T (point x) a) := by
      funext a x
      simp only [T, liftK]
      rw [D3_point hμ disj]
    have agree : liftK w μ K (D3 k A B) (full _) false = T (full _) false := by
      rw [of_points h, e, ← of_points ht]
    have all : parts μ (full (Fin 3 × Q)) = fun _ _ => 1 :=
      funext fun _ => full_mass hμ
    simp only [T, liftK] at agree
    rw [add_right_inj, all, D3_zero] at agree
    norm_num [D3] at agree
    linarith only [agree]
  · intro h
    have e : D3 k A B = D3 0 A B := by
      funext m b
      simp [D3, h]
    rw [e]
    exact lift_additive hw hμ hk (D3_linear _ _)

/-- The initial second price vanishes, so even nonzero k is invisible at height one. -/
theorem first_height (k : ℝ) : K3 k 1 = K3 0 1 := by
  have e : D3 k 1 0 = D3 0 1 0 := by
    funext m b
    simp [D3]
  simp only [K3, seq3_zero, e]

/-- The next level detects every nonzero k. -/
theorem second_height (k : ℝ) : Additive (K3 k 2) ↔ k = 0 := by
  have disj (b : Bool) (x : Bits (Addr 3 1)) (h : iterLaw w3 1 b x ≠ 0) :
      iterLaw w3 1 (!b) x = 0 := by
    by_contra h'
    have e := ((K3_support 1 x b).1.mp h).1.symm.trans ((K3_support 1 x (!b)).1.mp h').1
    cases b <;> cases e
  change Additive (liftK w3 (iterLaw w3 1) (K3 k 1)
    (D3 k (seq3 k 1).1 (seq3 k 1).2)) ↔ k = 0
  rw [first_height, lift_additive_iff w3_prob (iter_prob w3_prob 1) disj (K3_add 1)]
  norm_num

theorem all_heights (k : ℝ) : (∀ h, Additive (K3 k h)) ↔ k = 0 := by
  constructor
  · exact fun h => (second_height k).mp (h 2)
  · rintro rfl
    exact K3_add

end Boundary

section Variation

private theorem constant_child {I : Type} [Fintype I] [DecidableEq I]
    {w : Law I} (hw : Probability w) (b : Bool) (i : I) (t : ℝ) :
    inner (coef w (fun _ _ => 1) b i) (fun _ => t) = t := by
  calc
    _ = (∑ y, w b y) * t := by
      unfold inner coef
      rw [sum_mul, sum_mul, ← sum_add_distrib, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      cases e : y i <;> simp [e]
    _ = t := by rw [hw.total, one_mul]

/-- The nonstationary total uses the first price at this height. -/
theorem K3_full (h : ℕ) (b : Bool) :
    K3 0 h (full _) b = (3 : ℝ)^h - (seq3 0 h).1 := by
  induction h generalizing b with
  | zero => simp [K3, zeroK]
  | succ h ih =>
    have ones : parts (iterLaw w3 h) (full (Fin 3 × Addr 3 h)) = fun _ _ => 1 :=
      funext fun _ => full_mass (iter_prob w3_prob h)
    have vals (i : Fin 3) :
        K3 0 h (restrictTo (full (Fin 3 × Addr 3 h)) i) =
          fun _ => (3 : ℝ)^h - (seq3 0 h).1 := funext ih
    change liftK w3 (iterLaw w3 h) (K3 0 h) (D3 0 (seq3 0 h).1 (seq3 0 h).2)
      (full (Fin 3 × Addr 3 h)) b = _
    unfold liftK
    rw [ones]
    simp only [vals, constant_child w3_prob, D3_zero, prod_const_one, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, seq3_succ, nextA, pow_succ]
    ring

/-- Disjointness makes the signed bound sharp. The norm here is the full
sum of absolute masses, with no factor of one half. -/
theorem K3_variation (h : ℕ) (b : Bool) :
    let c := (3 : ℝ)^h - (seq3 0 h).1
    let L := fun x => c * iterLaw w3 h b x - K3 0 h (point x) b
    (∑ x, L x) = 0 ∧ (∑ x, |L x|) = 2 * c := by
  intro c L
  have hc : 0 ≤ c := (K3_nn h (full _) b).trans_eq (K3_full h b)
  have sumK : (∑ x, K3 0 h (point x) b) = c := by
    have hf := K3_full h b
    rw [of_points (K3_add h)] at hf
    simpa [mass, M3Paid.mass, inside, full] using hf
  have prob := iter_prob w3_prob h
  have absL (x) : |L x| = c * iterLaw w3 h b x + K3 0 h (point x) b := by
    by_cases hx : iterLaw w3 h b x = 0
    · simp [L, hx, abs_of_nonneg (K3_nn h (point x) b)]
    · have count := (((K3_support h x b).1).mp hx).2
      have zero : K3 0 h (point x) b = 0 := by
        by_contra hn
        exact zero_ne_one (count.symm.trans (((K3_support h x b).2).mp hn).2)
      simp [L, zero, abs_of_nonneg (mul_nonneg hc (prob.nn b x))]
  constructor
  · simp only [L, sum_sub_distrib, ← mul_sum, prob.total, mul_one, sumK, sub_self]
  · simp only [absL, sum_add_distrib, ← mul_sum, prob.total, mul_one, sumK, two_mul]

end Variation

end GateSigns
end Unread

#print axioms Unread.GateSigns.D3_linear
#print axioms Unread.K3_add
#print axioms Unread.K3_nn
#print axioms Unread.GateSigns.of_points
#print axioms Unread.GateSigns.gateCount_iff
#print axioms Unread.GateSigns.gate_support
#print axioms Unread.GateSigns.iter_support
#print axioms Unread.GateSigns.K3_support
#print axioms Unread.GateSigns.K3_mask
#print axioms Unread.GateSigns.lift_additive_iff
#print axioms Unread.GateSigns.first_height
#print axioms Unread.GateSigns.second_height
#print axioms Unread.GateSigns.all_heights
#print axioms Unread.GateSigns.K3_full
#print axioms Unread.GateSigns.K3_variation
