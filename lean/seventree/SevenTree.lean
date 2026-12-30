import Paid
import Move
import Seven

/-!
A certificate for a homogeneous deficit bounds a sum over the actual
M3Paid query tree. We charge a child under its actual side and keep the
two sibling likelihoods on that side, even for the comparison score.
-/

open Finset M3Paid M3Paid.Tree M3Paid.Ternary
open M3Move (Likelihood Box Laws root refineBox MultiHom AxisConcave cube shape)

noncomputable section

namespace SevenTree

set_option autoImplicit false

/-- The sole external mathematical input to `paid`. -/
def Certificate : Prop :=
  ∃ F : (Fin 3 → ℝ) → ℝ, M3Move.AxisConcave 25 F ∧
    (∀ s, M3Move.cube 25 s →
      SevenTerms.deficit (s 0) (s 1) (s 2) ≤ F s) ∧
    F (fun _ => 0) ≤ 0

variable {I X Q : Type}

section TreeBound

variable [DecidableEq I]

/-- Intersect a prefix with the constraints of one physical terminal path.
    A question constrains only the block in its address. -/
def pathBox (bit : X → Q → Bool) (A : Box I X) (T : M3Paid.Tree (I × Q)) (t : T.Leaf) :
    Box I X :=
  fun i x => A i x && T.accepts (inside i bit x) t

private theorem prepend (bit : X → Q → Bool) (A : Box I X) (i j : I) (q : Q)
    (x : X) (a z : Bool) :
    (A i x && (inside i bit x (j, q) a && z)) =
      (refineBox A j (fun y => bit y q) a i x && z) := by
  by_cases h : i = j
  · subst i
    simp [inside, refineBox, Bool.and_assoc]
  · simp [inside, refineBox, h, Ne.symm h]

variable [Fintype X] [Fintype I]

/-- A bound at any prefix, including an impossible one. The leaf sum is
    unweighted. Each summand already contains all likelihood factors. -/
theorem tree_bound (P : Laws I X) (bit : X → Q → Bool) (T : M3Paid.Tree (I × Q))
    (A : Box I X) {D : Likelihood I → ℝ} {F : (I → ℝ) → ℝ} {r : ℝ}
    (hd : MultiHom D) (hr : 0 < r) (hf : AxisConcave r F)
    (hg : ∀ s, cube r s → D (shape r s) ≤ F s) :
    r ^ Fintype.card I * (∑ t : T.Leaf, D (P.ell (pathBox bit A T t))) ≤
      M3Move.mass (P.ell A) * F (M3Move.post r (P.ell A)) := by
  induction T generalizing A with
  | stop =>
    have e : ∀ t : (M3Paid.Tree.stop (Q := I × Q)).Leaf,
        pathBox bit A .stop t = A := by
      intro t
      funext i x
      simp [pathBox, accepts]
    simp only [e]
    change r ^ Fintype.card I * (∑ _ : Unit, D (P.ell A)) ≤ _
    rw [Fintype.sum_unique, hd.change (P.valid A) hr, ← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]
    exact mul_le_mul_of_nonneg_left (hg _ ((P.valid A).in_cube hr.le))
      (P.valid A).mass_nonneg
  | ask p l u il iu =>
    obtain ⟨j, q⟩ := p
    rw [sum_ask]
    unfold pathBox
    simp only [accepts, prepend]
    rw [mul_add]
    exact (add_le_add (il (refineBox A j (fun x => bit x q) false))
      (iu (refineBox A j (fun x => bit x q) true))).trans
      ((P.split A j (fun x => bit x q)).jensen hr.le hf)

end TreeBound

/-- Bound the sum on the actual local likelihoods of a ternary parent. -/
theorem sum_nonpos [Fintype X] (μ : Bool → X → ℝ) (bit : X → Q → Bool)
    (hn : ∀ b x, 0 ≤ μ b x) (ht : ∀ b, ∑ x, μ b x = 1)
    {D : Likelihood J → ℝ} {F : (J → ℝ) → ℝ} {r : ℝ}
    (hd : MultiHom D) (hr : 0 < r) (hf : AxisConcave r F)
    (hg : ∀ s, cube r s → D (shape r s) ≤ F s) (hz : F (fun _ => 0) ≤ 0)
    (T : M3Paid.Tree (J × Q)) :
    (∑ t : T.Leaf, D (likelihood μ bit T t)) ≤ 0 := by
  let P : Laws J X := ⟨fun _ => μ, fun _ => hn, fun _ => ht⟩
  have h := tree_bound P bit T root hd hr hf hg
  rw [P.mass_root, P.post_root, one_mul] at h
  have he (t : T.Leaf) : P.ell (pathBox bit root T t) = likelihood μ bit T t := by
    funext i b
    simp only [Laws.ell, pathBox, root, Bool.true_and, likelihood, localMass, mass, P]
  simp only [he] at h
  exact nonpos_of_mul_nonpos_right (h.trans hz) (pow_pos hr _)

/-! ## From the cost of interleaved queries to a leaf deficit -/

/-- Positive homogeneity, with the zero scale included. -/
def Hom (H : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b t, 0 ≤ t → H (t * a) (t * b) = t * H a b

/-- Only child j changes side in the second argument of H. -/
def debit (H : ℝ → ℝ → ℝ) (l : Likelihood J) (y : J → Bool) (j : J) : ℝ :=
  H (l j (y j)) (l j (!y j)) * ∏ k : Other j, l k.val (y k.val)

def bill (H : ℝ → ℝ → ℝ) (l : Likelihood J) : ℝ :=
  mean (fun r => ∑ j, debit H l (side false r) j)

def gap (H : ℝ → ℝ → ℝ) (c : ℝ) (l : Likelihood J) : ℝ :=
  c * H (M false l) (M true l) - bill H l

variable {H : ℝ → ℝ → ℝ} {c r : ℝ}

/-- A product over the physical siblings can be written without a subtype. -/
theorem siblings_prod [Fintype I] [DecidableEq I] (j : I) (w : I → ℝ) :
    (∏ k : Other j, w k.val) = ∏ i ∈ univ.erase j, w i :=
  (prod_subtype (p := fun i => i ≠ j) (univ.erase j) (by simp) w).symm

theorem debit_hom (hh : Hom H) (y : J → Bool) (j : J) :
    MultiHom (fun l => debit H l y j) := by
  intro w hw l
  have e : (∏ i, w i) = w j * ∏ k : Other j, w k.val := by
    rw [siblings_prod, mul_prod_erase _ _ (mem_univ j)]
  simp only [debit, M3Move.scale, hh _ _ _ (hw j), prod_mul_distrib, e]
  exact mul_mul_mul_comm _ _ _ _

theorem bill_hom (hh : Hom H) : MultiHom (bill H) := by
  intro w hw l
  have e (y : J → Bool) (j : J) :
      debit H (M3Move.scale w l) y j = (∏ i, w i) * debit H l y j :=
    debit_hom hh y j w hw l
  simp only [bill, mean, e, ← mul_sum]
  rw [mul_left_comm]

theorem mixture_hom (b : Bool) : MultiHom (M b) := by
  intro w _ l
  simp only [M, mean, M3Move.scale, prod_mul_distrib, ← mul_sum]
  rw [mul_left_comm]

theorem gap_hom (hh : Hom H) (c : ℝ) : MultiHom (gap H c) := by
  intro w hw l
  rw [gap, gap, mixture_hom false w hw, mixture_hom true w hw,
    hh _ _ _ (prod_nonneg fun i _ => hw i), bill_hom hh w hw, mul_sub, mul_left_comm c]

section Step

variable [Fintype X]

/-- Average the three uses of the frozen product inequality. The tree may
    stop after any transcript and may return to a previously queried block. -/
theorem pay_bill (μ : Bool → X → ℝ) (bit : X → Q → Bool) {k : ℝ}
    (hn : ∀ b x, 0 ≤ μ b x) (ih : ∀ a, Paid k H (μ a) (μ (!a)) bit)
    (T : M3Paid.Tree (J × Q)) :
    k * (∑ t : T.Leaf, bill H (likelihood μ bit T t)) ≤
      cost (parent μ false) (answers bit) T := by
  rw [cost_parent]
  unfold bill
  rw [mean_sum (fun t r => ∑ j, debit H (likelihood μ bit T t) (side false r) j)]
  unfold mean
  rw [mul_left_comm, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i _
  exact paid_product k H (given μ false i) (fun j => μ (!side false i j)) bit T
    (fun j => hn _) (fun j => ih _)

/-- One parent step for arbitrary finite child inputs. The score inequality
    follows after summing over leaves, with no pointwise sign assumption. -/
theorem parent_step (μ : Bool → X → ℝ) (bit : X → Q → Bool) {k : ℝ}
    (hn : ∀ b x, 0 ≤ μ b x) (ht : ∀ b, ∑ x, μ b x = 1)
    (hk : 0 ≤ k) (ih : ∀ a, Paid k H (μ a) (μ (!a)) bit)
    (hh : Hom H) (hr : 0 < r) {F : (J → ℝ) → ℝ} (hf : AxisConcave r F)
    (hg : ∀ s, cube r s → gap H c (shape r s) ≤ F s) (hz : F (fun _ => 0) ≤ 0) :
    Paid (k * c) H (parent μ false) (parent μ true) (answers bit) := by
  intro T
  have h := sum_nonpos μ bit hn ht (gap_hom hh c) hr hf hg hz T
  unfold gap at h
  rw [sum_sub_distrib, ← mul_sum, sub_nonpos] at h
  unfold score
  simp only [terminal_parent]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h hk).trans (pay_bill μ bit hn ih T)

end Step

/-! ## From the one-step bound to every height and both orientations -/

/-- The two possible outcomes of the one-bit experiment. -/
def Normalized (H : ℝ → ℝ → ℝ) : Prop :=
  H 1 1 = 0 ∧ H 1 0 + H 0 1 = 1

open scoped Classical in
theorem point_score (hh : Hom H) (hu : Normalized H) (a b : Bool)
    (bit : Bool → Q → Bool) (T : M3Paid.Tree Q) :
    score H (point a) (point b) bit T =
      if T.run (bit a) = T.run (bit b) then 0 else 1 := by
  have h₀ : H 0 0 = 0 := by simpa using hh 1 1 0 le_rfl
  unfold score
  simp_rw [terminal_point]
  by_cases e : T.run (bit a) = T.run (bit b)
  · rw [if_pos e]
    apply sum_eq_zero
    intro t _
    rw [e]
    split
    · exact hu.1
    · exact h₀
  · rw [if_neg e]
    calc
      _ = ∑ t : T.Leaf, ((if T.run (bit a) = t then H 1 0 else 0) +
            (if T.run (bit b) = t then H 0 1 else 0)) := by
        apply sum_congr rfl
        intro t _
        by_cases ha : T.run (bit a) = t
        · have hb : T.run (bit b) ≠ t := fun h => e (ha.trans h.symm)
          simp [ha, hb]
        · by_cases hb : T.run (bit b) = t <;> simp [ha, hb, h₀]
      _ = 1 := by rw [sum_add_distrib]; simpa using hu.2

/-- A one-bit tree with two different paths must issue at least one probe. -/
theorem point_bound (hh : Hom H) (hu : Normalized H) (a b : Bool)
    (bit : Bool → Q → Bool) : Paid 1 H (point a) (point b) bit := by
  intro T
  have e : cost (point a) bit T = T.probes (bit a) := by
    simp [cost, point, ite_mul]
  rw [e, one_mul, point_score hh hu]
  split
  · exact probes_nonneg _ _
  · rename_i h
    cases T with
    | stop => exact (h rfl).elim
    | ask q l u =>
      rw [probes, work]
      apply le_add_of_nonneg_right
      split <;> exact probes_nonneg _ _

/-- Call the actual parent side false, regardless of its physical label. -/
def orient (b a : Bool) : Bool := if a then !b else b

theorem orient_not (b a : Bool) : orient b (!a) = !(orient b a) := by
  cases a <;> simp [orient]

theorem parent_orient [Fintype X] (μ : Bool → X → ℝ) (b a : Bool) :
    parent (fun z => μ (orient b z)) a = parent μ (orient b a) := by
  have e (i j : J) : orient b (side a i j) = side (orient b a) i j := by
    by_cases h : j = i <;> simp [side, h, orient_not]
  funext v
  simp only [parent, product, given, e]

/-- General recursive theorem. No symmetry of the score is assumed. -/
theorem paid_of_majorant (hh : Hom H) (hu : Normalized H) (hc : 0 ≤ c)
    (hr : 0 < r) {F : (J → ℝ) → ℝ} (hf : AxisConcave r F)
    (hg : ∀ s, cube r s → gap H c (shape r s) ≤ F s)
    (hz : F (fun _ => 0) ≤ 0) (h : ℕ) (b : Bool) :
    Paid (c ^ h) H (law h b) (law h (!b)) (probe h) := by
  induction h generalizing b with
  | zero =>
    rw [pow_zero]
    exact point_bound hh hu b (!b) (probe 0)
  | succ h ih =>
    let μ := fun z => law h (orient b z)
    have ih' (a : Bool) : Paid (c ^ h) H (μ a) (μ (!a)) (probe h) := by
      dsimp only [μ]
      rw [orient_not]
      exact ih _
    have hs := parent_step μ (probe h) (fun _ => law_nonneg h _)
      (fun _ => law_total h _) (pow_nonneg hc h) ih' hh hr hf hg hz
    dsimp only [μ] at hs
    rw [parent_orient, parent_orient] at hs
    rw [pow_succ]
    exact hs

/-! ## Identify the actual seven-term deficit on the radius-25 cube -/

/-- The averaged parent likelihoods on the two orientations. -/
theorem mixture_shape (s : J → ℝ) :
    M false (shape 25 s) = SevenTerms.M₀ (s 0) (s 1) (s 2) ∧
    M true (shape 25 s) = SevenTerms.M₁ (s 0) (s 1) (s 2) := by
  constructor <;>
    simp (config := { decide := true }) [M, mean, Fin.sum_univ_three,
      Fin.prod_univ_three, shape, side, SevenTerms.M₀, SevenTerms.M₁,
      one_div, div_eq_mul_inv] <;> ac_rfl

private theorem debit_erase (l : Likelihood J) (y : J → Bool) (j : J) :
    debit H l y j = H (l j (y j)) (l j (!y j)) *
      ∏ i ∈ univ.erase j, l i (y i) := by
  unfold debit
  rw [siblings_prod j (fun i => l i (y i))]

/-- All three minority placements and all three choices of charged block. -/
theorem bill_shape (s : J → ℝ) :
    bill SevenTerms.H (shape 25 s) = SevenTerms.B (s 0) (s 1) (s 2) := by
  have e₀ : (univ : Finset J).erase 0 = {1, 2} := by decide
  have e₁ : (univ : Finset J).erase 1 = {0, 2} := by decide
  have e₂ : (univ : Finset J).erase 2 = {0, 1} := by decide
  simp only [bill, mean, Fin.sum_univ_three, debit_erase, e₀, e₁, e₂]
  simp (config := { decide := true }) [shape, side, SevenTerms.B, SevenTerms.costRow,
    one_div, div_eq_mul_inv]
  ac_rfl

theorem gap_shape (s : J → ℝ) :
    gap SevenTerms.H (2629 / 1000) (shape 25 s) =
      SevenTerms.deficit (s 0) (s 1) (s 2) := by
  rw [gap, (mixture_shape s).1, (mixture_shape s).2, bill_shape, SevenTerms.deficit]

theorem seven_normalized : Normalized SevenTerms.H := by
  norm_num [Normalized, SevenTerms.H, SevenTerms.term, max_def]

/-- Physical lower bound conditional only on the continuous majorant. -/
theorem paid (cert : Certificate) (h : ℕ) (b : Bool) :
    Paid ((2629 / 1000 : ℝ) ^ h) SevenTerms.H (law h b) (law h (!b)) (probe h) := by
  obtain ⟨F, hf, hg, hz⟩ := cert
  refine paid_of_majorant SevenTerms.H_scale seven_normalized (by norm_num)
    (by norm_num) hf ?_ hz h b
  intro s hs
  rw [gap_shape]
  exact hg s hs

/-! ## A pointwise comparison fails on a common physical path -/

section OneProbe

/-- Stop after querying address q in block zero. -/
def oneProbe (q : Q) : M3Paid.Tree (J × Q) := .ask (0, q) .stop .stop

theorem yes_likelihood [Fintype X] (μ : Bool → X → ℝ) (bit : X → Q → Bool)
    (ht : ∀ b, ∑ x, μ b x = 1) (q : Q) (i : J) (b : Bool) :
    likelihood μ bit (oneProbe q) (Sum.inr ()) i b =
      if i = 0 then mass (μ b) (fun x => bit x q) else 1 := by
  change mass (μ b) (fun x => inside i bit x (0, q) true && true) = _
  by_cases h : i = 0
  · subst i
    simp [inside]
  · simp [inside, mass, h, Ne.symm h, ht]

theorem yes_mass [Fintype X] (μ : Bool → X → ℝ) (bit : X → Q → Bool)
    (ht : ∀ b, ∑ x, μ b x = 1) (q : Q) (b : Bool) :
    mass (parent μ b) (fun v => answers bit v (0, q)) =
      (mass (μ (!b)) (fun x => bit x q) + 2 * mass (μ b) (fun x => bit x q)) / 3 := by
  have e := terminal_parent μ b bit (oneProbe q) (Sum.inr ())
  simp only [terminal, oneProbe, accepts, Bool.and_true, Bool.beq_true] at e
  rw [e]
  change M b (likelihood μ bit (oneProbe q) (Sum.inr ())) = _
  simp (config := { decide := true }) [M, mean, Fin.sum_univ_three,
    Fin.prod_univ_three, yes_likelihood μ bit ht, side]
  ring

theorem height_one_yes (b : Bool) :
    mass (law 1 b) (fun v => probe 1 v (0, ())) = if b then 2 / 3 else 1 / 3 := by
  have e := yes_mass point (fun x (_ : Unit) => x) (law_total 0) () b
  change mass (parent point b) (fun v => answers (fun x (_ : Unit) => x) v (0, ())) = _
  rw [e, mass_point, mass_point]
  cases b <;> norm_num

/-- At height two the yes leaf of a single probe has positive probability
    on both sides. Even on that common support the leaf deficit is positive. -/
theorem positive_leaf :
    let T := oneProbe (Q := Address 1) (0, ())
    let t : T.Leaf := Sum.inr ()
    let d := gap SevenTerms.H (2629 / 1000) (likelihood (law 1) (probe 1) T t)
    terminal (law 2 false) (probe 2) T t = 4 / 9 ∧
    terminal (law 2 true) (probe 2) T t = 5 / 9 ∧
    d = 3114691391 / 683100000000 ∧ 0 < d := by
  let q : Address 1 := (0, ())
  let l := likelihood (law 1) (probe 1) (oneProbe q) (Sum.inr ())
  have el (i : J) (b : Bool) : l i b =
      if i = 0 then (if b then 2 / 3 else 1 / 3) else 1 := by
    dsimp only [l, q]
    rw [yes_likelihood _ _ (law_total 1), height_one_yes]
  have em (b : Bool) : M b l = if b then 5 / 9 else 4 / 9 := by
    cases b <;> simp (config := { decide := true }) [M, mean, Fin.sum_univ_three,
      Fin.prod_univ_three, el, side] <;> norm_num
  have et (b : Bool) :
      terminal (law 2 b) (probe 2) (oneProbe q) (Sum.inr ()) = M b l :=
    terminal_parent (law 1) b (probe 1) (oneProbe q) (Sum.inr ())
  have eb : bill SevenTerms.H l =
      (SevenTerms.H (2 / 3) (1 / 3) + 2 * SevenTerms.H (1 / 3) (2 / 3)) / 3 := by
    have e₀ : (univ : Finset J).erase 0 = {1, 2} := by decide
    simp only [bill, mean, Fin.sum_univ_three, debit_erase, el]
    simp (config := { decide := true }) [e₀, side, seven_normalized.1]
    ring
  have eg : gap SevenTerms.H (2629 / 1000) l = 3114691391 / 683100000000 := by
    rw [gap, em, em, eb]
    norm_num [SevenTerms.H, SevenTerms.term, max_def]
  exact ⟨(et false).trans (em false), (et true).trans (em true), eg,
    lt_of_lt_of_eq (by norm_num) eg.symm⟩

end OneProbe

#print axioms SevenTree.tree_bound
#print axioms SevenTree.paid_of_majorant
#print axioms SevenTree.gap_shape
#print axioms SevenTree.paid
#print axioms SevenTree.positive_leaf

end SevenTree
end
