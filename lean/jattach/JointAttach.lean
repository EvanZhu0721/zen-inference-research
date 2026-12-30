import JointBridge
import Mathlib.Algebra.BigOperators.Fin

/-!
# Giving a single discount to a cylinder

A nonempty product determines its factors by projection onto each block.
An empty product event may have different descriptions, but each has an
empty factor. The numerator vanishes in that case. No test of whether the
parent law gives the event positive mass is appropriate here.
-/

noncomputable section
namespace JointCost

open M3Paid M3Paid.Ternary

namespace Attachment

section Products

variable {I X Y : Type}

/-- The event is the intersection of the indicated block constraints. -/
def Factors (p : (I → X) → Bool) (A : I → X → Bool) : Prop :=
  ∀ v, p v = true ↔ ∀ i, A i (v i) = true

/-- Projection on the entire cube, including points outside both supports. -/
def project (p : (I → X) → Bool) (i : I) (x : X) : Bool := by
  classical
  exact decide (∃ v, p v = true ∧ v i = x)

theorem project_eq {p : (I → X) → Bool} {A : I → X → Bool}
    (hp : Factors p A) (hne : ∃ v, p v = true) : project p = A := by
  classical
  obtain ⟨v, hv⟩ := hne
  funext i x
  apply Bool.eq_iff_iff.mpr
  rw [project, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hp w).mp hw i
  · intro hx
    refine ⟨Function.update v i x, (hp _).mpr ?_, Function.update_same _ _ _⟩
    intro j
    by_cases he : j = i
    · subst j
      simpa using hx
    · rw [Function.update_noteq he]
      exact (hp v).mp hv j

theorem empty_factor {p : (I → X) → Bool} {A : I → X → Bool}
    (hp : Factors p A) (hempty : ¬ ∃ v, p v = true) :
    ∃ i, ∀ x, A i x ≠ true := by
  classical
  by_contra h
  have hex : ∀ i, ∃ x, A i x = true := by
    intro i
    by_contra hx
    exact h ⟨i, fun x hax => hx ⟨x, hax⟩⟩
  exact hempty ⟨fun i => (hex i).choose, (hp _).mpr fun i => (hex i).choose_spec⟩

variable [Zero Y]

/-- Extend a function on factors by zero off nonempty rectangles. -/
def onBox (f : (I → X → Bool) → Y) (p : (I → X) → Bool) : Y := by
  classical
  exact if (∃ A, Factors p A) ∧ (∃ v, p v = true) then f (project p) else 0

/-- Every representation yields the same value, even for inconsistent paths. -/
theorem onBox_eq {f : (I → X → Bool) → Y}
    (hf : ∀ A, (∃ i, ∀ x, A i x ≠ true) → f A = 0)
    {p : (I → X) → Bool} {A : I → X → Bool} (hp : Factors p A) :
    onBox f p = f A := by
  classical
  unfold onBox
  by_cases hne : ∃ v, p v = true
  · rw [if_pos ⟨⟨A, hp⟩, hne⟩, project_eq hp hne]
  · rw [if_neg (fun h => hne h.2), hf A (empty_factor hp hne)]

end Products

/-- Equation (6), with both orientations stored together. -/
def award (u r : ℝ) (x y z : Pair) : Pair :=
  (N u x y z / (3*r), N u x.swap y.swap z.swap / (3*r))

theorem award_zero (u r : ℝ) {x y z : Pair}
    (hz : x = 0 ∨ y = 0 ∨ z = 0) : award u r x y z = 0 := by
  rcases hz with rfl | rfl | rfl <;>
    simp [award, N, B, V, F, C, D, m, e, Prod.swap]

/-- The factor 1/3 belongs to the law, not to the unnormalized P and Q. -/
def third (s : Pair) : Pair := (s.1 / 3, s.2 / 3)

private theorem m_third (s : Pair) : m (third s) = m s / 3 :=
  min_div_div_right (by norm_num : (0 : ℝ) ≤ 3) _ _

private theorem e_third (s : Pair) : e (third s) = e s / 3 := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  change min (max (s.1 / 3 - s.2 / 3) 0) (s.2 / 3) = _
  have hmax := max_div_div_right h3 (s.1 - s.2) 0
  rw [zero_div] at hmax
  rw [← sub_div, hmax, min_div_div_right h3]
  rfl

private theorem normalize {u r : ℝ} (hr : 0 < r) {x y z : Pair}
    (hl : Local u r x y z) :
    (award u r x y z).1 ≤ m (third (parent x y z)) + u * e (third (parent x y z)) ∧
    2 * (award u r x y z).1 + (award u r x y z).2 ≤
      3 * m (third (parent x y z)) + u * e (third (parent x y z).swap) := by
  have hd : 0 < 3*r := mul_pos (by norm_num) hr
  simp only [award, m_third, e_third]
  constructor
  · rw [div_le_iff hd]
    linarith only [hl.1]
  · rw [← mul_div_assoc, ← add_div, div_le_iff hd]
    linarith only [hl.2]

/-- Apply (8) twice, with the labels exchanged in all three blocks at once. -/
theorem award_fits {u r : ℝ} (hr : 0 < r) (hv : Valid u r) {x y z : Pair}
    (hx : NN x) (hy : NN y) (hz : NN z) :
    Fits u (third (parent x y z)) (award u r x y z) := by
  have direct := normalize hr (hv x y z hx hy hz)
  have mirror := normalize hr (hv x.swap y.swap z.swap hx.symm hy.symm hz.symm)
  have hm : m (third (parent x.swap y.swap z.swap)) = m (third (parent x y z)) :=
    min_comm _ _
  rw [hm] at mirror
  exact ⟨direct.1, direct.2, mirror.1, mirror.2⟩

section Mixture

variable {X : Type} [Fintype X]

def weights (μ : Bool → X → ℝ) (a : X → Bool) : Pair :=
  (mass (μ false) a, mass (μ true) a)

private theorem three_cases : ∀ i : J, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem weights_nn {μ : Bool → X → ℝ} (hn : ∀ b x, 0 ≤ μ b x) (a : X → Bool) :
    NN (weights μ a) := by
  have h (b : Bool) : 0 ≤ mass (μ b) a := by
    apply Finset.sum_nonneg
    intro x _
    split
    · exact hn _ _
    · exact le_rfl
  exact ⟨h false, h true⟩

/-- The finite product identity behind terminal_parent also works for
    rectangles that need not be leaves of any physical tree. -/
private theorem mixture_mass (μ : Bool → X → ℝ) (b : Bool)
    {p : (J → X) → Bool} {A : J → X → Bool} (hp : Factors p A) :
    mass (Ternary.parent μ b) p = M b (fun j s => mass (μ s) (A j)) := by
  calc
    _ = mean (fun k => mass (product (given μ b k)) p) := by
      unfold mass
      rw [← mean_sum (fun v k => if p v then product (given μ b k) v else 0)]
      apply Finset.sum_congr rfl
      intro v _
      split <;> simp [Ternary.parent, mean]
    _ = _ := by
      unfold M
      apply congrArg mean
      funext k
      exact mass_product (given μ b k) p A hp

/-- Equation (5) under the actual three-row mixture, with the 1/3 restored. -/
theorem weights_product (μ : Bool → X → ℝ)
    {p : (J → X) → Bool} {A : J → X → Bool} (hp : Factors p A) :
    weights (Ternary.parent μ) p =
      third (parent (weights μ (A 0)) (weights μ (A 1)) (weights μ (A 2))) := by
  unfold weights
  rw [mixture_mass μ false hp, mixture_mass μ true hp]
  apply Prod.ext <;>
    simp (config := { decide := true }) [M, mean, Fin.sum_univ_three,
      Fin.prod_univ_three, side, third, parent, P, div_eq_mul_inv] <;> ac_rfl

private theorem fits_zero {u : ℝ} (hu : 0 ≤ u) {s : Pair} (hs : NN s) :
    Fits u s 0 := by
  have hm : 0 ≤ m s := le_min hs.1 hs.2
  have h3 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hm
  have he (x : Pair) (hx : NN x) : 0 ≤ u * e x :=
    mul_nonneg hu (le_min (le_max_right _ _) hx.2)
  simp only [Fits, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  exact ⟨add_nonneg hm (he s hs), add_nonneg h3 (he s.swap hs.symm),
    add_nonneg hm (he s.swap hs.symm), add_nonneg h3 (he s hs)⟩

/-- There is no ambient tree or strategy argument. -/
def discount (μ : Bool → X → ℝ) (u r : ℝ) : ((J → X) → Bool) → Pair :=
  onBox fun A : J → X → Bool =>
    award u r (weights μ (A 0)) (weights μ (A 1)) (weights μ (A 2))

theorem discount_eq (μ : Bool → X → ℝ) (u r : ℝ)
    {p : (J → X) → Bool} {A : J → X → Bool} (hp : Factors p A) :
    discount μ u r p =
      award u r (weights μ (A 0)) (weights μ (A 1)) (weights μ (A 2)) := by
  apply onBox_eq _ hp
  rintro a ⟨j, hj⟩
  have hj0 : weights μ (a j) = 0 := by simp [weights, mass, hj]
  apply award_zero
  rcases three_cases j with rfl | rfl | rfl <;> simp [hj0]

theorem discount_fits {μ : Bool → X → ℝ} (hn : ∀ b x, 0 ≤ μ b x)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) (hv : Valid u r) (p : (J → X) → Bool) :
    Fits u (weights (Ternary.parent μ) p) (discount μ u r p) := by
  by_cases h : ∃ A, Factors p A
  · obtain ⟨A, hp⟩ := h
    rw [discount_eq μ u r hp, weights_product μ hp]
    exact award_fits hr hv (weights_nn hn _) (weights_nn hn _) (weights_nn hn _)
  · unfold discount onBox
    rw [if_neg (fun hc => h hc.1)]
    have hn' (b : Bool) (v : J → X) : 0 ≤ Ternary.parent μ b v :=
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun j _ => hn _ (v j))
    exact fits_zero hu (weights_nn hn' p)

end Mixture

def block {h : ℕ} (T : M3Paid.Tree (J × Address h)) (t : T.Leaf)
    (j : J) (x : Input h) : Bool := T.accepts (Tree.inside j (probe h) x) t

/-- A path can interleave the blocks and repeat a query. Its predicate
    still factors by the questions addressed to each child. -/
theorem cut_factors {h : ℕ} (T : M3Paid.Tree (J × Address h)) (t : T.Leaf) :
    Factors (I := J) (X := Input h) (cut (h := h+1) T t) (block T t) := by
  intro v
  exact (Tree.accepts_run (Tree.answers (probe h) v) T t).trans
    (Tree.run_iff_inside v (probe h) T t)

theorem discount_cut (u r : ℝ) {h : ℕ}
    (T : M3Paid.Tree (J × Address h)) (t : T.Leaf) :
    discount (law h) u r (cut (h := h+1) T t) =
      award u r (row T t 0) (row T t 1) (row T t 2) := by
  have eqRow (j : J) : weights (law h) (block T t j) = row T t j := rfl
  rw [discount_eq (law h) u r (cut_factors T t), eqRow, eqRow, eqRow]

theorem discount_scaled (u : ℝ) {r : ℝ} (hr : 0 < r) {h : ℕ}
    (T : M3Paid.Tree (J × Address h)) (t : T.Leaf) (b : Bool) :
    3*r * pick b (discount (law h) u r (cut (h := h+1) T t)) = apply3 (N u) b T t := by
  rw [discount_cut]
  have hd : 3*r ≠ 0 := ne_of_gt (mul_pos (by norm_num) hr)
  cases b <;> simp [pick, award, apply3, atSide, mul_div_cancel₀, hd]

end Attachment

/-- The same function works for all trees and all leaves at height h+1.
    Only the two sign conditions and the local certificate are needed. -/
theorem attached_of_valid (u r : ℝ) (h : ℕ) (hu : 0 ≤ u) (hr : 0 < r)
    (hv : Valid u r) : Attached u r h := by
  refine ⟨Attachment.discount (law h) u r, ?_, Attachment.discount_scaled u hr⟩
  intro p
  exact Attachment.discount_fits (law_nonneg h) hu hr hv p

theorem attached (u r : ℝ) (h : ℕ) : Rates u r → Valid u r → Attached u r h :=
  fun hs => attached_of_valid u r h hs.1 hs.2.2.1

namespace Attachment

/-! ## Counterexample to attaching by the pair of parent masses alone -/

/-- Stop once two different bits are seen, or after reading all three. -/
def testTree : M3Paid.Tree (J × Address 0) :=
  .ask (0, ())
    (.ask (1, ()) (.ask (2, ()) .stop .stop) .stop)
    (.ask (1, ()) .stop (.ask (2, ()) .stop .stop))

def corner : Bool → testTree.Leaf
  | false => Sum.inl (Sum.inl (Sum.inl ()))
  | true => Sum.inr (Sum.inr (Sum.inr ()))

private theorem corner_row (s : Bool) (j : J) :
    row testTree (corner s) j = if s then (0,1) else (1,0) := by
  change (mass (point false) (block testTree (corner s) j),
    mass (point true) (block testTree (corner s) j)) = _
  rw [mass_point, mass_point]
  rcases three_cases j with rfl | rfl | rfl <;> cases s <;> rfl

/-- The paths 000 and 111 are both realizable, both have zero mass under
    both laws, and their side-zero numerators are u - 1 and 0. -/
theorem null_corners (u : ℝ) (s : Bool) :
    (∃ v, cut (h := 1) testTree (corner s) v = true) ∧
    weights (law 1) (cut (h := 1) testTree (corner s)) = 0 ∧
    apply3 (N u) false testTree (corner s) = if s then 0 else u - 1 := by
  refine ⟨⟨fun _ => s, ?_⟩, ?_, ?_⟩
  · cases s <;> rfl
  · have hw := weights_product (law 0) (cut_factors testTree (corner s))
    refine hw.trans ?_
    change third (parent (row testTree (corner s) 0) (row testTree (corner s) 1)
      (row testTree (corner s) 2)) = 0
    cases s <;> norm_num [corner_row, third, parent, P]
  · unfold apply3
    cases s <;> norm_num [corner_row, atSide, N, B, V, F, C, D, m, e]
    ring

/-- Even the first component of (6) cannot be a function solely of
    the two parent masses, already on one tree with no repeated reads. -/
theorem no_mass_rule {u r : ℝ} (hs : Rates u r) :
    ¬ ∃ f : Pair → ℝ, ∀ t : testTree.Leaf,
      3*r * f (weights (law 1) (cut (h := 1) testTree t)) = apply3 (N u) false testTree t := by
  rintro ⟨f, hf⟩
  have eqn (s : Bool) : 3*r * f 0 = if s then 0 else u - 1 := by
    obtain ⟨_, hw, hn⟩ := null_corners u s
    rw [← hw, hf, hn]
  have h1 : u = 1 := by
    have h : u - 1 = 0 := (eqn false).symm.trans (eqn true)
    exact sub_eq_zero.mp h
  subst u
  linarith only [hs.2.2.2.1, hs.2.2.2.2]

end Attachment

#print axioms JointCost.attached
#print axioms JointCost.attached_of_valid
#print axioms JointCost.Attachment.null_corners
#print axioms JointCost.Attachment.no_mass_rule

end JointCost
