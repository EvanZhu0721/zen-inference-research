import Paid
import Move

/-!
# From an axis-concave majorant to the recursive query invariant

Keep the original physical tree in the cost bound. Translate it to a tree of
local Boolean tests only to compare two sums over its terminal positions.
-/

noncomputable section
namespace M3Chain

open Finset M3Paid M3Paid.Tree M3Paid.Ternary

variable {I Q X : Type}

section Translation

/-- A probe at (i,q) is a local test of the input in block i. -/
def translate (bit : X → Q → Bool) : M3Paid.Tree (I × Q) → M3Move.Tree I X
  | .stop => .stop
  | .ask p l r => .ask p.1 (fun x => bit x p.2) (translate bit l) (translate bit r)

variable [DecidableEq I]

/-- Intersect a starting box with all constraints on a path, block by block. -/
def pathBox (bit : X → Q → Bool) (A : M3Move.Box I X) (T : M3Paid.Tree (I × Q))
    (t : T.Leaf) : M3Move.Box I X :=
  fun i x => A i x && T.accepts (inside i bit x) t

private theorem refine_inside (bit : X → Q → Bool) (A : M3Move.Box I X)
    (p : I × Q) (b : Bool) (i : I) (x : X) :
    M3Move.refineBox A p.1 (fun y => bit y p.2) b i x =
      (A i x && inside i bit x p b) := by
  by_cases h : i = p.1
  · subst i
    simp [M3Move.refineBox, inside]
  · simp [M3Move.refineBox, inside, h, Ne.symm h]

/-- A sum over syntax, for any starting box and any real functional.
Equal boxes at different terminals contribute separately. -/
theorem leaves_translate (bit : X → Q → Bool) (T : M3Paid.Tree (I × Q))
    (A : M3Move.Box I X) (f : M3Move.Box I X → ℝ) :
    (translate bit T).leaves A f = ∑ t : T.Leaf, f (pathBox bit A T t) := by
  induction T generalizing A with
  | stop =>
    change f A = ∑ _ : Unit, f (fun i x => A i x && true)
    simp
  | ask p l r il ir =>
    rw [translate, M3Move.Tree.leaves, il, ir, sum_ask]
    apply congrArg₂ (· + ·)
    all_goals
      apply sum_congr rfl
      intro t _
      apply congrArg f
      funext i x
      rw [pathBox, pathBox, refine_inside, accepts, Bool.and_assoc]

variable [Fintype X]

/-- At the root each block mass is exactly Paid's local mass. -/
theorem ell_pathBox (P : M3Move.Laws I X) (bit : X → Q → Bool)
    (T : M3Paid.Tree (I × Q)) (t : T.Leaf) (i : I) (b : Bool) :
    P.ell (pathBox bit M3Move.root T t) i b = localMass (P.p i b) bit T t i := by
  simp only [M3Move.Laws.ell, pathBox, M3Move.root, Bool.true_and, localMass, mass]

/-- Push forward *any* functional of the local likelihoods, with no restriction
to reachable transcripts or positive likelihoods. -/
theorem leaves_likelihood (P : M3Move.Laws I X) (bit : X → Q → Bool)
    (T : M3Paid.Tree (I × Q)) (f : M3Move.Likelihood I → ℝ) :
    (translate bit T).leaves M3Move.root (fun A => f (P.ell A)) =
      ∑ t : T.Leaf, f (fun i b => localMass (P.p i b) bit T t i) := by
  rw [leaves_translate]
  apply sum_congr rfl
  intro t _
  exact congrArg f (funext fun i => funext fun b => ell_pathBox P bit T t i b)

end Translation

section Comparison

/-- The erased-index product and the product over Paid's other blocks agree
even if the omitted factor vanishes. -/
theorem prod_other [Fintype I] [DecidableEq I] (j : I) (f : I → ℝ) :
    (∏ i ∈ univ.erase j, f i) = ∏ k : Other j, f k.val :=
  prod_subtype (p := fun i => i ≠ j) _ (fun i => by simp) f

theorem M_eq (b : Bool) (l : M3Move.Likelihood J) :
    M3Move.Ternary.M b l = M b l := by
  unfold M3Move.Ternary.M M mean
  rw [div_eq_mul_one_div, mul_comm]
  rfl

theorem B_eq (l : M3Move.Likelihood J) :
    M3Move.Ternary.B l = B l := by
  unfold M3Move.Ternary.B B Bside mean
  rw [div_eq_mul_one_div, mul_comm]
  apply congrArg ((1 / 3 : ℝ) * ·)
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro j _
  rw [M3Move.Ternary.charge, prod_other]
  rfl

variable [Fintype X]

theorem score_parent (μ : Bool → X → ℝ) (bit : X → Q → Bool)
    (T : M3Paid.Tree (J × Q)) :
    score H (parent μ false) (parent μ true) (answers bit) T =
      ∑ t : T.Leaf, M3Move.Ternary.score (likelihood μ bit T t) := by
  unfold score
  apply sum_congr rfl
  intro t _
  rw [terminal_parent, terminal_parent, M3Move.Ternary.score, M_eq, M_eq]
  rfl

variable {F : (J → ℝ) → ℝ}

/-- Move's comparison pulled back to a physical query tree. Only the local
laws need to be probabilities. The tree can stop anywhere. -/
theorem comparison_zero (hf : M3Move.AxisConcave 7 F)
    (hg : ∀ s, M3Move.cube 7 s → M3Move.Ternary.G s ≤ F s)
    (h0 : F (fun _ => 0) ≤ 0)
    (μ : Bool → X → ℝ) (hμ : ∀ b x, 0 ≤ μ b x) (ht : ∀ b, ∑ x, μ b x = 1)
    (bit : X → Q → Bool) (T : M3Paid.Tree (J × Q)) :
    131 / 50 * score H (parent μ false) (parent μ true) (answers bit) T ≤
      ∑ t : T.Leaf, B (likelihood μ bit T t) := by
  let P : M3Move.Laws J X := ⟨fun _ => μ, fun _ => hμ, fun _ => ht⟩
  have h := M3Move.Ternary.comparison P (translate bit T) hf hg h0
  rw [leaves_likelihood P bit T M3Move.Ternary.score,
      leaves_likelihood P bit T M3Move.Ternary.B] at h
  simp only [B_eq] at h
  rw [score_parent]
  exact h

/-- Compose the two inequalities at an arbitrary nonnegative child scale. -/
theorem paid_step_zero (hf : M3Move.AxisConcave 7 F)
    (hg : ∀ s, M3Move.cube 7 s → M3Move.Ternary.G s ≤ F s)
    (h0 : F (fun _ => 0) ≤ 0)
    (μ : Bool → X → ℝ) (hμ : ∀ b x, 0 ≤ μ b x) (ht : ∀ b, ∑ x, μ b x = 1)
    (bit : X → Q → Bool) {c : ℝ} (hc : 0 ≤ c)
    (ih : ∀ a : Bool, Paid c H (μ a) (μ (!a)) bit) :
    Paid (c * (131 / 50)) H (parent μ false) (parent μ true) (answers bit) := by
  intro T
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (comparison_zero hf hg h0 μ hμ ht bit T) hc).trans
    (paid_parent μ bit c hμ ih false T)

end Comparison

section Reflection

/-- Run the same algorithm with every reply negated. -/
def mirror : M3Paid.Tree Q → M3Paid.Tree Q
  | .stop => .stop
  | .ask q l r => .ask q (mirror r) (mirror l)

/-- The transcript bijection swaps the two summands at each query. -/
def mirrorLeaf : (T : M3Paid.Tree Q) → T.Leaf ≃ (mirror T).Leaf
  | .stop => Equiv.refl Unit
  | .ask _ l r => (Equiv.sumCongr (mirrorLeaf l) (mirrorLeaf r)).trans (Equiv.sumComm _ _)

theorem mirror_run (a : Q → Bool) (T : M3Paid.Tree Q) :
    (mirror T).run (fun q => !(a q)) = mirrorLeaf T (T.run a) := by
  induction T with
  | stop => rfl
  | ask q l r il ir =>
    cases h : a q
    · simp only [mirror, run, h, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      rw [il]
      rfl
    · simp only [mirror, run, h, Bool.not_true, if_true, Bool.false_eq_true, if_false]
      rw [ir]
      rfl

theorem mirror_work (a : Q → Bool) (fee : Q → ℝ) (T : M3Paid.Tree Q) :
    (mirror T).work (fun q => !(a q)) fee = T.work a fee := by
  induction T with
  | stop => rfl
  | ask q l r il ir => cases h : a q <;> simp [mirror, work, h, il, ir]

variable [Fintype X]

/-- Reindex the input law and negate the replies. The new tree incurs the
same expected number of probes. -/
theorem mirror_cost (e : X ≃ X) (bit : X → Q → Bool)
    (hb : ∀ x, bit (e x) = fun q => !(bit x q))
    (w w' : X → ℝ) (hw : ∀ x, w' (e x) = w x) (T : M3Paid.Tree Q) :
    cost w' bit (mirror T) = cost w bit T := by
  unfold cost probes
  rw [← e.sum_comp]
  apply sum_congr rfl
  intro x _
  rw [hw, hb, mirror_work]

open scoped Classical in
theorem mirror_terminal (e : X ≃ X) (bit : X → Q → Bool)
    (hb : ∀ x, bit (e x) = fun q => !(bit x q))
    (w w' : X → ℝ) (hw : ∀ x, w' (e x) = w x) (T : M3Paid.Tree Q) (t : T.Leaf) :
    terminal w' bit (mirror T) (mirrorLeaf T t) = terminal w bit T t := by
  rw [terminal_eq, terminal_eq, ← e.sum_comp]
  apply sum_congr rfl
  intro x _
  simp only [hb, hw, mirror_run, Equiv.apply_eq_iff_eq]

/-- The two masses move together. The score need not be symmetric. -/
theorem mirror_score (e : X ≃ X) (bit : X → Q → Bool)
    (hb : ∀ x, bit (e x) = fun q => !(bit x q))
    (w w' u u' : X → ℝ) (hw : ∀ x, w' (e x) = w x) (hu : ∀ x, u' (e x) = u x)
    (S : ℝ → ℝ → ℝ) (T : M3Paid.Tree Q) :
    score S w' u' bit (mirror T) = score S w u bit T := by
  unfold score
  rw [← (mirrorLeaf T).sum_comp]
  apply sum_congr rfl
  intro t _
  rw [mirror_terminal e bit hb w w' hw, mirror_terminal e bit hb u u' hu]

theorem paid_reflect (e : X ≃ X) (bit : X → Q → Bool)
    (hb : ∀ x, bit (e x) = fun q => !(bit x q))
    (w u : X → ℝ) (hw : ∀ x, w (e x) = u x) (hu : ∀ x, u (e x) = w x)
    {c : ℝ} {S : ℝ → ℝ → ℝ} (p : Paid c S w u bit) :
    Paid c S u w bit := by
  intro T
  have h := p (mirror T)
  rw [mirror_cost e bit hb u w hw, mirror_score e bit hb u w w u hw hu] at h
  exact h

end Reflection

section Complement

/-- Complement every physical bit, recursively in the same block layout. -/
def flipInput : (h : ℕ) → Input h ≃ Input h
  | 0 => ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  | h + 1 => Equiv.piCongrRight (fun _ : J => flipInput h)

theorem flip_probe (h : ℕ) (x : Input h) :
    probe h (flipInput h x) = fun q => !(probe h x q) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext q
    exact congrFun (ih (x q.1)) q.2

theorem flip_involutive (h : ℕ) : Function.Involutive (flipInput h) := by
  intro x
  induction h with
  | zero => exact Bool.not_not _
  | succ h ih => exact funext fun j => ih (x j)

/-- Physical complementation exchanges the actual majority outputs even
on inputs outside the supports of both recursive laws. -/
theorem flip_value (h : ℕ) (x : Input h) :
    value h (flipInput h x) = !(value h x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change majority (fun j => value h (flipInput h (x j))) =
      !(majority (fun j => value h (x j)))
    simp only [ih, majority]
    cases value h (x 0) <;> cases value h (x 1) <;> cases value h (x 2) <;> rfl

theorem side_not (b : Bool) (r j : J) : side (!b) r j = !(side b r j) := by
  unfold side
  split <;> rfl

/-- The minority position stays fixed when the parent bit changes. -/
theorem flip_law (h : ℕ) (b : Bool) (x : Input h) :
    law h b (flipInput h x) = law h (!b) x := by
  induction h generalizing b with
  | zero =>
    change point b (!x) = point (!b) x
    cases b <;> cases x <;> rfl
  | succ h ih =>
    change parent (law h) b (fun j => flipInput h (x j)) = parent (law h) (!b) x
    simp only [parent, mean, product, given, ih, side_not]

/-- The zero-side statement alone is equivalent to the full invariant. -/
theorem invariant_iff_zero (h : ℕ) :
    Invariant h ↔
      Paid ((131 / 50 : ℝ) ^ h) H (law h false) (law h true) (probe h) := by
  constructor
  · exact fun p => p false
  · intro p a
    cases a
    · exact p
    · exact paid_reflect (flipInput h) (probe h) (flip_probe h)
        (law h false) (law h true) (flip_law h false) (flip_law h true) p

end Complement

/-- One induction step in the original deterministic query model. -/
theorem invariant_succ {F : (M3Move.Ternary.J → ℝ) → ℝ}
    (hf : M3Move.AxisConcave 7 F)
    (hg : ∀ s, M3Move.cube 7 s → M3Move.Ternary.G s ≤ F s)
    (h0 : F (fun _ => 0) ≤ 0) (h : ℕ) (ih : Invariant h) :
    Invariant (h + 1) := by
  apply (invariant_iff_zero (h + 1)).mpr
  rw [pow_succ]
  exact paid_step_zero hf hg h0 (law h) (law_nonneg h) (law_total h) (probe h)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 131 / 50) h) ih

/-- Equation (2) at every height, conditional on exactly the three analytic
inputs of Move's comparison. -/
theorem m3chain {F : (M3Move.Ternary.J → ℝ) → ℝ}
    (hf : M3Move.AxisConcave 7 F)
    (hg : ∀ s, M3Move.cube 7 s → M3Move.Ternary.G s ≤ F s)
    (h0 : F (fun _ => 0) ≤ 0) (h : ℕ) :
    M3Paid.Ternary.Invariant h := by
  induction h with
  | zero => exact invariant_zero
  | succ h ih => exact invariant_succ hf hg h0 h ih

/-- An existential certificate can be eliminated inside the proof. -/
theorem m3chain_of_exists
    (cert : ∃ F : (M3Move.Ternary.J → ℝ) → ℝ,
      M3Move.AxisConcave 7 F ∧
      (∀ s, M3Move.cube 7 s → M3Move.Ternary.G s ≤ F s) ∧
      F (fun _ => 0) ≤ 0) (h : ℕ) :
    M3Paid.Ternary.Invariant h := by
  obtain ⟨F, hf, hg, h0⟩ := cert
  exact m3chain hf hg h0 h

end M3Chain

#print axioms M3Chain.m3chain
#print axioms M3Chain.m3chain_of_exists
#print axioms M3Chain.flip_involutive
#print axioms M3Chain.flip_value
