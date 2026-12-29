import Adaptive
import SubsetTest

/-!
# Witness multiplicity and the price of immediate answers

A leaf at the origin can also be reached at every test indexed by a
superset of its distinct reads. Count indices, even when inputs repeat.
The same tests bound both a tail and the mean of an exact private tree.
-/

open Finset
open SquareFlow (Draw hit)

noncomputable section
namespace PrivateRead.SlopeWitness

variable {Q A Y : Type} [DecidableEq Q] [Fintype Q]
variable {P : (Q → A) → Y → ℝ} {D : Draw (Tree Q A Y)} {d : ℕ}

/-- Deleting R is a bijection from its d-element extensions to the
(d - |R|)-subsets of its complement. -/
theorem count_extensions (R : Finset Q) (hs : R.card ≤ d) :
    ((powersetCard d (univ : Finset Q)).filter fun S => R ⊆ S).card =
      Nat.choose (Fintype.card Q - R.card) (d - R.card) := by
  have hcard : ((univ : Finset Q) \ R).card = Fintype.card Q - R.card := by
    rw [card_sdiff (subset_univ R), card_univ]
  rw [← hcard, ← card_powersetCard]
  apply card_bij (fun S _ => S \ R)
  · intro S hS
    obtain ⟨hm, hR⟩ := mem_filter.mp hS
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro i hi
      exact mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩
    · rw [card_sdiff hR, (mem_powersetCard.mp hm).2]
  · intro S hS T hT he
    rw [← sdiff_union_of_subset (mem_filter.mp hS).2, he,
      sdiff_union_of_subset (mem_filter.mp hT).2]
  · intro U hU
    obtain ⟨hu, hc⟩ := mem_powersetCard.mp hU
    have hj : Disjoint U R := disjoint_of_subset_left hu sdiff_disjoint
    refine ⟨U ∪ R, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, ?_⟩, subset_union_right⟩, union_sdiff_cancel_right hj⟩
    rw [card_union_of_disjoint hj, hc, Nat.sub_add_cancel hs]

/-- Every extension of the seen set forces the same answer. The resulting
coefficient counts all such indices, including the root case. -/
theorem tree_multiplicity (T : Tree Q A Y) (o : Q → A) (y : Y)
    (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ i ∈ S, w S i = o i)
    (hy : T.answer o = y) (hs : T.reads o ≤ d) :
    (Nat.choose (Fintype.card Q - T.reads o) (d - T.reads o) : ℝ) ≤
      ∑ S ∈ powersetCard d (univ : Finset Q), hit y (T.answer (w S)) := by
  rw [Tree.reads, ← count_extensions _ hs, ← sum_boole]
  apply sum_le_sum
  intro S hS
  split
  · rename_i hsub
    have he := (T.agree o (w S) fun i hi =>
      (hw S (mem_powersetCard.mp hS).2 i (hsub hi)).symm).1
    simp [hit, ← he, hy]
  · unfold hit
    split <;> simp

/-- Fix d - s + 1 elements of the complement. Omitting each one in
turn gives d + 1 - s choices for extending the s addresses already read. -/
theorem short_path (hd : d < Fintype.card Q) (T : Tree Q A Y) (o : Q → A) (y : Y)
    (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ i ∈ S, w S i = o i)
    (hy : T.answer o = y) (hs : T.reads o ≤ d) :
    (d : ℝ) + 1 - T.reads o ≤
      ∑ S ∈ powersetCard d (univ : Finset Q), hit y (T.answer (w S)) := by
  apply le_trans _ (tree_multiplicity T o y w hw hy hs)
  have h := Nat.choose_le_choose (d - T.reads o)
    (show d - T.reads o + 1 ≤ Fintype.card Q - T.reads o by omega)
  rw [Nat.choose_succ_self_right] at h
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_add, Nat.cast_sub hs, Nat.cast_one] at hc
  linarith

/-- The deterministic charging inequality. A root leaf is counted N times
by the tests. A query costs at least one even if its address is revisited. -/
theorem tree_charge (hd : d < Fintype.card Q) (T : Tree Q A Y) (o : Q → A) (y : Y)
    (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ i ∈ S, w S i = o i) :
    1 + (d : ℝ) * hit y (T.answer o) +
        ((Nat.choose (Fintype.card Q) d : ℝ) - d) * T.root y ≤
      T.free + (∑ S ∈ powersetCard d (univ : Finset Q), hit y (T.answer (w S))) +
        (T.reads o : ℝ) := by
  have hsum : 0 ≤ ∑ S ∈ powersetCard d (univ : Finset Q), hit y (T.answer (w S)) := by
    apply sum_nonneg
    intro S _
    unfold hit
    split <;> simp
  by_cases hp : 0 < T.reads o
  · obtain ⟨hf, hr⟩ : T.free = 0 ∧ T.root y = 0 := by
      cases T <;> simp [Tree.free, Tree.root, Tree.reads, Tree.seen] at *
    have h1 : (1 : ℝ) ≤ T.reads o := by exact_mod_cast hp
    by_cases hy : T.answer o = y
    · have hhit : hit y (T.answer o) = 1 := by simp [hit, hy]
      rcases le_or_lt (T.reads o) d with hs | hl
      · have h := short_path hd T o y w hw hy hs
        rw [hf, hr, hhit]
        linarith
      · have h : (d : ℝ) + 1 ≤ T.reads o := by exact_mod_cast hl
        rw [hf, hr, hhit]
        linarith
    · rw [hf, hr, show hit y (T.answer o) = 0 by simp [hit, Ne.symm hy]]
      linarith
  cases T with
  | stop z =>
    simp only [Tree.answer, Tree.free, Tree.root, Tree.reads, Tree.seen, card_empty,
      Nat.cast_zero, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]
    exact le_of_eq (by ring)
  | ask q next =>
    exact (hp (card_pos.mpr ⟨q, by simp [Tree.seen]⟩)).elim

private theorem mean_scale {X : Type} (D : Draw X) (c : ℝ) (f : X → ℝ) :
    D.mean (fun T => c * f T) = c * D.mean f := by
  simp only [Draw.mean, mul_sum, mul_left_comm c]

private theorem mean_tests {I X : Type} (D : Draw X) (C : Finset I) (f : X → I → ℝ) :
    D.mean (fun T => ∑ i ∈ C, f T i) = ∑ i ∈ C, D.mean (fun T => f T i) := by
  simp only [Draw.mean, mul_sum]
  rw [sum_comm]

/-- Mean part of (D). The immediate term is for answer y alone in the
last product and for all answers in the first difference. -/
theorem expected_subsets (hP : Exact P D) (hd : d < Fintype.card Q)
    (o : Q → A) (y : Y) (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ i ∈ S, w S i = o i) :
    1 - immediate D + (d : ℝ) * P o y -
        (∑ S ∈ powersetCard d (univ : Finset Q), P (w S) y) +
        ((Nat.choose (Fintype.card Q) d : ℝ) - d) * now D y ≤ expected D o := by
  have h := D.mean_mono (fun T => tree_charge hd T o y w hw)
  rw [Draw.mean_add, Draw.mean_add, Draw.mean_const, mean_scale, hP, mean_scale,
    Draw.mean_add, Draw.mean_add, mean_tests] at h
  unfold Exact at hP
  simp_rw [hP] at h
  unfold immediate now expected
  linarith

/-- Both bounds of (D) for the same draw, test family and answer. -/
theorem witness_bounds (hP : Exact P D) (hd : d < Fintype.card Q)
    (o : Q → A) (y : Y) (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ i ∈ S, w S i = o i) :
    P o y - (∑ S ∈ powersetCard d (univ : Finset Q), P (w S) y) +
        ((Nat.choose (Fintype.card Q) d : ℝ) - 1) * now D y ≤ tail D d o ∧
    1 - immediate D + (d : ℝ) * P o y -
        (∑ S ∈ powersetCard d (univ : Finset Q), P (w S) y) +
        ((Nat.choose (Fintype.card Q) d : ℝ) - d) * now D y ≤ expected D o :=
  ⟨SubsetTest.one_answer hP hd.le o y w hw, expected_subsets hP hd o y w hw⟩

/-- Only the non-immediate part can supply the missing mass at o.
The same immediate mass must fit the answer budget at every z. -/
theorem root_interval (hP : Exact P D) (o z : Q → A) (y : Y) :
    P o y + immediate D - 1 ≤ now D y ∧ now D y ≤ P z y := by
  have hlo : D.mean (fun T => hit y (T.answer o) + T.free) ≤
      D.mean (fun T => 1 + T.root y) := by
    apply Draw.mean_mono
    intro T
    cases T with
    | stop _ => exact le_of_eq (add_comm _ _)
    | ask q next =>
      rw [Tree.free, Tree.root]
      unfold hit
      split <;> simp
  rw [Draw.mean_add, Draw.mean_add, Draw.mean_const, hP] at hlo
  unfold immediate now
  constructor
  · linarith
  · rw [← hP z y]
    apply Draw.mean_mono
    intro T
    cases T with
    | stop _ => exact le_rfl
    | ask q next =>
      simp only [Tree.root, hit]
      split <;> simp

/-- At the endpoint the origin and any witness force equality of the root
budget. Agreement on every d-set then excludes cheap positive reads in
expectation. No optimality, binary alphabet or strict positivity is used. -/
theorem saturated_endpoint (hP : Exact P D) (hd : d < Fintype.card Q)
    (o : Q → A) (y : Y) (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ i ∈ S, w S i = o i)
    {b γ : ℝ} (hp : 1 - b + γ ≤ P o y)
    (hc : ∀ S : Finset Q, S.card = d → P (w S) y ≤ γ) (hb : b ≤ immediate D) :
    immediate D = b ∧ now D y = γ ∧ (1 - b) * (d + 1 : ℝ) ≤ expected D o := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq
    (s := (univ : Finset Q)) (n := d) (by simpa using hd.le)
  obtain ⟨hlo, hhi⟩ := root_interval hP o (w S) y
  have hcap := hhi.trans (hc S hs)
  have he : immediate D = b := by linarith
  have ha : now D y = γ := by linarith
  refine ⟨he, ha, ?_⟩
  have hW : (∑ S ∈ powersetCard d (univ : Finset Q), P (w S) y) ≤
      ∑ _S ∈ powersetCard d (univ : Finset Q), γ :=
    sum_le_sum (fun T hT => hc T (mem_powersetCard.mp hT).2)
  rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ] at hW
  have h := expected_subsets hP hd o y w hw
  rw [he, ha] at h
  linarith only [h, hW, mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) d)]

/-- The arithmetic in (6). The interval width is positive, so division
preserves the lower bound, even when the starting policy is suboptimal. -/
theorem secant_arithmetic {n k ε c₀ c₁ : ℝ} (hn : 0 < n) (hε : ε < 1)
    (hstart : c₀ ≤ (1 - ε) * k)
    (hend : (1 - (ε + (1 - ε) / n)) * (k + 1) ≤ c₁) :
    n - k - 1 ≤ (c₁ - c₀) / (ε + (1 - ε) / n - ε) := by
  have hδ := div_pos (sub_pos.mpr hε) hn
  rw [add_sub_cancel_left, le_div_iff hδ]
  linarith only [hstart, hend, div_mul_cancel₀ (1 - ε) hn.ne']

/-- Feasible worst-case cost bounds at an *exact* immediate mass.
Membership supplies one common private draw for every input. -/
def costBounds (P : (Q → A) → Y → ℝ) (b : ℝ) : Set ℝ :=
  {c | ∃ D : Draw (Tree Q A Y), Exact P D ∧ immediate D = b ∧ ∀ x, expected D x ≤ c}

/-- Section 4, (6), interpreted at the two infima. The starting input
is a feasible policy bound. The right cost is bounded from below using
every feasible policy there. Neither infimum needs an attaining draw. -/
theorem slope_from_witnesses (hd : d < Fintype.card Q)
    (o : Q → A) (y : Y) (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ i ∈ S, w S i = o i)
    {ε c₀ c₁ : ℝ} (hε : ε < 1)
    (hp : 1 - ε / 2 ≤ P o y)
    (hc : ∀ S : Finset Q, S.card = d →
      P (w S) y ≤ ε / 2 + (1 - ε) / Nat.choose (Fintype.card Q) d)
    (hstart : (1 - ε) * d ∈ costBounds P ε)
    (h₀ : IsGLB (costBounds P ε) c₀)
    (h₁ : IsGLB (costBounds P (ε + (1 - ε) / Nat.choose (Fintype.card Q) d)) c₁) :
    (Nat.choose (Fintype.card Q) d : ℝ) - d - 1 ≤
      (c₁ - c₀) / (ε + (1 - ε) / Nat.choose (Fintype.card Q) d - ε) := by
  refine secant_arithmetic (Nat.cast_pos.mpr (Nat.choose_pos hd.le)) hε
    (h₀.1 hstart) (h₁.2 ?_)
  rintro c ⟨D, hP, hb, hcost⟩
  have h := saturated_endpoint hP hd o y w hw (by linarith only [hp]) hc hb.ge
  exact h.2.2.trans (hcost o)

/-- For Section 4 the same two probability tests give a supporting line
at *every* budget. In particular a feasible starting cost (1 - ε)d is
already optimal. -/
theorem supporting_line (hP : Exact P D) (hd : d < Fintype.card Q)
    (o : Q → A) (y : Y) (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ i ∈ S, w S i = o i)
    {ε : ℝ} (hp : 1 - ε / 2 ≤ P o y)
    (hc : ∀ S : Finset Q, S.card = d →
      P (w S) y ≤ ε / 2 + (1 - ε) / Nat.choose (Fintype.card Q) d) :
    (1 - ε) * d + ((Nat.choose (Fintype.card Q) d : ℝ) - d - 1) *
      (immediate D - ε) ≤ expected D o := by
  have hn : 0 < (Nat.choose (Fintype.card Q) d : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hd.le)
  have hnd := Nat.choose_le_choose d (show d + 1 ≤ Fintype.card Q from hd)
  rw [Nat.choose_succ_self_right] at hnd
  have hcoef : 0 ≤ (Nat.choose (Fintype.card Q) d : ℝ) - d :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_of_succ_le hnd))
  have ha : immediate D - ε / 2 ≤ now D y := by
    linarith only [hp, (root_interval hP o o y).1]
  have hW := sum_le_sum (s := powersetCard d (univ : Finset Q)) fun S hS =>
    hc S (mem_powersetCard.mp hS).2
  rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, mul_add,
    mul_div_cancel₀ _ hn.ne'] at hW
  apply le_trans _ (expected_subsets hP hd o y w hw)
  linarith only [hW, mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left ha hcoef]

/-- A strictly larger budget need not be the maximal one. Comparing the
two worst-case costs with a single feasible draw at the start suffices. -/
theorem interval_slope (hd : d < Fintype.card Q)
    (o : Q → A) (y : Y) (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ i ∈ S, w S i = o i)
    {ε b c₀ c₁ : ℝ} (hb : ε < b) (hp : 1 - ε / 2 ≤ P o y)
    (hc : ∀ S : Finset Q, S.card = d →
      P (w S) y ≤ ε / 2 + (1 - ε) / Nat.choose (Fintype.card Q) d)
    (hstart : (1 - ε) * d ∈ costBounds P ε)
    (h₀ : IsGLB (costBounds P ε) c₀) (h₁ : IsGLB (costBounds P b) c₁) :
    c₀ = (1 - ε) * d ∧
    (Nat.choose (Fintype.card Q) d : ℝ) - d - 1 ≤ (c₁ - c₀) / (b - ε) := by
  have line {a c : ℝ} (h : c ∈ costBounds P a) :
      (1 - ε) * d + ((Nat.choose (Fintype.card Q) d : ℝ) - d - 1) * (a - ε) ≤ c := by
    obtain ⟨D, hP, ha, hcost⟩ := h
    rw [← ha]
    exact (supporting_line hP hd o y w hw hp hc).trans (hcost o)
  have hbase : c₀ = (1 - ε) * d :=
    le_antisymm (h₀.1 hstart) (h₀.2 (fun _ hc' => by simpa using line hc'))
  refine ⟨hbase, ?_⟩
  rw [hbase, le_div_iff (sub_pos.mpr hb), le_sub_iff_add_le']
  exact h₁.2 fun _ hc' => line hc'

/-- Binary inputs realizing the d-set witnesses. False denotes a zero. -/
def bits (S : Finset Q) (i : Q) : Bool := if i ∈ S then false else true

/-- Count zeros on the actual input, independently of how a tree queries it. -/
def zeros (x : Q → Bool) : Finset Q := univ.filter (fun i => x i = false)

theorem zeros_bits (S : Finset Q) : zeros (bits S) = S := by
  ext i
  simp [zeros, bits]

/-- The central binomial slope for bits and two answers at the specified
endpoints. Only the all-zero row and rows with m zeros are tested. -/
theorem central_bit_slope {B : (Q → Bool) → Bool → ℝ} (hr : 4 ≤ Fintype.card Q)
    {ε c₀ c₁ : ℝ} (hε : ε < 1)
    (hp : 1 - ε / 2 ≤ B (fun _ => false) true)
    (hc : ∀ x, (zeros x).card = Fintype.card Q / 2 →
      B x true ≤ ε / 2 + (1 - ε) / Nat.choose (Fintype.card Q) (Fintype.card Q / 2))
    (hstart : (1 - ε) * ↑(Fintype.card Q / 2) ∈ costBounds B ε)
    (h₀ : IsGLB (costBounds B ε) c₀)
    (h₁ : IsGLB (costBounds B (ε + (1 - ε) /
      Nat.choose (Fintype.card Q) (Fintype.card Q / 2))) c₁) :
    let m := Fintype.card Q / 2
    let M : ℝ := Nat.choose (Fintype.card Q) m
    M - m - 1 ≤ (c₁ - c₀) / (ε + (1 - ε) / M - ε) := by
  have hd : Fintype.card Q / 2 < Fintype.card Q := by omega
  exact slope_from_witnesses hd (fun _ => false) true bits
    (fun _ _ _ hi => if_pos hi) hε hp
    (fun S hs => hc (bits S) (by rw [zeros_bits, hs])) hstart h₀ h₁

/-- At d = r even a single query followed by a constant answer breaks the
mean inequality. The only test agrees everywhere. Its one copy cannot
pay r credits. This refutes replacing the strict inequality by d ≤ r. -/
theorem full_depth_failure (hr : 1 < Fintype.card Q) (i : Q) (o : Q → A) (y : Y) :
    ∃ (P : (Q → A) → Y → ℝ) (D : Draw (Tree Q A Y)) (w : Finset Q → Q → A),
      Exact P D ∧ (∀ S : Finset Q, S.card = Fintype.card Q → ∀ j ∈ S, w S j = o j) ∧
      expected D o < 1 - immediate D + (Fintype.card Q : ℝ) * P o y -
        (∑ S ∈ powersetCard (Fintype.card Q) (univ : Finset Q), P (w S) y) +
        ((Nat.choose (Fintype.card Q) (Fintype.card Q) : ℝ) - Fintype.card Q) * now D y := by
  let D : Draw (Tree Q A Y) :=
    ⟨Unit, SquareFlow.Law.point (), fun _ => .ask i fun _ => .stop y⟩
  refine ⟨fun _ z => hit z y, D, fun _ => o, ?_, fun _ _ _ _ => rfl, ?_⟩
  · intro x z
    change D.mean (fun _ => hit z y) = _
    exact Draw.mean_const _ _
  · have hmean : expected D o = 1 := by
      change D.mean (fun _ => ((insert i (∅ : Finset Q)).card : ℝ)) = _
      simp [Draw.mean_const]
    have hfree : immediate D = 0 := Draw.mean_const _ _
    have hnow : now D y = 0 := Draw.mean_const _ _
    rw [hmean, hfree, hnow, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]
    simpa [hit] using (show (1 : ℝ) < Fintype.card Q by exact_mod_cast hr)

/-! ## Realizing the binary endpoints

The next constructions operate on the original private trees. They also
give a way to check that the two budgets in the slope theorem are feasible.
-/

private def coin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Draw Bool :=
  Draw.sample {
    prob := fun b => if b then p else 1 - p
    nonneg := by rintro (_ | _) <;> simp [hp, hp']
    mass := by simp [Fintype.sum_bool] }

private theorem mean_coin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (f : Bool → ℝ) :
    (coin p hp hp').mean f = p * f true + (1 - p) * f false := by
  simp [coin, Draw.mean, Draw.sample, Fintype.sum_bool]

/-- An actual tree that reads precisely S and evaluates a function local to S. -/
private theorem inspect (S : Finset Q) (f : (Q → Bool) → Bool)
    (hf : ∀ x z, (∀ i ∈ S, x i = z i) → f x = f z) :
    ∃ T : Tree Q Bool Bool, ∀ x, T.answer x = f x ∧ T.seen x = S := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨.stop (f fun _ => false), fun x => ⟨hf _ x (by simp), rfl⟩⟩
  | @insert i S _ ih =>
    have aux (b : Bool) := ih (fun x => f (Function.update x i b)) (by
      intro x z h
      apply hf
      intro j hj
      by_cases he : j = i
      · subst j
        rw [Function.update_same, Function.update_same]
      · rw [Function.update_noteq he, Function.update_noteq he]
        exact h j ((mem_insert.mp hj).resolve_left he))
    choose T hT using aux
    refine ⟨.ask i T, fun x => ?_⟩
    simp only [Tree.answer, Tree.seen, (hT (x i) x).1, (hT (x i) x).2,
      Function.update_eq_self, and_self]

/-- Reserve a and b at the root, keeping the normalized continuation on
the rest of the tape. The continuation must always ask a question. -/
private theorem reserve (D : Draw (Tree Q Bool Bool)) (hD : immediate D = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    ∃ E : Draw (Tree Q Bool Bool), immediate E = a + b ∧
      (∀ x, expected E x = (1 - (a + b)) * expected D x) ∧
      ∀ x, E.mean (fun T => hit true (T.answer x)) =
        a + (1 - (a + b)) * D.mean (fun T => hit true (T.answer x)) := by
  let c := 1 - (a + b)
  let w : Bool ⊕ D.Seed → ℝ := Sum.elim (fun u => if u then a else b)
    (fun s => c * D.law.prob s)
  have hw : ∀ s, 0 ≤ w s := by
    rintro ((_ | _) | s)
    · exact hb
    · exact ha
    · exact mul_nonneg (sub_nonneg.mpr hab) (D.law.nonneg s)
  have hm : ∑ s, w s = 1 := by
    simp [w, Fintype.sum_sum_type, Fintype.sum_bool, ← mul_sum, D.law.mass, c]
  let E : Draw (Tree Q Bool Bool) := ⟨_, ⟨w, hw, hm⟩, Sum.elim Tree.stop D.decode⟩
  have he (f : Tree Q Bool Bool → ℝ) :
      E.mean f = a * f (.stop true) + b * f (.stop false) + c * D.mean f := by
    simp [E, Draw.mean, Fintype.sum_sum_type, Fintype.sum_bool, w, mul_sum, mul_assoc]
  refine ⟨E, ?_, ?_, ?_⟩
  · unfold immediate at *
    rw [he, hD]
    simp [Tree.free]
  · intro x
    unfold expected
    rw [he]
    simp [Tree.reads, Tree.seen, c]
  · intro x
    rw [he]
    simp [hit, Tree.answer, c]

/-- A finite tape can choose all the random bits before any input is seen. -/
private theorem random_table {X : Type} [Fintype X] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, p x ≤ 1) :
    ∃ D : Draw (X → Bool), ∀ x, D.mean (fun f => hit true (f x)) = p x := by
  classical
  suffices ∀ S : Finset X, ∃ D : Draw (X → Bool),
      ∀ x ∈ S, D.mean (fun f => hit true (f x)) = p x by
    obtain ⟨D, hD⟩ := this univ
    exact ⟨D, fun x => hD x (mem_univ x)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨Unit, SquareFlow.Law.point (), fun _ _ => false⟩, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨(coin _ (hp i) (hq i)).pair D (fun b f => Function.update f i b), ?_⟩
    intro x hx
    rw [Draw.mean_pair]
    by_cases hi : x = i
    · subst x
      simp only [Function.update_same, Draw.mean_const]
      simp [mean_coin, hit]
    · simp only [Function.update_noteq hi, Draw.mean_const]
      exact hD x ((mem_insert.mp hx).resolve_left hi)

/-- For two answers, the yes marginal determines both rows. -/
private theorem exact_binary {B : (Q → Bool) → Bool → ℝ} {E : Draw (Tree Q Bool Bool)}
    (hm : ∀ x, B x true + B x false = 1)
    (ht : ∀ x, E.mean (fun T => hit true (T.answer x)) = B x true) :
    Exact B E := by
  intro x y
  cases y
  · have h : E.mean (fun T => hit true (T.answer x) + hit false (T.answer x)) = 1 := by
      have hs (z : Bool) : hit true z + hit false z = 1 := by cases z <;> simp [hit]
      simp_rw [hs, Draw.mean_const]
    rw [Draw.mean_add, ht] at h
    linarith only [h, hm x]
  · exact ht x

/-- Feasibility on the right, with a full read on the residual mass. -/
theorem binary_feasible (hr : 0 < Fintype.card Q)
    {B : (Q → Bool) → Bool → ℝ} (hm : ∀ x, B x true + B x false = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1)
    (ht : ∀ x, a ≤ B x true) (hf : ∀ x, b ≤ B x false) :
    (1 - (a + b)) * Fintype.card Q ∈ costBounds B (a + b) := by
  have hc := sub_pos.mpr hab
  let p := fun x => (B x true - a) / (1 - (a + b))
  have hp (x) : 0 ≤ p x := div_nonneg (sub_nonneg.mpr (ht x)) hc.le
  have hq (x) : p x ≤ 1 := (div_le_one hc).mpr (by linarith only [hm x, hf x])
  obtain ⟨R, hR⟩ := random_table p hp hq
  have aux (f : (Q → Bool) → Bool) := inspect univ f
    (fun x z h => congrArg f (funext fun i => h i (mem_univ i)))
  choose T hT using aux
  let D : Draw (Tree Q Bool Bool) := ⟨R.Seed, R.law, fun s => T (R.decode s)⟩
  have hfree (f) : (T f).free = 0 := by
    have hu := (hT f (fun _ => false)).2
    cases heq : T f with
    | stop _ =>
      rw [heq, Tree.seen] at hu
      have h := congrArg Finset.card hu
      rw [card_empty, card_univ] at h
      exact (hr.ne h).elim
    | ask _ _ => rfl
  have hD : immediate D = 0 := by
    change R.mean (fun f => (T f).free) = _
    simp_rw [hfree, Draw.mean_const]
  obtain ⟨E, he, hec, het⟩ := reserve D hD ha hb hab.le
  refine ⟨E, exact_binary hm ?_, he, ?_⟩
  · intro x
    rw [het]
    change a + _ * R.mean (fun f => hit true ((T f).answer x)) = _
    simp_rw [(hT _ x).1, hR]
    rw [mul_div_cancel₀ _ hc.ne']
    ring
  · intro x
    rw [hec]
    have hcost : expected D x = Fintype.card Q := by
      change R.mean (fun f => ((T f).reads x : ℝ)) = _
      simp_rw [Tree.reads, (hT _ x).2, card_univ, Draw.mean_const]
    rw [hcost]

/-- A uniform d-set and a uniform first member, followed by a coin. -/
private theorem first_member {X : Type} (hd : 0 < d) (hr : d ≤ Fintype.card Q)
    {β : ℝ} (hb : 0 ≤ β) (hb' : β ≤ 1) (g : Finset Q → Q → Bool → X) :
    ∃ R : Draw X, ∀ f : X → ℝ,
      R.mean f = (∑ S ∈ powersetCard d (univ : Finset Q), ∑ i ∈ S,
        (β * f (g S i true) + (1 - β) * f (g S i false))) /
        ((Nat.choose (Fintype.card Q) d : ℝ) * d) := by
  let U : Finset (Sigma (fun _ : Finset Q => Q)) :=
    (powersetCard d (univ : Finset Q)).sigma (fun S => S)
  have hcard : U.card = Nat.choose (Fintype.card Q) d * d := by
    rw [card_sigma]
    change (∑ S ∈ powersetCard d (univ : Finset Q), S.card) = _
    rw [sum_congr rfl (fun S hS => (mem_powersetCard.mp hS).2), sum_const,
      smul_eq_mul, card_powersetCard, card_univ]
  have hpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr (hcard.symm ▸ Nat.mul_pos
    (Nat.choose_pos hr) hd)
  let L : SquareFlow.Law U := {
    prob := fun _ => 1 / U.card
    nonneg := fun _ => div_nonneg zero_le_one hpos.le
    mass := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe,
                    mul_div_cancel₀ _ hpos.ne'] }
  let G (a : Sigma (fun _ : Finset Q => Q)) (b : Bool) := g a.1 a.2 b
  refine ⟨(Draw.sample L).pair (coin β hb hb') (fun a b => G a.val b), ?_⟩
  intro f
  rw [Draw.mean_pair]
  simp_rw [mean_coin]
  let F := fun a => β * f (G a true) + (1 - β) * f (G a false)
  change (∑ a : U, 1 / (U.card : ℝ) * F a.val) = _
  rw [← mul_sum, univ_eq_attach, sum_attach, hcard, Nat.cast_mul,
    one_div, inv_mul_eq_div]
  exact congrArg (fun v => v / ((Nat.choose (Fintype.card Q) d : ℝ) * d))
    (sum_sigma _ (fun S => S) F)

/-- On a zero, inspect the d-set. On a one, either give up or count all
zeros. A repeated first query is free in the distinct-read model. -/
private theorem test_pair (d : ℕ) :
    ∃ g : Finset Q → Q → Bool → Tree Q Bool Bool,
      (∀ S i b, (g S i b).free = 0) ∧
      ∀ S i, i ∈ S → ∀ b x,
        (g S i b).reads x =
          (if x i then (if b then Fintype.card Q else 1) else S.card) ∧
        (g S i b).answer x =
          (if x i then (b && decide ((zeros x).card < d)) else decide (S ⊆ zeros x)) := by
  obtain ⟨T, hT⟩ := inspect (univ : Finset Q) (fun x => decide ((zeros x).card < d))
    (fun x z h => by rw [show x = z from funext fun i => h i (mem_univ i)])
  have aux (S : Finset Q) := inspect S (fun x => decide (S ⊆ zeros x)) (by
    intro x z h
    have he : S ⊆ zeros x ↔ S ⊆ zeros z := by
      simp only [zeros, subset_iff, mem_filter, mem_univ, true_and]
      exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
    simp only [he])
  choose R hR using aux
  let g := fun (S : Finset Q) (i : Q) (b : Bool) =>
    Tree.ask i fun u : Bool => if u then (if b then T else .stop false) else R S
  refine ⟨g, fun _ _ _ => rfl, ?_⟩
  intro S i hi b x
  cases he : x i <;> cases b <;>
    simp [g, Tree.reads, Tree.seen, Tree.answer, he, hT, hR, insert_eq_of_mem hi]

/-- The two cases of the unperturbed table in Section 4. -/
def bitRate (r d z : ℕ) : ℝ :=
  if d ≤ z then (Nat.choose z d : ℝ) / Nat.choose r d
  else ((r : ℝ) - z) / (((r : ℝ) - d + 1) * Nat.choose r d)

private theorem count_first (hd : 0 < d) (x : Q → Bool)
    (β : ℝ) :
    (∑ S ∈ powersetCard d (univ : Finset Q), ∑ i ∈ S, if x i then β else 0) =
      ((Fintype.card Q : ℝ) - (zeros x).card) *
        ((Nat.choose (Fintype.card Q - 1) (d - 1) : ℝ) * β) := by
  have ha (S : Finset Q) : (∑ i ∈ S, if x i then β else 0) =
      ∑ i ∈ univ \ zeros x, if ({i} : Finset Q) ⊆ S then β else 0 := by
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext i
    simp [zeros, and_comm]
  simp_rw [ha]
  rw [sum_comm]
  have he (i : Q) :
      (∑ S ∈ powersetCard d (univ : Finset Q), if ({i} : Finset Q) ⊆ S then β else 0) =
        (Nat.choose (Fintype.card Q - 1) (d - 1) : ℝ) * β := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, count_extensions _ (by simpa using hd),
      card_singleton]
  simp_rw [he]
  rw [sum_const, nsmul_eq_mul, card_sdiff (subset_univ _), Nat.cast_sub
    (card_le_card (subset_univ _)), card_univ]

private theorem count_success (Z : Finset Q) (d : ℕ) :
    (∑ S ∈ powersetCard d (univ : Finset Q), ∑ _i ∈ S, if S ⊆ Z then (1 : ℝ) else 0) =
      (Nat.choose Z.card d : ℝ) * d := by
  have he : ((powersetCard d (univ : Finset Q)).filter fun S => S ⊆ Z) =
      powersetCard d Z := by
    ext S
    simp [mem_powersetCard, and_comm]
  simp_rw [sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, he]
  rw [sum_congr rfl (fun S hS => congrArg (Nat.cast : ℕ → ℝ) (mem_powersetCard.mp hS).2),
    sum_const, nsmul_eq_mul, card_powersetCard]

private theorem first_count {r d : ℕ} (hd : 0 < d) (hr : d ≤ r) :
    (r : ℝ) * Nat.choose (r - 1) (d - 1) = (Nat.choose r d : ℝ) * d := by
  have h := Nat.succ_mul_choose_eq (r - 1) (d - 1)
  rw [show (r - 1).succ = r by omega, show (d - 1).succ = d by omega] at h
  exact_mod_cast h

private theorem first_ratio {r d : ℕ} (hd : 0 < d) (hr : d ≤ r) (z : ℕ) :
    let β := (r : ℝ) / (((r : ℝ) - d + 1) * Nat.choose r d)
    ((r : ℝ) - z) * ((Nat.choose (r - 1) (d - 1) : ℝ) * β) /
      ((Nat.choose r d : ℝ) * d) = ((r : ℝ) - z) / (((r : ℝ) - d + 1) * Nat.choose r d) := by
  have he := first_count hd hr
  have hn : 0 < (Nat.choose r d : ℝ) * d :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hr)) (Nat.cast_pos.mpr hd)
  dsimp only
  rw [div_eq_iff hn.ne', ← mul_div_assoc, mul_comm _ (r : ℝ), he]
  ring

/-- The permutation policy in its two sufficient statistics. The numeric
cost condition is discharged by branch_cost below. -/
theorem bit_policy (hd : 0 < d) (hlt : d < Fintype.card Q)
    (hcost : 1 + ((Fintype.card Q : ℝ) - 1) * ((Fintype.card Q : ℝ) /
      (((Fintype.card Q : ℝ) - d + 1) * Nat.choose (Fintype.card Q) d)) ≤ d) :
    ∃ D : Draw (Tree Q Bool Bool), immediate D = 0 ∧
      (∀ x, expected D x ≤ d) ∧
      ∀ x, D.mean (fun T => hit true (T.answer x)) =
        bitRate (Fintype.card Q) d (zeros x).card := by
  have hr := hlt.le
  let r := Fintype.card Q
  let N : ℝ := Nat.choose r d
  let β := (r : ℝ) / (((r : ℝ) - d + 1) * N)
  have hn : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr' : (d : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hp : 0 < ((r : ℝ) - d + 1) * N := mul_pos (by linarith) hn
  have hb : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) hp.le
  have hc : 1 + ((r : ℝ) - 1) * β ≤ d := hcost
  have hb' : β ≤ 1 := by
    have h : (1 : ℝ) < r := Nat.one_lt_cast.mpr (show 1 < r by omega)
    by_contra! hbad
    linarith only [hc, hr', mul_pos (sub_pos.mpr h) (sub_pos.mpr hbad)]
  obtain ⟨g, hg, ht⟩ := test_pair (Q := Q) d
  obtain ⟨D, hD⟩ := first_member hd hr hb hb' g
  refine ⟨D, ?_, ?_, ?_⟩
  · unfold immediate
    rw [hD]
    simp [hg]
  · intro x
    unfold expected
    rw [hD]
    conv_rhs => rw [← D.mean_const (d : ℝ), hD]
    apply div_le_div_of_nonneg_right _ (mul_pos hn hd').le
    apply sum_le_sum
    intro S hS
    apply sum_le_sum
    intro i hi
    rw [(ht S i hi true x).1, (ht S i hi false x).1, (mem_powersetCard.mp hS).2]
    cases x i <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.cast_one]
    · exact le_rfl
    · change β * (r : ℝ) + _ ≤ _
      linarith only [hc]
  · intro x
    rw [hD, bitRate]
    split
    · rename_i hge
      have he (S : Finset Q) (i : Q) (hi : i ∈ S) (b : Bool) :
          hit true ((g S i b).answer x) = if S ⊆ zeros x then 1 else 0 := by
        rw [(ht S i hi b x).2]
        cases hx : x i
        · by_cases hs : S ⊆ zeros x <;> simp [hit, hs]
        · have hs : ¬ S ⊆ zeros x := fun h => by simpa [zeros, hx] using h hi
          simp [hit, hs, not_lt.mpr hge]
      conv_rhs => rw [← mul_div_mul_right _ _ hd'.ne', ← count_success]
      apply congrArg (fun v => v / (N * d))
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro i hi
      rw [he _ _ hi, he _ _ hi]
      ring
    · rename_i hlt
      rw [← first_ratio hd hr, ← count_first hd x β]
      apply congrArg (fun v => v / (N * d))
      apply sum_congr rfl
      intro S hS
      have hs : ¬ S ⊆ zeros x := fun h =>
        hlt ((mem_powersetCard.mp hS).2 ▸ card_le_card h)
      apply sum_congr rfl
      intro i hi
      rw [(ht S i hi true x).2, (ht S i hi false x).2]
      cases x i <;> simp [hit, hs, lt_of_not_ge hlt]

private theorem interior_choose {n k : ℕ} (hk : 0 < k) (hl : k < n) :
    n ≤ n.choose k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h | h
    · have hprev := ih h
      cases k with
      | zero => omega
      | succ k =>
        have hpos := Nat.choose_pos (show k ≤ n by omega)
        rw [Nat.choose]
        omega
    · subst k
      exact (Nat.choose_succ_self_right n).ge

/-- One estimate covers all depths in Section 4. Count choices with a
specified first member. There are at least r - 1 of them, so the extra
expected reads after a one are at most d / (r - d + 1) ≤ d - 1. -/
theorem branch_cost {r d : ℕ} (hd : 2 ≤ d) (hr : d < r) :
    1 + ((r : ℝ) - 1) * ((r : ℝ) /
      (((r : ℝ) - d + 1) * Nat.choose r d)) ≤ d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : (r : ℝ) - 1 ≤ Nat.choose (r - 1) (d - 1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ r by omega)]
    exact Nat.cast_le.mpr (interior_choose (by omega) (by omega))
  have hn : 0 < (Nat.choose r d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr.le)
  have hgap : 2 ≤ (r : ℝ) - d + 1 := by
    have h : (d : ℝ) + 1 ≤ r := by exact_mod_cast (show d + 1 ≤ r by omega)
    linarith only [h]
  have hp : 0 < ((r : ℝ) - d + 1) * Nat.choose r d := mul_pos (by linarith) hn
  have hdg : (d : ℝ) ≤ (d - 1 : ℝ) * ((r : ℝ) - d + 1) := by
    linarith only [hd', mul_le_mul_of_nonneg_left hgap
      (show 0 ≤ (d : ℝ) - 1 by linarith only [hd'])]
  rw [← le_sub_iff_add_le', ← mul_div_assoc, div_le_iff hp]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) r),
    first_count (by omega : 0 < d) hr.le, mul_le_mul_of_nonneg_right hdg hn.le]

/-- All rows have at least the probability of a row with d zeros. -/
theorem bitRate_floor {r d : ℕ} (hd : d ≤ r) (z : ℕ) :
    1 / (Nat.choose r d : ℝ) ≤ bitRate r d z := by
  have hn : 0 < (Nat.choose r d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  rw [bitRate]
  split
  · rename_i hz
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_pos hz) hn.le
  · rename_i hz
    have ha : (z : ℝ) + 1 ≤ d := by exact_mod_cast (show z + 1 ≤ d by omega)
    have hb : (d : ℝ) ≤ r := Nat.cast_le.mpr hd
    rw [div_le_div_iff hn (mul_pos (by linarith) hn), one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hn.le

/-- The fair-coin perturbation of the actual bit policy. -/
def bitTable (d : ℕ) (ε : ℝ) (x : Q → Bool) (y : Bool) : ℝ :=
  let p := ε / 2 + (1 - ε) * bitRate (Fintype.card Q) d (zeros x).card
  if y then p else 1 - p

private theorem bit_origin (hd : d ≤ Fintype.card Q) (ε : ℝ) :
    bitTable d ε (fun _ : Q => false) true = 1 - ε / 2 := by
  have hn : 0 < (Nat.choose (Fintype.card Q) d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  simp [bitTable, bitRate, zeros, hd, div_self hn.ne']
  ring

private theorem bit_witness (ε : ℝ) (S : Finset Q) (hs : S.card = d) :
    bitTable d ε (bits S) true = ε / 2 + (1 - ε) / Nat.choose (Fintype.card Q) d := by
  simp [bitTable, bitRate, zeros_bits, hs, div_eq_mul_inv]

/-- Both budgets have actual private draws. The right one reads all r
coordinates on the residual branch. It need not minimize the cost. -/
theorem bit_endpoints (hd : 2 ≤ d) (hr : d < Fintype.card Q)
    {ε : ℝ} (hpos : 0 < ε) (hε : ε < 1) :
    let B := bitTable (Q := Q) d ε
    let h := ε + (1 - ε) / Nat.choose (Fintype.card Q) d
    (∀ x y, 0 < B x y) ∧
    (1 - ε) * d ∈ costBounds B ε ∧
    (1 - h) * Fintype.card Q ∈ costBounds B h := by
  let B := bitTable (Q := Q) d ε
  let N : ℝ := Nat.choose (Fintype.card Q) d
  let δ := (1 - ε) / N
  have hn : 1 < N := by
    have h := Nat.choose_le_choose d (show d + 1 ≤ Fintype.card Q from hr)
    rw [Nat.choose_succ_self_right] at h
    exact Nat.one_lt_cast.mpr (by omega)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hε) (by linarith)
  have hsum : ε / 2 + ε / 2 = ε := by ring
  have hcap : ε / 2 + δ + ε / 2 < 1 := by
    have : δ < 1 - ε := (div_lt_iff (by linarith : 0 < N)).mpr
      (by linarith only [mul_pos (sub_pos.mpr hε) (sub_pos.mpr hn)])
    linarith
  have hm (x) : B x true + B x false = 1 := by simp [B, bitTable]
  obtain ⟨D, hfree, hmean, hrate⟩ := bit_policy (by omega : 0 < d) hr (branch_cost hd hr)
  have hp : 0 < ε / 2 := by linarith
  obtain ⟨E, hE, hec, het⟩ := reserve D hfree hp.le hp.le (hsum.le.trans hε.le)
  have hB : Exact B E := by
    apply exact_binary hm
    intro x
    rw [het, hrate, hsum]
    rfl
  have ht (x) : ε / 2 + δ ≤ B x true := by
    have h := mul_le_mul_of_nonneg_left (bitRate_floor hr.le (zeros x).card) (sub_pos.mpr hε).le
    rw [← mul_div_assoc, mul_one] at h
    exact add_le_add_left h (ε / 2)
  have hf (x) : ε / 2 ≤ B x false := by
    have h : D.mean (fun T => hit true (T.answer x)) ≤ D.mean (fun _ => 1) := by
      apply Draw.mean_mono
      intro T
      unfold hit
      split <;> simp
    rw [Draw.mean_const] at h
    have hu := mul_le_mul_of_nonneg_left h (sub_pos.mpr hε).le
    have he := het x
    rw [hB, hsum] at he
    linarith only [he, hu, hm x]
  refine ⟨?_, ⟨E, hB, hE.trans hsum, ?_⟩, ?_⟩
  · intro x y
    cases y
    · exact hp.trans_le (hf x)
    · exact (add_pos hp hδ).trans_le (ht x)
  · intro x
    rw [hec, hsum]
    exact mul_le_mul_of_nonneg_left (hmean x) (sub_pos.mpr hε).le
  · have hu := binary_feasible (by omega : 0 < Fintype.card Q) hm
      (add_pos hp hδ).le hp.le hcap ht hf
    rw [show ε / 2 + δ + ε / 2 = ε + δ by ring] at hu
    exact hu

/-- Section 4 for every interior depth m ≥ 2, with no policy hypotheses.
The table is strictly positive. The initial cost is a minimum, h is the
largest feasible budget, and every cost bound at h satisfies (6). -/
theorem bit_obstruction {m : ℕ} (hm : 2 ≤ m) (hl : m < Fintype.card Q)
    {ε : ℝ} (hpos : 0 < ε) (hε : ε < 1) :
    let M : ℝ := Nat.choose (Fintype.card Q) m
    let B := bitTable (Q := Q) m ε
    let h := ε + (1 - ε) / M
    (∀ x y, 0 < B x y) ∧ ε < h ∧
    IsGreatest {b | (costBounds B b).Nonempty} h ∧
    IsLeast (costBounds B ε) ((1 - ε) * m) ∧
    ∀ c ∈ costBounds B h, (1 - h) * (m + 1 : ℝ) ≤ c ∧
      M - m - 1 ≤ (c - (1 - ε) * m) / (h - ε) := by
  let M : ℝ := Nat.choose (Fintype.card Q) m
  let B := bitTable (Q := Q) m ε
  let h := ε + (1 - ε) / M
  have hn : 0 < M := Nat.cast_pos.mpr (Nat.choose_pos hl.le)
  have hwidth : ε < h := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hε) hn)
  obtain ⟨hpositive, hstart, hend⟩ := bit_endpoints hm hl hpos hε
  let o : Q → Bool := fun _ => false
  have ho : B o true = 1 - ε / 2 := bit_origin hl.le ε
  have hw (S : Finset Q) (_ : S.card = m) (i : Q) (hi : i ∈ S) : bits S i = o i :=
    if_pos hi
  have hc (S : Finset Q) (hs : S.card = m) :
      B (bits S) true ≤ ε / 2 + (1 - ε) / M := (bit_witness ε S hs).le
  refine ⟨hpositive, hwidth, ⟨⟨_, hend⟩, ?_⟩, ⟨hstart, ?_⟩, ?_⟩
  · rintro b ⟨c, E, he, hb, _⟩
    obtain ⟨S, _, hs⟩ := exists_subset_card_eq
      (s := (univ : Finset Q)) (n := m) (by simpa using hl.le)
    obtain ⟨hlo, hhi⟩ := root_interval he o (bits S) true
    change b ≤ ε + (1 - ε) / M
    linarith only [hlo, hhi, hc S hs, hb, ho]
  · rintro c ⟨E, he, hb, hbound⟩
    have hline := (supporting_line he hl o true bits hw ho.ge hc).trans (hbound o)
    rw [hb, sub_self, mul_zero, add_zero] at hline
    exact hline
  · rintro c ⟨E, he, hb, hbound⟩
    have horigin : 1 - h + (ε / 2 + (1 - ε) / M) ≤ B o true := by
      rw [ho]
      dsimp only [h]
      exact le_of_eq (by ring)
    have hend' := (saturated_endpoint he hl o true bits hw horigin hc hb.ge).2.2
    have hc' := hend'.trans (hbound o)
    exact ⟨hc', secant_arithmetic hn hε le_rfl hc'⟩

/-- The central binomial obstruction. Only the definition of the right
cost as the greatest lower bound is needed to pass to that cost. -/
theorem central_obstruction (Q : Type) [Fintype Q] [DecidableEq Q]
    (hr : 4 ≤ Fintype.card Q) {ε : ℝ} (hpos : 0 < ε) (hε : ε < 1) :
    let m := Fintype.card Q / 2
    let M : ℝ := Nat.choose (Fintype.card Q) m
    let B := bitTable (Q := Q) m ε
    let h := ε + (1 - ε) / M
    (∀ x y, 0 < B x y) ∧ ε < h ∧
    IsGreatest {b | (costBounds B b).Nonempty} h ∧
    IsLeast (costBounds B ε) ((1 - ε) * m) ∧
    ∀ c₀ c₁, IsGLB (costBounds B ε) c₀ → IsGLB (costBounds B h) c₁ →
      (1 - h) * (m + 1 : ℝ) ≤ c₁ ∧ M - m - 1 ≤ (c₁ - c₀) / (h - ε) := by
  let m := Fintype.card Q / 2
  have hd : 2 ≤ m := by omega
  have hl : m < Fintype.card Q := by omega
  obtain ⟨hp, hw, hmax, hmin, hright⟩ := bit_obstruction hd hl hpos hε
  refine ⟨hp, hw, hmax, hmin, ?_⟩
  intro c₀ c₁ h₀ h₁
  have hc := h₁.2 (fun c h => (hright c h).1)
  exact ⟨hc, secant_arithmetic (Nat.cast_pos.mpr (Nat.choose_pos hl.le)) hε
    (h₀.1 hmin.1) hc⟩

-- Kernel dependency checks for the certificate, the boundary and the construction.
#print axioms count_extensions
#print axioms tree_multiplicity
#print axioms short_path
#print axioms tree_charge
#print axioms expected_subsets
#print axioms witness_bounds
#print axioms root_interval
#print axioms saturated_endpoint
#print axioms secant_arithmetic
#print axioms slope_from_witnesses
#print axioms supporting_line
#print axioms interval_slope
#print axioms zeros_bits
#print axioms central_bit_slope
#print axioms full_depth_failure
#print axioms binary_feasible
#print axioms bit_policy
#print axioms branch_cost
#print axioms bitRate_floor
#print axioms bit_endpoints
#print axioms bit_obstruction
#print axioms central_obstruction

end PrivateRead.SlopeWitness
