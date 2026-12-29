import Adaptive
import Mathlib.Data.Finset.Powerset

/-!
# Subset witnesses for adaptive queries

Section 3, equation (6) of `monograph/review/zrmore/proof.md`.
Each positive short path can be charged to any witness that agrees on its
observed addresses. The test family may overlap. The root is subtracted
from every witness, and the long paths are counted separately by answer.
-/

open Finset
open SquareFlow (Draw hit)

noncomputable section
namespace PrivateRead.SubsetTest

variable {Q A Y I : Type} {P : (Q → A) → Y → ℝ} {D : Draw (Tree Q A Y)}

private theorem sum_hit [Fintype Y] (z : Y) : ∑ y, hit y z = 1 := by
  classical
  simp [hit]

/-- Exactness and normalization of the private tape imply normalization of P. -/
theorem sum_exact [Fintype Y] (hP : Exact P D) (x : Q → A) :
    ∑ y, P x y = 1 := by
  simp_rw [← hP x, Draw.mean_sum, sum_hit, Draw.mean_const]

/-- The immediate vector has total mass b. -/
theorem sum_now [Fintype Y] (D : Draw (Tree Q A Y)) :
    ∑ y, now D y = immediate D := by
  have hr (T : Tree Q A Y) : ∑ y, T.root y = T.free := by
    cases T <;> simp [Tree.root, Tree.free, sum_hit]
  unfold now immediate
  rw [Draw.mean_sum]
  simp_rw [hr]

private theorem root_bounds (T : Tree Q A Y) (y : Y) (x : Q → A) :
    0 ≤ T.root y ∧ T.root y ≤ hit y (T.answer x) := by
  have h (z : Y) : 0 ≤ hit y z := by
    unfold hit
    split <;> simp
  cases T <;> simp [Tree.root, Tree.answer, h]

private theorem mean_mono_support {X : Type} (D : Draw X) {f g : X → ℝ}
    (h : ∀ s : D.Seed, 0 < D.law.prob s → f (D.decode s) ≤ g (D.decode s)) :
    D.mean f ≤ D.mean g := by
  apply sum_le_sum
  intro s _
  rcases (D.law.nonneg s).eq_or_lt with hs | hs
  · simp [← hs]
  · exact mul_le_mul_of_nonneg_left (h s hs) hs.le

private theorem mean_sum_on {X : Type} (D : Draw X) (C : Finset I) (f : X → I → ℝ) :
    D.mean (fun T => ∑ i ∈ C, f T i) = ∑ i ∈ C, D.mean (fun T => f T i) := by
  simp only [Draw.mean, mul_sum]
  rw [sum_comm]

private theorem mean_residual (hP : Exact P D) (x : Q → A) (y : Y) :
    D.mean (fun T => hit y (T.answer x) - T.root y) = P x y - now D y := by
  rw [← hP x, now]
  simp only [Draw.mean, mul_sub, sum_sub_distrib]

variable [DecidableEq Q]

/-- Joint probability that the tree exceeds d distinct reads and returns y. -/
def tailAnswer (D : Draw (Tree Q A Y)) (d : ℕ) (o : Q → A) (y : Y) : ℝ :=
  D.mean (fun T => if d < T.reads o then hit y (T.answer o) else 0)

theorem sum_tailAnswer [Fintype Y] (D : Draw (Tree Q A Y)) (d : ℕ) (o : Q → A) :
    ∑ y, tailAnswer D d o y = tail D d o := by
  unfold tailAnswer tail
  rw [Draw.mean_sum]
  congr 1
  funext T
  split <;> simp [sum_hit]

theorem tailAnswer_le_tail (D : Draw (Tree Q A Y)) (d : ℕ) (o : Q → A) (y : Y) :
    tailAnswer D d o y ≤ tail D d o := by
  apply Draw.mean_mono
  intro T
  by_cases h : d < T.reads o
  · simp only [h, if_true, hit]
    split <;> simp
  · simp [h]

/-- Only positive-weight paths returning y after 1 through d distinct reads
need a witness. The index family can depend on the chosen answer. -/
def Covers (D : Draw (Tree Q A Y)) (d : ℕ) (o : Q → A) (y : Y)
    (C : Finset I) (w : I → Q → A) : Prop :=
  ∀ s : D.Seed, 0 < D.law.prob s → (D.decode s).answer o = y →
    0 < (D.decode s).reads o → (D.decode s).reads o ≤ d →
    ∃ i ∈ C, ∀ q ∈ (D.decode s).seen o, w i q = o q

/-- For a fixed tape, the residual at a matching witness includes this leaf.
All other residuals are nonnegative. No path is changed or extended. -/
theorem charge_tree (T : Tree Q A Y) (d : ℕ) (o : Q → A) (y : Y)
    (C : Finset I) (w : I → Q → A)
    (hc : T.answer o = y → 0 < T.reads o → T.reads o ≤ d →
      ∃ i ∈ C, ∀ q ∈ T.seen o, w i q = o q) :
    hit y (T.answer o) ≤ (if d < T.reads o then hit y (T.answer o) else 0) +
      (T.root y + ∑ i ∈ C, (hit y (T.answer (w i)) - T.root y)) := by
  have hn (i : I) (_ : i ∈ C) : 0 ≤ hit y (T.answer (w i)) - T.root y :=
    sub_nonneg.mpr (root_bounds T y _).2
  have hsum := sum_nonneg hn
  have hroot := (root_bounds T y o).1
  by_cases hl : d < T.reads o
  · rw [if_pos hl]
    exact le_add_of_nonneg_right (add_nonneg hroot hsum)
  rw [if_neg hl, zero_add]
  by_cases hy : T.answer o = y
  · by_cases hp : 0 < T.reads o
    · obtain ⟨i, hi, hw⟩ := hc hy hp (le_of_not_gt hl)
      have ha := (T.agree o (w i) (fun q hq => (hw q hq).symm)).1
      rw [ha, ← sub_le_iff_le_add']
      exact single_le_sum hn hi
    · cases T with
      | stop z => exact le_add_of_nonneg_right hsum
      | ask q next =>
        exact (hp (card_pos.mpr ⟨q, by simp [Tree.seen]⟩)).elim
  · rw [show hit y (T.answer o) = 0 by simp [hit, Ne.symm hy]]
    exact add_nonneg hroot hsum

/-- A one-answer certificate with an arbitrary finite family of tests. -/
theorem tailAnswer_of_cover (hP : Exact P D) (d : ℕ) (o : Q → A) (y : Y)
    (C : Finset I) (w : I → Q → A) (hc : Covers D d o y C w) :
    P o y - now D y - ∑ i ∈ C, (P (w i) y - now D y) ≤ tailAnswer D d o y := by
  have h := mean_mono_support D
    (f := fun T => hit y (T.answer o))
    (g := fun T => (if d < T.reads o then hit y (T.answer o) else 0) +
      (T.root y + ∑ i ∈ C, (hit y (T.answer (w i)) - T.root y)))
    (fun s hs => charge_tree _ d o y C w (hc s hs))
  rw [hP, Draw.mean_add, Draw.mean_add, mean_sum_on] at h
  simp_rw [mean_residual hP] at h
  rw [sub_sub, sub_le_iff_le_add]
  exact h

section ActualSets

open Classical in
/-- Distinct sets seen at o by positive-weight tapes that answer y after
one through d reads. Several orders or tapes can give the same set. -/
def shortSets (D : Draw (Tree Q A Y)) (d : ℕ) (o : Q → A) (y : Y) : Finset (Finset Q) :=
  ((univ : Finset D.Seed).filter fun s =>
    0 < D.law.prob s ∧ (D.decode s).answer o = y ∧
      0 < (D.decode s).reads o ∧ (D.decode s).reads o ≤ d).image
    (fun s => (D.decode s).seen o)

theorem mem_shortSets {d : ℕ} {o : Q → A} {y : Y} {S : Finset Q} :
    S ∈ shortSets D d o y ↔
      ∃ s : D.Seed, 0 < D.law.prob s ∧ (D.decode s).answer o = y ∧
        0 < (D.decode s).reads o ∧ (D.decode s).reads o ≤ d ∧
        (D.decode s).seen o = S := by
  simp [shortSets, and_assoc]

/-- Pay for each actual short set once, including sets of size less than d. -/
theorem one_answer_actual (hP : Exact P D) (d : ℕ) (o : Q → A) (y : Y)
    (w : Finset Q → Q → A) (hw : ∀ S ∈ shortSets D d o y, ∀ q ∈ S, w S q = o q) :
    P o y - now D y - ∑ S ∈ shortSets D d o y, (P (w S) y - now D y) ≤ tail D d o := by
  refine (tailAnswer_of_cover hP d o y _ w ?_).trans (tailAnswer_le_tail D d o y)
  intro s hs hy hp hd
  have hm : (D.decode s).seen o ∈ shortSets D d o y :=
    mem_shortSets.mpr ⟨s, hs, hy, hp, hd, rfl⟩
  exact ⟨_, hm, hw _ hm⟩

/-- If every nonempty observation of size at most d has a completion at
the immediate mass for y, the entire residual for y must reach the tail. -/
theorem one_answer_certificate (hP : Exact P D) (d : ℕ) (o : Q → A) (y : Y)
    (hc : ∀ S : Finset Q, S.Nonempty → S.card ≤ d →
      ∃ x : Q → A, (∀ q ∈ S, x q = o q) ∧ P x y = now D y) :
    P o y - now D y ≤ tail D d o := by
  classical
  have he (S : Finset Q) (hS : S ∈ shortSets D d o y) :
      ∃ x : Q → A, (∀ q ∈ S, x q = o q) ∧ P x y = now D y := by
    obtain ⟨s, _, _, hp, hd, rfl⟩ := mem_shortSets.mp hS
    exact hc _ (card_pos.mp hp) hd
  let w (S : Finset Q) := if h : S ∈ shortSets D d o y then (he S h).choose else o
  have hw (S : Finset Q) (hS : S ∈ shortSets D d o y) :
      (∀ q ∈ S, w S q = o q) ∧ P (w S) y = now D y := by
    simp only [w, dif_pos hS]
    exact (he S hS).choose_spec
  have h := one_answer_actual hP d o y w (fun S hS => (hw S hS).1)
  rw [sum_eq_zero (fun S hS => sub_eq_zero.mpr (hw S hS).2), sub_zero] at h
  exact h

end ActualSets

section FixedSize

variable [Fintype Q]

/-- The set of addresses can be enlarged inside Q. This is a statement
about finite sets, with no assumption on legal continuations of the tree. -/
theorem subsets_cover (D : Draw (Tree Q A Y)) {d : ℕ} (hd : d ≤ Fintype.card Q)
    (o : Q → A) (y : Y) (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ q ∈ S, w S q = o q) :
    Covers D d o y (powersetCard d (univ : Finset Q)) w := by
  intro s _ _ _ hshort
  obtain ⟨S, hsub, hu, hsize⟩ := exists_subsuperset_card_eq
    (subset_univ ((D.decode s).seen o)) hshort (by simpa using hd)
  exact ⟨S, mem_powersetCard.mpr ⟨hu, hsize⟩, fun q hq => hw S hsize q (hsub hq)⟩

/-- Each answer pays only from its own long paths. The coefficient is
a real difference, with N given by the cardinality of the d-subsets. -/
theorem tailAnswer_subsets (hP : Exact P D) {d : ℕ} (hd : d ≤ Fintype.card Q)
    (o : Q → A) (y : Y) (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ q ∈ S, w S q = o q) :
    P o y - (∑ S ∈ powersetCard d (univ : Finset Q), P (w S) y) +
      ((Nat.choose (Fintype.card Q) d : ℝ) - 1) * now D y ≤ tailAnswer D d o y := by
  have h := tailAnswer_of_cover hP d o y _ w (subsets_cover D hd o y w hw)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_powersetCard, card_univ] at h
  exact le_trans (le_of_eq (by ring)) h

/-- The one-answer form immediately following equation (6). -/
theorem one_answer (hP : Exact P D) {d : ℕ} (hd : d ≤ Fintype.card Q)
    (o : Q → A) (y : Y) (w : Finset Q → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ q ∈ S, w S q = o q) :
    P o y - (∑ S ∈ powersetCard d (univ : Finset Q), P (w S) y) +
      ((Nat.choose (Fintype.card Q) d : ℝ) - 1) * now D y ≤ tail D d o := by
  exact (tailAnswer_subsets hP hd o y w hw).trans (tailAnswer_le_tail D d o y)

/-- Section 3, equation (6). The witness for a fixed S may vary with y. -/
theorem formula_six [Fintype Y] (hP : Exact P D) {d : ℕ} (hd : d ≤ Fintype.card Q)
    (o : Q → A) (w : Finset Q → Y → Q → A)
    (hw : ∀ S : Finset Q, S.card = d → ∀ y, ∀ q ∈ S, w S y q = o q) :
    1 - (∑ S ∈ powersetCard d (univ : Finset Q), ∑ y, P (w S y) y) +
      ((Nat.choose (Fintype.card Q) d : ℝ) - 1) * immediate D ≤ tail D d o := by
  have h := sum_le_sum (s := (univ : Finset Y)) fun y _ =>
    tailAnswer_subsets hP hd o y (fun S => w S y) (fun S hs => hw S hs y)
  rw [sum_add_distrib, sum_sub_distrib, sum_exact hP, sum_comm, ← mul_sum,
    sum_now, sum_tailAnswer] at h
  exact h

end FixedSize

/-- It is unsound to pay only for leaves with exactly d distinct reads.
Here the tree asks twice, at the same address. Even when d is two there is
no leaf at distinct depth d, yet some answer needs its full residual paid. -/
theorem shorter_paths_matter (q : Q) (o : Q → A) (f : A → Y) {d : ℕ} (hd : 1 < d) :
    ∃ (P : (Q → A) → Y → ℝ) (D : Draw (Tree Q A Y)), Exact P D ∧
      (∀ s : D.Seed, (D.decode s).reads o < d) ∧
      tail D d o < P o (f (o q)) - now D (f (o q)) ∧
      tail D d o = 0 ∧ immediate D = 0 := by
  let T : Tree Q A Y := .ask q (fun _ => .ask q (fun a => .stop (f a)))
  let D : Draw (Tree Q A Y) := ⟨Unit, SquareFlow.Law.point (), fun _ => T⟩
  have eval (g : Tree Q A Y → ℝ) : D.mean g = g T := D.mean_const (g T)
  have hr : T.reads o = 1 := by simp [T, Tree.reads, Tree.seen]
  have ht : tail D d o = 0 := by
    rw [tail, eval, hr, if_neg (not_lt_of_ge hd.le)]
  refine ⟨fun x y => hit y (f (x q)), D, ?_, ?_, ?_, ht, ?_⟩
  · intro x y
    rw [eval]
    rfl
  · intro _
    change T.reads o < d
    exact hr.trans_lt hd
  · rw [ht, now, eval]
    simp [T, Tree.root, hit]
  · rw [immediate, eval]
    rfl

/-- If d exceeds the number of addresses, agreement becomes vacuous.
The right side of (6) can then be one even though the tail is zero. -/
theorem card_condition_necessary [Fintype Q] [Fintype Y] (q : Q) (o : Q → A)
    (f : A → Y) {d : ℕ} (hd : Fintype.card Q < d) (w : Finset Q → Y → Q → A) :
    ∃ (P : (Q → A) → Y → ℝ) (D : Draw (Tree Q A Y)), Exact P D ∧
      (∀ S : Finset Q, S.card = d → ∀ y, ∀ i ∈ S, w S y i = o i) ∧
      tail D d o < 1 - (∑ S ∈ powersetCard d (univ : Finset Q), ∑ y, P (w S y) y) +
        ((Nat.choose (Fintype.card Q) d : ℝ) - 1) * immediate D := by
  have hq : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q⟩
  obtain ⟨P, D, hP, _, _, ht, hb⟩ := shorter_paths_matter q o f (lt_of_le_of_lt hq hd)
  refine ⟨P, D, hP, ?_, ?_⟩
  · intro S hS
    exact (hd.not_le (hS ▸ card_le_univ S)).elim
  · have hempty : powersetCard d (univ : Finset Q) = ∅ := by
      rw [← card_eq_zero, card_powersetCard, card_univ, Nat.choose_eq_zero_of_lt hd]
    simp [ht, hb, hempty]

#print axioms shorter_paths_matter
#print axioms card_condition_necessary

#print axioms tailAnswer_of_cover
#print axioms one_answer_actual
#print axioms one_answer_certificate
#print axioms one_answer
#print axioms formula_six

end PrivateRead.SubsetTest
