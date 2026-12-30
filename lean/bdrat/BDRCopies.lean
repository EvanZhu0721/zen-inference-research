import BDRSources

/-! Existence of finite streams with a prescribed law at each position.
Past-measurable tests may inspect all previous coordinates. -/
noncomputable section
open FCSum Finset
namespace BDRat

variable {Γ D H : Type} [Fintype Γ] [Fintype D] {P : Law Γ}
  {Q : Law D} {u : ℕ → Γ → D} {R : ℕ → Law D} {m : ℕ}

def pair (P : Law Γ) (Q : Law D) : Law (Γ × D) where
  mass t := P.mass t.1 * Q.mass t.2
  nonneg t := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, Q.total, mul_one, P.total]

theorem pair_test (P : Law Γ) (Q : Law D) (f : Γ → ℝ) (g : D → ℝ) :
    (pair P Q).E (fun t => f t.1 * g t.2) = P.E f * Q.E g := by
  unfold Law.E
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [pair]
  ring

theorem copy_fst (P : Law Γ) (Q : Law D) : Copy (pair P Q) P Prod.fst := by
  intro f
  simpa only [Q.const, mul_one] using pair_test P Q f (fun _ => 1)

theorem copy_snd (P : Law Γ) (Q : Law D) : Copy (pair P Q) Q Prod.snd := by
  intro g
  simpa only [P.const, one_mul] using pair_test P Q (fun _ => 1) g

def Past (u : ℕ → Γ → D) (i : ℕ) (f : Γ → H) : Prop :=
  ∀ x y, (∀ k < i, u k x = u k y) → f x = f y

def Stream (P : Law Γ) (R : ℕ → Law D) (u : ℕ → Γ → D) (m : ℕ) : Prop :=
  ∀ i < m, ∀ f : Γ → ℝ, Past u i f → ∀ g : D → ℝ,
    P.E (fun w => f w * g (u i w)) = P.E f * (R i).E g

theorem Stream.copy (h : Stream P R u m) {i : ℕ} (hi : i < m) : Copy P (R i) (u i) := by
  intro g
  simpa only [P.const, one_mul] using h i hi (fun _ => 1) (fun _ _ _ => rfl) g

theorem Stream.independent (h : Stream P R u m) {i : ℕ} (hi : i < m)
    {s : Γ → H} (hs : Past u i s) {B : Type} (v : D → B) :
    Independent P s (fun w => v (u i w)) := by
  intro f g
  have e := h.copy hi (fun x => g (v x))
  rw [e]
  exact h i hi _ (fun x y a => congrArg f (hs x y a)) (fun x => g (v x))

def extend (u : ℕ → Γ → D) (m : ℕ) (i : ℕ) (t : Γ × D) :=
  if i = m then t.2 else u i t.1

theorem Stream.succ (h : Stream P R u m) (d : D) :
    Stream (pair P (R m)) R (extend u m) (m+1) := by
  intro i hi f hf g
  let F := fun x => f (x,d)
  have ef : f = fun t => F t.1 := by
    funext t
    apply hf
    intro k hk
    simp [extend, show k ≠ m by omega]
  rw [ef]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | e
  · have eF : Past u i F := by
      intro x y a
      apply hf
      intro k hk
      simp [extend, show k ≠ m by omega, a k hk]
    simp only [extend, if_neg e.ne]
    exact (copy_fst P (R m) (fun x => F x * g (u i x))).trans
      ((h i e F eF g).trans (congrArg (· * (R i).E g) (copy_fst P (R m) F).symm))
  · subst i
    simp only [extend, if_pos rfl]
    exact (pair_test P (R m) F g).trans
      (congrArg (· * (R m).E g) (copy_fst P (R m) F).symm)

theorem stream_exists (R : ℕ → Law D) (m : ℕ) :
    ∃ (Γ : Type) (_ : Fintype Γ) (P : Law Γ) (u : ℕ → Γ → D), Stream P R u m := by
  induction m with
  | zero => exact ⟨D, inferInstance, R 0, fun _ x => x, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ m ih =>
    obtain ⟨Γ, inst, P, u, h⟩ := ih
    have hd : Nonempty D := by
      by_contra he
      haveI : IsEmpty D := ⟨fun d => he ⟨d⟩⟩
      have ht := (R 0).total
      simp at ht
    exact ⟨Γ × D, inferInstance, pair P (R m), extend u m, h.succ (Classical.choice hd)⟩

#print axioms stream_exists
end BDRat
