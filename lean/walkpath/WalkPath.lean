import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-!
A finite path bound for "A pair of walks". The edge weights at every step
have the same two marginals. We choose whole suffixes by backward induction.
No transition probabilities or products of path weights are needed.
-/

namespace Matched

open Finset

section

variable {A Y : Type} [Fintype A] [Nonempty A] {n : ℕ}

/-- Minimize on the positive support when the mass is positive. For a zero
row any choice works, so the successor map can be total. -/
private theorem pick (w c : A → ℝ) {m : ℝ} (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = m) :
    ∃ a, (0 < m → 0 < w a) ∧ m * c a ≤ ∑ b, w b * c b := by
  let s := univ.filter fun a => 0 < m → 0 < w a
  have hne : s.Nonempty := by
    by_cases hm : 0 < m
    · have h : (∑ _ : A, (0 : ℝ)) < ∑ a, w a := by
        rw [sum_const_zero, hs]
        exact hm
      obtain ⟨a, ha, hpos⟩ := exists_lt_of_sum_lt h
      exact ⟨a, mem_filter.mpr ⟨ha, fun _ => hpos⟩⟩
    · obtain ⟨a, ha⟩ := (univ_nonempty : (univ : Finset A).Nonempty)
      exact ⟨a, mem_filter.mpr ⟨ha, fun h => (hm h).elim⟩⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image s c hne
  refine ⟨a, (mem_filter.mp ha).2, ?_⟩
  rw [← hs, sum_mul]
  refine sum_le_sum fun b hb => ?_
  rcases (hw b).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hmin b (mem_filter.mpr ⟨hb, fun _ => hp⟩)) hp.le

private noncomputable def cost (v : A → ℝ) (d : Y → A → A → ℝ)
    (f : Fin n → Y) (x : Fin (n + 1) → A) : ℝ :=
  (∑ h, v (x h)) + ∑ i, d (f i) (x i.castSucc) (x i.succ)

private theorem cost_cons (v : A → ℝ) (d : Y → A → A → ℝ)
    (f : Fin (n + 1) → Y) (a : A) (x : Fin (n + 1) → A) :
    cost v d f (Fin.cons a x) =
      v a + (d (f 0) a (x 0) + cost v d (fun i : Fin n => f i.succ) x) := by
  unfold cost
  conv_lhs =>
    arg 1
    rw [Fin.sum_univ_succ]
  conv_lhs =>
    arg 2
    rw [Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, ← Fin.succ_castSucc, Fin.cons_zero, Fin.cons_succ]
  ac_rfl

/-- Keep a path for every starting state. Only the average over starting
states is bounded. A positive-mass start must use positive-mass edges. -/
private theorem paths_from (μ : A → ℝ) (g : Y → A → A → ℝ)
    (hg : ∀ y a b, 0 ≤ g y a b)
    (hr : ∀ y a, ∑ b, g y a b = μ a)
    (hs : ∀ y b, ∑ a, g y a b = μ b)
    (v : A → ℝ) (d : Y → A → A → ℝ) (f : Fin n → Y) :
    ∃ x : A → Fin (n + 1) → A,
      (∀ a, x a 0 = a) ∧
      (∀ a, 0 < μ a → ∀ i, 0 < g (f i) (x a i.castSucc) (x a i.succ)) ∧
      (∑ a, μ a * cost v d f (x a)) ≤
        ((n : ℝ) + 1) * (∑ a, μ a * v a) + ∑ i, ∑ a, ∑ b, g (f i) a b * d (f i) a b := by
  induction n with
  | zero =>
    refine ⟨fun a _ => a, fun _ => rfl, fun _ _ i => Fin.elim0 i, ?_⟩
    simp [cost]
  | succ n ih =>
    let t : Fin n → Y := fun i => f i.succ
    obtain ⟨x, hstart, hsupport, hcost⟩ := ih t
    let C (b : A) := cost v d t (x b)
    -- Pick the next vertex using the cost of the entire remaining path.
    obtain ⟨next, hnext⟩ := Classical.skolem.mp fun a =>
      pick (g (f 0) a) (fun b => d (f 0) a b + C b) (hg (f 0) a) (hr (f 0) a)
    let p (a : A) : Fin (n + 2) → A := Fin.cons a (x (next a))
    refine ⟨p, fun a => Fin.cons_zero .., ?_, ?_⟩
    · intro a ha i
      have hedge := (hnext a).1 ha
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [p, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hstart] using hedge
      · have hpos : 0 < μ (next a) := by
          rw [← hs (f 0)]
          exact hedge.trans_le (single_le_sum (fun b _ => hg (f 0) b (next a)) (mem_univ a))
        simpa only [p, ← Fin.succ_castSucc, Fin.cons_succ, t] using hsupport (next a) hpos j
    -- The column marginal restores the weight of each suffix.
    have hcol : (∑ a, ∑ b, g (f 0) a b * C b) = ∑ b, μ b * C b := by
      rw [sum_comm]
      simp_rw [← sum_mul, hs]
    let V := ∑ a, μ a * v a
    let E (y : Y) := ∑ a, ∑ b, g y a b * d y a b
    calc
      (∑ a, μ a * cost v d f (p a))
          ≤ ∑ a, (μ a * v a + ∑ b, g (f 0) a b * (d (f 0) a b + C b)) := by
            refine sum_le_sum fun a _ => ?_
            dsimp only [p]
            rw [cost_cons, hstart, mul_add]
            exact add_le_add_left (hnext a).2 _
      _ = V + (E (f 0) + ∑ b, μ b * C b) := by
            simp only [mul_add, sum_add_distrib, hcol, V, E]
      _ ≤ V + (E (f 0) + (((n : ℝ) + 1) * V + ∑ i, E (t i))) :=
            add_le_add_left (add_le_add_left hcost _) _
      _ = ((n.succ : ℝ) + 1) * V + ∑ i, E (f i) := by
            rw [Fin.sum_univ_succ (fun i => E (f i)), Nat.cast_succ,
              add_mul ((n : ℝ) + 1) 1 V, one_mul]
            dsimp only [t]
            ac_rfl

end

/-- A witness can be taken in the support of the initial law and of
every prescribed edge law, even for signed costs and zero-mass states. -/
theorem supported_cheap_path {A Y : Type} [Fintype A] [Nonempty A] {n : ℕ}
    (μ : A → ℝ) (g : Y → A → A → ℝ)
    (hm : ∀ a, 0 ≤ μ a) (hu : ∑ a, μ a = 1)
    (hg : ∀ y a b, 0 ≤ g y a b)
    (hr : ∀ y a, ∑ b, g y a b = μ a)
    (hs : ∀ y b, ∑ a, g y a b = μ b)
    (v : A → ℝ) (d : Y → A → A → ℝ) (f : Fin n → Y) :
    ∃ x : Fin (n+1) → A,
      0 < μ (x 0) ∧
      (∀ i, 0 < g (f i) (x i.castSucc) (x i.succ)) ∧
      (∑ h, v (x h)) + (∑ i, d (f i) (x i.castSucc) (x i.succ)) ≤
      ((n:ℝ)+1) * (∑ a, μ a * v a) + ∑ i, ∑ a, ∑ b, g (f i) a b * d (f i) a b := by
  obtain ⟨x, hstart, hsupport, hcost⟩ := paths_from μ g hg hr hs v d f
  obtain ⟨a, ha, hle⟩ := pick μ (fun a => cost v d f (x a)) hm hu
  have hpos := ha zero_lt_one
  rw [one_mul] at hle
  refine ⟨x a, ?_, hsupport a hpos, hle.trans hcost⟩
  simpa only [hstart] using hpos

/-- For any fixed label sequence some path costs at most the sum of
the given vertex and edge averages. -/
theorem cheap_path {A Y : Type} [Fintype A] [Nonempty A] {n : ℕ}
    (μ : A → ℝ) (g : Y → A → A → ℝ)
    (hm : ∀ a, 0 ≤ μ a) (hu : ∑ a, μ a = 1)
    (hg : ∀ y a b, 0 ≤ g y a b)
    (hr : ∀ y a, ∑ b, g y a b = μ a)
    (hs : ∀ y b, ∑ a, g y a b = μ b)
    (v : A → ℝ) (d : Y → A → A → ℝ) (f : Fin n → Y) :
    ∃ x : Fin (n+1) → A,
      (∑ h, v (x h)) + (∑ i, d (f i) (x i.castSucc) (x i.succ)) ≤
      ((n:ℝ)+1) * (∑ a, μ a * v a) + ∑ i, ∑ a, ∑ b, g (f i) a b * d (f i) a b := by
  obtain ⟨x, _, _, h⟩ := supported_cheap_path μ g hm hu hg hr hs v d f
  exact ⟨x, h⟩

/-- A unit flow from false to true cannot be used twice in succession.
Take the vertex cost to be zero. Either endpoint law is a probability law,
but neither one-sided marginal condition alone gives the path bound. -/
theorem one_marginal_insufficient :
    ∃ μ g d : Bool → Bool → ℝ,
      (∀ s, (∀ a, 0 ≤ μ s a) ∧ ∑ a, μ s a = 1) ∧
      (∀ a b, 0 ≤ g a b ∧ 0 ≤ d a b) ∧
      (∀ a, ∑ b, g a b = μ false a) ∧
      (∀ b, ∑ a, g a b = μ true b) ∧
      μ false ≠ μ true ∧
      ∀ x : Fin 3 → Bool,
        (∑ _ : Fin 2, ∑ a, ∑ b, g a b * d a b) <
        ∑ i : Fin 2, d (x i.castSucc) (x i.succ) := by
  let μ (s a : Bool) : ℝ := if s = a then 1 else 0
  let g (a b : Bool) : ℝ := if a = false ∧ b = true then 1 else 0
  let d (a b : Bool) : ℝ := if a = false ∧ b = true then 0 else 1
  refine ⟨μ, g, d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    constructor
    · intro a
      cases s <;> cases a <;> simp [μ]
    · cases s <;> simp [μ, Fintype.sum_bool]
  · intro a b
    cases a <;> cases b <;> simp [g, d]
  · intro a
    cases a <;> simp [μ, g, Fintype.sum_bool]
  · intro b
    cases b <;> simp [μ, g, Fintype.sum_bool]
  · intro heq
    have := congrFun heq false
    simp [μ] at this
  · intro x
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    change _ < d (x 0) (x 1) + d (x 1) (x 2)
    cases x 1 <;> simp [g, d, Fintype.sum_bool]
    · exact add_pos_of_pos_of_nonneg zero_lt_one (by split <;> simp)
    · exact add_pos_of_nonneg_of_pos (by split <;> simp) zero_lt_one

end Matched

#print axioms Matched.supported_cheap_path
#print axioms Matched.cheap_path
#print axioms Matched.one_marginal_insufficient
