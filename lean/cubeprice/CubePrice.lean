import CubeResidual
import CubeRates

/-! The simultaneous three-coordinate product bound for Chapter 6, Theorem 4.
The first lottery is public. Each of its continuations knows just one value. -/

noncomputable section
open Finset TwoReads
namespace CubePrice

variable {A B C Y : Type} [Fintype Y]

structure Tree3 (A B C Y : Type) [Fintype Y] where
  stop : Y → ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  stop_nn : ∀ u, 0 ≤ stop u
  x_nn : 0 ≤ x
  y_nn : 0 ≤ y
  z_nn : 0 ≤ z
  root : mass stop + (x + y + z) = 1
  onA : A → Tree B C Y
  onB : B → Tree C A Y
  onC : C → Tree A B Y

namespace Tree3
variable (T : Tree3 A B C Y)

def output (a : A) (b : B) (c : C) (u : Y) :=
  T.stop u + (T.x * out₂ (T.onA a) b c u + T.y * out₂ (T.onB b) c a u +
    T.z * out₂ (T.onC c) a b u)

def Exact (P : Channel A B C Y) := ∀ a b c u, T.output a b c u = (P.row a b c).p u

def first (i j l : Bool) := selected T.x T.y T.z i j l

/-- A charged first query already makes the hit certain. Otherwise count
the paths hitting the remaining group in the conditional tree. -/
def hit (i j l : Bool) (a : A) (b : B) (c : C) :=
  T.x * (if i then 1 else hit₂ (T.onA a) j l b c) +
  T.y * (if j then 1 else hit₂ (T.onB b) l i c a) +
  T.z * (if l then 1 else hit₂ (T.onC c) i j a b)

end Tree3

/-- Three branches with the same scaled output law. -/
lemma mix_rows {x y z R p q r d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z = R) (hp : R * p = d) (hq : R * q = d) (hr : R * r = d) :
    x * p + y * q + z * r = d := by
  by_cases h : R = 0
  · have a : x = 0 := by linarith
    have b : y = 0 := by linarith
    have c : z = 0 := by linarith
    simp only [a, b, c, zero_mul, add_zero]
    rw [← hp, h, zero_mul]
  have e₁ := mul_left_cancel₀ h (hq.trans hp.symm)
  have e₂ := mul_left_cancel₀ h (hr.trans hp.symm)
  rw [e₁, e₂, ← add_mul, ← add_mul, hs, hp]

lemma branch_bill {R v h : ℝ} (hu : R ≠ 0) (x : ℝ) (i : Bool)
    (hv : i = false → R * v = h) :
    x * (if i then 1 else v) =
      x * (h / R) + (if i then x else 0) * (1 - h / R) := by
  cases i
  · have he : v = h / R := mul_left_cancel₀ hu
      ((hv rfl).trans (mul_div_cancel₀ h hu).symm)
    simp [he]
  · simp only [if_true]
    ring

/-- Equation (21) for general first-query probabilities. Only uncharged
first branches need a conditional price identity. -/
lemma mix_hits {x y z R p q r h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z = R) (hl : 0 ≤ h) (hu : h ≤ R) (i j l : Bool)
    (hp : i = false → R * p = h) (hq : j = false → R * q = h)
    (hr : l = false → R * r = h) :
    x * (if i then 1 else p) + y * (if j then 1 else q) +
      z * (if l then 1 else r) - h = selected x y z i j l * (1 - h / R) := by
  by_cases h₀ : R = 0
  · have a : x = 0 := by linarith
    have b : y = 0 := by linarith
    have c : z = 0 := by linarith
    have d : h = 0 := by linarith
    simp [a, b, c, d, selected]
  rw [branch_bill h₀ x i hp, branch_bill h₀ y j hq, branch_bill h₀ z l hr]
  have e : (x + y + z) * (h / R) = h := by rw [hs, mul_div_cancel₀ _ h₀]
  unfold selected
  linarith only [e]

namespace Channel
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
variable (P : Channel A B C Y)

/-- Every admissible first lottery works for (21). There is no dependence of
the chosen continuations on the input outside their first observed value. -/
theorem assemble {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z = P.R) :
    ∃ T : Tree3 A B C Y, T.stop = P.base ∧ T.x = x ∧ T.y = y ∧ T.z = z ∧
      T.Exact P ∧ ∀ i j l a b c,
        T.hit i j l a b c - P.price i j l a b c =
          T.first i j l * (1 - P.price i j l a b c / P.R) := by
  obtain ⟨U, hU⟩ := Classical.skolem.mp P.continuation
  obtain ⟨V, hV⟩ := Classical.skolem.mp P.rot.continuation
  obtain ⟨W, hW⟩ := Classical.skolem.mp P.rot.rot.continuation
  have root : mass P.base + (x + y + z) = 1 := by rw [hs, R]; ring
  let T : Tree3 A B C Y := ⟨P.base, x, y, z, P.base_nn, hx, hy, hz, root, U, V, W⟩
  refine ⟨T, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro a b c u
    have v := (hV b).1 c a u
    have w := (hW c).1 a b u
    simp only [rot_R, rot_row, rot_base] at v w
    have e := mix_rows hx hy hz hs ((hU a).1 b c u) v w
    change P.base u + (x * out₂ (U a) b c u + y * out₂ (V b) c a u +
      z * out₂ (W c) a b u) = _
    rw [e]
    ring
  · intro i j l a b c
    obtain ⟨hl, hu⟩ := P.price_bounds i j l a b c
    refine mix_hits hx hy hz hs hl hu i j l ?_ ?_ ?_
    · rintro rfl
      exact (hU a).2 j l b c
    · rintro rfl
      simpa only [rot_R, rot_price] using (hV b).2 l i c a
    · rintro rfl
      simpa only [rot_R, rot_price] using (hW c).2 i j a b


/-- One tree for every input and group, with public first-query masses.
At zero budget all charges and prices vanish, so no branch divides by zero. -/
theorem cube_bound :
    ∃ T : Tree3 A B C Y, T.Exact P ∧ T.stop = P.base ∧
      (∃ t, P.Level t ∧ T.x = P.rate t ∧ T.y = P.rot.rate t ∧ T.z = P.rot.rot.rate t) ∧
      ∀ i j l a b c,
        T.hit i j l a b c - P.price i j l a b c =
          T.first i j l * (1 - P.price i j l a b c / P.R) ∧
        0 ≤ T.hit i j l a b c - P.price i j l a b c ∧
        T.hit i j l a b c - P.price i j l a b c ≤ P.R / 3 := by
  obtain ⟨t, ht⟩ := P.level_exists
  obtain ⟨T, hs, hx, hy, hz, he, hbill⟩ := P.assemble (P.rate_nn t) (P.rot.rate_nn t)
    (P.rot.rot.rate_nn t) ht.total
  refine ⟨T, he, hs, ⟨t, ht, hx, hy, hz⟩, ?_⟩
  intro i j l a b c
  refine ⟨hbill i j l a b c, ?_⟩
  rw [hbill, Tree3.first, hx, hy, hz]
  refine ⟨mul_nonneg (selected_nn (P.rate_nn t) (P.rot.rate_nn t)
    (P.rot.rot.rate_nn t) i j l) ?_, P.rate_bound ht i j l a b c⟩
  rcases P.R_bounds.1.eq_or_lt with h | h
  · simp [← h]
  apply sub_nonneg.mpr
  apply le_of_mul_le_mul_left _ h
  rw [mul_div_cancel₀ _ h.ne', mul_one]
  exact (P.price_bounds i j l a b c).2

/-- The finite comparison space for the maximum in Theorem 4. -/
abbrev Test (A B C : Type) := Bool × Bool × Bool × A × B × C

def excess (T : Tree3 A B C Y) (s : Test A B C) : ℝ :=
  let (i, j, l, a, b, c) := s
  T.hit i j l a b c - P.price i j l a b c

def loss (T : Tree3 A B C Y) := -low fun s => -P.excess T s

theorem loss_spec (T : Tree3 A B C Y) :
    IsGreatest (Set.range (P.excess T)) (P.loss T) := by
  obtain ⟨s, _, hs⟩ := exists_max_image univ (P.excess T) univ_nonempty
  have h : low (fun t => -P.excess T t) = -P.excess T s :=
    low_eq (fun t => neg_le_neg (hs t (mem_univ t))) s rfl
  rw [loss, h, neg_neg]
  refine ⟨Set.mem_range_self s, ?_⟩
  rintro u ⟨t, rfl⟩
  exact hs t (mem_univ t)

lemma loss_nn (T : Tree3 A B C Y) : 0 ≤ P.loss T := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨c⟩ := ‹Nonempty C›
  have h := (P.loss_spec T).2 (Set.mem_range_self (false, false, false, a, b, c))
  simpa [excess, Tree3.hit, hit₂, price_empty] using h

/-- An attained worst-case excess at most R/3 for an exact tree. -/
theorem max_loss_bound :
    ∃ T : Tree3 A B C Y, T.Exact P ∧ P.loss T ≤ P.R / 3 := by
  obtain ⟨T, he, _, _, h⟩ := P.cube_bound
  obtain ⟨⟨i, j, l, a, b, c⟩, hm⟩ := (P.loss_spec T).1
  exact ⟨T, he, hm ▸ (show P.excess T (i, j, l, a, b, c) ≤ P.R / 3 from
    (h i j l a b c).2.2)⟩

/-- The upper bound does not require a minimizing tree to exist. -/
def losses := {d : ℝ | ∃ T : Tree3 A B C Y, T.Exact P ∧ P.loss T = d}

theorem inf_loss_bound :
    0 ≤ sInf P.losses ∧ sInf P.losses ≤ P.R / 3 ∧ P.R / 3 ≤ 1 / 3 := by
  obtain ⟨T, he, hb⟩ := P.max_loss_bound
  have h : P.loss T ∈ P.losses := ⟨T, he, rfl⟩
  have hl : ∀ d ∈ P.losses, 0 ≤ d := by
    rintro d ⟨U, _, rfl⟩
    exact P.loss_nn U
  exact ⟨le_csInf ⟨_, h⟩ hl, (csInf_le ⟨0, hl⟩ h).trans hb,
    by linarith only [P.R_bounds.2]⟩

end Channel

#print axioms Channel.price_least
#print axioms Channel.maxima_fit
#print axioms Channel.residual_envelopes
#print axioms Channel.residual_gap
#print axioms Channel.residual_tree
#print axioms Channel.continuation
#print axioms water_level
#print axioms Channel.rate_bound
#print axioms Channel.assemble
#print axioms Channel.cube_bound
#print axioms Channel.loss_spec
#print axioms Channel.max_loss_bound
#print axioms Channel.inf_loss_bound

end CubePrice
