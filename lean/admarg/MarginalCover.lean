import Adaptive
import ConeAlt

/-!
The one-query stopping LP on the full input product (Section 4, (7) and (8)).
The residual table is supplied as R x y = P x y - a y. No input prior is used.
-/

open Finset
open scoped Classical
noncomputable section
namespace PrivateRead.MarginalCover

variable {Q A Y : Type} [Fintype Q] [Fintype A] [Fintype Y] [DecidableEq Q]

/-- (7). A coordinate ticket has the same total mass at each of its values. -/
structure Feasible (R : (Q → A) → Y → ℝ) (f : Q → A → Y → ℝ) (c : Q → ℝ) : Prop where
  nonneg : ∀ i v y, 0 ≤ f i v y
  total : ∀ i v, ∑ y, f i v y = c i
  fits : ∀ x y, ∑ i, f i (x i) y ≤ R x y

def Reaches (R : (Q → A) → Y → ℝ) (w : ℝ) : Prop :=
  ∃ (f : Q → A → Y → ℝ) (c : Q → ℝ), Feasible R f c ∧ w ≤ ∑ i, c i

/-- Mass of a coordinate fiber of an input measure. -/
def marginal (m : (Q → A) → ℝ) (i : Q) (v : A) : ℝ :=
  ∑ x, if x i = v then m x else 0

/-- (8). The coordinate laws are shared by every answer. -/
structure Covers (ρ : Q → A → ℝ) (μ : Y → (Q → A) → ℝ) : Prop where
  law_nonneg : ∀ i v, 0 ≤ ρ i v
  law_total : ∀ i, ∑ v, ρ i v = 1
  nonneg : ∀ y x, 0 ≤ μ y x
  dominates : ∀ y i v, ρ i v ≤ marginal (μ y) i v

def price (R : (Q → A) → Y → ℝ) (μ : Y → (Q → A) → ℝ) : ℝ :=
  ∑ y, ∑ x, μ y x * R x y

/-! ### Two uses of proportional thinning -/

private theorem scale {s t : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    0 ≤ t / s ∧ t / s ≤ 1 ∧ s * (t / s) = t := by
  rcases (ht.trans hs).eq_or_lt with h | h
  · have e : t = 0 := le_antisymm (hs.trans h.ge) ht
    simp [e]
  · exact ⟨div_nonneg ht h.le, (div_le_iff h).mpr (by simpa using hs),
      mul_div_cancel₀ _ h.ne'⟩

/-- Free lower bounds on the ticket totals suffice. Negative bounds are
raised to zero before thinning, so the objective can only increase. -/
theorem trim {R : (Q → A) → Y → ℝ} {f : Q → A → Y → ℝ} {c : Q → ℝ}
    (hn : ∀ i v y, 0 ≤ f i v y) (hl : ∀ i v, c i ≤ ∑ y, f i v y)
    (hb : ∀ x y, ∑ i, f i (x i) y ≤ R x y) :
    ∃ g : Q → A → Y → ℝ, Feasible R g (fun i => max (c i) 0) ∧
      ∀ i v y, g i v y ≤ f i v y := by
  let k i v := max (c i) 0 / ∑ y, f i v y
  have hk (i : Q) (v : A) :
      0 ≤ k i v ∧ k i v ≤ 1 ∧ (∑ y, f i v y) * k i v = max (c i) 0 :=
    scale (le_max_right _ _) (max_le (hl i v) (sum_nonneg fun y _ => hn i v y))
  have sub (i : Q) (v : A) (y : Y) : f i v y * k i v ≤ f i v y :=
    mul_le_of_le_one_right (hn i v y) (hk i v).2.1
  refine ⟨fun i v y => f i v y * k i v, ⟨?_, ?_, ?_⟩, sub⟩
  · exact fun i v y => mul_nonneg (hn i v y) (hk i v).1
  · intro i v
    rw [← sum_mul]
    exact (hk i v).2.2
  · exact fun x y => (sum_le_sum fun i _ => sub i (x i) y).trans (hb x y)

theorem sum_marginal (m : (Q → A) → ℝ) (i : Q) :
    ∑ v, marginal m i v = ∑ x, m x := by
  unfold marginal
  rw [sum_comm]
  simp

theorem marginal_mono {m n : (Q → A) → ℝ} (h : ∀ x, m x ≤ n x) (i : Q) (v : A) :
    marginal m i v ≤ marginal n i v := by
  apply sum_le_sum
  intro x _
  by_cases he : x i = v <;> simp [he, h x]

theorem Covers.one_le [Nonempty Q] {ρ : Q → A → ℝ} {μ : Y → (Q → A) → ℝ}
    (h : Covers ρ μ) (y : Y) : 1 ≤ ∑ x, μ y x := by
  let i : Q := Classical.arbitrary Q
  rw [← sum_marginal (μ y) i, ← h.law_total i]
  exact sum_le_sum fun v _ => h.dominates y i v

/-- Thin each coordinate separately, then take the pointwise maximum.
The resulting measure need not have exactly the prescribed marginals. -/
theorem Covers.compress [Nonempty Q] {ρ : Q → A → ℝ} {μ : Y → (Q → A) → ℝ}
    (h : Covers ρ μ) :
    ∃ ν : Y → (Q → A) → ℝ, Covers ρ ν ∧ (∀ y x, ν y x ≤ μ y x) ∧
      ∀ y, 1 ≤ ∑ x, ν y x ∧ (∑ x, ν y x) ≤ (Fintype.card Q : ℝ) := by
  let k y i v := ρ i v / marginal (μ y) i v
  let part y i (x : Q → A) := μ y x * k y i (x i)
  have hk (y : Y) (i : Q) (v : A) :
      0 ≤ k y i v ∧ k y i v ≤ 1 ∧ marginal (μ y) i v * k y i v = ρ i v :=
    scale (h.law_nonneg i v) (h.dominates y i v)
  have hn (y : Y) (i : Q) (x : Q → A) : 0 ≤ part y i x :=
    mul_nonneg (h.nonneg y x) (hk y i (x i)).1
  have hm (y : Y) (i : Q) (v : A) : marginal (part y i) i v = ρ i v := by
    refine Eq.trans ?_ (hk y i v).2.2
    unfold marginal
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases he : x i = v <;> simp [he, part]
  have ht (y : Y) (i : Q) : ∑ x, part y i x = 1 := by
    rw [← sum_marginal (part y i) i]
    simp only [hm, h.law_total]
  let ν y x := univ.sup' univ_nonempty fun i => part y i x
  have sub (y : Y) (i : Q) (x : Q → A) : part y i x ≤ ν y x :=
    le_sup' (fun j => part y j x) (mem_univ i)
  have cov : Covers ρ ν := by
    refine ⟨h.law_nonneg, h.law_total, ?_, ?_⟩
    · let i : Q := Classical.arbitrary Q
      exact fun y x => (hn y i x).trans (sub y i x)
    · intro y i v
      exact (hm y i v).ge.trans (marginal_mono (sub y i) i v)
  refine ⟨ν, cov, ?_, fun y => ⟨cov.one_le y, ?_⟩⟩
  · intro y x
    exact sup'_le _ _ fun i _ => mul_le_of_le_one_right (h.nonneg y x) (hk y i (x i)).2.1
  · calc
      ∑ x, ν y x ≤ ∑ x, ∑ i, part y i x := by
        apply sum_le_sum
        intro x _
        exact sup'_le _ _ fun i _ =>
          single_le_sum (f := fun j => part y j x) (fun j _ => hn y j x) (mem_univ i)
      _ = (Fintype.card Q : ℝ) := by rw [sum_comm]; simp [ht]

theorem price_mono {R : (Q → A) → Y → ℝ} (hR : ∀ x y, 0 ≤ R x y)
    {ν μ : Y → (Q → A) → ℝ} (h : ∀ y x, ν y x ≤ μ y x) : price R ν ≤ price R μ :=
  sum_le_sum fun y _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h y x) (hR x y)

/-! ### Attainment for a finite LP with unrestricted columns

Apply the threshold alternative to the primal and dual side by side with
objective equal to minus the duality gap. A representation of this objective
itself encodes two feasible points. Weak duality gives the required bound.
This avoids assuming that either extremum is attained.
-/

namespace LP

variable {U V : Type} [Fintype U] [Fintype V]

def Primal (M : U → V → ℝ) (b : U → ℝ) (z : V → ℝ) : Prop :=
  ∀ u, ∑ v, M u v * z v ≤ b u

def Dual (M : U → V → ℝ) (g : V → ℝ) (d : U → ℝ) : Prop :=
  (∀ u, 0 ≤ d u) ∧ ∀ v, ∑ u, d u * M u v = g v

theorem weak {M : U → V → ℝ} {b : U → ℝ} {g z : V → ℝ} {d : U → ℝ}
    (hz : Primal M b z) (hd : Dual M g d) :
    ∑ v, g v * z v ≤ ∑ u, d u * b u :=
  (Matched.coneAlt_threshold M b g _ ⟨z, hz⟩).mp ⟨z, hz, le_rfl⟩ d hd.1 hd.2

theorem optimum {M : U → V → ℝ} {b : U → ℝ} {g : V → ℝ}
    (hp : ∃ z, Primal M b z) (hd : ∃ d, Dual M g d) :
    ∃ z d, Primal M b z ∧ Dual M g d ∧ (∑ v, g v * z v) = ∑ u, d u * b u := by
  -- The four blocks are Mz ≤ b, -d ≤ 0, Mᵀd ≤ g and -Mᵀd ≤ -g.
  let L : (U ⊕ U ⊕ V ⊕ V) → V ⊕ U → ℝ :=
    Sum.elim (fun u => Sum.elim (M u) (fun _ => 0))
      (Sum.elim (fun u => Sum.elim (fun _ => 0) (fun r => if r = u then -1 else 0))
        (Sum.elim (fun v => Sum.elim (fun _ => 0) (fun u => M u v))
          (fun v => Sum.elim (fun _ => 0) (fun u => -M u v))))
  let B : U ⊕ U ⊕ V ⊕ V → ℝ := Sum.elim b (Sum.elim (fun _ => 0) (Sum.elim g (-g)))
  let G : V ⊕ U → ℝ := Sum.elim g (-b)
  have split (x : V ⊕ U → ℝ) : Primal L B x ↔
      Primal M b (fun v => x (.inl v)) ∧ Dual M g (fun u => x (.inr u)) := by
    simp [Primal, Dual, L, B, Sum.forall, Fintype.sum_sum_type, ite_mul,
      neg_mul, sum_neg_distrib, mul_comm, le_antisymm_iff, forall_and]
  have base : ∃ x, Primal L B x := by
    obtain ⟨z, hz⟩ := hp
    obtain ⟨d, h⟩ := hd
    exact ⟨Sum.elim z d, (split _).mpr ⟨hz, h⟩⟩
  have bound : ∀ w, Dual L G w → 0 ≤ ∑ r, w r * B r := by
    rintro w ⟨hn, he⟩
    let d (u : U) := w (.inl u)
    let p (v : V) := w (.inr (.inr (.inl v)))
    let n (v : V) := w (.inr (.inr (.inr v)))
    have dual : Dual M g d := by
      refine ⟨fun u => hn (.inl u), fun v => ?_⟩
      simpa [d, L, G, Fintype.sum_sum_type] using he (.inl v)
    have primal : Primal M b (fun v => n v - p v) := by
      intro u
      have h := he (.inr u)
      simp [L, G, Fintype.sum_sum_type, mul_ite, mul_neg, sum_neg_distrib] at h
      simp only [sub_mul, sum_sub_distrib, p, n, mul_comm (M u _)]
      linarith only [h, hn (.inr (.inl u))]
    have hw := weak primal dual
    simp only [sub_mul, sum_sub_distrib, mul_comm (g _)] at hw
    simp [B, Fintype.sum_sum_type, mul_neg, sum_neg_distrib]
    dsimp [d, n, p] at hw
    linarith only [hw]
  obtain ⟨x, hx, hgap⟩ := (Matched.coneAlt_threshold L B G 0 base).mpr
    (fun w hn he => bound w ⟨hn, he⟩)
  obtain ⟨hz, hd'⟩ := (split x).mp hx
  refine ⟨_, _, hz, hd', (weak hz hd').antisymm ?_⟩
  simpa [G, Fintype.sum_sum_type, neg_mul, sum_neg_distrib, ← sub_eq_add_neg,
    sub_nonneg, mul_comm] using hgap

end LP

/-! ### Matrix of the relaxed program

The first block of columns contains the free c, the second contains f.
Rows enforce c - total ≤ 0, the answer budgets and -f ≤ 0, respectively.
-/

private abbrev Col (Q A Y : Type) := Q ⊕ Q × A × Y
private abbrev Row (Q A Y : Type) := (Q × A) ⊕ (Y × (Q → A)) ⊕ (Q × A × Y)

private def matrix : Row Q A Y → Col Q A Y → ℝ
  | .inl (i, _), .inl j => if j = i then 1 else 0
  | .inl (i, v), .inr (j, u, _) => if j = i then (if u = v then -1 else 0) else 0
  | .inr (.inl _), .inl _ => 0
  | .inr (.inl (y, x)), .inr (i, v, z) =>
    if z = y then (if x i = v then 1 else 0) else 0
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr (i, v, y)), .inr (j, u, z) =>
    if j = i then (if u = v then (if z = y then -1 else 0) else 0) else 0

private def rhs (R : (Q → A) → Y → ℝ) : Row Q A Y → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun p => R p.2 p.1) (fun _ => 0))

private def objective : Col Q A Y → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

private theorem eval_objective (z : Col Q A Y → ℝ) :
    ∑ j, objective j * z j = ∑ i, z (.inl i) := by
  simp [objective, Fintype.sum_sum_type]

private theorem eval_rhs (R : (Q → A) → Y → ℝ) (d : Row Q A Y → ℝ) :
    ∑ r, d r * rhs R r = price R (fun y x => d (.inr (.inl (y, x)))) := by
  simp [rhs, price, Fintype.sum_sum_type, Fintype.sum_prod_type]

private theorem primal_iff (R : (Q → A) → Y → ℝ) (z : Col Q A Y → ℝ) :
    LP.Primal matrix (rhs R) z ↔
      (∀ i v, z (.inl i) ≤ ∑ y, z (.inr (i, v, y))) ∧
      (∀ y x, ∑ i, z (.inr (i, x i, y)) ≤ R x y) ∧
      (∀ i v y, 0 ≤ z (.inr (i, v, y))) := by
  simp [LP.Primal, Sum.forall, Prod.forall, Fintype.sum_sum_type, Fintype.sum_prod_type,
    matrix, rhs, ite_mul, sum_ite_irrel, sum_neg_distrib, ← sub_eq_add_neg, sub_nonpos]

private theorem balance_iff (d : Row Q A Y → ℝ) :
    (∀ j, ∑ r, d r * matrix r j = objective j) ↔
      (∀ i, ∑ v, d (.inl (i, v)) = 1) ∧
      ∀ i v y, d (.inr (.inr (i, v, y))) =
        marginal (fun x => d (.inr (.inl (y, x)))) i v - d (.inl (i, v)) := by
  simp [Sum.forall, Prod.forall, Fintype.sum_sum_type, Fintype.sum_prod_type,
    matrix, objective, marginal, mul_ite, sum_ite_irrel, sum_neg_distrib]
  intro _
  refine forall_congr' fun i => forall_congr' fun v => forall_congr' fun y => ?_
  constructor <;> intro h <;> linarith only [h]

private def pack (f : Q → A → Y → ℝ) (c : Q → ℝ) : Col Q A Y → ℝ :=
  Sum.elim c fun p => f p.1 p.2.1 p.2.2

private theorem pack_primal {R : (Q → A) → Y → ℝ} {f : Q → A → Y → ℝ} {c : Q → ℝ}
    (h : Feasible R f c) : LP.Primal matrix (rhs R) (pack f c) :=
  (primal_iff _ _).mpr ⟨fun i v => (h.total i v).ge, fun y x => h.fits x y, h.nonneg⟩

private theorem unpack_primal {R : (Q → A) → Y → ℝ} {z : Col Q A Y → ℝ} {w : ℝ}
    (hz : LP.Primal matrix (rhs R) z) (hw : w ≤ ∑ j, objective j * z j) :
    Reaches R w := by
  obtain ⟨hl, hb, hn⟩ := (primal_iff _ _).mp hz
  obtain ⟨f, hf, _⟩ := trim (R := R) (f := fun i v y => z (.inr (i, v, y)))
    (c := fun i => z (.inl i)) hn hl (fun x y => hb y x)
  rw [eval_objective] at hw
  exact ⟨f, _, hf, hw.trans (sum_le_sum fun _ _ => le_max_left _ _)⟩

/-- The third block of weights is determined by the first two. Each weight
is the excess marginal, hence nonnegative precisely for domination. -/
private def weights (ρ : Q → A → ℝ) (μ : Y → (Q → A) → ℝ) : Row Q A Y → ℝ
  | .inl (i, v) => ρ i v
  | .inr (.inl (y, x)) => μ y x
  | .inr (.inr (i, v, y)) => marginal (μ y) i v - ρ i v

private theorem pack_dual {ρ : Q → A → ℝ} {μ : Y → (Q → A) → ℝ} (h : Covers ρ μ) :
    LP.Dual matrix objective (weights ρ μ) := by
  refine ⟨?_, (balance_iff _).mpr ⟨h.law_total, fun _ _ _ => rfl⟩⟩
  rintro (⟨i, v⟩ | ⟨y, x⟩ | ⟨i, v, y⟩)
  · exact h.law_nonneg i v
  · exact h.nonneg y x
  · exact sub_nonneg.mpr (h.dominates y i v)

private theorem unpack_dual {d : Row Q A Y → ℝ} (hd : LP.Dual matrix objective d) :
    Covers (fun i v => d (.inl (i, v))) (fun y x => d (.inr (.inl (y, x)))) := by
  obtain ⟨hl, he⟩ := (balance_iff _).mp hd.2
  refine ⟨fun _ _ => hd.1 _, hl, fun _ _ => hd.1 _, ?_⟩
  intro y i v
  exact sub_nonneg.mp ((he i v y) ▸ hd.1 (.inr (.inr (i, v, y))))

private theorem base_primal {R : (Q → A) → Y → ℝ} (hR : ∀ x y, 0 ≤ R x y) :
    ∃ z, LP.Primal matrix (rhs R) z := by
  refine ⟨fun _ => 0, (primal_iff _ _).mpr ?_⟩
  simp [hR]

/-! ### The stopping thresholds and the common optimum -/

theorem weak_duality {R : (Q → A) → Y → ℝ} {f : Q → A → Y → ℝ} {c : Q → ℝ}
    {ρ : Q → A → ℝ} {μ : Y → (Q → A) → ℝ} (hf : Feasible R f c) (h : Covers ρ μ) :
    ∑ i, c i ≤ price R μ := by
  have hw := LP.weak (pack_primal hf) (pack_dual h)
  rw [eval_objective, eval_rhs] at hw
  exact hw

/-- (7) reaches w exactly when every cover in (8) costs at least w. -/
theorem reaches_iff {R : (Q → A) → Y → ℝ} (hR : ∀ x y, 0 ≤ R x y) (w : ℝ) :
    Reaches R w ↔ ∀ (ρ : Q → A → ℝ) (μ : Y → (Q → A) → ℝ), Covers ρ μ → w ≤ price R μ := by
  constructor
  · rintro ⟨f, c, hf, hw⟩ ρ μ h
    exact hw.trans (weak_duality hf h)
  · intro h
    have bound (d : Row Q A Y → ℝ) (hd : LP.Dual matrix objective d) :
        w ≤ ∑ r, d r * rhs R r := by
      rw [eval_rhs]
      exact h _ _ (unpack_dual hd)
    obtain ⟨z, hz, hw⟩ := (Matched.coneAlt_threshold matrix (rhs R) objective w
      (base_primal hR)).mpr (fun d hn he => bound d ⟨hn, he⟩)
    exact unpack_primal hz hw

/-- A point mass on any input gives a cover, using its own marginals. -/
private theorem base_dual [Nonempty A] :
    ∃ d : Row Q A Y → ℝ, LP.Dual matrix objective d := by
  let x₀ : Q → A := fun _ => Classical.arbitrary A
  let m : (Q → A) → ℝ := fun x => if x = x₀ then 1 else 0
  have hm (x) : 0 ≤ m x := by simp [m]; split <;> simp
  have cov : Covers (marginal m) (fun _ : Y => m) := by
    refine ⟨?_, ?_, fun _ => hm, fun _ _ _ => le_rfl⟩
    · intro i v
      apply sum_nonneg
      intro x _
      split
      · exact hm x
      · exact le_rfl
    · intro i
      rw [sum_marginal]
      simp [m]
  exact ⟨_, pack_dual cov⟩

/-- Both optima are attained, even with each answer measure capped at r.
Together with weak_duality, equality certifies global optimality on both sides. -/
theorem optimum [Nonempty Q] [Nonempty A] {R : (Q → A) → Y → ℝ}
    (hR : ∀ x y, 0 ≤ R x y) :
    ∃ (f : Q → A → Y → ℝ) (c : Q → ℝ) (ρ : Q → A → ℝ) (μ : Y → (Q → A) → ℝ),
      Feasible R f c ∧ Covers ρ μ ∧
      (∀ y, 1 ≤ ∑ x, μ y x ∧ (∑ x, μ y x) ≤ (Fintype.card Q : ℝ)) ∧
      (∑ i, c i) = price R μ := by
  obtain ⟨z, d, hz, hd, he⟩ := LP.optimum (base_primal hR) base_dual
  rw [eval_rhs] at he
  obtain ⟨f, c, hf, hw⟩ := unpack_primal hz he.ge
  obtain ⟨μ, hμ, hsub, hmass⟩ := (unpack_dual hd).compress
  exact ⟨f, c, _, μ, hf, hμ, hmass, (weak_duality hf hμ).antisymm
    ((price_mono hR hsub).trans hw)⟩

/-- The threshold test remains complete with the mass cap. -/
theorem reaches_iff_bounded [Nonempty Q] {R : (Q → A) → Y → ℝ}
    (hR : ∀ x y, 0 ≤ R x y) (w : ℝ) :
    Reaches R w ↔ ∀ (ρ : Q → A → ℝ) (μ : Y → (Q → A) → ℝ), Covers ρ μ →
      (∀ y, (∑ x, μ y x) ≤ (Fintype.card Q : ℝ)) → w ≤ price R μ := by
  rw [reaches_iff hR]
  constructor
  · exact fun h ρ μ hμ _ => h ρ μ hμ
  · intro h ρ μ hμ
    obtain ⟨ν, hν, hsub, hm⟩ := hμ.compress
    exact (h ρ ν hν (fun y => (hm y).2)).trans (price_mono hR hsub)

/-- Inputwise guarantees give the same threshold. The minimizing values can
be assembled into a single input because the domain is the full product. -/
theorem reaches_iff_pointwise [Nonempty A] (R : (Q → A) → Y → ℝ) (w : ℝ) :
    Reaches R w ↔ ∃ f : Q → A → Y → ℝ, (∀ i v y, 0 ≤ f i v y) ∧
      (∀ x y, ∑ i, f i (x i) y ≤ R x y) ∧
      ∀ x : Q → A, w ≤ ∑ i, ∑ y, f i (x i) y := by
  constructor
  · rintro ⟨f, c, hf, hw⟩
    exact ⟨f, hf.nonneg, hf.fits, fun x => by simpa only [hf.total] using hw⟩
  · rintro ⟨f, hn, hb, hw⟩
    have low (i : Q) : ∃ u : A, ∀ v, ∑ y, f i u y ≤ ∑ y, f i v y := by
      obtain ⟨u, _, hu⟩ := exists_min_image univ (fun v => ∑ y, f i v y) univ_nonempty
      exact ⟨u, fun v => hu v (mem_univ _)⟩
    let x (i : Q) := Classical.choose (low i)
    obtain ⟨g, hg, _⟩ := trim (c := fun i => ∑ y, f i (x i) y)
      hn (fun i => Classical.choose_spec (low i)) hb
    exact ⟨g, _, hg, (hw x).trans (sum_le_sum fun _ _ => le_max_left _ _)⟩

/-! ### Sharpness of the answerwise mass cap

Consider a binary law. With k ones, the probability of true is k/r, except
that a singleton one gives probability zero. A ticket that sees a one must
work both on the all-ones input and on a singleton. These require opposite
answers. Meanwhile any cover satisfies r ≤ mass(true) + r * price.
-/

namespace Sharp

private def count (x : Q → Bool) (y : Bool) : ℝ :=
  ∑ i, if x i = y then 1 else 0

private theorem count_add (x : Q → Bool) :
    count x true + count x false = (Fintype.card Q : ℝ) := by
  unfold count
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : Q, (1 : ℝ) := by
      apply sum_congr rfl
      intro i _
      cases x i <;> simp
    _ = _ := by simp

private theorem count_nonneg (x : Q → Bool) (y : Bool) : 0 ≤ count x y := by
  apply sum_nonneg
  intro i _
  split <;> simp

private def prob (x : Q → Bool) : ℝ :=
  if count x true ≤ 1 then 0 else count x true / (Fintype.card Q : ℝ)

private def law (x : Q → Bool) (y : Bool) : ℝ := if y then prob x else 1 - prob x

private theorem law_nonneg (hr : (1 : ℝ) < Fintype.card Q) (x : Q → Bool) (y : Bool) :
    0 ≤ law x y := by
  have h : (0 : ℝ) < Fintype.card Q := zero_lt_one.trans hr
  have hb : count x true ≤ (Fintype.card Q : ℝ) := by
    rw [← count_add x]
    exact le_add_of_nonneg_right (count_nonneg _ _)
  cases y
  · change 0 ≤ 1 - prob x
    apply sub_nonneg.mpr
    unfold prob
    split
    · exact zero_le_one
    · exact (div_le_iff h).mpr (by simpa using hb)
  · change 0 ≤ prob x
    unfold prob
    split
    · exact le_rfl
    · exact div_nonneg (count_nonneg _ _) h.le

private theorem blocked (hr : (1 : ℝ) < Fintype.card Q) {f : Q → Bool → Bool → ℝ}
    {c : Q → ℝ} (hf : Feasible law f c) : ∑ i, c i ≤ 0 := by
  have h (i : Q) (x : Q → Bool) (y : Bool) : f i (x i) y ≤ law x y :=
    (single_le_sum (f := fun j => f j (x j) y) (fun j _ => hf.nonneg j _ _) (mem_univ i)).trans
      (hf.fits x y)
  apply sum_nonpos
  intro i _
  let e : Q → Bool := fun j => if j = i then true else false
  have he : count e true = 1 := by simp [count, e]
  have ha : count (fun _ : Q => true) true = (Fintype.card Q : ℝ) := by simp [count]
  have ht : f i true true ≤ 0 := by
    have u := h i e true
    have hi : e i = true := by simp [e]
    simpa [law, prob, he, hi] using u
  have hf' : f i true false ≤ 0 := by
    have pos := zero_lt_one.trans hr
    simpa [law, prob, ha, not_le.mpr hr, div_self pos.ne'] using h i (fun _ => true) false
  rw [← hf.total i true, Fintype.sum_bool]
  exact add_nonpos ht hf'

private theorem counts {ρ : Q → Bool → ℝ} {μ : Bool → (Q → Bool) → ℝ}
    (h : Covers ρ μ) (y : Bool) :
    ∑ i, ρ i y ≤ ∑ x, μ y x * count x y := by
  calc
    _ ≤ ∑ i, marginal (μ y) i y := sum_le_sum fun i _ => h.dominates y i y
    _ = _ := by
      unfold marginal count
      rw [sum_comm]
      simp only [mul_sum, mul_ite, mul_one, mul_zero]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro i _
      by_cases hi : x i = y <;> simp [hi]

private theorem tradeoff (hr : (1 : ℝ) < Fintype.card Q)
    {ρ : Q → Bool → ℝ} {μ : Bool → (Q → Bool) → ℝ} (h : Covers ρ μ) :
    (Fintype.card Q : ℝ) ≤ (∑ x, μ true x) + (Fintype.card Q : ℝ) * price law μ := by
  let r := (Fintype.card Q : ℝ)
  have pos : 0 < r := zero_lt_one.trans hr
  have pair (x : Q → Bool) :
      count x true ≤ 1 + r * law x true ∧ count x false ≤ r * law x false := by
    change count x true ≤ 1 + r * prob x ∧ count x false ≤ r * (1 - prob x)
    have eq : count x true + count x false = r := count_add x
    rw [mul_sub, mul_one]
    by_cases low : count x true ≤ 1
    · rw [prob, if_pos low, mul_zero]
      constructor <;> linarith only [low, eq, count_nonneg x true]
    · have he : r * prob x = count x true := by
        rw [prob, if_neg low]
        exact mul_div_cancel₀ _ pos.ne'
      rw [he]
      constructor <;> linarith only [eq]
  have norm (i : Q) : ρ i true + ρ i false = 1 := by
    simpa only [Fintype.sum_bool] using h.law_total i
  calc
    (Fintype.card Q : ℝ) = (∑ i, ρ i true) + ∑ i, ρ i false := by
      rw [← sum_add_distrib]
      simp [norm]
    _ ≤ (∑ x, μ true x * count x true) + ∑ x, μ false x * count x false :=
      add_le_add (counts h true) (counts h false)
    _ ≤ (∑ x, μ true x * (1 + r * law x true)) + ∑ x, μ false x * (r * law x false) :=
      add_le_add
        (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pair x).1 (h.nonneg _ _))
        (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pair x).2 (h.nonneg _ _))
    _ = _ := by
      rw [price, Fintype.sum_bool]
      simp only [r, mul_add, mul_one, sum_add_distrib, mul_sum, mul_left_comm, add_assoc]

/-- Sharp even for two answers with normalized laws. For any r > 1 there
is a zero-price cover, but every cover with true mass one costs at least
1 - 1/r. In particular an optimal cover needs true mass at least r. -/
theorem cap_sharp (Q : Type) [Fintype Q] [DecidableEq Q] (hr : 1 < Fintype.card Q) :
    ∃ P : (Q → Bool) → Bool → ℝ, (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1) ∧
      (∃ (ρ : Q → Bool → ℝ) (μ : Bool → (Q → Bool) → ℝ), Covers ρ μ ∧
        price P μ = 0 ∧ (∑ x, μ true x) = (Fintype.card Q : ℝ)) ∧
      ∀ (ρ : Q → Bool → ℝ) (μ : Bool → (Q → Bool) → ℝ), Covers ρ μ →
        (Fintype.card Q : ℝ) ≤ (∑ x, μ true x) + (Fintype.card Q : ℝ) * price P μ ∧
        (price P μ = 0 → (Fintype.card Q : ℝ) ≤ ∑ x, μ true x) ∧
        ((∑ x, μ true x) = 1 → 1 - 1 / (Fintype.card Q : ℝ) ≤ price P μ) := by
  letI : Nonempty Q := Fintype.card_pos_iff.mp (Nat.zero_lt_one.trans hr)
  have hr' : (1 : ℝ) < Fintype.card Q := by exact_mod_cast hr
  refine ⟨law, law_nonneg hr', ?_, ?_, ?_⟩
  · intro x
    simp [Fintype.sum_bool, law]
  · obtain ⟨f, c, ρ, μ, hf, h, hm, he⟩ := optimum (law_nonneg hr')
    have zero : price law μ = 0 := by
      refine le_antisymm (he.ge.trans (blocked hr' hf)) ?_
      exact sum_nonneg fun y _ => sum_nonneg fun x _ =>
        mul_nonneg (h.nonneg y x) (law_nonneg hr' x y)
    have lower := tradeoff hr' h
    rw [zero, mul_zero, add_zero] at lower
    exact ⟨ρ, μ, h, zero, (hm true).2.antisymm lower⟩
  · intro ρ μ h
    have ht := tradeoff hr' h
    refine ⟨ht, fun he => by simpa only [he, mul_zero, add_zero] using ht, ?_⟩
    intro hm
    rw [hm] at ht
    have pos := zero_lt_one.trans hr'
    apply (mul_le_mul_left pos).mp
    rw [mul_sub, mul_one, mul_div_cancel₀ _ pos.ne']
    linarith only [ht]

end Sharp

#print axioms trim
#print axioms sum_marginal
#print axioms marginal_mono
#print axioms Covers.one_le
#print axioms Covers.compress
#print axioms price_mono
#print axioms LP.weak
#print axioms LP.optimum
#print axioms weak_duality
#print axioms reaches_iff
#print axioms optimum
#print axioms reaches_iff_bounded
#print axioms reaches_iff_pointwise
#print axioms Sharp.cap_sharp

end PrivateRead.MarginalCover
