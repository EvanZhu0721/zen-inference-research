import MarginalCover
import TailThinning

/-!
From an allocation in (8) to a finite private draw of adaptive trees.
The ticket and both tables of replies are drawn before any query.
A test of the actual set of coordinates read and the answer recovers
the three contributions, even when a ticket has mass zero.
-/

open Finset
open SquareFlow (Law Draw hit sum_hit)

noncomputable section
namespace PrivateRead.PackStop

open TailThinning (base full full_run)

variable {I Q A Y : Type} [Fintype Y]

/-- Pre-draw all replies. The identity is weighted by the incoming mass,
so the choice of fallback on an unreachable row has no observable effect. -/
theorem weighted_table [Fintype I] [Nonempty Y]
    (w : I → Y → ℝ) (m : I → ℝ) (hw : ∀ i y, 0 ≤ w i y)
    (hm : ∀ i, ∑ y, w i y = m i) :
    ∃ G : Draw (I → Y), ∀ i (V : Y → ℝ),
      m i * G.mean (fun g => V (g i)) = ∑ y, w i y * V y := by
  let K := fun i => Law.condition (w i) (hw i) (m i) (hm i)
    (Law.point (Classical.arbitrary Y))
  obtain ⟨G, hG⟩ := Draw.table (fun i => Draw.sample (K i))
  refine ⟨G, ?_⟩
  intro i V
  rw [hG i V]
  change m i * (∑ y, (K i).prob y * V y) = _
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have h : m i * (K i).prob y = w i y := Law.condition_apply ..
  rw [← mul_assoc, h]

variable [Fintype Q]

/-- Root tickets encode a blind answer, an address, or a full scan (none). -/
private theorem tickets (a : Y → ℝ) (c : Q → ℝ)
    (ha : ∀ y, 0 ≤ a y) (hc : ∀ i, 0 ≤ c i)
    (hr : 0 ≤ 1 - (∑ y, a y) - ∑ i, c i) :
    ∃ B : Draw (Option (Y ⊕ Q)), ∀ V : Option (Y ⊕ Q) → ℝ,
      B.mean V = (∑ y, a y * V (some (.inl y))) + (∑ i, c i * V (some (.inr i))) +
        (1 - (∑ y, a y) - ∑ i, c i) * V none := by
  let r := 1 - (∑ y, a y) - ∑ i, c i
  let L : Law (Option (Y ⊕ Q)) := {
    prob := fun t => Option.elim t r (Sum.elim a c)
    nonneg := by
      rintro (_ | (y | i))
      · exact hr
      · exact ha y
      · exact hc i
    mass := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      change r + ((∑ y, a y) + ∑ i, c i) = 1
      dsimp only [r]
      ring }
  refine ⟨Draw.sample L, fun V => ?_⟩
  change (∑ t, L.prob t * V t) = _
  rw [Fintype.sum_option, Fintype.sum_sum_type, add_comm]
  rfl

variable [DecidableEq Q]
variable {P : (Q → A) → Y → ℝ} {a : Y → ℝ} {f : Q → A → Y → ℝ} {c : Q → ℝ}

/-- The part of each entry assigned to the full scan. -/
def residual (P : (Q → A) → Y → ℝ) (a : Y → ℝ) (f : Q → A → Y → ℝ)
    (x : Q → A) (y : Y) : ℝ :=
  P x y - a y - ∑ i, f i (x i) y

/-- The total paid on the scan ticket is independent of the input. -/
theorem residual_total (hP : ∀ x, ∑ y, P x y = 1)
    (hf : MarginalCover.Feasible (fun x y => P x y - a y) f c) (x : Q → A) :
    ∑ y, residual P a f x y = 1 - (∑ y, a y) - ∑ i, c i := by
  simp only [residual, sum_sub_distrib, hP]
  rw [sum_comm (s := (univ : Finset Y)) (t := (univ : Finset Q))]
  simp only [hf.total]

variable [Nonempty A]

/-- Decode a deterministic tree. There is no input argument here. -/
private def decode : Option (Y ⊕ Q) → ((Q × A → Y) × ((Q → A) → Y)) → Tree Q A Y
  | some (.inl y), _ => .stop y
  | some (.inr i), t => .ask i (fun v => .stop (t.1 (i, v)))
  | none, t => full t.2

variable [Fintype A] [Nonempty Y]

/-- The joint law of the read set and answer. The same draw works for every
input and every test. Overlap of the sets when Q is small causes no problem. -/
theorem compile_joint (hP : ∀ x, ∑ y, P x y = 1) (ha : ∀ y, 0 ≤ a y)
    (hf : MarginalCover.Feasible (fun x y => P x y - a y) f c) :
    ∃ D : Draw (Tree Q A Y), ∀ x (F : Finset Q → Y → ℝ),
      D.mean (fun T => F (T.seen x) (T.answer x)) =
        (∑ y, a y * F ∅ y) + (∑ i, ∑ y, f i (x i) y * F {i} y) +
        ∑ y, residual P a f x y * F univ y := by
  have hc (i : Q) : 0 ≤ c i := by
    rw [← hf.total i (Classical.arbitrary A)]
    exact sum_nonneg fun y _ => hf.nonneg _ _ y
  have hr (x : Q → A) (y : Y) : 0 ≤ residual P a f x y :=
    sub_nonneg.mpr (hf.fits x y)
  have ht : 0 ≤ 1 - (∑ y, a y) - ∑ i, c i := by
    rw [← residual_total hP hf (base Q A)]
    exact sum_nonneg fun y _ => hr _ y
  obtain ⟨B, hB⟩ := tickets a c ha hc ht
  obtain ⟨G, hG⟩ := weighted_table (fun p : Q × A => f p.1 p.2) (fun p => c p.1)
    (fun p => hf.nonneg p.1 p.2) (fun p => hf.total p.1 p.2)
  obtain ⟨H, hH⟩ := weighted_table (residual P a f)
    (fun _ => 1 - (∑ y, a y) - ∑ i, c i) hr (residual_total hP hf)
  refine ⟨B.pair (G.pair H Prod.mk) decode, ?_⟩
  intro x F
  rw [Draw.mean_pair, hB]
  have hs (g : (Q → A) → Y) : (full g).seen x = univ := (full_run g x).2
  have hy (g : (Q → A) → Y) : (full g).answer x = g x := (full_run g x).1
  simp only [Draw.mean_pair, decode, Tree.seen, Tree.answer, hs, hy, Draw.mean_const]
  refine congrArg₂ (· + ·) (congrArg (_ + ·) ?_) (hH x (F univ))
  exact sum_congr rfl fun i _ => hG (i, x i) (F {i})

/-- The constructive direction of (8). Nonnegativity of P is explicit for
the probability-table interface. It also follows from ha and feasibility.
At least two addresses make the full scan cross the second-read threshold. -/
theorem compile (hQ : 1 < Fintype.card Q) (_hp : ∀ x y, 0 ≤ P x y)
    (hP : ∀ x, ∑ y, P x y = 1) (ha : ∀ y, 0 ≤ a y)
    (hf : MarginalCover.Feasible (fun x y => P x y - a y) f c) :
    ∃ D : Draw (Tree Q A Y), Exact P D ∧ (∀ y, now D y = a y) ∧
      immediate D = ∑ y, a y ∧
      ∀ x, tail D 1 x = 1 - (∑ y, a y) - ∑ i, c i := by
  obtain ⟨D, hD⟩ := compile_joint hP ha hf
  have hnow (y : Y) : now D y = a y := by
    let x := base Q A
    have h := hD x (fun S z => if S.card = 0 then hit y z else 0)
    have he : (fun T : Tree Q A Y =>
        if (T.seen x).card = 0 then hit y (T.answer x) else 0) = Tree.root y :=
      funext (TailThinning.root_test x y)
    rw [he] at h
    have hn : Fintype.card Q ≠ 0 := (Nat.zero_lt_of_lt hQ).ne'
    simpa [now, hn, sum_hit] using h
  refine ⟨D, ?_, hnow, ?_, ?_⟩
  · intro x y
    have h := hD x (fun _ z => hit y z)
    simp only [sum_hit] at h
    rw [h, residual]
    ring
  · rw [← TailThinning.sum_now]
    exact sum_congr rfl fun y _ => hnow y
  · intro x
    have h := hD x (fun S _ => if 1 < S.card then 1 else 0)
    simpa [tail, Tree.reads, hQ, residual_total hP hf x] using h

/-- With at most one address, zero allocation leaves one unit for a scan,
yet even a full scan cannot reach a second distinct address. -/
theorem small_card_obstruction (hQ : Fintype.card Q ≤ 1) (hp : ∀ x y, 0 ≤ P x y) :
    ∃ (a : Y → ℝ) (f : Q → A → Y → ℝ) (c : Q → ℝ),
      (∀ y, 0 ≤ a y) ∧ MarginalCover.Feasible (fun x y => P x y - a y) f c ∧
      ∀ (D : Draw (Tree Q A Y)) (x : Q → A),
        tail D 1 x < 1 - (∑ y, a y) - ∑ i, c i := by
  refine ⟨fun _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
  · exact ⟨fun _ _ _ => le_rfl, by simp, by simpa using hp⟩
  · intro D x
    have he (T : Tree Q A Y) : ¬ 1 < T.reads x :=
      not_lt.mpr ((card_le_univ (T.seen x)).trans hQ)
    simp [tail, he, Draw.mean_const]

#print axioms weighted_table
#print axioms tickets
#print axioms residual_total
#print axioms compile_joint
#print axioms compile
#print axioms small_card_obstruction

end PrivateRead.PackStop
