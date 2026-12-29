import MakeFrame
import FrameUpper
import FrameLower
import AfterPrice
import ReserveCurve
import ZeroTape

/-! All possible triples of immediate mass, second-read price and second-read
price after exhausting immediate answers. The same table realizes every
point of the lower envelope, including both endpoints. -/

open Finset SquareFlow
namespace Matched

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
variable [Nonempty I] [Nonempty J] [Nonempty Y]
variable {P : I → J → Y → ℝ} {h t u : ℝ}

def FeasibleTriple (k h t u : ℝ) : Prop :=
  0 ≤ h ∧ h ≤ 1 ∧ 0 ≤ t ∧ t ≤ u ∧ u ≤ 1-h ∧ u ≤ t+h ∧ u ≤ (k+1)*t

structure HasTriple (P : I → J → Y → ℝ) (h t u : ℝ) : Prop where
  nonneg : ∀ i j y, 0 ≤ P i j y
  norm : ∀ i j, ∑ y, P i j y = 1
  immediate : ∃ g, FloorLaw P g ∧ (∑ y, g y) = h
  price : Price P t
  exhausted : Frontier P h u

theorem HasTriple.feasible (H : HasTriple P h t u) :
    FeasibleTriple (Fintype.card Y) h t u := by
  obtain ⟨g,hg,rfl⟩ := H.immediate
  have ht := Price.after_zero H.nonneg H.norm H.price
  have hu := (floor_after_iff_frontier hg u).mpr H.exhausted
  obtain ⟨htu,hut⟩ := ht.massBounds hu hg.1
  simp only [Pi.zero_apply, sum_const_zero, sub_zero] at hut
  exact ⟨sum_nonneg (fun y _ => hg.1 y), hg.total_le_one H.norm,
    H.price.never_negative H.nonneg H.norm, htu,
    (AfterPrice.bounds hu H.norm).2, hut, hu.le_factor H.price⟩

theorem HasTriple.expected (H : HasTriple P h t u) :
    IsLeast {c : ℝ | ∃ d : Draw (Tree I J Y),
      Returns P d ∧ worstInput (expectedReads d) = c} (1-h+u) := by
  obtain ⟨g,hg,rfl⟩ := H.immediate
  exact floor_optimal H.norm hg ((floor_after_iff_frontier hg u).mpr H.exhausted)

theorem HasTriple.envelope (H : HasTriple P h t u) (hh : 0 < h)
    {b x : ℝ} (hx : Frontier P b x) :
    max t (u-h+b) ≤ x ∧ x ≤ t + (u-t)*b/h := by
  obtain ⟨g,hg,rfl⟩ := H.immediate
  exact Frontier.envelope hg hh (Price.after_zero H.nonneg H.norm H.price)
    ((floor_after_iff_frontier hg u).mpr H.exhausted) hx

/-- A single table works for all b, on one address value per answer and
one additional value. Strict positivity follows whenever h is positive. -/
theorem realize_triple (Y : Type) [Fintype Y] [Nonempty Y]
    (hk : 2 ≤ Fintype.card Y) (H : FeasibleTriple (Fintype.card Y) h t u) :
    ∃ P : Option Y → Option Y → Y → ℝ, HasTriple P h t u ∧
      (0 < h → ∀ i j y, 0 < P i j y) ∧
      ∀ b, 0 ≤ b → b ≤ h → Frontier P b (max t (u-h+b)) := by
  obtain ⟨hh, _, _, htu, hu, hut, hkt⟩ := H
  obtain ⟨v,B,D,a,hf⟩ := MakeFrame.exists_frame Y hk
  let Q := arranged v B D h t u
  obtain ⟨hp,hr,hg⟩ := MakeFrame.arranged_law hf hh htu hu hkt
  have allb (b : ℝ) (hb : 0 ≤ b) (hbh : b ≤ h) :
      Frontier Q b (max t (u-h+b)) := by
    intro x
    constructor
    · rintro ⟨A,rfl,hx⟩
      exact max_le_iff.mpr (hf.reserve_lower hx)
    · intro hx
      exact ⟨_, MakeFrame.floor_mass Y b, hf.reserve_upper htu hu hkt hb hbh hx⟩
  have hz := allb 0 le_rfl hh
  rw [add_zero,max_eq_left (sub_le_iff_le_add.mpr hut)] at hz
  have he := allb h hh le_rfl
  rw [sub_add_cancel, max_eq_right htu] at he
  obtain ⟨w,_,_,_,hw,_⟩ := two_addresses hp hr
  have hw' : After Q 0 w := Price.after_zero hp hr hw
  have hwz := hw'.unique (frontier_zero_iff_after.mp hz)
  refine ⟨Q, ⟨hp,hr,⟨_,hg,MakeFrame.floor_mass Y h⟩,?_,he⟩,
    fun hpos => MakeFrame.arranged_pos hf hpos htu hu hkt,allb⟩
  exact hwz ▸ hw

theorem triple_iff (Y : Type) [Fintype Y] [Nonempty Y] (hk : 2 ≤ Fintype.card Y) :
    (∃ P : Option Y → Option Y → Y → ℝ, HasTriple P h t u) ↔
      FeasibleTriple (Fintype.card Y) h t u := by
  constructor
  · rintro ⟨_,H⟩
    exact H.feasible
  · intro H
    obtain ⟨P,hP,_⟩ := realize_triple Y hk H
    exact ⟨P,hP⟩

end Matched
