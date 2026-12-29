import Frame

/-!
The family in (5) of zero-read.md on a finite alphabet. The extra address
is `none`. The letter `a` is the distinguished answer, not the scalar 1/(k+1).
-/

noncomputable section
open Finset
open scoped Classical

namespace Matched.MakeFrame

variable {Y : Type}

/-- Unit mass at the specified answer. -/
def point (i y : Y) : ℝ := if y = i then 1 else 0

def shift (f : Y → Y) : Option Y → Y → ℝ
  | none => fun _ => 0
  | some i => fun y => point (f i) y - point i y

def rowKernel (f : Y → Y) (a : Y) : Option Y → Y → ℝ
  | none => point a
  | some i => point (f i)

/-- Only the off-diagonal cells with two ordinary indices consult `other`. -/
def pairKernel (f : Y → Y) (a : Y) (other : Y → Y → Y) :
    Option Y → Option Y → Y → ℝ
  | none, none => point a
  | none, some i | some i, none => point (f i)
  | some i, some j => point (if i = j then i else other i j)

private theorem point_nonneg (i y : Y) : 0 ≤ point i y := by
  unfold point
  split <;> simp

private theorem point_sum [Fintype Y] (i : Y) : ∑ y, point i y = 1 := by
  simp [point]

private theorem shift_debt {f : Y → Y} (hf : ∀ i, f i ≠ i) (y : Y) :
    shift f (some y) y = -1 := by
  simp [shift, point, (hf y).symm]

private theorem shift_away (f : Y → Y) {i : Option Y} {y : Y} (hi : i ≠ some y) :
    0 ≤ shift f i y := by
  cases i with
  | none => exact le_rfl
  | some i =>
    have h : y ≠ i := fun e => hi (congrArg some e.symm)
    change 0 ≤ point (f i) y - point i y
    rw [show point i y = 0 from if_neg h, sub_zero]
    exact point_nonneg _ _

variable [Fintype Y]

/-- A fixed-point-free map suffices. The proof uses no cyclic order or injectivity. -/
theorem build (f : Y → Y) (hf : ∀ i, f i ≠ i) (a : Y) (other : Y → Y → Y) :
    Frame (shift f) (rowKernel f a) (pairKernel f a other) a := by
  have debit (i : Option Y) (y : Y) : -1 ≤ shift f i y := by
    by_cases hi : i = some y
    · rw [hi, shift_debt hf]
    · exact le_trans (by simp) (shift_away f hi)
  have dpos (i j : Option Y) (y : Y) : 0 ≤ pairKernel f a other i j y := by
    cases i <;> cases j <;> exact point_nonneg _ _
  refine {
    vsum := ?_
    bpos := ?_
    bsum := ?_
    dpos := dpos
    dsum := ?_
    debit := debit
    repair := ?_
    origin := fun _ => rfl
    debt := shift_debt hf
    row := ?_
    left := ?_
    right := ?_
    top := ?_
    bottom := ?_ }
  · intro i
    cases i <;> simp [shift, sum_sub_distrib, point_sum]
  · intro i y
    cases i <;> exact point_nonneg _ _
  · intro i
    cases i <;> exact point_sum _
  · intro i j
    cases i <;> cases j <;> exact point_sum _
  · intro i j y
    -- Two debits can coincide only at the diagonal cell that restores one unit.
    by_cases hi : i = some y
    · by_cases hj : j = some y
      · rw [hi, hj, shift_debt hf]
        simp [pairKernel, point]
      · linarith only [debit i y, shift_away f hj, dpos i j y]
    · linarith only [shift_away f hi, debit j y, dpos i j y]
  · intro y
    exact if_neg (hf y).symm
  · intro y
    exact if_neg (hf y).symm
  · intro y
    exact if_neg (hf y).symm
  · intro y hy
    exact if_neg hy
  · intro y hy
    simp [pairKernel, point, hy]

theorem exists_frame (Y : Type) [Fintype Y] (hk : 2 ≤ Fintype.card Y) :
    ∃ (v B : Option Y → Y → ℝ) (D : Option Y → Option Y → Y → ℝ) (a : Y),
      Frame v B D a := by
  letI : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp hk
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  let f : Y → Y := fun i => if i = a then b else a
  have hf (i : Y) : f i ≠ i := by
    by_cases hi : i = a
    · simp [f, hi, hab.symm]
    · simp [f, hi, Ne.symm hi]
  exact ⟨_, _, _, a, build f hf a (fun _ _ => a)⟩

variable {v B : Option Y → Y → ℝ} {D : Option Y → Option Y → Y → ℝ} {a : Y}

/-- Sharpness of the alphabet size condition, for every frame. -/
theorem two_le_card (F : Frame v B D a) : 2 ≤ Fintype.card Y := by
  change 1 < Fintype.card Y
  by_contra h
  have he := Fintype.card_le_one_iff.mp (le_of_not_gt h)
  have hz (y : Y) : B (some a) y = 0 := by rw [he y a, F.row]
  have hb := F.bsum (some a)
  simp [hz] at hb

private theorem card_pos (a : Y) : 0 < (Fintype.card Y : ℝ) := by
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)

/-- The signed terms have zero total. No feasibility constraints are needed. -/
theorem arranged_sum (F : Frame v B D a) (h t u : ℝ) (i j : Option Y) :
    ∑ y, arranged v B D h t u i j y = 1 := by
  have hk := (card_pos a).ne'
  simp only [arranged, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    F.bsum, F.dsum, F.vsum, add_zero, mul_one]
  rw [mul_div_cancel₀ _ hk, div_mul_cancel₀ _ hk]
  ring

private theorem pair_le_one (F : Frame v B D a) (i j : Option Y) (y : Y) :
    D i j y ≤ 1 := by
  rw [← F.dsum i j]
  exact single_le_sum (fun z _ => F.dpos i j z) (mem_univ y)

/-- Repair and normalization force all positive diagonal entries, even for an
abstract frame where only the distinguished diagonal is constrained explicitly. -/
theorem pair_diagonal (F : Frame v B D a) (y : Y) :
    D (some y) (some y) y = 1 := by
  have hr := F.repair (some y) (some y) y
  rw [F.debt] at hr
  exact le_antisymm (pair_le_one F _ _ _) (by linarith only [hr])

theorem arranged_edge (F : Frame v B D a) (h t u : ℝ) (y : Y) :
    arranged v B D h t u (some y) none y = h / Fintype.card Y := by
  simp [arranged, F.row, F.debt, F.origin, F.right]

theorem arranged_diagonal (F : Frame v B D a) (h t u : ℝ) (y : Y) :
    arranged v B D h t u (some y) (some y) y =
      h / Fintype.card Y + (t - (u-t) / Fintype.card Y) := by
  rw [arranged, F.row, F.debt, pair_diagonal F]
  ring

variable {h t u : ℝ}

/-- Exact coordinate minimum, including outside the cap in (1). The only
possible loss below h/k is a shortfall of diagonal compensation. -/
theorem arranged_minimum (F : Frame v B D a) (htu : t ≤ u) (hu : u ≤ 1 - h) (y : Y) :
    IsLeast (Set.range fun p : Option Y × Option Y => arranged v B D h t u p.1 p.2 y)
      (h / Fintype.card Y + min 0 (t - (u-t) / Fintype.card Y)) := by
  let q : ℝ := (u-t) / Fintype.card Y
  constructor
  · rcases le_total 0 (t - q) with hq | hq
    · rw [min_eq_left hq, add_zero]
      exact ⟨(some y, none), arranged_edge F h t u y⟩
    · rw [min_eq_right hq]
      exact ⟨(some y, some y), arranged_diagonal F h t u y⟩
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr htu) (card_pos a).le
    have hc : min 0 (t - q) ≤ (t - q) * D i j y := calc
      _ = min 0 (t - q) * 1 := (mul_one _).symm
      _ ≤ min 0 (t - q) * D i j y :=
        mul_le_mul_of_nonpos_left (pair_le_one F i j y) (min_le_left _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) (F.dpos i j y)
    change h / Fintype.card Y + min 0 (t - q) ≤
      h / Fintype.card Y + (1-h-u) * B i y + q * (1 + v i y + v j y) + t * D i j y
    linarith only [hc, mul_nonneg hq (F.repair i j y),
      mul_nonneg (sub_nonneg.mpr hu) (F.bpos i y)]

/-- Under the two sign conditions on the row and signed components, the cap
in (1) is necessary and sufficient for a nonnegative floor of exactly h/k. -/
theorem arranged_floor_iff (F : Frame v B D a) (htu : t ≤ u) (hu : u ≤ 1 - h) :
    FloorLaw (arranged v B D h t u) (fun _ => h / Fintype.card Y) ↔
      0 ≤ h ∧ u ≤ ((Fintype.card Y : ℝ) + 1) * t := by
  have hk := card_pos a
  have cap : u ≤ ((Fintype.card Y : ℝ) + 1) * t ↔ (u-t) / Fintype.card Y ≤ t := by
    rw [div_le_iff hk]
    constructor <;> intro h' <;> linarith only [h']
  rw [cap]
  constructor
  · intro H
    have hh := (le_div_iff hk).mp (H.1 a)
    rw [zero_mul] at hh
    have hd := H.2.1 (some a) (some a) a
    rw [arranged_diagonal F] at hd
    exact ⟨hh, by linarith only [hd]⟩
  · rintro ⟨hh, hq⟩
    refine ⟨fun _ => div_nonneg hh hk.le, ?_,
      fun y => ⟨some y, none, (arranged_edge F h t u y).symm⟩⟩
    intro i j y
    have hm := arranged_minimum F htu hu y
    rw [min_eq_left (sub_nonneg.mpr hq), add_zero] at hm
    exact hm.2 ⟨(i, j), rfl⟩

/-- Simultaneous guarantees for any frame. Only four inequalities are needed. -/
theorem arranged_law (F : Frame v B D a) (hh : 0 ≤ h) (htu : t ≤ u)
    (hu : u ≤ 1 - h) (hcap : u ≤ ((Fintype.card Y : ℝ) + 1) * t) :
    (∀ i j y, 0 ≤ arranged v B D h t u i j y) ∧
    (∀ i j, ∑ y, arranged v B D h t u i j y = 1) ∧
    FloorLaw (arranged v B D h t u) (fun _ => h / Fintype.card Y) := by
  have H := (arranged_floor_iff F htu hu).mpr ⟨hh, hcap⟩
  exact ⟨fun i j y => (H.1 y).trans (H.2.1 i j y), arranged_sum F h t u, H⟩

theorem arranged_pos (F : Frame v B D a) (hh : 0 < h) (htu : t ≤ u)
    (hu : u ≤ 1 - h) (hcap : u ≤ ((Fintype.card Y : ℝ) + 1) * t)
    (i j : Option Y) (y : Y) : 0 < arranged v B D h t u i j y := by
  have H := (arranged_floor_iff F htu hu).mpr ⟨hh.le, hcap⟩
  exact (div_pos hh (card_pos a)).trans_le (H.2.1 i j y)

/-- Choose the frame once, before choosing any feasible triple in (1). -/
theorem exists_law (Y : Type) [Fintype Y] (hk : 2 ≤ Fintype.card Y) :
    ∃ (v B : Option Y → Y → ℝ) (D : Option Y → Option Y → Y → ℝ) (a : Y),
      Frame v B D a ∧ ∀ h t u : ℝ,
        0 ≤ h → h ≤ 1 → 0 ≤ t → t ≤ u →
        u ≤ min (1-h) (min (t+h) (((Fintype.card Y : ℝ) + 1) * t)) →
        (∀ i j y, 0 ≤ arranged v B D h t u i j y) ∧
        (∀ i j, ∑ y, arranged v B D h t u i j y = 1) ∧
        FloorLaw (arranged v B D h t u) (fun _ => h / Fintype.card Y) := by
  obtain ⟨v, B, D, a, F⟩ := exists_frame Y hk
  refine ⟨v, B, D, a, F, ?_⟩
  intro h t u hh _ _ htu hbound
  obtain ⟨hu, hrest⟩ := le_min_iff.mp hbound
  exact arranged_law F hh htu hu (le_min_iff.mp hrest).2

/-- Summing the uniform floor recovers the prescribed immediate mass. -/
theorem floor_mass (Y : Type) [Fintype Y] [Nonempty Y] (h : ℝ) :
    ∑ _y : Y, h / (Fintype.card Y : ℝ) = h := by
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'

/-! Agreement with the unexpanded mixture in (5). -/

/-- The repair term turns the signed array A into a probability kernel S. -/
theorem repaired_stochastic (F : Frame v B D a) :
    let c := 1 / ((Fintype.card Y : ℝ) + 1)
    let S := fun i j y => c * (1 + v i y + v j y) + c * D i j y
    (∀ i j y, 0 ≤ S i j y) ∧ (∀ i j, ∑ y, S i j y = 1) := by
  intro c S
  have hk := add_pos (card_pos a) zero_lt_one
  constructor
  · intro i j y
    dsimp only [S]
    rw [← mul_add]
    exact mul_nonneg (one_div_pos.mpr hk).le (F.repair i j y)
  · intro i j
    simp only [S, ← mul_add, ← mul_sum, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, F.vsum, F.dsum, add_zero, mul_one]
    exact div_mul_cancel₀ 1 hk.ne'

private theorem coefficients {k : ℝ} (hk : 0 < k) (t u : ℝ) :
    let c := 1 / (k + 1)
    let x := (u-t) / (k*c)
    x*c = (u-t)/k ∧ x = u-t + (u-t)/k := by
  intro c x
  have hc : 0 < c := one_div_pos.mpr (add_pos hk zero_lt_one)
  constructor
  · dsimp only [x]
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hc.ne']
  · dsimp only [x, c]
    rw [div_mul_eq_div_div, div_div_eq_mul_div, div_one, mul_add, mul_one,
      div_mul_cancel₀ _ hk.ne']

/-- The bounds on the mixture weight have exactly the same cap. -/
theorem weight_bounds {k : ℝ} (hk : 0 < k) (t u : ℝ) :
    let c := 1 / (k + 1)
    let x := (u-t) / (k*c)
    0 ≤ x ∧ x ≤ u ↔ t ≤ u ∧ u ≤ (k + 1) * t := by
  intro c x
  have hc : 0 < c := one_div_pos.mpr (add_pos hk zero_lt_one)
  have h₁ : 0 ≤ x ↔ t ≤ u := by
    dsimp only [x]
    rw [le_div_iff (mul_pos hk hc), zero_mul, sub_nonneg]
  have h₂ : x ≤ u ↔ u ≤ (k + 1) * t := by
    have hx : x = u-t + (u-t)/k := (coefficients hk t u).2
    rw [hx, ← le_sub_iff_add_le', div_le_iff hk]
    constructor <;> intro H <;> linarith only [H]
  rw [h₁, h₂]

/-- Pointwise equality to (5) before any constraints on the parameters. -/
theorem arranged_eq_five (v B : Option Y → Y → ℝ) (D : Option Y → Option Y → Y → ℝ)
    (h t u : ℝ) (i j : Option Y) (y : Y) :
    let k : ℝ := Fintype.card Y
    let c := 1 / (k + 1)
    let A := c * (1 + v i y + v j y)
    let S := A + c * D i j y
    let x := (u-t) / (k*c)
    let w := 1-h-u
    arranged v B D h t u i j y = h/k + w * B i y + x * S + (u-x) * D i j y := by
  intro k c A S x w
  obtain ⟨hxc, hx⟩ := coefficients (card_pos y) t u
  change x = u-t + (u-t)/k at hx
  dsimp only [S, A, w, arranged]
  rw [mul_add x, ← mul_assoc x c, ← mul_assoc x c, hxc, hx]
  dsimp only [k]
  ring

#check exists_frame
#check exists_law

#print axioms build
#print axioms exists_frame
#print axioms two_le_card
#print axioms arranged_sum
#print axioms pair_diagonal
#print axioms arranged_edge
#print axioms arranged_diagonal
#print axioms arranged_minimum
#print axioms arranged_floor_iff
#print axioms arranged_law
#print axioms arranged_pos
#print axioms exists_law
#print axioms floor_mass
#print axioms repaired_stochastic
#print axioms weight_bounds
#print axioms arranged_eq_five

end Matched.MakeFrame
