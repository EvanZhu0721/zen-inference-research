import Address
import PlanMin
import Expose
import Cycles

/-! The minimax probability of a second read, with optimizers on both sides. -/

noncomputable section
open Finset SquareFlow Function
namespace Matched

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y]
variable [Nonempty I] [Nonempty J] [Nonempty Y]
variable {P : I → J → Y → ℝ}

def Price (P : I → J → Y → ℝ) (t : ℝ) : Prop :=
  (∀ x, Capped P x ↔ t ≤ x) ∧
  (∃ D : Draw (Tree I J Y), Returns P D ∧ ∀ i j, twice D i j = t)

theorem Price.unique {t s : ℝ} (ht : Price P t) (hs : Price P s) : t = s :=
  le_antisymm ((ht.1 s).mp ((hs.1 s).mpr le_rfl)) ((hs.1 t).mp ((ht.1 t).mpr le_rfl))

theorem Price.never_negative {t : ℝ} (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) (h : Price P t) : 0 ≤ t := by
  have htest := (access_iff hp hr t).mp ((h.1 t).mpr le_rfl)
  obtain ⟨u,v,_,_,hh,he⟩ :=
    (common_marginals (fun y i j => P i j y) (fun y i j => hp i j y) (1-t)).mpr htest
  let i : I := Classical.arbitrary I
  let j : J := Classical.arbitrary J
  have hle : 1-t ≤ 1 := (he i j).trans
    ((sum_le_sum (s := univ) (fun y _ => hh y i j)).trans (hr i j).le)
  linarith

theorem tests_zero (hp : ∀ i j y, 0 ≤ P i j y) : Tests (matrix P) 0 :=
   (common_marginals (fun y i j => P i j y) (fun y i j => hp i j y) 0).mp
      ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => le_rfl,fun _ _ => le_rfl,
      fun y i j => by simpa only [zero_add] using hp i j y,fun _ _ => by simp⟩

theorem price_of_plans (hp : ∀ i j y, 0 ≤ P i j y) (hr : ∀ i j, ∑ y, P i j y = 1)
    {w : Y → I → J → ℝ} {v : ℝ} (hw : Common w)
    (he : (∑ y, ∑ i, ∑ j, w y i j * matrix P y i j) = v)
    (h : Tests (matrix P) v) : Price P (1-v) := by
  have hx (x : ℝ) : Capped P x ↔ 1-v ≤ x := by
    rw [access_iff hp hr x]
    constructor
    · intro hl
      have := hl w hw
      rw [he] at this
      linarith
    · intro hl w' hw'
      exact le_trans (by linarith : 1-x ≤ v) (h w' hw')
  have hv := tests_zero hp w hw
  rw [he] at hv
  exact ⟨hx, constant_cost hp hr (sub_le_self _ hv) ((hx _).mpr le_rfl)⟩

theorem two_addresses (hp : ∀ i j y, 0 ≤ P i j y)
    (hr : ∀ i j, ∑ y, P i j y = 1) :
    ∃ (t : ℝ) (w : Y → I → J → ℝ), 0 ≤ t ∧ t ≤ 1 ∧ Price P t ∧
      w ∈ Set.extremePoints ℝ {z | Common z} ∧ Tests (matrix P) (1-t) ∧
      (∑ y, ∑ i, ∑ j, w y i j * matrix P y i j) = 1-t := by
  obtain ⟨w,hx,ht⟩ := plan_min_extreme (matrix P)
  let v := ∑ y, ∑ i, ∑ j, w y i j * matrix P y i j
  have h := price_of_plans hp hr (v := v) hx.1 rfl ht
  refine ⟨1-v,w,h.never_negative hp hr,sub_le_self _ (tests_zero hp w hx.1),h,hx,?_⟩
  rw [sub_sub_cancel]
  exact ⟨ht,rfl⟩

theorem two_answers {p : I → J → Bool → ℝ} (hp : ∀ i j y, 0 ≤ p i j y)
    (hr : ∀ i j, ∑ y, p i j y = 1) :
    ∃ (s : ℕ) (f : Fin s → I) (g : Fin s → J),
      1 ≤ s ∧ s ≤ min (Fintype.card I) (Fintype.card J) ∧ Injective f ∧ Injective g ∧
      Price p (1 - (∑ i, (matrix p false (f i) (g i) +
        matrix p true (f (finRotate s i)) (g i))) / s) := by
  obtain ⟨w,hw,h⟩ := plan_min (matrix p)
  obtain ⟨s,f,g,h1,h2,hf,hg,_,_,he⟩ := hw.exists_optimal_simple_cycle h rfl
  exact ⟨s,f,g,h1,h2,hf,hg,by rw [he]; exact price_of_plans hp hr hw rfl h⟩

theorem forced_price {w : Y → I → J → ℝ}
    (he : w ∈ Set.extremePoints ℝ {v | Common v})
    (hz : ∀ i j, ∃ y, w y i j = 0) :
    let k : ℝ := Fintype.card Y
    ∃ p : I → J → Y → ℝ, (∀ i j, ∑ y, p i j y = 1) ∧
      (∀ i j y, 0 < p i j y ∧ 1 / (k+1) ≤ p i j y ∧ p i j y ≤ 2 / (k+1)) ∧
      Price p (1 / (k+1)) ∧
      ∀ v, Common v → ((∑ y, ∑ i, ∑ j, v y i j * matrix p y i j) = k / (k+1) ↔ v = w) := by
  intro k
  obtain ⟨c,hr,hb,hc,hm,ht,hu⟩ := expose_vertex he hz
  let p := fun i j y => c y i j
  have cp : matrix p = c := hc
  refine ⟨p,hr,fun i j y => hb y i j,?_,by rw [cp]; exact hu⟩
  have eq : 1 / (k+1) = 1 - k / (k+1) := by
    have hk : 0 ≤ k := Nat.cast_nonneg _
    have hp : 0 < k+1 := by linarith
    calc
      _ = ((k+1)-k)/(k+1) := by rw [add_sub_cancel_left]
      _ = _ := by rw [sub_div, div_self hp.ne']
  rw [eq]
  apply price_of_plans (fun i j y => (hb y i j).1.le) hr he.1
  · rw [cp]
    exact hm
  · rw [cp]
    exact ht

end Matched
