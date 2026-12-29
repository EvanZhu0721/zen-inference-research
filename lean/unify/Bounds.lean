import RelinkLower
import SharedPrefix
import SuffixChoice
import Unroll

/-!
# Normalization, the two discrete prices and finite witnesses

All arrays below are the original leaf laws. The private benchmark is
the optimum in the same stopped game with a blank observation channel.
-/

open Finset Filter
open scoped Topology
noncomputable section

namespace Switch.Global

variable {I Y Z S : Type} [Fintype I] [Nonempty I]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [Fintype S] [DecidableEq S]

def hiddenPrice (p : I → Y → ℝ) := 1 - ∑ y, common p y

theorem normalize [Nonempty Y] (p : I → Y → ℝ)
    (hp : ∀ i y, 0 < p i y) (hn : ∀ i, ∑ y, p i y = 1) (hq : 0 < hiddenPrice p) :
    ∃ r : Residual I Y, r.p = p ∧ r.q = hiddenPrice p := by
  let q := hiddenPrice p
  have pos : ∀ y, 0 < common p y := by
    intro y
    obtain ⟨i, hi⟩ := common_hit p y
    rw [hi]
    exact hp i y
  have sumpos := sum_pos (s := univ) (fun y _ => pos y) univ_nonempty
  have s : ∑ y, common p y = 1 - q := by simp [q, hiddenPrice]
  have h : 0 < 1 - q := s ▸ sumpos
  let B : Base Y := {
    p := fun y => common p y / (1 - q)
    pos := fun y => div_pos (pos y) h
    total := by
      rw [← sum_div, s]
      exact div_self h.ne' }
  let r : Residual I Y := {
    B := B
    q := q
    pos := hq
    small := sub_pos.mp h
    E := fun i y => (p i y - common p y) / q
    nn := fun i y => div_nonneg (sub_nonneg.mpr (common_le p i y)) hq.le
    total := by
      intro i
      rw [← sum_div, sum_sub_distrib, hn]
      exact div_self hq.ne'
    hit := by
      intro y
      obtain ⟨i, hi⟩ := common_hit p y
      exact ⟨i, by simp [hi]⟩ }
  refine ⟨r, ?_, rfl⟩
  funext i y
  change (1 - q) * (common p y / (1 - q)) + q * ((p i y - common p y) / q) = _
  have hqq : q ≠ 0 := hq.ne'
  rw [mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ hqq]
  ring

theorem normalized_price (r : Residual I Y) : hiddenPrice r.p = r.q := by
  have val (y : Y) : common r.p y = (1 - r.q) * r.B.p y := by
    unfold common
    apply le_antisymm
    · obtain ⟨i, hi⟩ := r.hit y
      apply (inf'_le _ (mem_univ i)).trans
      simp [Residual.p, hi]
    · apply le_inf'
      exact fun i _ => le_add_of_nonneg_right (mul_nonneg r.pos.le (r.nn i y))
  simp only [hiddenPrice, val, ← mul_sum, r.B.total, mul_one, sub_sub_cancel]

variable {T : Tree Y} (W : Laws T Z) {m : I → Y} {a : Y → ℕ}

/-- Straddling a step forces a mark on each side of its cell. -/
theorem between_splits {y : Y} {l j h : ℕ}
    (hl : l ∈ candidates T m a y) (hh : h ∈ candidates T m a y)
    (lo : l ≤ j) (hi : j < h) : j ∈ splits T m a y := by
  classical
  obtain ⟨i,ei,rfl⟩ := mem_times.mp hl
  obtain ⟨k,ek,rfl⟩ := mem_times.mp hh
  unfold switchTime at lo hi
  have ha := (max_le_iff.mp lo).1
  have hj : j < splitAt T (m k) y := (lt_max_iff.mp hi).resolve_left (not_lt_of_ge ha)
  simp only [splits, mem_filter, mem_range]
  refine ⟨hj.trans_le (split_spec T ek).1, ha,
    ⟨k, (split_spec T ek).2 j |>.mpr hj⟩, i, ?_⟩
  exact fun hx => not_lt_of_ge (max_le_iff.mp lo).2 (((split_spec T ei).2 j).mp hx)

/-- The discrete set of times is dominated by its full split chain,
even when some intermediate times are absent. -/
theorem leaf_le_chain (hm : Spread m) (ha : Valid T a) (y : Y) :
    excess W hm a y ≤ chain W y (splits T m a y) := by
  classical
  let K := candidates T m a y
  have ne : K.Nonempty := times_ne hm T a y
  by_cases pair : ∃ l ∈ K, ∃ h ∈ K, l < h
  · obtain ⟨l,hl,h,hh,lt⟩ := pair
    have hs : (splits T m a y).Nonempty := ⟨l, between_splits hl hh le_rfl lt⟩
    unfold chain excess
    rw [dif_pos hs]
    apply sub_le_sub_right
    refine sum_le_sum fun z _ => ?_
    let f := fun j => max (W.L y j z) (W.L y (j+1) z)
    apply sup'_le
    intro k hk
    by_cases e : k < h
    · exact (le_max_left _ _).trans (le_sup' f (between_splits hk hh le_rfl e))
    · have hlt : l < k := lt.trans_le (le_of_not_gt e)
      have hj := between_splits (j := k - 1) hl hk (by omega) (by omega)
      have eq : k - 1 + 1 = k := by omega
      exact (show W.L y k z ≤ f (k - 1) by simp [f, eq]).trans (le_sup' f hj)
  · obtain ⟨k, hk⟩ := ne
    have single : ∀ j ∈ K, j = k := by
      intro j hj
      rcases lt_trichotomy j k with t | e | t
      · exact False.elim (pair ⟨j,hj,k,hk,t⟩)
      · exact e
      · exact False.elim (pair ⟨k,hk,j,hj,t⟩)
    have bound : excess W hm a y ≤ 0 := by
      unfold excess
      apply sub_nonpos.mpr
      rw [← W.total y k (times_le ha hk)]
      refine sum_le_sum fun z _ => sup'_le _ _ (fun j hj => ?_)
      rw [single j hj]
    apply bound.trans
    unfold chain
    split
    · rename_i hs
      obtain ⟨j,hj⟩ := hs
      have hstep := hj
      simp only [splits, mem_filter, mem_range] at hstep
      have u := hstep.1
      apply sub_nonneg.mpr
      rw [← W.total y j u.le]
      exact sum_le_sum fun z _ => (le_max_left _ _).trans
        (le_sup' (fun l => max (W.L y l z) (W.L y (l+1) z)) hj)
    · exact le_rfl

theorem candidate_le_score (hm : Spread m) (ha : Valid T a) :
    ∑ y, excess W hm a y ≤ score W m a :=
  sum_le_sum fun y _ => leaf_le_chain W hm ha y

variable (T) (C : Join.Channel Y S)

theorem private_exact [Nonempty Y] (p : I → Y → ℝ)
    (hp : ∀ i y, 0 < p i y) (hn : ∀ i, ∑ y, p i y = 1) :
    Join.stopOpt T (Join.hidden C) p = hiddenPrice p := by
  let K := Join.hidden C
  let i := Classical.arbitrary I
  let B : Base Y := ⟨p i, hp i, hn i⟩
  let H : I → Y → ℝ := fun _ _ => 0
  let P : ℝ → I → Y → ℝ := fun _ => p
  let G := Join.game T K B H P
  let x := Classical.arbitrary Y
  have live (n d : ℕ) (y : Y) : G.Live 0 n (Join.node T y d) := by
    induction n generalizing d y with
    | zero =>
      rw [Game.Live]
      exact fun k => sum_pos (fun v _ => hp k v) ⟨y, T.own y d⟩
    | succ n ih =>
      rw [Game.Live]
      refine ⟨⟨_, Join.child_mem T y d⟩, ?_⟩
      intro w hw
      obtain ⟨v, _, rfl⟩ := mem_image.mp hw
      exact ih (d+1) v
  have root : G.Live 0 (Join.height T + 1) (Join.root Y) := by
    rw [← Join.root_eq T x]
    exact live _ _ _
  have norm : ∀ j, G.law (Join.height T + 1) (Join.root Y) j 0 = 1 := by
    intro j
    rw [← Join.root_eq T x]
    exact (Join.game_mass T K B H P (p j) _ _ x).trans (by rw [T.root]; exact hn j)
  refine (Join.opt_eq_stop T K B H P root).symm.trans ?_
  rw [Join.private_optimum T K B H P _ root norm rfl]
  simp only [Join.overlapCost, hiddenPrice, Join.low_eq_inf, common]

def finiteRates (I : Type) [Fintype I] [Nonempty I] : Set ℝ :=
  {v | ∃ p : I → Y → ℝ, (∀ i y, 0 < p i y) ∧ (∀ i, ∑ y, p i y = 1) ∧
    0 < Join.stopOpt T (Join.hidden C) p ∧
    v = Join.stopOpt T C p / Join.stopOpt T (Join.hidden C) p}

variable [Nontrivial Y] [Nontrivial I]

/-- Product record laws on one tree. Combining the two comparisons
identifies the maximum, with no appeal to attainment by positive bases. -/
theorem maximum_chain (hr : Reduced T) :
    IsGreatest (scores I (Join.experiment T C))
      (sSup (routed I (Join.experiment T C))) := by
  let W := Join.experiment T C
  have h := (theorem2 (I := I) W).2.1
  rw [routed_eq_discrete] at h ⊢
  have bound : ∀ v ∈ scores I W, v ≤ sSup (discrete I W) := by
    rintro v ⟨m,hm,a,ha,rfl⟩
    obtain ⟨a',h',le⟩ := Relink.score_le_excess W hr (SharedPrefix.chain_shared T C) m hm ha
    exact le.trans (h.2 ⟨m,hm,a',h',rfl⟩)
  obtain ⟨m,hm,a,ha,eq⟩ := h.1
  have mem : score W m a ∈ scores I W := ⟨m,hm,a,ha,rfl⟩
  have hle : sSup (discrete I W) ≤ score W m a :=
    eq.trans_le (candidate_le_score W hm ha)
  exact ⟨(hle.antisymm (bound _ mem)).symm ▸ mem, fun v hv => bound v hv⟩

theorem finite_witness {v : ℝ}
    (hv : v < 1 + sSup (routed I (Join.experiment T C))) :
    ∃ x ∈ finiteRates T C I, v < x := by
  obtain ⟨b,m,_,hl⟩ := Join.sharp_marked (I := I) T C hv
  obtain ⟨t,ht,hp,hn,he,h⟩ := (posT.and hl).exists
  exact ⟨_, ⟨_,hp,hn,he.symm ▸ ht,rfl⟩, h⟩

end Switch.Global

#print axioms Switch.Global.maximum_chain
#print axioms Switch.Global.private_exact
#print axioms Switch.Global.normalize
#print axioms Switch.Global.finite_witness
