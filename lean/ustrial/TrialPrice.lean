import PriceMap

/-!
# A trial vector at a vanishing face

The inputs are the coefficient table, the stopping rule, the optimality identity
for (16), and the two local rates in (13). The mass comparison, leading price
gap, nonlinear row estimate and residual are proved here. All limits are from
the positive side. The quantitative estimates also apply at a single ε.
-/

open Filter PriceMap
open scoped BigOperators Topology

noncomputable section
namespace TrialPrice

variable {X ι : Type*} {ε K R : ℝ} {j k r : ℕ}

/-- L₀ = log (1/ε), Lⱼ₊₁ = log Lⱼ. -/
def L (ε : ℝ) : ℕ → ℝ
  | 0 => Real.log (1 / ε)
  | j + 1 => Real.log (L ε j)

theorem L_top (j : ℕ) : Tendsto (fun ε => L ε j) (𝓝[>] 0) atTop := by
  induction j with
  | zero =>
    simpa only [L, one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_zero_atTop (𝕜 := ℝ))
  | succ j ih => exact Real.tendsto_log_atTop.comp ih

structure Ready (ε : ℝ) (r : ℕ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  large : ∀ j ≤ r, 1 ≤ L ε j

theorem eventually_ready (r : ℕ) : ∀ᶠ ε in 𝓝[>] 0, Ready ε r := by
  have h : ∀ᶠ ε in 𝓝[>] 0, ∀ j ∈ Finset.range (r + 1), 1 ≤ L ε j :=
    (eventually_all_finset _).mpr fun j _ => (L_top j).eventually (eventually_ge_atTop 1)
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp, hs, h] with ε he he' hl
  exact ⟨he, he'.le, fun j hj => hl j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩

theorem Ready.antitone (h : Ready ε r) (hjk : j ≤ k) (hk : k ≤ r) :
    L ε k ≤ L ε j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hkr := (Nat.le_succ k).trans hk
    exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (h.large k hkr))).trans
      ((sub_le_self _ zero_le_one).trans (ih hkr))

/-- Every later scale vanishes relative to the first differing scale. -/
theorem later_ratio (hjk : j < k) :
    Tendsto (fun ε => L ε k / L ε j) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlog.comp (L_top j))
  · filter_upwards [eventually_ready k] with ε h
    exact div_nonneg (zero_le_one.trans (h.large k le_rfl))
      (zero_le_one.trans (h.large j hjk.le))
  · filter_upwards [eventually_ready k] with ε h
    exact div_le_div_of_nonneg_right (h.antitone hjk le_rfl)
      (zero_le_one.trans (h.large j hjk.le))

variable [DecidableEq X] {G : Finset X} {c : X → ℕ → ℝ} {x z : X}

/-- For x,z in G this is z ∈ Aⱼ(x). -/
def Earlier (c : X → ℕ → ℝ) (x z : X) (j : ℕ) : Prop :=
  (∀ i < j, c x i = c z i) ∧ c z j < c x j

def Stopped (G : Finset X) (c : X → ℕ → ℝ) (r : ℕ) : Prop :=
  ∀ x ∈ G, ∀ z ∈ G, ¬ Earlier c x z r

def V (G : Finset X) (c : X → ℕ → ℝ) (r : ℕ) (ε : ℝ) (x : X) : ℝ :=
  if x ∈ G then ∑ i ∈ Finset.range (r + 1), c x i * L ε i else 0

/-- The rows of (16), extended by zero at unused moves and exterior centres. -/
def row (G : Finset X) (c : X → ℕ → ℝ) (r : ℕ) (ε : ℝ) (x z : X) : ℝ := by
  classical
  exact if x ∈ G then
    if z ∈ G then ∑ j ∈ Finset.range r, if Earlier c x z j then L ε (j+1) else 0
    else L ε 0
  else 0

theorem Earlier.unique {i : ℕ} (h : Earlier c x z j) (h' : Earlier c x z i) : j = i := by
  rcases lt_trichotomy j i with hlt | he | hgt
  · exact (h.2.ne (h'.1 j hlt).symm).elim
  · exact he
  · exact (h'.2.ne (h.1 i hgt).symm).elim

theorem row_of_earlier (hx : x ∈ G) (hz : z ∈ G) (hj : j < r) (he : Earlier c x z j) :
    row G c r ε x z = L ε (j + 1) := by
  classical
  simp only [row, if_pos hx, if_pos hz]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj), if_pos he]
  intro i _ hi
  exact if_neg fun h => hi (Earlier.unique h he)

theorem row_of_none (hx : x ∈ G) (hz : z ∈ G) (hn : ∀ j < r, ¬ Earlier c x z j) :
    row G c r ε x z = 0 := by
  classical
  simp only [row, if_pos hx, if_pos hz]
  exact Finset.sum_eq_zero fun j hj => if_neg (hn j (Finset.mem_range.mp hj))

/-- The limiting slope of the *actual finite sum*, including all later terms. -/
theorem leading_gap (hx : x ∈ G) (hz : z ∈ G) (hj : j ≤ r) (he : Earlier c x z j) :
    Tendsto (fun ε => (V G c r ε x - V G c r ε z) / L ε j)
      (𝓝[>] 0) (𝓝 (c x j - c z j)) := by
  let d (i : ℕ) := c x i - c z i
  have term (i : ℕ) :
      Tendsto (fun ε => d i * L ε i / L ε j) (𝓝[>] 0) (𝓝 (if i = j then d j else 0)) := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [d, he.1 i hlt, hlt.ne, tendsto_const_nhds]
    · simp only [if_true]
      apply tendsto_const_nhds.congr'
      filter_upwards [(L_top i).eventually (eventually_gt_atTop 0)] with ε h
      exact (mul_div_cancel_right₀ _ h.ne').symm
    · simpa only [mul_div_assoc, if_neg hgt.ne', mul_zero] using
        (later_ratio hgt).const_mul (d i)
  have hs := tendsto_finset_sum (Finset.range (r+1)) (fun i _ => term i)
  have hmem := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  simpa only [V, if_pos hx, if_pos hz, ← Finset.sum_sub_distrib, ← sub_mul,
    Finset.sum_div, Finset.sum_ite_eq', if_pos hmem, d] using hs

/-! ## Multiplicative comparisons before taking the logarithm -/

/-- Both arguments are strictly positive and within a factor K of one another. -/
structure Within (K a b : ℝ) : Prop where
  left : 0 < a
  right : 0 < b
  upper : a ≤ K * b
  lower : b ≤ K * a

namespace Within

variable {a b u v : ℝ}

theorem mono (h : Within K a b) (hk : K ≤ R) : Within R a b :=
  ⟨h.left, h.right, h.upper.trans (mul_le_mul_of_nonneg_right hk h.right.le),
    h.lower.trans (mul_le_mul_of_nonneg_right hk h.left.le)⟩

theorem refl (ha : 0 < a) (hk : 1 ≤ K) : Within K a a :=
  ⟨ha, ha, le_mul_of_one_le_left ha.le hk, le_mul_of_one_le_left ha.le hk⟩

theorem ratio (h : Within K a u) (h' : Within K b v) :
    Within (K * K) (a / b) (u / v) := by
  refine ⟨div_pos h.left h'.left, div_pos h.right h'.right, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_div_iff h'.left h'.right]
    calc
      a * v ≤ (K * u) * (K * b) :=
        mul_le_mul h.upper h'.lower h'.right.le (h.left.le.trans h.upper)
      _ = K * K * u * b := by ring
  · rw [← mul_div_assoc, div_le_div_iff h'.right h'.left]
    calc
      u * b ≤ (K * a) * (K * v) :=
        mul_le_mul h.lower h'.upper h'.left.le (h.right.le.trans h.lower)
      _ = K * K * a * v := by ring

theorem maximum (hk : 0 ≤ K) (h : Within K a u) (h' : Within K b v) :
    Within K (max a b) (max u v) := by
  refine ⟨h.left.trans_le (le_max_left _ _), h.right.trans_le (le_max_left _ _), ?_, ?_⟩
  · rw [mul_max_of_nonneg _ _ hk]
    exact max_le_max h.upper h'.upper
  · rw [mul_max_of_nonneg _ _ hk]
    exact max_le_max h.lower h'.lower

/-- A signed competitor may be inserted if it is bounded by the same upper envelope. -/
theorem insert (h : Within K a u) (hk : 0 ≤ K) (hb : b ≤ K * u) :
    Within K (max a b) u :=
  ⟨h.left.trans_le (le_max_left _ _), h.right, max_le h.upper hb,
    h.lower.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hk)⟩

theorem log_error (h : Within K a b) (hk : 0 < K) :
    |Real.log a - Real.log b| ≤ Real.log K := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact sub_le_iff_le_add.mpr
      ((Real.log_le_log h.left h.upper).trans_eq (Real.log_mul hk.ne' h.right.ne'))
  · exact sub_le_iff_le_add.mpr
      ((Real.log_le_log h.right h.lower).trans_eq (Real.log_mul hk.ne' h.left.ne'))

end Within

/-- A limit in (0,∞) supplies a two-sided multiplicative bound. -/
theorem within_of_limit {f g : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hg : ∀ᶠ ε in 𝓝[>] 0, 0 < g ε)
    (hf : Tendsto (fun ε => f ε / g ε) (𝓝[>] 0) (𝓝 d)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ ε in 𝓝[>] 0, Within K (f ε) (g ε) := by
  refine ⟨max 1 (max (2*d) (2/d)), le_max_left _ _, ?_⟩
  filter_upwards [hg, hf.eventually (lt_mem_nhds (show d / 2 < d by linarith)),
    hf.eventually (gt_mem_nhds (show d < 2 * d by linarith))] with ε hp hl hu
  have hlo := (lt_div_iff hp).mp hl
  have hpos := (mul_pos (half_pos hd) hp).trans hlo
  refine ⟨hpos, hp, ?_, ?_⟩
  · exact ((div_lt_iff hp).mp hu).le.trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hp.le)
  · have hb : g ε ≤ 2 / d * f ε := by
      rw [div_mul_eq_mul_div, le_div_iff hd]
      linarith only [hlo]
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hpos.le)

/-- Choose a single constant and neighbourhood for any finite collection of estimates. -/
theorem uniform_bound {I : Type*} [Finite I] (P : I → ℝ → ℝ → Prop)
    (mono : ∀ i K K' ε, K ≤ K' → P i K ε → P i K' ε)
    (h : ∀ i, ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ ε in 𝓝[>] 0, P i K ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ i, P i K ε := by
  choose f hf using h
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 M, le_max_left _ _, eventually_all.mpr fun i => ?_⟩
  filter_upwards [(hf i).2] with ε he
  exact mono i _ _ ε ((hM (Set.mem_range_self i)).trans (le_max_right _ _)) he

/-- Scale of the probability in (13). -/
def mass (G : Finset X) (ε : ℝ) (x : X) : ℝ := if x ∈ G then 1 else ε

def MassControl (G : Finset X) (ρ : X → ℝ) (ε K : ℝ) : Prop :=
  ∀ x, Within K (ρ x) (mass G ε x)

def GapControl (G : Finset X) (c : X → ℕ → ℝ) (r : ℕ) (ε γ R : ℝ) : Prop :=
  ∀ x ∈ G, ∀ z ∈ G, ∀ j < r, Earlier c x z j →
    Within R ((V G c r ε x - V G c r ε z) / γ) (L ε j)

theorem eventual_gaps [Fintype X] (G : Finset X) (c : X → ℕ → ℝ) (r : ℕ)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ ε in 𝓝[>] 0, GapControl G c r ε γ R := by
  let P (p : X × X × Fin r) (R ε : ℝ) :=
    p.1 ∈ G → p.2.1 ∈ G → Earlier c p.1 p.2.1 p.2.2 →
      Within R ((V G c r ε p.1 - V G c r ε p.2.1) / γ) (L ε p.2.2)
  have h : ∀ p, ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ ε in 𝓝[>] 0, P p R ε := by
    rintro ⟨x, z, j⟩
    by_cases ht : x ∈ G ∧ z ∈ G ∧ Earlier c x z j
    · obtain ⟨hx, hz, he⟩ := ht
      have hs := (leading_gap hx hz j.isLt.le he).div_const γ
      rw [show (fun ε => (V G c r ε x - V G c r ε z) / L ε j / γ) =
          (fun ε => (V G c r ε x - V G c r ε z) / γ / L ε j) from
          funext fun _ => div_right_comm _ _ _] at hs
      obtain ⟨R, hr, hb⟩ := within_of_limit (div_pos (sub_pos.mpr he.2) hγ)
        ((L_top j).eventually (eventually_gt_atTop 0)) hs
      exact ⟨R, hr, hb.mono fun _ h' _ _ _ => h'⟩
    · exact ⟨1, le_rfl, eventually_of_forall fun _ hx hz he => (ht ⟨hx, hz, he⟩).elim⟩
  obtain ⟨R, hr, he⟩ := uniform_bound P
    (fun _ _ _ _ hle hp hx hz hj => (hp hx hz hj).mono hle) h
  refine ⟨R, hr, ?_⟩
  filter_upwards [he] with ε hε
  exact fun x hx z hz j hj => hε (x, z, ⟨j,hj⟩) hx hz

/-! ## The linear program and the nonlinear rows -/

/-- The stopping condition rules out a first strict decrease at the last index.
If there is no earlier decrease either, the gap is nonpositive. -/
theorem no_drop {γ : ℝ} (hγ : 0 < γ) (stop : Stopped G c r)
    (hg : GapControl G c r ε γ R) (hx : x ∈ G) (hz : z ∈ G)
    (hn : ∀ j < r, ¬ Earlier c x z j) :
    V G c r ε x ≤ V G c r ε z := by
  classical
  by_cases h : ∃ j ≤ r, c x j ≠ c z j
  · let i := Nat.find h
    have hi : i ≤ r ∧ c x i ≠ c z i := Nat.find_spec h
    have ht : ∀ k < i, c x k = c z k := by
      intro k hk
      by_contra ne
      exact Nat.find_min h hk ⟨hk.le.trans hi.1, ne⟩
    rcases lt_or_eq_of_le hi.1 with hlt | heq
    · rcases lt_or_gt_of_ne hi.2 with hlt' | hgt'
      · have e : Earlier c z x i := ⟨fun k hk => (ht k hk).symm, hlt'⟩
        have hp := (le_div_iff hγ).mp (hg z hz x hx i hlt e).left.le
        rw [zero_mul] at hp
        exact sub_nonneg.mp hp
      · exact (hn i hlt ⟨ht, hgt'⟩).elim
    · have hne : ¬ Earlier c x z i := heq.symm ▸ stop x hx z hz
      have hne' : ¬ Earlier c z x i := heq.symm ▸ stop z hz x hx
      rcases lt_or_gt_of_ne hi.2 with hlt' | hgt'
      · exact (hne' ⟨fun k hk => (ht k hk).symm, hlt'⟩).elim
      · exact (hne ⟨ht, hgt'⟩).elim
  · simp only [V, if_pos hx, if_pos hz]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    rw [show c x i = c z i from by
      by_contra ne
      exact h ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), ne⟩]

theorem row_bounds (hr : Ready ε r) (x z : X) :
    |row G c r ε x z| ≤ L ε 0 := by
  have hp := zero_le_one.trans (hr.large 0 (Nat.zero_le r))
  by_cases hx : x ∈ G
  · by_cases hz : z ∈ G
    · by_cases he : ∃ j < r, Earlier c x z j
      · obtain ⟨j,hj,he⟩ := he
        rw [row_of_earlier hx hz hj he, abs_of_nonneg (zero_le_one.trans (hr.large _ hj))]
        exact hr.antitone (Nat.zero_le _) hj
      · push_neg at he
        rw [row_of_none hx hz he, abs_zero]
        exact hp
    · simp only [row, if_pos hx, if_neg hz, abs_of_nonneg hp, le_refl]
  · simp only [row, if_neg hx, abs_zero, hp]

variable [Fintype ι] [Fintype X] {w : ι → ℝ} {D : X → X → Finset ι} {ρ π : X → ℝ}

/-- Exactly the optimal value identity in (16) for centres in G. -/
def Optimal (D : X → X → Finset ι) (w : ι → ℝ) (G : Finset X) (c : X → ℕ → ℝ)
    (r : ℕ) (ε : ℝ) : Prop :=
  ∀ x ∈ G, V G c r ε x = value D w x (row G c r ε x)

theorem trial_value (hD : Separates D) (hw : ∀ i, 0 ≤ w i)
    (ho : Optimal D w G c r ε) (x : X) :
    V G c r ε x = value D w x (row G c r ε x) := by
  by_cases hx : x ∈ G
  · exact ho x hx
  · have hz : row G c r ε x = 0 := funext fun z => by simp [row, hx]
    have hb := value_bounds hD hw x (row G c r ε x)
    rw [hz, norm_zero, mul_zero] at hb
    rw [hz, le_antisymm hb.2 hb.1]
    simp [V, hx]

/-- No independent size bound on the coefficient table is needed. -/
theorem trial_bounds (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (hr : Ready ε r) (ho : Optimal D w G c r ε) (x : X) :
    0 ≤ V G c r ε x ∧ V G c r ε x ≤ W w * L ε 0 := by
  rw [trial_value hD hw ho]
  have hb := value_bounds hD hw x (row G c r ε x)
  refine ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_left ?_ hW.le)⟩
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans (hr.large 0 (Nat.zero_le r)))).mpr
  intro z
  rw [Real.norm_eq_abs]
  exact row_bounds hr x z

/-- On an exterior move the linear price is dominated by the reciprocal mass scale. -/
theorem exterior_gap (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (hr : Ready ε r) (ho : Optimal D w G c r ε) (x z : X) :
    (V G c r ε x - V G c r ε z) / (4 * W w) ≤ 1 / ε := by
  have ht := div_pos one_pos hr.pos
  have hl : L ε 0 ≤ 1 / ε :=
    (Real.log_le_sub_one_of_pos ht).trans (sub_le_self _ zero_le_one)
  apply (div_le_iff (mul_pos (by norm_num : (0 : ℝ) < 4) hW)).mpr
  calc
    _ ≤ V G c r ε x := sub_le_self _ (trial_bounds hD hw hW hr ho z).1
    _ ≤ W w * L ε 0 := (trial_bounds hD hw hW hr ho x).2
    _ ≤ W w * (1 / ε) := mul_le_mul_of_nonneg_left hl hW.le
    _ ≤ 1 / ε * (4 * W w) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hW]) ht.le

/-- The only amplification before the logarithm is squaring the marginal factor K
for a ratio. The price difference has its own factor R. -/
theorem rhs_error (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (hr : Ready ε r) (stop : Stopped G c r) (ho : Optimal D w G c r ε)
    (hm : MassControl G ρ ε K) (hR : 1 ≤ R)
    (hg : GapControl G c r ε (4 * W w) R) (x z : X) :
    |rhs ρ (4 * W w) (V G c r ε) x z - row G c r ε x z| ≤ Real.log (max (K*K) R) := by
  let Q := max (K*K) R
  have hq : 1 ≤ Q := hR.trans (le_max_right _ _)
  have hq' := zero_lt_one.trans_le hq
  have hγ : 0 < 4 * W w := mul_pos (by norm_num) hW
  have ha := Within.maximum hq'.le (Within.refl zero_lt_one hq)
    (((hm x).ratio (hm z)).mono (le_max_left _ R))
  unfold rhs
  by_cases hx : x ∈ G
  · by_cases hz : z ∈ G
    · simp only [mass, if_pos hx, if_pos hz, div_one, max_self] at ha
      by_cases he : ∃ j < r, Earlier c x z j
      · obtain ⟨j,hj,he⟩ := he
        have h := ha.maximum hq'.le ((hg x hx z hz j hj he).mono (le_max_right (K*K) _))
        rw [max_eq_right (hr.large j hj.le)] at h
        rw [row_of_earlier hx hz hj he, L]
        exact h.log_error hq'
      · push_neg at he
        have hle := no_drop hγ stop hg hx hz he
        have hgap := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hγ.le
        have h := ha.insert hq'.le (hgap.trans (mul_nonneg hq'.le zero_le_one))
        rw [row_of_none hx hz he, ← Real.log_one]
        exact h.log_error hq'
    · have ht : 1 ≤ 1 / ε := (one_le_div hr.pos).mpr hr.small
      simp only [mass, if_pos hx, if_neg hz, max_eq_right ht] at ha
      have h := ha.insert hq'.le ((exterior_gap hD hw hW hr ho x z).trans
        (le_mul_of_one_le_left (zero_le_one.trans ht) hq))
      simp only [row, if_pos hx, if_neg hz, L]
      exact h.log_error hq'
  · have ht : mass G ε x / mass G ε z ≤ 1 := by
      apply (div_le_one (hm z).right).mpr
      by_cases hz : z ∈ G
      · simpa only [mass, if_neg hx, if_pos hz] using hr.small
      · simp [mass, hx, hz]
    rw [max_eq_left ht] at ha
    have hle : V G c r ε x ≤ V G c r ε z := by
      rw [show V G c r ε x = 0 by simp [V, hx]]
      exact (trial_bounds hD hw hW hr ho z).1
    have hgap := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hγ.le
    have h := ha.insert hq'.le (hgap.trans (mul_nonneg hq'.le zero_le_one))
    simp only [row, if_neg hx]
    rw [← Real.log_one]
    exact h.log_error hq'

/-- Compare the two actual covering minima, using the uniform repair in PriceMap. -/
theorem minimum_error (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (hr : Ready ε r) (stop : Stopped G c r) (ho : Optimal D w G c r ε)
    (hm : MassControl G ρ ε K) (hR : 1 ≤ R)
    (hg : GapControl G c r ε (4 * W w) R) (x : X) :
    |F D w ρ (V G c r ε) x - V G c r ε x| ≤ W w * Real.log (max (K*K) R) := by
  rw [trial_value hD hw ho x]
  exact value_stability hD hw (Real.log_nonneg (hR.trans (le_max_right _ _)))
    (fun z _ => rhs_error hD hw hW hr stop ho hm hR hg x z)

theorem residual_bound (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (hr : Ready ε r) (stop : Stopped G c r) (ho : Optimal D w G c r ε)
    (hm : MassControl G ρ ε K) (hR : 1 ≤ R)
    (hg : GapControl G c r ε (4 * W w) R) :
    residual D w ρ (V G c r ε) ≤ W w * Real.log (max (K*K) R) := by
  have hq : 1 ≤ max (K*K) R := hR.trans (le_max_right _ _)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hW.le (Real.log_nonneg hq))).mpr
  intro x
  rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
  exact minimum_error hD hw hW hr stop ho hm hR hg x

/-! ## Replacing the weights -/

def mean (ρ v : X → ℝ) : ℝ := ∑ x, ρ x * v x

/-- Collect equal logarithmic scales as in (15). -/
def expansion (G : Finset X) (c : X → ℕ → ℝ) (r : ℕ) (π : X → ℝ) (ε : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r+1), (∑ x ∈ G, π x * c x j) * L ε j

theorem mean_on_face (ρ : X → ℝ) :
    mean ρ (V G c r ε) = ∑ x ∈ G, ρ x * V G c r ε x := by
  unfold mean
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  simp [V, hx]

theorem collect_terms (π : X → ℝ) :
    mean π (V G c r ε) = expansion G c r π ε := by
  rw [mean_on_face, expansion]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (r+1))]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [V, if_pos hx, Finset.mul_sum, mul_assoc]

/-- This bound only requires the rate on G. The exterior weights vanish from the sum. -/
theorem weight_error (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (hr : Ready ε r) (ho : Optimal D w G c r ε)
    {M : ℝ} (hd : ∀ x ∈ G, |ρ x - π x| ≤ M / L ε 0) :
    |mean ρ (V G c r ε) - expansion G c r π ε| ≤ G.card * (M * W w) := by
  rw [← collect_terms, mean_on_face, mean_on_face π, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hl := zero_lt_one.trans_le (hr.large 0 (Nat.zero_le r))
  calc
    _ ≤ ∑ _x ∈ G, M * W w := by
      apply Finset.sum_le_sum
      intro x hx
      have hv := trial_bounds hD hw hW hr ho x
      rw [← sub_mul, abs_mul, abs_of_nonneg hv.1]
      calc
        _ ≤ (M / L ε 0) * (W w * L ε 0) :=
          mul_le_mul (hd x hx) hv.2 hv.1 ((abs_nonneg _).trans (hd x hx))
        _ = M * W w := by
          rw [mul_comm (W w), ← mul_assoc, div_mul_cancel₀ _ hl.ne']
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Uniform estimates from the hypotheses in the paper -/

/-- The local assumptions of (13), with separate constants and neighbourhoods.
Only the positive entries of π on G are used here. -/
structure NearFace (G : Finset X) (π : X → ℝ) (ρ : ℝ → X → ℝ) : Prop where
  inside : ∀ x ∈ G, 0 < π x ∧ ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ ε in 𝓝[>] 0, |ρ ε x - π x| ≤ M / L ε 0
  outside : ∀ z ∉ G, ∃ a b : ℝ, 0 < a ∧
    ∀ᶠ ε in 𝓝[>] 0, a * ε ≤ ρ ε z ∧ ρ ε z ≤ b * ε

variable {law : ℝ → X → ℝ}

theorem NearFace.converges (h : NearFace G π law) (hx : x ∈ G) :
    Tendsto (fun ε => law ε x) (𝓝[>] 0) (𝓝 (π x)) := by
  obtain ⟨M, _, hb⟩ := (h.inside x hx).2
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := M)).div_atTop (L_top 0))
  · exact eventually_of_forall fun _ => dist_nonneg
  · simpa only [Real.dist_eq] using hb

/-- The residual argument needs only convergence to positive interior masses.
The rate reappears when replacing the weights. -/
theorem masses_of_limits
    (hin : ∀ x ∈ G, 0 < π x ∧ Tendsto (fun ε => law ε x) (𝓝[>] 0) (𝓝 (π x)))
    (hout : ∀ z ∉ G, ∃ a b : ℝ, 0 < a ∧
      ∀ᶠ ε in 𝓝[>] 0, a * ε ≤ law ε z ∧ law ε z ≤ b * ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ ε in 𝓝[>] 0, MassControl G (law ε) ε K := by
  apply uniform_bound (fun x K ε => Within K (law ε x) (mass G ε x))
    (fun _ _ _ _ hle he => he.mono hle)
  intro x
  by_cases hx : x ∈ G
  · apply within_of_limit (hin x hx).1
    · simp [mass, hx]
    · simpa only [mass, if_pos hx, div_one] using (hin x hx).2
  · obtain ⟨a,b,ha,hb⟩ := hout x hx
    refine ⟨max 1 (max b (1/a)), le_max_left _ _, ?_⟩
    filter_upwards [hb, eventually_ready 0] with ε hε hr
    have hp := (mul_pos ha hr.pos).trans_le hε.1
    rw [mass, if_neg hx]
    refine ⟨hp, hr.pos, ?_, ?_⟩
    · exact hε.2.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hr.pos.le)
    · have hl : ε ≤ 1/a * law ε x := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff ha, mul_comm]
        exact hε.1
      exact hl.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hp.le)

theorem NearFace.masses (h : NearFace G π law) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ ε in 𝓝[>] 0, MassControl G (law ε) ε K :=
  masses_of_limits (π := π) (fun x hx => ⟨(h.inside x hx).1, h.converges hx⟩) h.outside

theorem NearFace.rate (h : NearFace G π law) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ G, |law ε x - π x| ≤ M / L ε 0 := by
  let P (x : X) (M ε : ℝ) := x ∈ G → 0 < L ε 0 ∧ |law ε x - π x| ≤ M / L ε 0
  have hm : ∀ x M M' ε, M ≤ M' → P x M ε → P x M' ε := by
    intro x M M' ε hle h' hx
    exact ⟨(h' hx).1, (h' hx).2.trans (div_le_div_of_nonneg_right hle (h' hx).1.le)⟩
  have hp : ∀ x, ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ ε in 𝓝[>] 0, P x M ε := by
    intro x
    by_cases hx : x ∈ G
    · obtain ⟨M,_,hb⟩ := (h.inside x hx).2
      refine ⟨max 1 M, le_max_left _ _, ?_⟩
      filter_upwards [hb, (L_top 0).eventually (eventually_gt_atTop 0)] with ε he hl
      exact hm x M _ ε (le_max_right _ _) (fun _ => ⟨hl, he⟩)
    · exact ⟨1, le_rfl, eventually_of_forall fun _ hx' => (hx hx').elim⟩
  obtain ⟨M, hM, hb⟩ := uniform_bound P hm hp
  exact ⟨M, hM, hb.mono (fun _ he x hx => (he x hx).2)⟩

/-- Quantitative trial estimates with constants independent of ε. No hypothesis
about the nonlinear operator or the sampling cost is used. -/
theorem trial_estimates (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (stop : Stopped G c r) (h : NearFace G π law)
    (ho : ∀ᶠ ε in 𝓝[>] 0, Optimal D w G c r ε) :
    ∃ K R M : ℝ, 1 ≤ K ∧ 1 ≤ R ∧ 1 ≤ M ∧ ∀ᶠ ε in 𝓝[>] 0,
      residual D w (law ε) (V G c r ε) ≤ W w * Real.log (max (K*K) R) ∧
      |mean (law ε) (V G c r ε) - expansion G c r π ε| ≤ G.card * (M * W w) := by
  obtain ⟨K,hK,hm⟩ := h.masses
  obtain ⟨R,hR,hg⟩ := eventual_gaps G c r (mul_pos (by norm_num : (0 : ℝ) < 4) hW)
  obtain ⟨M,hM,hd⟩ := h.rate
  refine ⟨K,R,M,hK,hR,hM,?_⟩
  filter_upwards [eventually_ready r, ho, hm, hg, hd] with ε hr he hm' hg' hd'
  exact ⟨residual_bound hD hw hW hr stop he hm' hR hg', weight_error hD hw hW hr he hd'⟩

/-- Conditional transfer from the two inequalities of Theorem 2. Here A and B
are the fixed lower and upper overheads in (6), excluding the residual. -/
theorem expansion_of_price_estimate (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (stop : Stopped G c r) (h : NearFace G π law)
    (ho : ∀ᶠ ε in 𝓝[>] 0, Optimal D w G c r ε)
    {C : ℝ → ℝ} {A B : ℝ}
    (price : ∀ᶠ ε in 𝓝[>] 0, ∀ v : X → ℝ,
      mean (law ε) v - A - residual D w (law ε) v ≤ C ε ∧
      C ε ≤ mean (law ε) v + B + residual D w (law ε) v) :
    Asymptotics.IsBigO (𝓝[>] 0) (fun ε => C ε - expansion G c r π ε)
      (fun _ => (1 : ℝ)) := by
  obtain ⟨K,R,M,_,_,_,ht⟩ := trial_estimates hD hw hW stop h ho
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨max A B + W w * Real.log (max (K*K) R) + G.card * (M * W w), ?_⟩
  filter_upwards [ht, price] with ε he hp
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
  obtain ⟨hl,hu⟩ := hp (V G c r ε)
  obtain ⟨hl',hu'⟩ := abs_le.mp he.2
  constructor
  · linarith only [hl, hl', he.1, le_max_left A B]
  · linarith only [hu, hu', he.1, le_max_right A B]

/-! ## Stress test for the rate on G

Move 1/L₁ from z to x. This preserves total mass, converges to zero and
leaves the exterior law untouched. A primary price gap makes the resulting
error in the frozen expansion diverge.
-/

def drift (law : ℝ → X → ℝ) (x z : X) (ε : ℝ) (y : X) : ℝ :=
  law ε y + (if y = x then 1 / L ε 1 else 0) - (if y = z then 1 / L ε 1 else 0)

theorem drift_properties (h : NearFace G π law) (hx : x ∈ G) (hz : z ∈ G) :
    (∀ ε, ∑ y, drift law x z ε y = ∑ y, law ε y) ∧
    (∀ y ∉ G, ∀ ε, drift law x z ε y = law ε y) ∧
    (∀ y ∈ G, Tendsto (fun ε => drift law x z ε y) (𝓝[>] 0) (𝓝 (π y))) ∧
    ∀ᶠ ε in 𝓝[>] 0, ∀ y, 0 < drift law x z ε y := by
  have hout : ∀ y ∉ G, ∀ ε, drift law x z ε y = law ε y := by
    intro y hy ε
    have nx : y ≠ x := fun he => hy (he.symm ▸ hx)
    have nz : y ≠ z := fun he => hy (he.symm ▸ hz)
    simp [drift, nx, nz]
  have ht (y u : X) :
      Tendsto (fun ε => if y = u then 1 / L ε 1 else 0) (𝓝[>] 0) (𝓝 0) := by
    by_cases he : y = u
    · simpa only [if_pos he, one_div] using (L_top 1).inv_tendsto_atTop
    · simpa only [if_neg he] using (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[>] (0 : ℝ)))
  have hin : ∀ y ∈ G, Tendsto (fun ε => drift law x z ε y) (𝓝[>] 0) (𝓝 (π y)) := by
    intro y hy
    simpa only [drift, add_zero, sub_zero] using
      ((h.converges hy).add (ht y x)).sub (ht y z)
  refine ⟨?_, hout, hin, eventually_all.mpr ?_⟩
  · intro ε
    simp [drift, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  · intro y
    by_cases hy : y ∈ G
    · exact (hin y hy).eventually (lt_mem_nhds (h.inside y hy).1)
    · obtain ⟨_,_,hm⟩ := h.masses
      filter_upwards [hm] with ε he
      rw [hout y hy ε]
      exact (he y).left

theorem drift_mean (law : ℝ → X → ℝ) (x z : X) (v : X → ℝ) :
    mean (drift law x z ε) v - mean (law ε) v = (1 / L ε 1) * (v x - v z) := by
  simp only [mean, drift, sub_mul, add_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  simp
  ring

/-- Even with the exterior probabilities unchanged and convergence on G, the
substitution error tends to +∞ whenever the two primary coefficients differ
in the stated direction. -/
theorem drift_error (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (h : NearFace G π law) (ho : ∀ᶠ ε in 𝓝[>] 0, Optimal D w G c r ε)
    (hx : x ∈ G) (hz : z ∈ G) (hd : c z 0 < c x 0) :
    Tendsto (fun ε => mean (drift law x z ε) (V G c r ε) - expansion G c r π ε)
      (𝓝[>] 0) atTop := by
  have hratio : Tendsto (fun ε => L ε 1 / L ε 0) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨later_ratio Nat.zero_lt_one, ?_⟩
    filter_upwards [eventually_ready 1] with ε hr
    exact div_pos (zero_lt_one.trans_le (hr.large 1 le_rfl))
      (zero_lt_one.trans_le (hr.large 0 (Nat.zero_le 1)))
  have hslow : Tendsto (fun ε => L ε 0 / L ε 1) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_zero_atTop.comp hratio
  have he : Earlier c x z 0 := ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, hd⟩
  have hg := leading_gap hx hz (Nat.zero_le r) he
  have ht := hslow.atTop_mul (sub_pos.mpr hd) hg
  obtain ⟨M,_,hm⟩ := h.rate
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (b + G.card * (M * W w))),
    eventually_ready r, hm, ho] with ε hb hr hm' ho'
  have hl := zero_lt_one.trans_le (hr.large 0 (Nat.zero_le r))
  have hwgt := (abs_le.mp (weight_error hD hw hW hr ho' hm')).1
  have hid : L ε 0 / L ε 1 * ((V G c r ε x - V G c r ε z) / L ε 0) =
      mean (drift law x z ε) (V G c r ε) - mean (law ε) (V G c r ε) := by
    rw [drift_mean, div_mul_div_comm, mul_comm (L ε 1), mul_div_mul_left _ _ hl.ne',
      one_div, div_eq_inv_mul]
  rw [hid] at hb
  linarith only [hb, hwgt]

/-- The lower estimate in (6) alone transports the divergence to the cost.
In particular the nonlinear residual cannot cancel the divergent term. -/
theorem drift_cost_error (hD : Separates D) (hw : ∀ i, 0 ≤ w i) (hW : 0 < W w)
    (stop : Stopped G c r) (h : NearFace G π law)
    (ho : ∀ᶠ ε in 𝓝[>] 0, Optimal D w G c r ε)
    (hx : x ∈ G) (hz : z ∈ G) (hd : c z 0 < c x 0)
    {C : ℝ → ℝ} {A : ℝ}
    (lower : ∀ᶠ ε in 𝓝[>] 0, ∀ v : X → ℝ,
      mean (drift law x z ε) v - A - residual D w (drift law x z ε) v ≤ C ε) :
    Tendsto (fun ε => C ε - expansion G c r π ε) (𝓝[>] 0) atTop := by
  obtain ⟨_, hout, hin, _⟩ := drift_properties h hx hz
  obtain ⟨K,_,hm⟩ := masses_of_limits (G := G) (π := π) (law := drift law x z)
    (fun y hy => ⟨(h.inside y hy).1, hin y hy⟩) (by
      intro y hy
      simpa only [hout y hy] using h.outside y hy)
  obtain ⟨R,hR,hg⟩ := eventual_gaps G c r (mul_pos (by norm_num : (0 : ℝ) < 4) hW)
  have ht := drift_error hD hw hW h ho hx hz hd
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (b + A + W w * Real.log (max (K*K) R))),
    eventually_ready r, ho, hm, hg, lower] with ε hb hr he hm' hg' hl
  have hres := residual_bound hD hw hW hr stop he hm' hR hg'
  linarith only [hb, hres, hl (V G c r ε)]

#print axioms leading_gap
#print axioms eventual_gaps
#print axioms trial_bounds
#print axioms rhs_error
#print axioms minimum_error
#print axioms residual_bound
#print axioms collect_terms
#print axioms weight_error
#print axioms masses_of_limits
#print axioms trial_estimates
#print axioms expansion_of_price_estimate
#print axioms drift_properties
#print axioms drift_error
#print axioms drift_cost_error

end TrialPrice
end
