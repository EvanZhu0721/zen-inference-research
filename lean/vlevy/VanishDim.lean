import Mathlib.Analysis.Convex.Extreme
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter
open scoped BigOperators Classical Topology

noncomputable section
namespace VanishDim

/-! ## Finite polyhedra in the nonnegative orthant

A column is a function on the capacity rows. No sign, rank, boundedness or
strict feasibility assumption is needed for the vertex criterion.
-/

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The vector of row loads, expressed in columns. -/
def load (A : J → I → ℝ) : (J → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun u := ∑ j, u j • A j
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a u := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul,
    RingHom.id_apply, Finset.smul_sum]

theorem load_apply (A : J → I → ℝ) (u : J → ℝ) (i : I) :
    load A u i = ∑ j, u j * A j i := by
  change (∑ j, u j • A j) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

def packing (A : J → I → ℝ) (w : I → ℝ) : Set (J → ℝ) :=
  {u | 0 ≤ u ∧ load A u ≤ w}

abbrev Pos (u : J → ℝ) := {j // 0 < u j}
abbrev Tight (A : J → I → ℝ) (w : I → ℝ) (u : J → ℝ) :=
  {i // load A u i = w i}

def activeCols (A : J → I → ℝ) (w : I → ℝ) (u : J → ℝ) :
    Pos u → Tight A w u → ℝ := fun j i => A j.val i.val

variable {A : J → I → ℝ} {w : I → ℝ} {u : J → ℝ}

/-- An inequality with slack survives small changes of either sign.
At zero slack we require that the change is zero. -/
private theorem smallChange {a b : ℝ} (ha : 0 ≤ a) (hb : a = 0 → b = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ a + t * b := by
  rcases ha.eq_or_lt with e | h
  · simp [hb e.symm, ha]
  have ht : Tendsto (fun t : ℝ => a + t * b) (𝓝 0) (𝓝 a) := by
    have hcont : Continuous (fun t : ℝ => a + t * b) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa using (hcont.tendsto 0)
  exact (ht.eventually (lt_mem_nhds h)).mono fun _ hp => hp.le

/-- A direction which fixes all binding inequalities is feasible locally. -/
theorem perturb_feasible (hu : u ∈ packing A w) {d : J → ℝ}
    (hd : ∀ j, u j = 0 → d j = 0)
    (hr : ∀ i, load A u i = w i → load A d i = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, u + t • d ∈ packing A w := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 ≤ u j + t * d j :=
    eventually_all.mpr fun j => smallChange (hu.1 j) (hd j)
  have hs : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ w i - load A u i + t * (-load A d i) :=
    eventually_all.mpr fun i => smallChange (sub_nonneg.mpr (hu.2 i)) fun e =>
      neg_eq_zero.mpr (hr i (sub_eq_zero.mp e).symm)
  refine (hn.and hs).mono fun t h => ⟨h.1, ?_⟩
  intro i
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hi := h.2 i
  rw [mul_neg] at hi
  linarith

theorem extreme_direction_zero (hu : u ∈ (packing A w).extremePoints ℝ)
    {d : J → ℝ} (hd : ∀ j, u j = 0 → d j = 0)
    (hr : ∀ i, load A u i = w i → load A d i = 0) : d = 0 := by
  have h := perturb_feasible hu.1 hd hr
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  have both := (h.and (hneg.eventually h)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, ht, hp, hm⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and both).exists
  have ht' : 0 < t := ht
  have seg : u ∈ openSegment ℝ (u + t • d) (u + (-t) • d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have he := (hu.2 hp hm seg).1
  funext j
  have hz : u j + t * d j = u j := congrFun he j
  exact (mul_eq_zero.mp (add_left_cancel (hz.trans (add_zero _).symm))).resolve_left ht'.ne'

/-- Sum only over the positive support of `u` when `d` vanishes off it. -/
private theorem load_support {d : J → ℝ} (h : ∀ j, ¬0 < u j → d j = 0) (i : I) :
    load A d i = ∑ j : Pos u, d j.val * A j.val i := by
  rw [load_apply, ← Fintype.sum_subtype_add_sum_subtype (fun j => 0 < u j)]
  have hz : ∑ j : {j // ¬0 < u j}, d j.val * A j.val i = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [h j.val j.property, zero_mul]
  rw [hz, add_zero]

/-- Even the restriction to tight rows has independent positive columns. -/
theorem extreme_active_independent (hu : u ∈ (packing A w).extremePoints ℝ) :
    LinearIndependent ℝ (activeCols A w u) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let d : J → ℝ := fun j => if hj : 0 < u j then c ⟨j, hj⟩ else 0
  have off : ∀ j, ¬0 < u j → d j = 0 := fun j hj => dif_neg hj
  have onPos (j : Pos u) : d j.val = c j := dif_pos j.property
  have hd : d = 0 := by
    apply extreme_direction_zero hu (fun j hj => off j (not_lt.mpr hj.le))
    intro i hi
    rw [load_support off i]
    simp_rw [onPos]
    have h := congrFun hc (⟨i, hi⟩ : Tight A w u)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, activeCols] using h
  intro j
  rw [← onPos j, hd, Pi.zero_apply]

theorem extreme_independent (hu : u ∈ (packing A w).extremePoints ℝ) :
    LinearIndependent ℝ (fun j : Pos u => A j.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp (extreme_active_independent hu) c
  funext i
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, activeCols] using congrFun hc i.val

theorem extreme_support_card (hu : u ∈ (packing A w).extremePoints ℝ) :
    Fintype.card (Pos u) ≤ Fintype.card (Tight A w u) := by
  simpa only [FiniteDimensional.finrank_pi] using
    (extreme_active_independent hu).fintype_card_le_finrank

/-- Equality at a strict convex combination forces both upper bounds to bind. -/
private theorem both_bind {a b x y m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hx : x ≤ m) (hy : y ≤ m) (e : a*x + b*y = m) :
    x = m ∧ y = m := by
  have s : a * (m - x) + b * (m - y) = 0 := by
    linarith only [e, congrArg (fun t => t * m) hab]
  have p := mul_nonneg ha.le (sub_nonneg.mpr hx)
  have q := mul_nonneg hb.le (sub_nonneg.mpr hy)
  constructor
  · exact hx.eq_or_lt.resolve_right fun h => by
      linarith only [s, q, mul_pos ha (sub_pos.mpr h)]
  · exact hy.eq_or_lt.resolve_right fun h => by
      linarith only [s, p, mul_pos hb (sub_pos.mpr h)]

/-- Independent columns give uniqueness when the same constraints bind. -/
theorem eq_of_binding (hu : u ∈ packing A w) (hlin : LinearIndependent ℝ (activeCols A w u))
    {v : J → ℝ} (hz : ∀ j, u j = 0 → v j = 0)
    (hr : ∀ i, load A u i = w i → load A v i = w i) : v = u := by
  have off (j : J) (hj : ¬0 < u j) : (v - u) j = 0 := by
    have e : u j = 0 := le_antisymm (not_lt.mp hj) (hu.1 j)
    simp [hz j e, e]
  have hs : ∑ j : Pos u, (v - u) j.val • activeCols A w u j = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, activeCols, Pi.zero_apply]
    rw [← load_support off i.val, map_sub, Pi.sub_apply, hr i.val i.property, i.property,
      sub_self]
  apply sub_eq_zero.mp
  funext j
  by_cases hj : 0 < u j
  · exact Fintype.linearIndependent_iff.mp hlin _ hs ⟨j, hj⟩
  · exact off j hj

theorem extreme_iff_active_independent (hu : u ∈ packing A w) :
    u ∈ (packing A w).extremePoints ℝ ↔ LinearIndependent ℝ (activeCols A w u) := by
  refine ⟨extreme_active_independent, fun hi => ⟨hu, ?_⟩⟩
  rintro v hv z hz ⟨a, b, ha, hb, hab, he⟩
  have zeros (j : J) (hj : u j = 0) : v j = 0 ∧ z j = 0 := by
    have e : a * v j + b * z j = 0 := (congrFun he j).trans hj
    have p := mul_nonneg ha.le (show 0 ≤ v j from hv.1 j)
    have q := mul_nonneg hb.le (show 0 ≤ z j from hz.1 j)
    exact ⟨(mul_eq_zero.mp (show a * v j = 0 by linarith)).resolve_left ha.ne',
      (mul_eq_zero.mp (show b * z j = 0 by linarith)).resolve_left hb.ne'⟩
  have rows (i : I) (heq : load A u i = w i) :
      load A v i = w i ∧ load A z i = w i := by
    apply both_bind ha hb hab (hv.2 i) (hz.2 i)
    rw [← heq, ← he, map_add, map_smul, map_smul]
    rfl
  exact ⟨eq_of_binding hu hi (fun j h => (zeros j h).1) (fun i h => (rows i h).1),
    eq_of_binding hu hi (fun j h => (zeros j h).2) (fun i h => (rows i h).2)⟩

/-! ## Bounded packing problems and successive maximization -/

/-- A nonnegative matrix with a positive entry in each column gives a
bounded packing set. Strict positivity of the capacities is unnecessary. -/
theorem compact_packing (hA : ∀ j i, 0 ≤ A j i) (hit : ∀ j, ∃ i, 0 < A j i)
    (w : I → ℝ) : IsCompact (packing A w) := by
  have hc : IsClosed (packing A w) := by
    change IsClosed {v | (∀ j, (0 : ℝ) ≤ v j) ∧ (∀ i, load A v i ≤ w i)}
    rw [setOf_and, setOf_forall, setOf_forall]
    refine (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_le ?_ continuous_const)
    simp_rw [load_apply]
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  choose row hrow using hit
  let upper := fun j => w (row j) / A j (row j)
  apply (isCompact_Icc (a := (0 : J → ℝ)) (b := upper)).of_isClosed_subset hc
  intro v hv
  refine ⟨hv.1, fun j => (le_div_iff (hrow j)).mpr ?_⟩
  apply le_trans _ (hv.2 (row j))
  rw [load_apply]
  exact Finset.single_le_sum (f := fun k => v k * A k (row j))
    (fun k _ => mul_nonneg (hv.1 k) (hA k _)) (Finset.mem_univ j)

theorem nonempty_packing (A : J → I → ℝ) (hw : 0 ≤ w) : (packing A w).Nonempty :=
  ⟨0, le_rfl, by rw [map_zero]; exact hw⟩

/-- The objective of a block counts all its mass. -/
def mass (b : Finset J) : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j ∈ b, v j
  map_add' v z := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a v := by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]

theorem continuous_mass (b : Finset J) : Continuous (mass b) :=
  continuous_finset_sum _ fun j _ => continuous_apply j

def peak (K : Set (J → ℝ)) (b : Finset J) : ℝ := sSup (mass b '' K)

def keep (K : Set (J → ℝ)) (b : Finset J) : Set (J → ℝ) :=
  K ∩ {v | mass b v = peak K b}

variable {K : Set (J → ℝ)}

theorem keep_props (hc : IsCompact K) (hn : K.Nonempty) (b : Finset J) :
    IsCompact (keep K b) ∧ (keep K b).Nonempty ∧ IsExtreme ℝ K (keep K b) := by
  obtain ⟨v, hv, hm⟩ := hc.exists_isMaxOn hn (continuous_mass b).continuousOn
  have top : IsGreatest (mass b '' K) (mass b v) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hm hz
  have eq : peak K b = mass b v := top.csSup_eq
  have ub {z : J → ℝ} (hz : z ∈ K) : mass b z ≤ peak K b := eq.symm ▸ hm hz
  refine ⟨hc.inter_right (isClosed_eq (continuous_mass b) continuous_const),
    ⟨v, hv, eq.symm⟩, inter_subset_left, ?_⟩
  rintro x hx y hy z hz ⟨r, s, hr, hs, hrs, e⟩
  have he : mass b (r • x + s • y) = peak K b := e.symm ▸ hz.2
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  have h := both_bind hr hs hrs (ub hx) (ub hy) he
  exact ⟨⟨hx, h.1⟩, ⟨hy, h.2⟩⟩

/-- `face K B k` is the whole maximizing face after objectives 0 through k−1. -/
def face (K : Set (J → ℝ)) (B : ℕ → Finset J) : ℕ → Set (J → ℝ)
  | 0 => K
  | k+1 => keep (face K B k) (B k)

def score (K : Set (J → ℝ)) (B : ℕ → Finset J) (k : ℕ) : ℝ :=
  peak (face K B k) (B k)

theorem face_props (hc : IsCompact K) (hn : K.Nonempty) (B : ℕ → Finset J) (k : ℕ) :
    IsCompact (face K B k) ∧ (face K B k).Nonempty ∧ IsExtreme ℝ K (face K B k) := by
  induction k with
  | zero => exact ⟨hc, hn, IsExtreme.rfl⟩
  | succ k ih =>
    have h := keep_props ih.1 ih.2.1 (B k)
    exact ⟨h.1, h.2.1, ih.2.2.trans h.2.2⟩

/-- Equating all previous objective values characterizes membership in
the retained face. No uniqueness of the maximizer is required. -/
theorem mem_face_iff {B : ℕ → Finset J} {k : ℕ} :
    u ∈ face K B k ↔ u ∈ K ∧ ∀ j < k, mass (B j) u = score K B j := by
  induction k with
  | zero => simp [face]
  | succ k ih =>
    change u ∈ face K B k ∧ mass (B k) u = score K B k ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨hu, hp⟩, hk⟩
      refine ⟨hu, fun j hj => ?_⟩
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
      · exact hk
      · exact hp j lt
    · rintro ⟨hu, hp⟩
      exact ⟨⟨hu, fun j hj => hp j (Nat.lt_succ_of_lt hj)⟩, hp k (Nat.lt_succ_self k)⟩

/-- A retained-face vertex needs no extra objective rows in its test. -/
theorem face_vertex_iff (hc : IsCompact (packing A w)) (hn : (packing A w).Nonempty)
    {B : ℕ → Finset J} {k : ℕ} (hu : u ∈ face (packing A w) B k) :
    u ∈ (face (packing A w) B k).extremePoints ℝ ↔
      LinearIndependent ℝ (activeCols A w u) := by
  have he := (face_props hc hn B k).2.2
  rw [he.extremePoints_eq, mem_inter_iff, and_iff_right hu]
  exact extreme_iff_active_independent (he.1 hu)

/-- Break remaining ties by maximizing the coordinates one at a time. -/
private theorem fix_coords (hc : IsCompact K) (hn : K.Nonempty) (s : Finset J) :
    ∃ H : Set (J → ℝ), IsCompact H ∧ H.Nonempty ∧ IsExtreme ℝ K H ∧
      ∀ x ∈ H, ∀ y ∈ H, ∀ j ∈ s, x j = y j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨K, hc, hn, IsExtreme.rfl, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨H, hc', hn', he, hfix⟩ := ih
    obtain ⟨hk, hne, hface⟩ := keep_props hc' hn' {j}
    refine ⟨keep H {j}, hk, hne, he.trans hface, ?_⟩
    intro x hx y hy i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have eq : mass {i} x = mass {i} y := hx.2.trans hy.2.symm
      change ∑ k ∈ ({i} : Finset J), x k = ∑ k ∈ ({i} : Finset J), y k at eq
      simpa using eq
    · exact hfix x hx.1 y hy.1 i hi

theorem compact_has_vertex (hc : IsCompact K) (hn : K.Nonempty) :
    (K.extremePoints ℝ).Nonempty := by
  obtain ⟨H, _, ⟨u, hu⟩, he, hfix⟩ := fix_coords hc hn Finset.univ
  refine ⟨u, he.1 hu, ?_⟩
  intro v hv z hz seg
  obtain ⟨p, q⟩ := he.2 hv hz hu seg
  exact ⟨funext fun j => hfix v p u hu j (Finset.mem_univ j),
    funext fun j => hfix z q u hu j (Finset.mem_univ j)⟩

/-- Even a countable sequence of successive block objectives has one
common optimizing vertex of the original compact set. -/
theorem lex_vertex (hc : IsCompact K) (hn : K.Nonempty) (B : ℕ → Finset J) :
    ∃ u ∈ K.extremePoints ℝ, ∀ k, mass (B k) u = score K B k := by
  have h := face_props hc hn B
  have hn' := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (face K B) (fun _ => inter_subset_left) (fun k => (h k).2.1)
    (h 0).1 (fun k => (h k).1.isClosed)
  have he : IsExtreme ℝ K (⋂ k, face K B k) :=
    isExtreme_iInter fun k => (h k).2.2
  have hc' := hc.of_isClosed_subset (isClosed_iInter fun k => (h k).1.isClosed) he.1
  obtain ⟨v, hv⟩ := compact_has_vertex hc' hn'
  exact ⟨v, he.extremePoints_subset_extremePoints hv,
    fun k => (mem_iInter.mp hv.1 (k+1)).2⟩

/-- Choose a different positive column for each nonzero block sum.
The index type of the blocks need not be finite. -/
theorem block_injection {T : Type*} {B : T → Finset J} (hu : 0 ≤ u)
    (hd : ∀ a b j, j ∈ B a → j ∈ B b → a = b)
    (hne : ∀ a, mass (B a) u ≠ 0) :
    ∃ f : T → Pos u, Function.Injective f ∧ ∀ a, (f a).val ∈ B a := by
  have hit : ∀ a, ∃ j : Pos u, j.val ∈ B a := by
    intro a
    obtain ⟨j, hj, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ j ∈ B a, u j ≠ 0 from hne a)
    exact ⟨⟨j, lt_of_le_of_ne (hu j) (Ne.symm h)⟩, hj⟩
  choose f hf using hit
  refine ⟨f, ?_, hf⟩
  intro a b e
  exact hd a b (f b).val (e ▸ hf a) (hf b)

/-- Sparsity for disjoint blocks of a general compact packing polytope.
`Finite` is explicit because `Nat.card` alone would say little for infinite types. -/
theorem lex_block_bound (hc : IsCompact (packing A w)) (hn : (packing A w).Nonempty)
    {B : ℕ → Finset J} (hd : ∀ a b j, j ∈ B a → j ∈ B b → a = b) :
    let S := {k // score (packing A w) B k ≠ 0}
    Finite S ∧ Nat.card S ≤ Fintype.card I := by
  intro S
  obtain ⟨v, hv, hopt⟩ := lex_vertex hc hn B
  obtain ⟨f, hf, _⟩ := block_injection (B := fun k : S => B k.val) hv.1.1
    (fun a b j p q => Subtype.ext (hd a.val b.val j p q))
    (fun k => (hopt k.val).symm ▸ k.property)
  refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact (extreme_support_card hv).trans (Fintype.card_subtype_le _)

theorem score_empty (hc : IsCompact K) (hn : K.Nonempty)
    {B : ℕ → Finset J} {k : ℕ} (he : B k = ∅) : score K B k = 0 := by
  obtain ⟨v, _, h⟩ := lex_vertex hc hn B
  rw [← h k, he]
  exact Finset.sum_empty (f := v)

theorem face_congr {B C : ℕ → Finset J} {k : ℕ} (h : ∀ j < k, B j = C j) :
    face K B k = face K C k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [face, face, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem score_congr {B C : ℕ → Finset J} {k : ℕ} (h : ∀ j ≤ k, B j = C j) :
    score K B k = score K C k := by
  unfold score
  rw [face_congr (K := K) (B := B) (C := C) (k := k) (fun j hj => h j hj.le), h k le_rfl]

/-! ## First strict differences and the recursion of §2

A row x has one variable for every state other than x. Block zero is the
bad set. Block k+1 consists of good states first cheaper at level k.
-/

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev Target (x : X) := {z : X // z ≠ x}

def blocks (G : Finset X) (c : ℕ → X → ℝ) (x : X) : ℕ → Finset (Target x)
  | 0 => Finset.univ.filter fun z => z.val ∉ G
  | k+1 => Finset.univ.filter fun z =>
      z.val ∈ G ∧ (∀ j < k, c j z.val = c j x) ∧ c k z.val < c k x

variable {G : Finset X} {c : ℕ → X → ℝ} {x : X}

@[simp] theorem mem_bad {z : Target x} : z ∈ blocks G c x 0 ↔ z.val ∉ G := by
  simp [blocks]

@[simp] theorem mem_cheaper {z : Target x} {k : ℕ} :
    z ∈ blocks G c x (k+1) ↔
      z.val ∈ G ∧ (∀ j < k, c j z.val = c j x) ∧ c k z.val < c k x := by
  simp [blocks]

/-- Each target can contribute to at most one objective. -/
theorem blocks_unique (G : Finset X) (c : ℕ → X → ℝ) (x : X) :
    ∀ a b z, z ∈ blocks G c x a → z ∈ blocks G c x b → a = b := by
  intro a b z ha hb
  cases a <;> cases b
  · rfl
  · exact False.elim (mem_bad.mp ha (mem_cheaper.mp hb).1)
  · exact False.elim (mem_bad.mp hb (mem_cheaper.mp ha).1)
  · obtain ⟨_, ta, la⟩ := mem_cheaper.mp ha
    obtain ⟨_, tb, lb⟩ := mem_cheaper.mp hb
    apply congrArg Nat.succ
    exact le_antisymm (le_of_not_gt fun h => lb.ne (ta _ h))
      (le_of_not_gt fun h => la.ne (tb _ h))

theorem blocks_congr {d : ℕ → X → ℝ} {k : ℕ}
    (eq : ∀ i < k, ∀ y ∈ G, c i y = d i y) (hx : x ∈ G) :
    ∀ j ≤ k, blocks G c x j = blocks G d x j := by
  intro j hj
  cases j with
  | zero => rfl
  | succ j =>
    have hj' : j < k := hj
    ext z
    by_cases hz : z.val ∈ G
    · simp only [mem_cheaper, eq j hj' z.val hz, eq j hj' x hx]
      have tie : (∀ i < j, c i z.val = c i x) ↔
          (∀ i < j, d i z.val = d i x) := by
        apply forall_congr'
        intro i
        exact forall_congr' fun hi => by
          rw [eq i (lt_trans hi hj') z.val hz, eq i (lt_trans hi hj') x hx]
      rw [tie]
    · simp [hz]

/-- Abstract row sets allow the no-jump result to be used independently
of the incidence matrix. Only good rows will need to be regular. -/
abbrev Rows (X : Type*) := (x : X) → Set (Target x → ℝ)

def Regular (G : Finset X) (P : Rows X) : Prop :=
  ∀ x ∈ G, IsCompact (P x) ∧ (P x).Nonempty ∧ ∀ v ∈ P x, 0 ≤ v

/-- Compute row values by strong recursion. Filling the unused tail with
zeros is immaterial by `blocks_congr` and `score_congr`. -/
def coeff (G : Finset X) (P : Rows X) : ℕ → X → ℝ :=
  Nat.strongRec (motive := fun _ => X → ℝ) fun k prev x =>
    score (P x) (blocks G (fun j => if h : j < k then prev j h else 0) x) k

variable {P : Rows X}

theorem coeff_eq (G : Finset X) (P : Rows X) (k : ℕ) (hx : x ∈ G) :
    coeff G P k x = score (P x) (blocks G (coeff G P) x) k := by
  unfold coeff
  rw [Nat.strongRec_eq]
  apply score_congr
  refine blocks_congr ?_ hx
  intro j hj y _
  rw [dif_pos hj]

/-- Uniqueness for all finite prefixes, also when a proposed solution
specifies the recurrence only on good rows. -/
theorem coeff_unique {t : ℕ} (h : ∀ k < t, ∀ x ∈ G,
    c k x = score (P x) (blocks G c x) k) :
    ∀ k < t, ∀ x ∈ G, c k x = coeff G P k x := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk x hx
    rw [h k hk x hx, coeff_eq G P k hx]
    exact score_congr (blocks_congr (fun j hj => ih j hj (lt_trans hj hk)) hx)

theorem coeff_vertex (hp : Regular G P) (hx : x ∈ G) :
    ∃ v ∈ (P x).extremePoints ℝ, ∀ k, mass (blocks G (coeff G P) x k) v = coeff G P k x := by
  obtain ⟨hc, hn, _⟩ := hp x hx
  obtain ⟨v, hv, h⟩ := lex_vertex hc hn (blocks G (coeff G P) x)
  exact ⟨v, hv, fun k => (h k).trans (coeff_eq G P k hx).symm⟩

theorem coeff_nonneg (hp : Regular G P) (hx : x ∈ G) (k : ℕ) : 0 ≤ coeff G P k x := by
  obtain ⟨v, hv, h⟩ := coeff_vertex hp hx
  rw [← h k]
  exact Finset.sum_nonneg fun j _ => (hp x hx).2.2 v hv.1 j

/-- A zero in one row already precludes a cheaper *good* target there. -/
theorem empty_after_zero (hp : Regular G P) {k : ℕ}
    (h : coeff G P k x = 0) : blocks G (coeff G P) x (k+1) = ∅ := by
  apply Finset.eq_empty_of_forall_not_mem
  intro z hz
  obtain ⟨hg, _, lt⟩ := mem_cheaper.mp hz
  exact not_lt_of_ge (coeff_nonneg hp hg k) (lt.trans_eq h)

theorem coeff_empty (hp : Regular G P) (hx : x ∈ G) {k : ℕ}
    (h : blocks G (coeff G P) x k = ∅) : coeff G P k x = 0 := by
  rw [coeff_eq G P k hx]
  exact score_empty (hp x hx).1 (hp x hx).2.1 h

/-- No jumps. Once zero, this row stays zero even if other rows continue. -/
theorem no_jump (hp : Regular G P) (hx : x ∈ G) {k l : ℕ}
    (h : coeff G P k x = 0) (hkl : k ≤ l) : coeff G P l x = 0 := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact coeff_empty hp hx (empty_after_zero hp ih)

/-- Stopping at an empty comparison round means that the infinite recursion
simply pads the retained finite price vectors with zeros. -/
theorem tail_after_stop (hp : Regular G P) {r : ℕ}
    (stop : ∀ x ∈ G, blocks G (coeff G P) x (r+1) = ∅) :
    ∀ x ∈ G, ∀ k > r, coeff G P k x = 0 :=
  fun x hx _ hk => no_jump hp hx (coeff_empty hp hx (stop x hx)) hk

/-- Before a nonzero coefficient there must be a distinct positive variable
for each objective, including the current objective. -/
theorem prefix_card (hp : Regular G P) (hx : x ∈ G) {v : Target x → ℝ}
    (hv : v ∈ P x) (hopt : ∀ k, mass (blocks G (coeff G P) x k) v = coeff G P k x)
    {k : ℕ} (hk : coeff G P k x ≠ 0) : k < Fintype.card (Pos v) := by
  let B := blocks G (coeff G P) x
  obtain ⟨f, hf, _⟩ := block_injection (B := fun j : Fin (k+1) => B j.val)
    ((hp x hx).2.2 v hv)
    (fun a b z p q => Fin.ext (blocks_unique G (coeff G P) x a.val b.val z p q))
    (fun j h => hk (no_jump hp hx ((hopt j.val).symm.trans h) (Nat.le_of_lt_succ j.isLt)))
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at h
  exact h

/-- The section 6 bound, with a certificate consisting of one vertex and
a prefix length bounded by its number of tight capacities. Only the row
under study needs a packing representation. -/
theorem row_prefix (hp : Regular G P) (hx : x ∈ G)
    {M : Target x → I → ℝ} (hrow : P x = packing M w) :
    ∃ v ∈ (packing M w).extremePoints ℝ,
      (∀ k, mass (blocks G (coeff G P) x k) v = coeff G P k x) ∧
      ∃ l : ℕ, l ≤ Fintype.card (Pos v) ∧
        Fintype.card (Pos v) ≤ Fintype.card (Tight M w v) ∧
        Fintype.card (Tight M w v) ≤ Fintype.card I ∧
        ∀ k, (0 < coeff G P k x ↔ k < l) ∧ (coeff G P k x = 0 ↔ l ≤ k) := by
  obtain ⟨v, hv, ho⟩ := coeff_vertex hp hx
  have he : v ∈ (packing M w).extremePoints ℝ := hrow ▸ hv
  have hz : coeff G P (Fintype.card (Pos v)) x = 0 := by
    by_contra h
    exact (lt_irrefl _) (prefix_card hp hx hv.1 ho h)
  have hex : ∃ k, coeff G P k x = 0 := ⟨_, hz⟩
  refine ⟨v, he, ho, Nat.find hex, Nat.find_min' hex hz, extreme_support_card he,
    Fintype.card_subtype_le _, ?_⟩
  intro k
  have iffzero : coeff G P k x = 0 ↔ Nat.find hex ≤ k :=
    ⟨Nat.find_min' hex, no_jump hp hx (Nat.find_spec hex)⟩
  refine ⟨?_, iffzero⟩
  rw [lt_iff_le_and_ne, and_iff_right (coeff_nonneg hp hx k), ne_comm, Ne, iffzero, not_le]

/-! ## Specialization to the Boolean cube with weighted mismatch constraints -/

/-- Column for changing x into z. The index excludes x, so each column
hits a capacity, even for a good state tied forever. -/
def mismatch (x : I → Bool) (z : Target x) (i : I) : ℝ :=
  if x i = z.val i then 0 else 1

def cubeRows (w : I → ℝ) : Rows (I → Bool) := fun x => packing (mismatch x) w

/-- The actual capacity sums in §2, including all targets except x. -/
theorem mem_cubeRows {x : I → Bool} {v : Target x → ℝ} :
    v ∈ cubeRows w x ↔ 0 ≤ v ∧
      ∀ i, ∑ z ∈ Finset.univ.filter (fun z : Target x => x i ≠ z.val i), v z ≤ w i := by
  change (0 ≤ v ∧ ∀ i, load (mismatch x) v i ≤ w i) ↔ _
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [load_apply, Finset.sum_filter]
  have eq (z : Target x) :
      v z * mismatch x z i = if x i ≠ z.val i then v z else 0 := by
    by_cases h : x i = z.val i <;> simp [mismatch, h]
  simp_rw [eq]

theorem cube_regular (G : Finset (I → Bool)) (hw : 0 ≤ w) : Regular G (cubeRows w) := by
  intro x _
  refine ⟨compact_packing (A := mismatch x) ?_ ?_ w, nonempty_packing _ hw,
    fun _ hv => hv.1⟩
  · intro z i
    unfold mismatch
    split <;> norm_num
  · intro z
    obtain ⟨i, hi⟩ := Function.ne_iff.mp z.property
    exact ⟨i, by simp [mismatch, Ne.symm hi]⟩

variable {H : Finset (I → Bool)} {y : I → Bool}

theorem cube_no_jump (hw : 0 ≤ w) (hy : y ∈ H) {k l : ℕ}
    (h : coeff H (cubeRows w) k y = 0) (hkl : k ≤ l) :
    coeff H (cubeRows w) l y = 0 :=
  no_jump (cube_regular H hw) hy h hkl

/-- Exactly a positive prefix followed by zeros, of length at most n. -/
theorem cube_prefix (hw : 0 ≤ w) (hy : y ∈ H) :
    ∃ l ≤ Fintype.card I, ∀ k, (0 < coeff H (cubeRows w) k y ↔ k < l) ∧
      (coeff H (cubeRows w) k y = 0 ↔ l ≤ k) := by
  obtain ⟨_, _, _, l, h₁, h₂, h₃, h⟩ :=
    row_prefix (cube_regular H hw) hy (M := mismatch y) (w := w) rfl
  exact ⟨l, h₁.trans (h₂.trans h₃), h⟩

/-- Count all nonzero objectives, without assuming a stopping time. -/
theorem cube_count (hw : 0 ≤ w) (hy : y ∈ H) :
    let S := {k // coeff H (cubeRows w) k y ≠ 0}
    Finite S ∧ Nat.card S ≤ Fintype.card I := by
  let B := blocks H (coeff H (cubeRows w)) y
  have eq : (fun k => coeff H (cubeRows w) k y) = score (cubeRows w y) B :=
    funext fun k => coeff_eq H (cubeRows w) k hy
  have h := cube_regular H hw y hy
  have bound := lex_block_bound (A := mismatch y) (w := w) h.1 h.2.1
    (blocks_unique H (coeff H (cubeRows w)) y)
  change Finite {k // (fun j => coeff H (cubeRows w) j y) k ≠ 0} ∧
    Nat.card {k // (fun j => coeff H (cubeRows w) j y) k ≠ 0} ≤ _
  rw [eq]
  exact bound

/-- All D_k(x) are empty by k = n, even if we continue forever. -/
theorem cube_stop (hw : 0 ≤ w) (H : Finset (I → Bool)) {k : ℕ}
    (hk : Fintype.card I ≤ k) :
    ∀ y ∈ H, blocks H (coeff H (cubeRows w)) y (k+1) = ∅ := by
  intro y hy
  obtain ⟨l, hl, h⟩ := cube_prefix hw hy
  exact empty_after_zero (cube_regular H hw) ((h k).2.mpr (hl.trans hk))

/-! ## Why one must choose a vertex

With unit capacities let goodness mean that one designated bit is false.
Even when all variables outside the objectives are zero, a final optimizer
can have exponentially many positive entries.
-/

def half (i : I) : Finset (I → Bool) := Finset.univ.filter fun x => x i = false

private theorem half_card (i : I) (hy : y ∈ half i) :
    (Finset.univ.filter fun z : Target y => y i ≠ z.val i).card =
      2 ^ (Fintype.card I - 1) := by
  let b := Finset.univ.filter fun z : Target y => y i ≠ z.val i
  let R := {j : I // j ≠ i}
  let fill (p : R → Bool) (j : I) := if h : j ≠ i then p ⟨j, h⟩ else true
  have hyi : y i = false := (Finset.mem_filter.mp hy).2
  have flip (p : R → Bool) : y i ≠ fill p i := by simp [fill, hyi]
  let f : (R → Bool) → ↥b := fun p =>
    ⟨⟨fill p, fun e => flip p (congrFun e.symm i)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, flip p⟩⟩
  let g : ↥b → R → Bool := fun z j => z.val.val j.val
  have left : Function.LeftInverse g f := by
    intro p
    funext j
    exact dif_pos j.property
  have right : Function.RightInverse g f := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change fill (g z) j = z.val.val j
    by_cases he : j ≠ i
    · exact dif_pos he
    · have hz : y i ≠ z.val.val i := (Finset.mem_filter.mp z.property).2
      rw [hyi] at hz
      rw [not_ne_iff.mp he]
      cases ht : z.val.val i with
      | false => exact False.elim (hz ht.symm)
      | true => simp [fill]
  have card := Fintype.card_congr (⟨f, g, left, right⟩ : (R → Bool) ≃ ↥b)
  have rcard : Fintype.card R = Fintype.card I - 1 := by
    change Fintype.card {j : I // ¬j = i} = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, rcard] at card
  exact card.symm

/-- All mass can be spread uniformly over the entire bad block. -/
private theorem uniform_feasible (i : I) (hy : y ∈ half i) :
    let b := Finset.univ.filter fun z : Target y => y i ≠ z.val i
    ∃ v ∈ cubeRows (1 : I → ℝ) y, mass b v = 1 ∧ (∀ z, 0 < v z ↔ z ∈ b) ∧
      Fintype.card (Pos v) = 2 ^ (Fintype.card I - 1) := by
  intro b
  have card : b.card = 2 ^ (Fintype.card I - 1) := half_card i hy
  have pos : (0 : ℝ) < b.card := Nat.cast_pos.mpr (card.symm ▸ Nat.two_pow_pos _)
  let v : Target y → ℝ := fun z => if z ∈ b then (b.card : ℝ)⁻¹ else 0
  have vn (z : Target y) : 0 ≤ v z := by
    by_cases hz : z ∈ b <;> simp [v, hz, (inv_pos.mpr pos).le]
  have vp (z : Target y) : 0 < v z ↔ z ∈ b := by
    by_cases hz : z ∈ b <;> simp [v, hz, pos]
  have sum : ∑ z ∈ b, v z = 1 := by
    rw [Finset.sum_congr (s₂ := b) (g := fun _ => (b.card : ℝ)⁻¹) rfl
      (fun z hz => if_pos hz), Finset.sum_const, nsmul_eq_mul, mul_inv_cancel pos.ne']
  have total : ∑ z, v z = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ b) (f := v) (fun z _ hz => if_neg hz), sum]
  refine ⟨v, mem_cubeRows.mpr ⟨vn, ?_⟩, sum, vp, ?_⟩
  · intro j
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => vn z)).trans total.le
  · have e : Pos v ≃ ↥b :=
      ⟨fun z => ⟨z.val, (vp _).mp z.property⟩,
       fun z => ⟨z.val, (vp _).mpr z.property⟩, fun _ => rfl, fun _ => rfl⟩
    exact (Fintype.card_congr e).trans ((Fintype.card_coe b).trans card)

private theorem half_block (i : I) (hy : y ∈ half i) (d : ℕ → (I → Bool) → ℝ) :
    blocks (half i) d y 0 = Finset.univ.filter fun z : Target y => y i ≠ z.val i := by
  have hyi : y i = false := (Finset.mem_filter.mp hy).2
  ext z
  rw [mem_bad]
  simp only [half, Finset.mem_filter, Finset.mem_univ, true_and, hyi, ne_eq]
  exact not_congr eq_comm

theorem half_primary (i : I) (hy : y ∈ half i) :
    coeff (half i) (cubeRows (1 : I → ℝ)) 0 y = 1 := by
  rw [coeff_eq _ _ _ hy, score, face, half_block i hy, peak]
  obtain ⟨v, hv, he, _⟩ := uniform_feasible i hy
  apply IsGreatest.csSup_eq
  refine ⟨⟨v, hv, he⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (mem_cubeRows.mp hz).2 i

/-- There is an optimizer with exactly 2^(n−1) positive entries, all in
the first objective. No positive entry is an irrelevant free variable. -/
theorem half_dense_optimizer (i : I) (hy : y ∈ half i) :
    let P := cubeRows (1 : I → ℝ)
    let c := coeff (half i) P
    ∃ v ∈ P y, (∀ k, mass (blocks (half i) c y k) v = c k y) ∧
      (∀ z, 0 < v z ↔ z ∈ blocks (half i) c y 0) ∧
      Fintype.card (Pos v) = 2 ^ (Fintype.card I - 1) := by
  intro P c
  obtain ⟨v, hv, hm, hp, hc⟩ := uniform_feasible i hy
  have reg : Regular (half i) P := cube_regular _ (fun _ => zero_le_one)
  have first : blocks (half i) c y 1 = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro z hz
    obtain ⟨hg, _, lt⟩ := mem_cheaper.mp hz
    exact lt.ne ((half_primary i hg).trans (half_primary i hy).symm)
  have empty (k : ℕ) : blocks (half i) c y (k+1) = ∅ := by
    cases k with
    | zero => exact first
    | succ j =>
      exact empty_after_zero reg
        (no_jump reg hy (coeff_empty reg hy first) (Nat.succ_le_succ (Nat.zero_le j)))
  refine ⟨v, hv, ?_, by rw [half_block i hy]; exact hp, hc⟩
  intro k
  cases k with
  | zero =>
    rw [half_block i hy]
    exact hm.trans (half_primary i hy).symm
  | succ k =>
    rw [empty k]
    exact (Finset.sum_empty (f := v)).trans (coeff_empty reg hy (empty k)).symm

/-- The stronger assertion for arbitrary final optimizers fails from
dimension three on, even with unit capacities and no unused positive mass. -/
theorem half_nonvertex (i : I) (hy : y ∈ half i) (hn : 3 ≤ Fintype.card I) :
    let P := cubeRows (1 : I → ℝ)
    let c := coeff (half i) P
    ∃ v ∈ P y, (∀ k, v ∈ face (P y) (blocks (half i) c y) k) ∧
      Fintype.card I < Fintype.card (Pos v) ∧ v ∉ (P y).extremePoints ℝ := by
  intro P c
  obtain ⟨v, hv, hm, _, card⟩ := half_dense_optimizer i hy
  have grow : ∀ n : ℕ, 3 ≤ n → n < 2 ^ (n - 1) := by
    intro n h
    induction n, h using Nat.le_induction with
    | base => norm_num
    | succ n h ih =>
      rw [show n + 1 - 1 = n - 1 + 1 by omega, pow_succ]
      omega
  have large := (grow _ hn).trans_eq card.symm
  refine ⟨v, hv, ?_, large, fun he => ?_⟩
  · intro k
    exact mem_face_iff.mpr ⟨hv, fun j _ => (hm j).trans (coeff_eq _ _ j hy)⟩
  exact (not_le_of_gt large) ((extreme_support_card (A := mismatch y) (w := 1) he).trans
    (Fintype.card_subtype_le _))

end VanishDim
end

#print axioms VanishDim.extreme_active_independent
#print axioms VanishDim.extreme_independent
#print axioms VanishDim.extreme_iff_active_independent
#print axioms VanishDim.extreme_support_card
#print axioms VanishDim.compact_packing
#print axioms VanishDim.mem_face_iff
#print axioms VanishDim.face_vertex_iff
#print axioms VanishDim.lex_vertex
#print axioms VanishDim.lex_block_bound
#print axioms VanishDim.blocks_unique
#print axioms VanishDim.coeff_eq
#print axioms VanishDim.coeff_unique
#print axioms VanishDim.no_jump
#print axioms VanishDim.tail_after_stop
#print axioms VanishDim.row_prefix
#print axioms VanishDim.mem_cubeRows
#print axioms VanishDim.cube_regular
#print axioms VanishDim.cube_no_jump
#print axioms VanishDim.cube_prefix
#print axioms VanishDim.cube_count
#print axioms VanishDim.cube_stop
#print axioms VanishDim.half_primary
#print axioms VanishDim.half_dense_optimizer
#print axioms VanishDim.half_nonvertex
