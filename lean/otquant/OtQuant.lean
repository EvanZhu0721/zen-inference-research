import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped BigOperators Topology Classical

noncomputable section
namespace OtQuant

/-! Quantitative form of the capped loss in outcome-test (1).
The index type need not consist of distinct posterior values. -/

variable {Y : Type*} [Fintype Y] {k : ℕ} [NeZero k]

def phi (u : ℝ) : ℝ := 1 - Real.sqrt (1 - u ^ 2)

@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]

theorem phi_nonneg (u : ℝ) : 0 ≤ phi u := by
  apply sub_nonneg.mpr
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg u]⟩

theorem phi_le_one (u : ℝ) : phi u ≤ 1 :=
  sub_le_self _ (Real.sqrt_nonneg _)

theorem half_sq_le_phi {u : ℝ} (hu : |u| ≤ 1) : u ^ 2 / 2 ≤ phi u := by
  have h : u ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left (abs_nonneg u) hu 2
  unfold phi
  have hs : Real.sqrt (1 - u ^ 2) ≤ 1 - u ^ 2 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (u ^ 2)]⟩
  linarith

def info (p b : Y → ℝ) : ℝ := ∑ i, p i * phi (b i)

def nearest (u : ℝ) (z : Fin k → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun j => (u - z j) ^ 2 / 2)

def loss (h u : ℝ) (z : Fin k → ℝ) : ℝ := min (nearest u z) (h * phi u)

def risk (p b : Y → ℝ) (h : ℝ) (z : Fin k → ℝ) : ℝ :=
  ∑ i, p i * loss h (b i) z

theorem loss_nonneg {h : ℝ} (hh : 0 ≤ h) (u : ℝ) (z : Fin k → ℝ) :
    0 ≤ loss h u z :=
  le_min (le_inf' _ _ fun _ _ => by positivity) (mul_nonneg hh (phi_nonneg _))

theorem loss_stop (h u : ℝ) (z : Fin k → ℝ) (j : Fin k) :
    loss h u z ≤ (u - z j) ^ 2 / 2 :=
  (min_le_left _ _).trans (inf'_le (fun t => (u - z t) ^ 2 / 2) (mem_univ j))

theorem loss_more (h u : ℝ) (z : Fin k → ℝ) : loss h u z ≤ h * phi u :=
  min_le_right _ _

theorem info_nonneg {p : Y → ℝ} (hp : ∀ i, 0 ≤ p i) (b : Y → ℝ) : 0 ≤ info p b :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (phi_nonneg _)

theorem info_le_one {p : Y → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (b : Y → ℝ) : info p b ≤ 1 :=
  (sum_le_sum fun i _ => mul_le_of_le_one_right (hp i) (phi_le_one (b i))).trans hs.le

theorem risk_nonneg {p : Y → ℝ} (hp : ∀ i, 0 ≤ p i) (b : Y → ℝ)
    {h : ℝ} (hh : 0 ≤ h) (z : Fin k → ℝ) : 0 ≤ risk p b h z :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (loss_nonneg hh _ z)

theorem risk_le {p : Y → ℝ} (hp : ∀ i, 0 ≤ p i) (b : Y → ℝ)
    (h : ℝ) (z : Fin k → ℝ) : risk p b h z ≤ h * info p b := by
  unfold info risk
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_left_comm h]
    exact mul_le_mul_of_nonneg_left (loss_more _ _ _) (hp _)

/-- One representative can be strictly closer than R to at most one selected point.
Ties at exactly R count as misses. -/
theorem packing {S : Finset Y} {b : Y → ℝ} {R : ℝ}
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * R ≤ |b i - b j|) (z : Fin k → ℝ) :
    ∃ T : Finset Y, T ⊆ S ∧ S.card - k ≤ T.card ∧
      ∀ i ∈ T, ∀ j, R ≤ |b i - z j| := by
  let near (i : Y) := ∃ j, |b i - z j| < R
  let C := S.filter near
  let f (i : Y) := if h : near i then h.choose else (0 : Fin k)
  have hf (i) (hi : i ∈ C) : |b i - z (f i)| < R := by
    have hn := (mem_filter.mp hi).2
    simpa [f, hn] using hn.choose_spec
  have hc : C.card ≤ k := by
    rw [← Fintype.card_fin k, ← card_univ]
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro i hi j hj he
    by_contra hne
    have ht := abs_sub_le (b i) (z (f i)) (b j)
    rw [he, abs_sub_comm (z (f j))] at ht
    have hi' := hf i hi
    rw [he] at hi'
    linarith [hf j hj, sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne]
  refine ⟨S \ C, sdiff_subset, (Nat.sub_le_sub_left hc _).trans (le_card_sdiff C S), ?_⟩
  intro i hi j
  exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, j, h⟩)

/-- A subset suffices. All other letters, including duplicates, may be ignored. -/
theorem separated {p b : Y → ℝ} (hp : ∀ i, 0 ≤ p i) {h m a R : ℝ}
    (hh : 0 ≤ h) (hm : 0 ≤ m) (ha : 0 ≤ a) (hr : 0 ≤ R)
    (S : Finset Y) (mass : ∀ i ∈ S, m ≤ p i)
    (mag : ∀ i ∈ S, a ≤ |b i| ∧ |b i| ≤ 1)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * R ≤ |b i - b j|) (z : Fin k → ℝ) :
    ((S.card - k : ℕ) : ℝ) * (m * min (R ^ 2 / 2) (h * (a ^ 2 / 2))) ≤ risk p b h z := by
  obtain ⟨T, hT, hsize, far⟩ := packing sep z
  let c := m * min (R ^ 2 / 2) (h * (a ^ 2 / 2))
  calc
    _ ≤ (T.card : ℝ) * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (by positivity)
    _ = ∑ _i ∈ T, c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, p i * loss h (b i) z := by
      apply sum_le_sum
      intro i hi
      obtain ⟨ha', hb⟩ := mag i (hT hi)
      apply mul_le_mul (mass i (hT hi)) _ (by positivity) (hp i)
      refine le_min ((min_le_left _ _).trans (le_inf' _ _ ?_))
        ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ hh))
      · intro j _
        have ht := pow_le_pow_left hr (far i hi j) 2
        rw [sq_abs] at ht
        linarith
      · have ht := pow_le_pow_left ha ha' 2
        rw [sq_abs] at ht
        exact le_trans (by linarith : a ^ 2 / 2 ≤ b i ^ 2 / 2) (half_sq_le_phi hb)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ =>
      mul_nonneg (hp i) (loss_nonneg hh _ z)

/-- Only positive-mass letters with nonzero posterior enter the count. -/
def active (p b : Y → ℝ) : Finset Y := univ.filter fun i => 0 < p i ∧ b i ≠ 0

def values (p b : Y → ℝ) : Finset ℝ := (active p b).image b

private theorem extract {p b : Y → ℝ} (hd : 0 < (values p b).card) :
    ∃ S ⊆ active p b, S.card = (values p b).card ∧ Set.InjOn b S := by
  have he (v) (hv : v ∈ values p b) : ∃ i ∈ active p b, b i = v := mem_image.mp hv
  obtain ⟨v, hv⟩ := card_pos.mp hd
  let f (x : ℝ) := if h : x ∈ values p b then (he x h).choose else (he v hv).choose
  have hf (x) (hx : x ∈ values p b) : f x ∈ active p b ∧ b (f x) = x := by
    simpa [f, hx] using (he x hx).choose_spec
  have hi : Set.InjOn f ↑(values p b) := by
    intro x hx y hy hxy
    exact (hf x hx).2.symm.trans ((congrArg b hxy).trans (hf y hy).2)
  refine ⟨(values p b).image f, ?_, card_image_of_injOn hi, ?_⟩
  · intro i h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact (hf x hx).1
  · intro i hi j hj h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    exact congrArg f ((hf x hx).2.symm.trans (h.trans (hf y hy).2))

/-- Empty minima are used only for vacuous constraints. -/
def floorOn {I : Type*} (S : Finset I) (f : I → ℝ) : ℝ :=
  if h : S.Nonempty then S.inf' h f else 1

private theorem floor_le {I : Type*} {S : Finset I} (f : I → ℝ) {i} (hi : i ∈ S) :
    floorOn S f ≤ f i := by
  rw [floorOn, dif_pos (show S.Nonempty from ⟨i, hi⟩)]
  exact inf'_le _ hi

private theorem floor_pos {I : Type*} {S : Finset I} {f : I → ℝ}
    (hf : ∀ i ∈ S, 0 < f i) : 0 < floorOn S f := by
  unfold floorOn
  split
  · rename_i hs
    obtain ⟨i, hi, h⟩ := exists_mem_eq_inf' hs f
    rw [h]
    exact hf i hi
  · exact zero_lt_one

def pairs (p b : Y → ℝ) : Finset (Y × Y) :=
  (active p b ×ˢ active p b).filter (fun ij => b ij.1 ≠ b ij.2)

/-- An explicit certificate, independent of the representatives. -/
def bound (p b : Y → ℝ) (k : ℕ) : ℝ :=
  let m := floorOn (active p b) p
  let a := floorOn (active p b) fun i => |b i|
  let R := floorOn (pairs p b) fun ij => |b ij.1 - b ij.2| / 2
  (((values p b).card - k : ℕ) : ℝ) *
    (m * min (R ^ 2 / 2) (info p b * (a ^ 2 / 2)))

theorem uniform_gap {p b : Y → ℝ} (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, |b i| ≤ 1)
    (hd : k < (values p b).card) :
    0 < info p b ∧ 0 < bound p b k ∧
      ∀ z : Fin k → ℝ, bound p b k ≤ risk p b (info p b) z := by
  obtain ⟨S, hs, hc, hi⟩ := extract (Nat.zero_le k |>.trans_lt hd)
  have ha (i) (h : i ∈ active p b) := (mem_filter.mp h).2
  have hm := floor_pos (S := active p b) (f := p) fun i h => (ha i h).1
  have hu := floor_pos (S := active p b) (f := fun i => |b i|)
    fun i h => abs_pos.mpr (ha i h).2
  have hr := floor_pos (S := pairs p b) (f := fun ij => |b ij.1 - b ij.2| / 2)
    fun _ h => half_pos (abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp h).2))
  have hh : 0 < info p b := by
    obtain ⟨i, h⟩ := card_pos.mp (hc.symm ▸ Nat.lt_of_le_of_lt (Nat.zero_le k) hd : 0 < S.card)
    obtain ⟨h1, h2⟩ := ha i (hs h)
    exact sum_pos' (fun j _ => mul_nonneg (hp j) (phi_nonneg _))
      ⟨i, mem_univ _, mul_pos h1 ((half_pos (sq_pos_of_ne_zero h2)).trans_le (half_sq_le_phi (hb i)))⟩
  refine ⟨hh, ?_, ?_⟩
  · have hn : 0 < ((values p b).card - k : ℕ) := Nat.sub_pos_of_lt hd
    unfold bound
    dsimp only
    positivity
  · intro z
    unfold bound
    rw [← hc]
    refine separated hp hh.le hm.le hu.le hr.le S (fun _ h => floor_le _ (hs h))
      (fun i h => ⟨floor_le _ (hs h), hb i⟩) ?_ z
    intro i hi' j hj hne
    have h : (i, j) ∈ pairs p b := mem_filter.mpr
      ⟨mem_product.mpr ⟨hs hi', hs hj⟩, fun he => hne (hi hi' hj he)⟩
    have ht := floor_le (fun ij => |b ij.1 - b ij.2| / 2) h
    dsimp only at ht
    linarith

/-! The actual minimum over the closed cube. -/

abbrev Box (k : ℕ) := Fin k → Set.Icc (-1 : ℝ) 1

def point (z : Box k) : Fin k → ℝ := fun j => (z j).1

private theorem at_phi {X : Type*} [TopologicalSpace X] {x : X} {u : X → ℝ}
    (hu : ContinuousAt u x) : ContinuousAt (fun t => phi (u t)) x :=
  continuousAt_const.sub (continuousAt_const.sub (hu.pow 2)).sqrt

private theorem at_loss {X : Type*} [TopologicalSpace X] {x : X} {u : X → ℝ}
    {z : X → Fin k → ℝ} {h : ℝ} (hu : ContinuousAt u x)
    (hz : ∀ j, ContinuousAt (fun t => z t j) x) :
    ContinuousAt (fun t => loss h (u t) (z t)) x := by
  have hn : ContinuousAt (fun t => nearest (u t) (z t)) x :=
    Tendsto.finset_inf'_nhds_apply (f := fun j t => (u t - z t j) ^ 2 / 2)
      univ_nonempty (fun j _ => (((hu.sub (hz j)).pow 2).div_const 2).tendsto)
  exact hn.min (continuousAt_const.mul (at_phi hu))

theorem minimum_exists (p b : Y → ℝ) (h : ℝ) (k : ℕ) [NeZero k] :
    ∃ z : Box k, ∀ w : Box k, risk p b h (point z) ≤ risk p b h (point w) := by
  have hc : Continuous (fun z : Box k => risk p b h (point z)) := by
    apply continuous_finset_sum
    intro i _
    apply continuous_iff_continuousAt.mpr
    intro z
    exact continuousAt_const.mul (at_loss continuousAt_const (fun j =>
      (continuous_subtype_val.comp (continuous_apply j)).continuousAt))
  let z₀ : Box k := fun _ => ⟨0, by constructor <;> norm_num⟩
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn
    (show (Set.univ : Set (Box k)).Nonempty from ⟨z₀, Set.mem_univ _⟩) hc.continuousOn
  exact ⟨z, fun w => hz (Set.mem_univ w)⟩

def delta (p b : Y → ℝ) (h : ℝ) (k : ℕ) [NeZero k] : ℝ :=
  risk p b h (point (minimum_exists p b h k).choose)

theorem delta_le (p b : Y → ℝ) (h : ℝ) (z : Box k) :
    delta p b h k ≤ risk p b h (point z) :=
  (minimum_exists p b h k).choose_spec z

theorem strict_margin {p b : Y → ℝ} (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, |b i| ≤ 1)
    (hd : k < (values p b).card) :
    0 < bound p b k ∧ bound p b k ≤ delta p b (info p b) k ∧
    delta p b (info p b) k ≤ info p b ^ 2 := by
  obtain ⟨_, h, hu⟩ := uniform_gap hp hb hd
  rw [sq]
  exact ⟨h, hu _, risk_le hp b _ _⟩

/-- The count is sharp. Zero posterior letters spend no representative. -/
theorem delta_pos_iff {p b : Y → ℝ} (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, |b i| ≤ 1) :
    0 < delta p b (info p b) k ↔ k < (values p b).card := by
  constructor
  · intro hd
    by_contra! he
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(values p b) ≤ Fintype.card (Fin k) by
        simpa only [Fintype.card_coe, Fintype.card_fin] using he)
    have hv (v : ↥(values p b)) : v.val ∈ Set.Icc (-1 : ℝ) 1 := by
      obtain ⟨i, _, hi⟩ := mem_image.mp v.property
      rw [← hi]
      exact abs_le.mp (hb i)
    let g (v : ↥(values p b)) : Set.Icc (-1 : ℝ) 1 := ⟨v, hv v⟩
    let d : Box k := fun _ => ⟨0, by constructor <;> norm_num⟩
    let z : Box k := Function.extend e g d
    apply (not_le_of_gt hd)
    refine (delta_le p b _ z).trans (sum_nonpos ?_)
    intro i _
    by_cases hi : p i = 0
    · simp [hi]
    apply mul_nonpos_of_nonneg_of_nonpos (hp i)
    by_cases hu : b i = 0
    · exact (loss_more _ _ _).trans (by simp [hu])
    let v : ↥(values p b) := ⟨b i, mem_image_of_mem b
      (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hp i) (Ne.symm hi), hu⟩)⟩
    have hz : point z (e v) = b i := congrArg Subtype.val (e.injective.extend_apply g d v)
    exact (loss_stop _ _ _ (e v)).trans (by simp [hz])
  · intro hd
    obtain ⟨hm, hl, _⟩ := strict_margin hp hb hd
    exact hm.trans_le hl

/-! Scalar identities used both for one letter and for a node of an adaptive tree. -/

namespace Tree

def prob (a b : ℝ) := (a + b) / 2
def mean (a b : ℝ) := (a - b) / (a + b)
def potential (a b : ℝ) := prob a b - Real.sqrt (a * b)
def arc (u : ℝ) := Real.sqrt (1 - u ^ 2)

variable {a b u : ℝ}

theorem arc_sq (hu : |u| ≤ 1) : arc u ^ 2 = 1 - u ^ 2 := by
  have ht := pow_le_pow_left (abs_nonneg _) hu 2
  rw [sq_abs, one_pow] at ht
  exact Real.sq_sqrt (by linarith)

theorem node (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ prob a b ∧ |mean a b| ≤ 1 ∧ prob a b * mean a b = (a - b) / 2 ∧
    Real.sqrt (a * b) = prob a b * arc (mean a b) ∧
    potential a b = prob a b * phi (mean a b) := by
  have hp : 0 ≤ prob a b := by unfold prob; positivity
  have hu : |mean a b| ≤ 1 ∧ prob a b * mean a b = (a - b) / 2 := by
    unfold prob mean
    rcases (add_nonneg ha hb).eq_or_lt with hs | hs
    · have h1 : a = 0 := by linarith
      have h2 : b = 0 := by linarith
      simp [h1, h2]
    constructor
    · rw [abs_div, abs_of_pos hs, div_le_iff hs, one_mul]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · field_simp
      ring
  have hs : Real.sqrt (a * b) = prob a b * arc (mean a b) := by
    have ht : prob a b ^ 2 * (1 - mean a b ^ 2) = a * b := by
      rw [mul_sub, mul_one, ← mul_pow, hu.2, prob]
      ring
    rw [← ht, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp]
    rfl
  refine ⟨hp, hu.1, hu.2, hs, ?_⟩
  rw [potential, hs, phi, mul_sub, mul_one]
  rfl

end Tree

/-! Raw two-row experiments. Neither strict positivity nor a common support is required. -/

abbrev Rows (Y : Type*) := (Y → ℝ) × (Y → ℝ)

def law (q : Rows Y) : Prop :=
  (∀ i, 0 ≤ q.1 i ∧ 0 ≤ q.2 i) ∧ (∑ i, q.1 i) = 1 ∧ (∑ i, q.2 i) = 1

def mass (q : Rows Y) (i : Y) : ℝ := Tree.prob (q.1 i) (q.2 i)

def post (q : Rows Y) (i : Y) : ℝ := Tree.mean (q.1 i) (q.2 i)

def H (q : Rows Y) : ℝ := info (mass q) (post q)

theorem law_facts {q : Rows Y} (hq : law q) :
    (∀ i, 0 ≤ mass q i) ∧ (∑ i, mass q i) = 1 ∧ (∀ i, |post q i| ≤ 1) := by
  have ht (i) := Tree.node (hq.1 i).1 (hq.1 i).2
  refine ⟨fun i => (ht i).1, ?_, fun i => (ht i).2.1⟩
  unfold mass Tree.prob
  rw [← sum_div, sum_add_distrib, hq.2.1, hq.2.2]
  norm_num

theorem hellinger {q : Rows Y} (hq : law q) :
    H q = 1 - ∑ i, Real.sqrt (q.1 i * q.2 i) := by
  calc
    H q = ∑ i, (mass q i - Real.sqrt (q.1 i * q.2 i)) :=
      sum_congr rfl fun i _ => (Tree.node (hq.1 i).1 (hq.1 i).2).2.2.2.2.symm
    _ = _ := by rw [sum_sub_distrib, (law_facts hq).2.1]

/-- At zero total mass, boundedness replaces continuity of the posterior. -/
private theorem weighted_continuous {X : Type*} [TopologicalSpace X]
    {q : X → Rows Y} (hc : Continuous q) (i : Y)
    {g : X → ℝ} (C : ℝ) (hC : ∀ x, |g x| ≤ C)
    (hg : ∀ x, ContinuousAt (fun y => post (q y) i) x → ContinuousAt g x) :
    Continuous (fun x => mass (q x) i * g x) := by
  have h1 := (continuous_apply i).comp hc.fst
  have h2 := (continuous_apply i).comp hc.snd
  have hp : Continuous (fun x => mass (q x) i) := (h1.add h2).div_const 2
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hs : (q x).1 i + (q x).2 i = 0
  · have hm : mass (q x) i = 0 := by simp [mass, Tree.prob, hs]
    have ht : Tendsto (fun y => |mass (q y) i| * C) (𝓝 x) (𝓝 0) := by
      simpa only [hm, abs_zero, zero_mul] using (hp.abs.mul continuous_const).tendsto x
        (f := fun y => |mass (q y) i| * C)
    have h (y : X) : |mass (q y) i * g y| ≤ |mass (q y) i| * C := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg _)
    unfold ContinuousAt
    simp only [hm, zero_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht.neg) ht
      (fun y => (abs_le.mp (h y)).1) (fun y => (abs_le.mp (h y)).2)
  · exact hp.continuousAt.mul (hg x
      ((h1.sub h2).continuousAt.div (h1.add h2).continuousAt hs))

theorem continuous_H : Continuous (H (Y := Y)) := by
  apply continuous_finset_sum
  intro i _
  exact weighted_continuous continuous_id i 1
    (fun _ => by rw [abs_of_nonneg (phi_nonneg _)]; exact phi_le_one _)
    (fun _ hu => at_phi hu)

theorem joint_risk {h : ℝ} (hh : 0 ≤ h) :
    Continuous (fun x : Rows Y × Box k => risk (mass x.1) (post x.1) h (point x.2)) := by
  apply continuous_finset_sum
  intro i _
  refine weighted_continuous continuous_fst i h (fun x => ?_) (fun x hu => ?_)
  · rw [abs_of_nonneg (loss_nonneg hh _ _)]
    exact (loss_more _ _ _).trans (mul_le_of_le_one_right hh (phi_le_one _))
  · exact at_loss hu (fun j => (continuous_subtype_val.comp
      ((continuous_apply j).comp continuous_snd)).continuousAt)

/-- The cap parameter stays fixed as in (2). No continuity of an optimizer is used. -/
theorem continuous_delta {h : ℝ} (hh : 0 ≤ h) (k : ℕ) [NeZero k] :
    Continuous (fun q : Rows Y => delta (mass q) (post q) h k) := by
  let F (x : Rows Y × Box k) := risk (mass x.1) (post x.1) h (point x.2)
  have hc : Continuous F := joint_risk hh
  let opt (q : Rows Y) := (minimum_exists (mass q) (post q) h k).choose
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hs : ({q} : Set (Rows Y)) ×ˢ (Set.univ : Set (Box k)) ⊆ {x | a < F x} := by
      rintro ⟨r, z⟩ ⟨hr, _⟩
      change r = q at hr
      subst r
      exact ha.trans_le (delta_le _ _ _ z)
    obtain ⟨u, v, hu, _, hq, hv, ht⟩ := generalized_tube_lemma
      isCompact_singleton isCompact_univ (isOpen_lt continuous_const hc) hs
    exact (hu.eventually_mem (hq (Set.mem_singleton q))).mono fun r hr =>
      ht (show (r, opt r) ∈ u ×ˢ v from ⟨hr, hv (Set.mem_univ _)⟩)
  · intro a ha
    have ht : Continuous (fun r => F (r, opt q)) :=
      hc.comp (continuous_id.prod_mk continuous_const)
    exact (ht.continuousAt.eventually (gt_mem_nhds ha)).mono fun r hr =>
      (delta_le _ _ _ (opt q)).trans_lt hr

/-- A whole neighborhood works simultaneously for every vector in the cube.
The two rows may acquire new support. -/
theorem menu_neighborhood {q : Rows Y} (hq : law q)
    (hd : k < (values (mass q) (post q)).card) :
    let d := delta (mass q) (post q) (H q) k
    0 < H q ∧ 0 < d ∧ d ≤ 1 ∧
    ∀ᶠ r in 𝓝 q, |H r - H q| ≤ H q * d / 64 ∧
      ∀ z : Box k, 3 * d / 4 ≤ risk (mass r) (post r) (H q) (point z) := by
  obtain ⟨hp, hs, hb⟩ := law_facts hq
  have hh : 0 < H q := (uniform_gap hp hb hd).1
  let d := delta (mass q) (post q) (H q) k
  have hd' : 0 < d := (delta_pos_iff hp hb).mpr hd
  have h1 : H q ≤ 1 := info_le_one hp hs _
  have hd1 : d ≤ 1 := (strict_margin hp hb hd).2.2.trans (by
    change H q ^ 2 ≤ 1
    nlinarith)
  refine ⟨hh, hd', hd1, ?_⟩
  have ht : ∀ᶠ r in 𝓝 q, |H r - H q| < H q * d / 64 :=
    (continuous_H.sub (continuous_const (y := H q))).abs.continuousAt.eventually
      (gt_mem_nhds (by simp only [sub_self, abs_zero]; positivity))
  have hu : ∀ᶠ r in 𝓝 q, 3 * d / 4 < delta (mass r) (post r) (H q) k :=
    (continuous_delta hh.le k).continuousAt.eventually
      (lt_mem_nhds (by change 3 * d / 4 < d; linarith))
  exact (ht.and hu).mono fun r hr => ⟨hr.1.le, fun z =>
    hr.2.le.trans (delta_le _ _ _ z)⟩

/-! The family in the final section. The numerical constant below uses r ≥ 3. -/

theorem adjacent_bound {p b : Y → ℝ} {r : ℕ}
    (hr : 3 ≤ r) (hc : Fintype.card Y = r)
    (hs : ∑ i, p i = 1) (hm : ∀ i, 1 / (3 * (r : ℝ)) ≤ p i)
    (hb : ∀ i, 1 / 4 ≤ |b i| ∧ |b i| ≤ 1)
    (sep : ∀ i j, i ≠ j → 1 / (4 * (r : ℝ)) ≤ |b i - b j|) :
    1 / 32 ≤ info p b ∧
    ((r - k : ℕ) : ℝ) / (384 * (r : ℝ) ^ 3) ≤ delta p b (info p b) k := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hp (i) : 0 ≤ p i := le_trans (by positivity) (hm i)
  have hu (i) : 1 / 32 ≤ phi (b i) := by
    have ht := pow_le_pow_left (by norm_num : (0 : ℝ) ≤ 1/4) (hb i).1 2
    rw [sq_abs] at ht
    exact le_trans (by linarith : 1 / 32 ≤ b i ^ 2 / 2) (half_sq_le_phi (hb i).2)
  have hh : 1 / 32 ≤ info p b := by
    calc
      _ = ∑ i, p i * (1 / 32) := by rw [← sum_mul, hs, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hp i)
  let R := 1 / (8 * (r : ℝ))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR' : R ≤ 1 / 24 := (div_le_iff (by positivity : 0 < 8 * (r : ℝ))).mpr (by linarith)
  have hcap : R ^ 2 / 2 ≤ info p b * ((1 / 4) ^ 2 / 2) := by
    nlinarith [pow_le_pow_left hR hR' 2]
  have hl := separated hp (info_nonneg hp b) (by positivity : (0 : ℝ) ≤ 1 / (3 * r))
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hR univ (fun i _ => hm i) (fun i _ => hb i)
    (fun i _ j _ h => le_trans (by dsimp [R]; ring_nf; exact le_rfl) (sep i j h))
    (point (minimum_exists p b (info p b) k).choose)
  rw [card_univ, hc, min_eq_left hcap] at hl
  refine ⟨hh, le_trans (le_of_eq ?_) hl⟩
  dsimp [R]
  ring

def rowsOf (p b : Y → ℝ) : Rows Y :=
  (fun i => p i * (1 + b i), fun i => p i * (1 - b i))

theorem rowsOf_spec {p b : Y → ℝ} (hp : ∀ i, 0 < p i) (hb : ∀ i, |b i| < 1)
    (hs : ∑ i, p i = 1) (h0 : ∑ i, p i * b i = 0) :
    law (rowsOf p b) ∧ (∀ i, 0 < (rowsOf p b).1 i ∧ 0 < (rowsOf p b).2 i) ∧
      mass (rowsOf p b) = p ∧ post (rowsOf p b) = b := by
  have ht (i) : 0 < (rowsOf p b).1 i ∧ 0 < (rowsOf p b).2 i := by
    obtain ⟨h1, h2⟩ := abs_lt.mp (hb i)
    exact ⟨mul_pos (hp i) (by linarith : 0 < 1 + b i), mul_pos (hp i) (sub_pos.mpr h2)⟩
  refine ⟨⟨fun i => ⟨(ht i).1.le, (ht i).2.le⟩, ?_, ?_⟩, ht, ?_, ?_⟩
  · simp only [rowsOf, mul_add, mul_one, sum_add_distrib, hs, h0, add_zero]
  · simp only [rowsOf, mul_sub, mul_one, sum_sub_distrib, hs, h0, sub_zero]
  · funext i
    dsimp [mass, Tree.prob, rowsOf]
    ring
  · funext i
    apply (div_eq_iff (add_pos (ht i).1 (ht i).2).ne').mpr
    dsimp [rowsOf]
    ring

namespace Grid

variable {n m : ℕ} {r : ℝ}

def magnitude (r : ℝ) (i : Fin n) := 1 / 4 + (i.val : ℝ) / (4 * r)

def total (r : ℝ) (n : ℕ) := ∑ i : Fin n, magnitude r i

theorem limits (hr : 0 < r) (hn : (n : ℝ) ≤ r) (i : Fin n) :
    1 / 4 ≤ magnitude r i ∧ magnitude r i ≤ 1 / 2 := by
  have hi : (i.val : ℝ) ≤ r := (Nat.cast_le.mpr i.isLt.le).trans hn
  unfold magnitude
  have ht : (i.val : ℝ) / (4 * r) ≤ 1 / 4 :=
    (div_le_iff (by positivity : 0 < 4 * r)).mpr (by linarith)
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

theorem totals (hr : 0 < r) (hn : (n : ℝ) ≤ r) :
    (n : ℝ) * (1 / 4) ≤ total r n ∧ total r n ≤ (n : ℝ) * (1 / 2) := by
  constructor
  · simpa [total, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => (limits hr hn (i : Fin n)).1)
  · simpa [total, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => (limits hr hn (i : Fin n)).2)

theorem spacing (hr : 0 < r) (i j : Fin n) (hne : i ≠ j) :
    1 / (4 * r) ≤ |magnitude r i - magnitude r j| := by
  have ht (u v : Fin n) (h : u < v) : 1 / (4 * r) ≤ magnitude r v - magnitude r u := by
    have hv : (u.val : ℝ) + 1 ≤ v.val := by exact_mod_cast (show u.val + 1 ≤ v.val from h)
    unfold magnitude
    rw [add_sub_add_left_eq_sub, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]
    exact (ht i j h).trans (le_abs_self _)
  · exact (ht j i h).trans (le_abs_self _)

def bias (r : ℝ) : Fin n ⊕ Fin m → ℝ := Sum.elim (fun i => -magnitude r i) (magnitude r)

theorem cross (hr : 3 ≤ r) {u v : ℝ} (hu : 1/4 ≤ u) (hv : 1/4 ≤ v) :
    1 / (4 * r) ≤ |-u - v| := by
  have hp : 0 < 4 * r := by linarith
  exact le_trans ((div_le_iff hp).mpr (by nlinarith : 1 ≤ -(-u - v) * (4 * r))) (neg_le_abs _)

/-- Total masses are proportional to the opposite side's average magnitude.
Within a side the individual masses are equal. -/
def weights (r : ℝ) : Fin n ⊕ Fin m → ℝ :=
  let D := (n : ℝ) * total r m + m * total r n
  Sum.elim (fun _ => total r m / D) (fun _ => total r n / D)

theorem construction (hn : 0 < n) (hm : 0 < m) (hr : 3 ≤ r)
    (hs : (n : ℝ) + m = r) :
    let p := weights (n := n) (m := m) r
    let b := bias (n := n) (m := m) r
    (∑ i, p i) = 1 ∧ (∑ i, p i * b i) = 0 ∧
      (∀ i, 1 / (3 * r) ≤ p i) ∧
      (∀ i, 1 / 4 ≤ |b i| ∧ |b i| ≤ 1 / 2) ∧
      (∀ i j, i ≠ j → 1 / (4 * r) ≤ |b i - b j|) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr' : 0 < r := by linarith
  have hnr : (n : ℝ) ≤ r := by linarith
  have hmr : (m : ℝ) ≤ r := by linarith
  obtain ⟨hn1, hn2⟩ := totals hr' hnr
  obtain ⟨hm1, hm2⟩ := totals hr' hmr
  let D := (n : ℝ) * total r m + m * total r n
  have hn0 : 0 < total r n := by linarith
  have hm0 : 0 < total r m := by linarith
  have hd : 0 < D := by dsimp [D]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [weights, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, ← add_div]
    exact div_self hd.ne'
  · rw [Fintype.sum_sum_type]
    simp only [weights, bias, Sum.elim_inl, Sum.elim_inr, ← mul_sum, sum_neg_distrib]
    change total r m / D * (-total r n) + total r n / D * total r m = 0
    ring
  · rintro (_ | _)
    · change 1 / (3 * r) ≤ total r m / D
      rw [div_le_div_iff (by positivity) hd]
      dsimp [D]
      nlinarith [mul_le_mul_of_nonneg_left hm1 hn'.le, mul_le_mul_of_nonneg_left hn2 hm'.le,
        mul_le_mul_of_nonneg_right hnr hm0.le]
    · change 1 / (3 * r) ≤ total r n / D
      rw [div_le_div_iff (by positivity) hd]
      dsimp [D]
      nlinarith [mul_le_mul_of_nonneg_left hn1 hm'.le, mul_le_mul_of_nonneg_left hm2 hn'.le,
        mul_le_mul_of_nonneg_right hmr hn0.le]
  · rintro (i | i)
    · have h := limits hr' hnr i
      simpa only [bias, Sum.elim_inl, abs_neg, abs_of_pos (by linarith : 0 < magnitude r i)]
        using h
    · have h := limits hr' hmr i
      simpa only [bias, Sum.elim_inr, abs_of_pos (by linarith : 0 < magnitude r i)] using h
  · rintro (i | i) (j | j) h
    · simp only [bias, Sum.elim_inl, neg_sub_neg]
      exact spacing hr' j i fun he => h (congrArg Sum.inl he.symm)
    · exact cross hr (limits hr' hnr i).1 (limits hr' hmr j).1
    · rw [abs_sub_comm]
      exact cross hr (limits hr' hnr j).1 (limits hr' hmr i).1
    · exact spacing hr' i j fun he => h (congrArg Sum.inr he)

end Grid

abbrev Alphabet (r : ℕ) := Fin (r / 2) ⊕ Fin (r - r / 2)

def family (r : ℕ) : Rows (Alphabet r) := rowsOf (Grid.weights r) (Grid.bias r)

/-- A concrete law, uniform within each sign, for every alphabet size r ≥ 3. -/
theorem family_bound {r : ℕ} (hr : 3 ≤ r) (k : ℕ) [NeZero k] :
    let q := family r
    Fintype.card (Alphabet r) = r ∧ law q ∧
    (∀ i, 0 < q.1 i ∧ 0 < q.2 i) ∧ 1 / 32 ≤ H q ∧
    ((r - k : ℕ) : ℝ) / (384 * (r : ℝ) ^ 3) ≤ delta (mass q) (post q) (H q) k := by
  have hs : r / 2 + (r - r / 2) = r := by omega
  have hc : Fintype.card (Alphabet r) = r := by
    simpa only [Alphabet, Fintype.card_sum, Fintype.card_fin] using hs
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨h1, h0, hm, hb, ht⟩ :=
    Grid.construction (by omega : 0 < r / 2) (by omega : 0 < r - r / 2) hr'
      (by exact_mod_cast hs)
  have hp (i : Alphabet r) : 0 < Grid.weights r i :=
    lt_of_lt_of_le (by positivity) (hm i)
  obtain ⟨hl, hf, hmass, hpost⟩ :=
    rowsOf_spec hp (fun i => lt_of_le_of_lt (hb i).2 (by norm_num)) h1 h0
  refine ⟨hc, hl, hf, ?_⟩
  dsimp only [H, family]
  rw [hmass, hpost]
  exact adjacent_bound hr hc h1 hm (fun i => ⟨(hb i).1, (hb i).2.trans (by norm_num)⟩) ht

theorem family_count {r : ℕ} (hr : 3 ≤ r) :
    (values (mass (family r)) (post (family r))).card = r := by
  haveI : NeZero (r - 1) := ⟨by omega⟩
  obtain ⟨hc, hl, _, _, hg⟩ := family_bound hr (r - 1)
  have hr0 : 0 < r - (r - 1) := by omega
  obtain ⟨hm, _, hb⟩ := law_facts hl
  have hlt := (delta_pos_iff hm hb (k := r - 1)).mp (lt_of_lt_of_le (by positivity) hg)
  have hle : (values (mass (family r)) (post (family r))).card ≤ r :=
    card_image_le.trans ((card_le_univ _).trans hc.le)
  omega

def scaledMargin (r k : ℕ) [NeZero k] :=
  delta (mass (family r)) (post (family r)) (H (family r)) k / 32

/-- This bounds the numeric term delta/32, without assuming any price comparison. -/
theorem adjacent_rates (hk : 2 ≤ k) :
    1 / (98304 * (k : ℝ) ^ 3) ≤ scaledMargin (k + 1) k ∧
    1 / (98304 * (k : ℝ) ^ 2) ≤ scaledMargin (2 * k) k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h (r : ℕ) (hr : 3 ≤ r) :
      ((r - k : ℕ) : ℝ) / (384 * (r : ℝ) ^ 3) / 32 ≤ scaledMargin r k :=
    div_le_div_of_nonneg_right (family_bound hr k).2.2.2.2 (by norm_num)
  constructor
  · apply le_trans _ (h (k + 1) (by omega))
    rw [show k + 1 - k = 1 by omega, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    have ht := pow_le_pow_left (by positivity : (0 : ℝ) ≤ k + 1)
      (by linarith : (k : ℝ) + 1 ≤ 2 * k) 3
    rw [div_div, div_le_div_iff (by positivity) (by positivity)]
    nlinarith
  · apply le_trans _ (h (2 * k) (by omega))
    rw [show 2 * k - k = k by omega, Nat.cast_mul, Nat.cast_ofNat]
    rw [div_div, div_le_div_iff (by positivity) (by positivity)]
    nlinarith

/-! Fresh finite trees for (4). At a node a and b are reach probabilities
conditional on the positive and negative sign, respectively. All costs are
unnormalized. This makes a node of zero probability harmless. -/

namespace Tree

def residual (z a b : ℝ) := prob a b - (a - b) / 2 * z

/-- An affine lower support at z for interior z. At either endpoint the
expression evaluates to prob a b and is used only on a compatible branch. -/
def score (z a b : ℝ) := prob a b - residual z a b / arc z

variable {a b z : ℝ}

theorem residual_eq (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ) :
    residual z a b = prob a b * (1 - mean a b * z) := by
  rw [residual, mul_sub, mul_one, ← mul_assoc, (node ha hb).2.2.1]

theorem residual_nonneg (hz : |z| ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ residual z a b := by
  have ht : mean a b * z ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_one (node ha hb).2.1 (abs_nonneg _) hz)
  rw [residual_eq ha hb]
  exact mul_nonneg (node ha hb).1 (sub_nonneg.mpr ht)

theorem at_mean (ha : 0 ≤ a) (hb : 0 ≤ b) :
    score (mean a b) a b = potential a b := by
  have ht := (node ha hb).2.2.2.1
  rw [score, potential, residual_eq ha hb, ← sq, ← arc_sq (node ha hb).2.1, ht]
  by_cases h : arc (mean a b) = 0
  · simp [h]
  rw [sq, ← mul_assoc, mul_div_cancel_right₀ _ h]

/-- The missing quadratic follows from the squared chord of the upper unit
semicircle. The compatibility premise will follow from the actual output rows. -/
theorem terminal (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : |z| ≤ 1)
    (fit : arc z = 0 → residual z a b = 0) :
    score z a b + prob a b * ((mean a b - z) ^ 2 / 2) ≤ potential a b := by
  obtain ⟨hp, hu, _, ht, _⟩ := node ha hb
  have chord : (mean a b - z) ^ 2 / 2 + arc (mean a b) * arc z ≤ 1 - mean a b * z := by
    nlinarith [arc_sq hu, arc_sq hz, sq_nonneg (arc (mean a b) - arc z)]
  have hq := mul_le_mul_of_nonneg_left chord hp
  rw [mul_add, ← mul_assoc (prob a b) (arc _), ← ht, ← residual_eq ha hb] at hq
  unfold score potential
  rcases (show 0 ≤ arc z from Real.sqrt_nonneg _).eq_or_lt with h | h
  · have hr := fit h.symm
    rw [← h, mul_zero, add_zero, hr] at hq
    have hv : prob a b * ((mean a b - z) ^ 2 / 2) = 0 :=
      le_antisymm hq (by positivity)
    have ht0 : Real.sqrt (a * b) = 0 := by
      rcases mul_eq_zero.mp hv with h0 | h0
      · rw [ht, h0, zero_mul]
      · have he : mean a b = z := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
        rw [ht, he, ← h, mul_zero]
    simp [hv, ht0, hr]
  · have h1 : arc z ≤ 1 := sub_nonneg.mp (phi_nonneg z)
    have hv := mul_le_of_le_one_right
      (by positivity : 0 ≤ prob a b * ((mean a b - z) ^ 2 / 2)) h1
    have hi : prob a b * ((mean a b - z) ^ 2 / 2) + Real.sqrt (a * b) ≤ residual z a b / arc z :=
      (le_div_iff h).mpr (by rw [add_mul]; linarith)
    linarith

/-- Equation (3) in reach probabilities. -/
theorem drift {q : Rows Y} (hq : law q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i, potential (a * q.1 i) (b * q.2 i) =
      potential a b + Real.sqrt (a * b) * H q := by
  have ht (i) : Real.sqrt (a * q.1 i * (b * q.2 i)) =
      Real.sqrt (a * b) * Real.sqrt (q.1 i * q.2 i) := by
    rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg ha hb)]
  simp only [potential, prob, ht, sum_sub_distrib, ← sum_div, sum_add_distrib,
    ← mul_sum, hq.2.1, hq.2.2, hellinger hq]
  ring

abbrev Output (k : ℕ) := Rows (Fin k)

def balanced (a b : ℝ) (o : Output k) : Prop :=
  (∀ j, 0 ≤ o.1 j ∧ 0 ≤ o.2 j) ∧ (∑ j, o.1 j) = a ∧ (∑ j, o.2 j) = b

def fits (c : Box k) (o : Output k) : Prop :=
  ∀ j, arc (point c j) = 0 → residual (point c j) (o.1 j) (o.2 j) = 0

def earned (c : Box k) (o : Output k) : ℝ :=
  ∑ j, score (point c j) (o.1 j) (o.2 j)

theorem representatives {o : Output k} (ho : law o) :
    ∃ c : Box k, fits c o ∧ earned c o = H o := by
  obtain ⟨_, _, hu⟩ := law_facts ho
  let c : Box k := fun j => ⟨post o j, abs_le.mp (hu j)⟩
  refine ⟨c, ?_, ?_⟩
  · intro j h
    change arc (mean (o.1 j) (o.2 j)) = 0 at h
    have hs := arc_sq (show |mean (o.1 j) (o.2 j)| ≤ 1 from hu j)
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
    change residual (mean (o.1 j) (o.2 j)) _ _ = _
    rw [residual_eq (ho.1 j).1 (ho.1 j).2, ← sq, ← hs, mul_zero]
  · apply sum_congr rfl
    intro j _
    exact (at_mean (ho.1 j).1 (ho.1 j).2).trans ((node (ho.1 j).1 (ho.1 j).2).2.2.2.2)

def merge (o : Y → Output k) : Output k :=
  (fun j => ∑ i, (o i).1 j, fun j => ∑ i, (o i).2 j)

def emit (j : Fin k) (a b : ℝ) : Output k :=
  (fun l => if l = j then a else 0, fun l => if l = j then b else 0)

theorem earned_emit (c : Box k) (j : Fin k) :
    earned c (emit j a b) = score (point c j) a b := by
  unfold earned
  rw [sum_eq_single j]
  · simp [emit]
  · intro l _ h
    simp [emit, h, score, prob, residual]
  · simp

theorem merge_balanced {q : Rows Y} (hq : law q) {o : Y → Output k}
    (ho : ∀ i, balanced (a * q.1 i) (b * q.2 i) (o i)) :
    balanced a b (merge o) := by
  refine ⟨fun j => ⟨sum_nonneg fun i _ => ((ho i).1 j).1,
    sum_nonneg fun i _ => ((ho i).1 j).2⟩, ?_, ?_⟩
  · dsimp only [merge]
    rw [sum_comm]
    simp_rw [fun i => (ho i).2.1, ← mul_sum, hq.2.1, mul_one]
  · dsimp only [merge]
    rw [sum_comm]
    simp_rw [fun i => (ho i).2.2, ← mul_sum, hq.2.2, mul_one]

theorem merge_earned (o : Y → Output k) (c : Box k) :
    earned c (merge o) = ∑ i, earned c (o i) := by
  unfold earned
  rw [sum_comm (γ := Y)]
  apply sum_congr rfl
  intro j _
  simp only [score, residual, prob, merge, ← sum_div, sum_sub_distrib, sum_add_distrib, ← sum_mul]

/-- Endpoint restrictions propagate downwards because all residuals are nonnegative. -/
theorem child_fits {o : Y → Output k} {c : Box k} (hf : fits c (merge o))
    (ho : ∀ i j, 0 ≤ (o i).1 j ∧ 0 ≤ (o i).2 j) (i : Y) : fits c (o i) := by
  intro j hj
  have he : ∑ y, residual (point c j) ((o y).1 j) ((o y).2 j) = 0 := by
    simpa only [residual, prob, merge, ← sum_div, sum_sub_distrib, sum_add_distrib, ← sum_mul]
      using hf j hj
  have hz : |point c j| ≤ 1 := abs_le.mpr (c j).2
  exact (sum_eq_zero_iff_of_nonneg fun y _ =>
    residual_nonneg hz (ho y j).1 (ho y j).2).mp he i (mem_univ i)

/-- The actual two requirements on a purchased experiment from (2). -/
def allowed (h d : ℝ) (k : ℕ) [NeZero k] (q : Rows Y) : Prop :=
  law q ∧ |H q - h| ≤ h * d / 64 ∧
    ∀ c : Box k, 3 * d / 4 ≤ risk (mass q) (post q) h (point c)

def rate (h d : ℝ) := h + h * d / 64

/-- Before the first purchase the reserve is the desired strict gap.
Thereafter it is a lower bound on either of the two next actions. -/
def reserve (h d : ℝ) (c : Box k) (first : Bool) (a b : ℝ) :=
  if first then prob a b * (2 * d / 3)
  else (1 - d / 64) * (prob a b * loss h (mean a b) (point c))

variable {h d : ℝ}

theorem reserve_scale (h d : ℝ) (c : Box k) (first : Bool) (a b : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    reserve h d c first (a * t) (b * t) = t * reserve h d c first a b := by
  rcases ht.eq_or_lt with he | he
  · subst t
    simp [reserve, prob]
  have hu : mean (a * t) (b * t) = mean a b := by
    rw [mean, ← sub_mul, ← add_mul, mul_div_mul_right _ _ he.ne']
    rfl
  cases first <;> simp only [reserve, Bool.false_eq_true, if_false, if_true, hu, prob] <;> ring

theorem reserve_leaf (hh : 0 ≤ h) (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : Box k) (j : Fin k) (hf : fits c (emit j a b)) :
    score (point c j) a b + reserve h d c false a b ≤ potential a b := by
  have fit : arc (point c j) = 0 → residual (point c j) a b = 0 := by
    simpa only [emit, if_true] using hf j
  refine le_trans (add_le_add_left ?_ _) (terminal ha hb (abs_le.mpr (c j).2) fit)
  have hp := (node ha hb).1
  exact (mul_le_of_le_one_left (mul_nonneg hp (loss_nonneg hh _ (point c)))
    (by linarith : 1 - d / 64 ≤ 1)).trans
      (mul_le_mul_of_nonneg_left (loss_stop _ _ _ j) hp)

theorem reserve_continue (h : ℝ) (hd : d ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : Box k) :
    reserve h d c false a b ≤ (h - h * d / 64) * potential a b := by
  rw [(node ha hb).2.2.2.2]
  have ht := mul_le_mul_of_nonneg_left (loss_more h (mean a b) (point c)) (node ha hb).1
  have ht' := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1 - d / 64)
  exact ht'.trans_eq (by ring)

/-- A purchase pays for the current reserve. At the very first purchase we
retain the sum over children before using the uniform bound in (2). -/
theorem purchase {q : Rows Y} (hq : allowed h d k q)
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (c : Box k) (first : Bool)
    (fair : first = true → a = b) :
    Real.sqrt (a * b) * H q + reserve h d c first a b ≤
      prob a b * rate h d + ∑ i, reserve h d c false (a * q.1 i) (b * q.2 i) := by
  have hc : 0 ≤ 1 - d / 64 := by linarith
  have hmax : H q ≤ rate h d := by unfold rate; linarith [(abs_le.mp hq.2.1).2]
  have hp := (node ha hb).1
  cases first
  · have ht : 0 ≤ ∑ i, reserve h d c false (a * q.1 i) (b * q.2 i) := by
      apply sum_nonneg
      intro i _
      have hi := node (mul_nonneg ha (hq.1.1 i).1) (mul_nonneg hb (hq.1.1 i).2)
      exact mul_nonneg hc (mul_nonneg hi.1 (loss_nonneg hh _ _))
    have hn : 0 ≤ potential a b := by
      rw [(node ha hb).2.2.2.2]
      exact mul_nonneg hp (phi_nonneg _)
    have hmin : h - h * d / 64 ≤ H q := by linarith [(abs_le.mp hq.2.1).1]
    have ht' := (reserve_continue h hd1 ha hb c).trans (mul_le_mul_of_nonneg_right hmin hn)
    rw [potential] at ht'
    nlinarith only [ht, ht', mul_le_mul_of_nonneg_left hmax hp]
  · have he := fair rfl
    subst b
    have hsum : ∑ i, reserve h d c false (a * q.1 i) (a * q.2 i) =
        a * ((1 - d / 64) * risk (mass q) (post q) h (point c)) := by
      unfold risk
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_comm a (q.1 i), mul_comm a (q.2 i), reserve_scale _ _ _ _ _ _ ha]
      rfl
    have hslack : 2 * d / 3 ≤ (1 - d / 64) * risk (mass q) (post q) h (point c) := by
      exact le_trans (by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)] :
        2 * d / 3 ≤ (1 - d / 64) * (3 * d / 4))
        (mul_le_mul_of_nonneg_left (hq.2.2 c) hc)
    rw [hsum, ← sq, Real.sqrt_sq ha, reserve, if_pos rfl, show prob a a = a by unfold prob; ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hmax ha) (mul_le_mul_of_nonneg_left hslack ha)

/-- A free random split has identical rows. A paid split draws a fresh
experiment from the menu. The child derivations are indexed by the full answer. -/
def step (h d : ℝ) (k : ℕ) [NeZero k] (q : Rows Y) (buy : Bool) :=
  if buy then allowed h d k q else law q ∧ q.1 = q.2

theorem step_law {q : Rows Y} {buy : Bool} (hs : step h d k q buy) : law q := by
  cases buy <;> exact hs.1

theorem step_cost {q : Rows Y} {buy : Bool} (hs : step h d k q buy)
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (c : Box k) (first : Bool)
    (fair : first = true → a = b) :
    Real.sqrt (a * b) * H q + reserve h d c first a b ≤
      (if buy then prob a b else 0) * rate h d +
        ∑ i, reserve h d c (if buy then false else first) (a * q.1 i) (b * q.2 i) := by
  cases buy
  · have he : q.1 = q.2 := hs.2
    have hq := step_law hs
    have h0 : H q = 0 := by
      simp [H, info, post, mean, he]
    simp only [Bool.false_eq_true, if_false, h0, mul_zero, zero_mul, zero_add, he]
    simp_rw [fun i => reserve_scale h d c first a b (hq.1 i).2, ← sum_mul, hq.2.2, one_mul]
    exact le_rfl
  · exact purchase hs hh hd hd1 ha hb c first fair

/-- Finite operational semantics. The flag starts true, so a report must be
preceded by a purchase. n is the unconditional contribution to E N, not
the conditional number given arrival. No constraint links different children. -/
inductive Run (Y : Type*) [Fintype Y] (k : ℕ) [NeZero k] (h d : ℝ) :
    Bool → ℝ → ℝ → Output k → ℝ → Prop where
  | stop (a b : ℝ) (j : Fin k) : Run Y k h d false a b (emit j a b) 0
  | fork (first buy : Bool) (a b : ℝ) (q : Rows Y) (o : Y → Output k) (n : Y → ℝ)
      (hs : step h d k q buy)
      (sub : ∀ i, Run Y k h d (if buy then false else first)
        (a * q.1 i) (b * q.2 i) (o i) (n i)) :
      Run Y k h d first a b (merge o) ((if buy then prob a b else 0) + ∑ i, n i)

/-- Induction invariant for any fixed representatives, including endpoints. -/
theorem account {first : Bool} {o : Output k} {n : ℝ} (run : Run Y k h d first a b o n)
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hd1 : d ≤ 1) (c : Box k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (fair : first = true → a = b) :
    balanced a b o ∧
    (fits c o → earned c o + reserve h d c first a b ≤ potential a b + n * rate h d) := by
  induction run with
  | stop a b j =>
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro l
      by_cases he : l = j <;> simp [emit, he, ha, hb]
    · simp [emit]
    · simp [emit]
    · intro hf
      rw [earned_emit, zero_mul, add_zero]
      exact reserve_leaf hh hd ha hb c j hf
  | fork first buy a b q o n hs _ ih =>
    have hq := step_law hs
    have child (i : Y) := ih i (mul_nonneg ha (hq.1 i).1) (mul_nonneg hb (hq.1 i).2)
      (by
        cases buy
        · intro ht
          have he : q.1 = q.2 := hs.2
          rw [fair ht, he]
        · simp)
    refine ⟨merge_balanced hq (fun i => (child i).1), ?_⟩
    intro hf
    have hfit := child_fits hf (fun i => (child i).1.1)
    have ht := sum_le_sum (s := univ) fun i _ => (child i).2 (hfit i)
    rw [sum_add_distrib, sum_add_distrib, drift hq ha hb, ← sum_mul] at ht
    rw [merge_earned, add_mul]
    linarith only [ht, step_cost hs hh hd hd1 ha hb c first fair]

/-- Equation (4) for an arbitrary finite adaptive fresh-sample tree. -/
theorem stopped_tree {o : Output k} {n : ℝ} (run : Run Y k h d true 1 1 o n)
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    law o ∧ H o ≤ (h + h * d / 64) * n - 2 * d / 3 := by
  have ht (c : Box k) := account run hh hd hd1 c zero_le_one zero_le_one (fun _ => rfl)
  have ho : law o := (ht (fun _ => ⟨0, by constructor <;> norm_num⟩)).1
  obtain ⟨c, hf, he⟩ := representatives ho
  have hl := (ht c).2 hf
  rw [he] at hl
  norm_num [potential, prob, reserve, rate] at hl
  exact ⟨ho, by linarith⟩

end Tree

/-- For an actual target, the allowed paid experiments include all nearby
laws. The same positive gap works for every legal fresh tree at this target. -/
theorem outcome_test {q : Rows Y} (hq : law q) (hd : k < (values (mass q) (post q)).card) :
    let h := H q
    let d := delta (mass q) (post q) h k
    0 < h ∧ 0 < bound (mass q) (post q) k ∧ bound (mass q) (post q) k ≤ d ∧
    d ≤ h ^ 2 ∧ (∀ᶠ r in 𝓝 q, law r → Tree.allowed h d k r) ∧
    ∀ (o : Tree.Output k) (n : ℝ), Tree.Run Y k h d true 1 1 o n →
      law o ∧ H o ≤ (h + h * d / 64) * n - 2 * d / 3 ∧
        (h + h * d / 64) * n - 2 * d / 3 < (h + h * d / 64) * n := by
  obtain ⟨hp, _, hb⟩ := law_facts hq
  obtain ⟨hm, hl, hu⟩ := strict_margin hp hb hd
  obtain ⟨hh, hd', hd1, ht⟩ := menu_neighborhood hq hd
  refine ⟨hh, hm, hl, hu, ht.mono (fun r hr h => ⟨h, hr⟩), ?_⟩
  intro o n run
  obtain ⟨ho, hcost⟩ := Tree.stopped_tree run hh.le hd'.le hd1
  exact ⟨ho, hcost, sub_lt_self _ (by positivity)⟩

/-- Every deterministic one-purchase reporting rule is an instance.
In particular the legal class in outcome_test is inhabited at the target. -/
theorem one_purchase {q : Rows Y} (hq : law q) (hd : k < (values (mass q) (post q)).card)
    (f : Y → Fin k) :
    Tree.Run Y k (H q) (delta (mass q) (post q) (H q) k) true 1 1
      (Tree.merge (fun i => Tree.emit (f i) (q.1 i) (q.2 i))) 1 := by
  obtain ⟨_, _, _, _, ht, _⟩ := outcome_test hq hd
  have hs := ht.self_of_nhds hq
  have hrun := Tree.Run.fork (h := H q) (d := delta (mass q) (post q) (H q) k)
    true true 1 1 q (fun i => Tree.emit (f i) (1 * q.1 i) (1 * q.2 i))
    (fun _ => 0) hs (fun i => Tree.Run.stop _ _ (f i))
  simpa [Tree.prob] using hrun

/-! A stress test for the order of the quantifiers. Keep the same alphabet
and masses, but dilute the distinction between the two signs. -/

def fade (q : Rows Y) (t : ℝ) : Rows Y :=
  (fun i => (1 + t) / 2 * q.1 i + (1 - t) / 2 * q.2 i,
   fun i => (1 - t) / 2 * q.1 i + (1 + t) / 2 * q.2 i)

theorem fade_law {q : Rows Y} (hq : law q) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    law (fade q t) ∧ mass (fade q t) = mass q ∧
    post (fade q t) = (fun i => t * post q i) ∧
    (values (mass (fade q t)) (post (fade q t))).card = (values (mass q) (post q)).card := by
  have hm (i) : (fade q t).1 i + (fade q t).2 i = q.1 i + q.2 i := by
    dsimp [fade]
    ring
  have hm' : mass (fade q t) = mass q := by
    funext i
    rw [mass, Tree.prob, hm, mass, Tree.prob]
  have hp : post (fade q t) = (fun i => t * post q i) := by
    funext i
    rw [post, Tree.mean, hm, post, Tree.mean]
    dsimp [fade]
    ring
  refine ⟨⟨?_, ?_, ?_⟩, hm', hp, ?_⟩
  · intro i
    have h1 := (hq.1 i).1
    have h2 := (hq.1 i).2
    have h3 := sub_nonneg.mpr ht1
    dsimp [fade]
    constructor <;> positivity
  · simp only [fade, sum_add_distrib, ← mul_sum, hq.2.1, hq.2.2]
    ring
  · simp only [fade, sum_add_distrib, ← mul_sum, hq.2.1, hq.2.2]
    ring
  · rw [hm', hp]
    have hv : values (mass q) (fun i => t * post q i) =
        (values (mass q) (post q)).image (fun x => t * x) := by
      simp [values, active, image_image, Function.comp_def, ht.ne']
    rw [hv]
    exact card_image_of_injOn fun _ _ _ _ he => mul_left_cancel₀ ht.ne' he

theorem phi_le_sq {u : ℝ} (hu : |u| ≤ 1) : phi u ≤ u ^ 2 := by
  have h0 : 0 ≤ Tree.arc u := Real.sqrt_nonneg _
  have h1 : Tree.arc u ≤ 1 := sub_nonneg.mp (phi_nonneg u)
  change 1 - Tree.arc u ≤ u ^ 2
  nlinarith [Tree.arc_sq hu]

/-- There is no count-only or mass-and-count-only positive lower bound. -/
theorem no_count_only_gap {q : Rows Y} (hq : law q)
    (hd : k < (values (mass q) (post q)).card) {ε : ℝ} (he : 0 < ε) :
    ∃ r : Rows Y, law r ∧ mass r = mass q ∧
      (values (mass r) (post r)).card = (values (mass q) (post q)).card ∧
      0 < delta (mass r) (post r) (H r) k ∧ delta (mass r) (post r) (H r) k < ε := by
  let t := min (ε / 2) 1
  have ht : 0 < t := lt_min (half_pos he) zero_lt_one
  have ht1 : t ≤ 1 := min_le_right _ _
  have hte : t < ε := (min_le_left _ _).trans_lt (half_lt_self he)
  let r := fade q t
  obtain ⟨hr, hm, hb, hc⟩ := fade_law hq ht ht1
  have hd' : k < (values (mass r) (post r)).card := hc.symm ▸ hd
  obtain ⟨hp, hs, hu⟩ := law_facts hr
  have ht' : H r ≤ t ^ 2 := by
    calc
      H r ≤ ∑ i, mass r i * t ^ 2 := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hp i)
        refine (phi_le_sq (hu i)).trans ?_
        rw [hb, mul_pow]
        have hx := pow_le_pow_left (abs_nonneg _) ((law_facts hq).2.2 i) 2
        rw [sq_abs, one_pow] at hx
        exact mul_le_of_le_one_right (sq_nonneg _) hx
      _ = _ := by rw [← sum_mul, hs, one_mul]
  have h0 : 0 ≤ H r := info_nonneg hp _
  refine ⟨r, hr, hm, hc, (delta_pos_iff hp hu).mpr hd', ?_⟩
  exact (strict_margin hp hu hd').2.2.trans_lt
    ((pow_le_pow_left h0 ht' 2).trans_lt (by
      have h2 : t ^ 2 ≤ t := by nlinarith
      exact lt_of_le_of_lt (by nlinarith [sq_nonneg t]) hte))

end OtQuant
end

#print axioms OtQuant.packing
#print axioms OtQuant.separated
#print axioms OtQuant.uniform_gap
#print axioms OtQuant.strict_margin
#print axioms OtQuant.delta_pos_iff
#print axioms OtQuant.hellinger
#print axioms OtQuant.continuous_delta
#print axioms OtQuant.menu_neighborhood
#print axioms OtQuant.adjacent_bound
#print axioms OtQuant.family_bound
#print axioms OtQuant.family_count
#print axioms OtQuant.adjacent_rates
#print axioms OtQuant.Tree.terminal
#print axioms OtQuant.Tree.drift
#print axioms OtQuant.Tree.account
#print axioms OtQuant.Tree.stopped_tree
#print axioms OtQuant.outcome_test
#print axioms OtQuant.one_purchase
#print axioms OtQuant.fade_law
#print axioms OtQuant.no_count_only_gap
